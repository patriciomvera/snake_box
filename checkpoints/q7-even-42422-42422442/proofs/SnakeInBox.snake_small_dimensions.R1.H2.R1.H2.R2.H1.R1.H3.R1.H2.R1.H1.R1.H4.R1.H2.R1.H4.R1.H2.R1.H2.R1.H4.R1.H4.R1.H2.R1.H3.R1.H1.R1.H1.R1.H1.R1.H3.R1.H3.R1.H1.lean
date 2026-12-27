import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19543 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527091324072197799966) (lf 155653) (lf 155653)) (node (lf 1342130966025822218) (lf 1071984269629177960) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 62127843434513) (lf 132507057856721)) (node (node (lf 5167751181) (lf 116560312827956) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 792721504743063564) (lf 1482805) (lf 1482805)) (lf 1728711) (lf 8523833459)) (node (node (lf 12013707411) (lf 1044957718224109576) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 11007164452) (lf 532525) (lf 532525)) (lf 1040479) (lf 3293509)) (node (node (lf 1302559) (lf 1004399484933111844) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 8560081975002093977638) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803273) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 8707493781512778776584) (lf 3288702989) (lf 3288702989)) (lf 123709085573321) (lf 2007157)) (node (node (lf 43432789811215) (lf 112163071557696) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152566751396) (lf 7674638245168773726220) (lf 134152566751396) (lf 134152566751396)) (lf 8120901705) (lf 1148553160883421374)) (node (node (lf 954846693886673028) (lf 950357387305697292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 1044931881311469616) (lf 17114325151) (lf 17114325151)) (lf 1013431976714764448) (lf 3440987)) (node (node (lf 123705863954577) (lf 14966636582) (lf 123705863954577) (lf 123705863954577)) (node (lf 1053955576194228362) (lf 8707800044979138199594) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16846282987) (lf 112159850332176))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 747672308692598792) (lf 792728653582860428) (lf 792728653582860428)) (lf 8855446076609906933904) (lf 9150688575524852891828)) (node (node (lf 26939175854089) (lf 136352864600136) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220062870) (lf 8781713105571002810380) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1007699) (lf 3391773)) (node (node (lf 10671546503) (lf 1004393985898496014) (lf 10671546503) (lf 10671546503)) (node (lf 11953940561512800755716) (lf 1071986464424575084) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7315693605) (lf 3375473)) (node (node (lf 125356406571173) (lf 1071979318672736304) (lf 125356406571173) (lf 125356406571173)) (node (lf 8707854109071898132676) (lf 134152364916786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080994218402152652) (lf 1245208))) (node (node (node (lf 2885787659) (lf 139653010145376) (lf 2885787659) (lf 2885787659)) (node (lf 131954281685164) (lf 8707908112678497615880) (lf 131954281685164) (lf 131954281685164)) (lf 8117540287063797563540) (lf 9372063017957968363702)) (node (node (lf 114908697059465) (lf 136354475212896) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023577) (lf 8707655917696434176020) (lf 66524816023577) (lf 66524816023577)) (lf 2056395) (lf 3277107)) (node (node (lf 720660063086346376) (lf 1044951121959649300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503794375) (lf 8560081973902582349860) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3359103)) (node (node (lf 3825524745) (lf 1728568) (lf 3825524745) (lf 3825524745)) (node (lf 131405532684431) (lf 114362363281476) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913796814) (lf 9150666008041444212760)))) (node (node (node (node (lf 1204357) (lf 109961766567966) (lf 1204357) (lf 1204357)) (node (lf 128654404575370) (lf 1071986468652433516) (lf 128654404575370) (lf 128654404575370)) (lf 62128917192781) (lf 1085498367919587536)) (node (node (lf 95117487743109) (lf 136351522422836) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171315) (lf 6272631652368769122316) (lf 7852171315) (lf 7852171315)) (lf 1826967) (lf 2089211)) (node (node (lf 3556974613) (lf 1098994316682887176) (lf 3556974613) (lf 3556974613)) (node (lf 35738356211743) (lf 1062940782262845478) (lf 35738356211743) (lf 35738356211743)) (lf 2089183) (lf 3391821)) (node (node (lf 10551960982613777367054) (lf 1062965521542905892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769540) (lf 11140530214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1117020816129425608) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 1474612) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 765699906710355976) (lf 7315234853) (lf 7315234853)) (lf 123709085556937) (lf 13724918087124272316468)) (node (node (lf 113809185431687) (lf 139650862661696) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 855760899175546892) (lf 1499191) (lf 1499191)) (lf 14564368585) (lf 3350935)) (node (node (lf 954862087250813060) (lf 950373879980359692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592305) (lf 97867272749106) (lf 4362592305) (lf 4362592305)) (lf 1892581) (lf 3440993)) (node (node (lf 123708011454617) (lf 1071979318270083114) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928820162573) (lf 134151828045866) (lf 59928820162573) (lf 59928820162573)) (lf 15772246187) (lf 136349106503696))) (node (node (node (lf 4899151881) (lf 131955086458956) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693858444) (lf 765686707202113544) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728659) (lf 8523817079)) (node (node (lf 44531361882121) (lf 113263388508236) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 7674611224670521081870) (lf 35737953558553) (lf 35737953558553)) (lf 104576584825608356753915930) (lf 3440927)) (node (node (lf 1253401) (lf 950367283044712462) (lf 1253401) (lf 1253401)) (node (lf 125908377215173) (lf 6272640672762163413028) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3277173)) (node (node (lf 127005875298439) (lf 14966718512) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854107422429315212) (lf 1062957271447273528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1067481769849749676) (lf 98966247473176))) (node (node (node (lf 11476770955) (lf 139654620758136) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 6124958620587021942796) (lf 1466419) (lf 1466419)) (lf 974937) (lf 13872496543863466164280)) (node (node (lf 97316510998665) (lf 139654620758136) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889715) (lf 1098959680723943444) (lf 16845889715) (lf 16845889715)) (lf 6510321749) (lf 3178813)) (node (node (lf 972865490711134344) (lf 122607358967856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1035941177416278150) (lf 1044925280483213348) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577781927) (lf 3506559)) (node (node (lf 3288637449) (lf 950373883738456132) (lf 3288637449) (lf 3288637449)) (node (lf 8781650092566125265038) (lf 8781713142954398154832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1974385) (lf 98966650126366)))) (node (node (node (node (lf 80273610948740) (lf 123155906297886) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055131661) (lf 16376291444) (lf 26941055131661) (lf 26941055131661)) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 774698310208405636) (lf 109963377180726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557072917) (lf 90169349013516) (lf 3557072917) (lf 3557072917)) (lf 9076798002143725928598) (lf 14093884496544902529118)) (node (node (lf 99516071190675) (lf 116009215295500) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575607) (lf 93469226237994) (lf 12953575607) (lf 12953575607)) (lf 12986944728738600517712) (lf 3457359)) (node (node (lf 8191210140627843104918) (lf 14966620196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 129753513033766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763) (lf 9371756716550672252944))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 10738532360) (lf 97318390292621) (lf 97318390292621)) (lf 123709085556881) (lf 134706483601589)) (node (node (lf 711647915559436422) (lf 112163608428616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407757334) (lf 1071933684510556172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16711950553) (lf 3457297)) (node (node (lf 2080563207) (lf 1062972117002059788) (lf 2080563207) (lf 2080563207)) (node (lf 106115624206496) (lf 129753110380600) (lf 106115624206496) (lf 106115624206496)) (lf 1990887) (lf 3539297)) (node (node (lf 1008911880453079192) (lf 116010288349232) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130305886871749) (lf 107763951239216) (lf 130305886871749) (lf 130305886871749)) (lf 13429734148749317144620) (lf 9150296712871999160344))) (node (node (node (lf 84122371432581) (lf 131955220676686) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583834161) (lf 96766150443016) (lf 7583834161) (lf 7583834161)) (lf 102762089264516544363790356) (lf 17114800375)) (node (node (lf 10035389090457605750796) (lf 136353133035596) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524279136281) (lf 765699907515662356) (lf 66524279136281) (lf 66524279136281)) (lf 2056413) (lf 3178789)) (node (node (lf 10330573028832560988180) (lf 1098994317085540366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026937276964864197) (lf 8707610890496253411364) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906676901) (lf 3408249)) (node (node (lf 126456052375686) (lf 116011630624824) (lf 126456052375686) (lf 126456052375686)) (node (lf 100949364644900102929465414) (lf 1099008059235991608) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 100067638165556) (lf 13624270987) (lf 13624270987)) (node (lf 1378164161628233746) (lf 7674485122781442850828) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 581655) (lf 13872496542763149099064)) (node (node (lf 114910844559501) (lf 950340894362599432) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845791403) (lf 129752305074196) (lf 16845791403) (lf 16845791403)) (lf 761941) (lf 3440961)) (node (node (lf 10671579283) (lf 129756533358700) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 104464611000356) (lf 57729259970569) (lf 57729259970569)) (lf 66528037642313) (lf 7526956208386795044880)) (node (node (lf 7046733833) (lf 14161576004) (lf 7046733833) (lf 7046733833)) (node (lf 53331750412365) (lf 130857453863016) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913457) (lf 123155906297886)))) (node (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 6124949611188743929864) (lf 3020251149) (lf 3020251149)) (lf 114912858317001) (lf 16443662515)) (node (node (lf 918828891447050372) (lf 9150593966940080570422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 7674611223571009454092) (lf 134702322573477) (lf 134702322573477)) (lf 5973385241) (lf 115457101795695841518534718)) (node (node (lf 117108257235077) (lf 950350790235832332) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117047) (lf 1062942981286101034) (lf 140200686117047) (lf 140200686117047)) (lf 123709890896033) (lf 3391829)) (node (node (lf 88521357598865) (lf 950367284655325222) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772262603) (lf 1062942977796014122) (lf 15772262603) (lf 15772262603)) (lf 16040960235) (lf 7527172381168909221904))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 8560027915313891016712) (lf 130303739125901) (lf 130303739125901)) (lf 132505178546321) (lf 134705544077493)) (node (node (lf 927828394254614662) (lf 8855446071655795523656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 8707745985290935238668) (lf 855784546461073558) (lf 855784546461073558)) (lf 16711884953) (lf 3424537)) (node (node (lf 10268893319) (lf 14966423564) (lf 10268893319) (lf 10268893319)) (node (lf 106115624206496) (lf 13959954512) (lf 106115624206496) (lf 106115624206496)) (lf 7315726437) (lf 3178861)) (node (node (lf 10773348927599370608644) (lf 1004417077924724784) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 130306155323533) (lf 129754184122416) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873069) (lf 109961363914776))) (node (node (node (lf 7379382255801213173892) (lf 1736788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607917) (lf 9127264264) (lf 132504104607917) (lf 132504104607917)) (lf 121510330671253) (lf 16577880247)) (node (node (lf 88520417992845) (lf 139651802185806) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120639541) (lf 738671706507608084) (lf 8120639541) (lf 8120639541)) (lf 1826971) (lf 3260715)) (node (node (lf 88520954929289) (lf 950356288330924052) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026937276964839556) (lf 7674611236765148987428) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449944167) (lf 3506553)) (node (node (lf 7046750245) (lf 129756532932664) (lf 7046750245) (lf 7046750245)) (node (lf 100949364644899552838074382) (lf 107764890763326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735759) (lf 113259898847256))) (node (node (node (lf 1155085) (lf 9150485879449511854132) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 81373255860236) (lf 12148170899) (lf 12148170899)) (lf 1827033) (lf 1121531563521933528)) (node (node (lf 7674638256168252833928) (lf 1004400582565707784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705548954) (lf 801730904363253796) (lf 137451705548954) (lf 137451705548954)) (lf 14832804045) (lf 3547567)) (node (node (lf 1269899) (lf 1004393987374891044) (lf 1269899) (lf 1269899)) (node (lf 99135754527527676485877768) (lf 127554355527716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905372803303) (lf 86871082516496)) (node (node (lf 7046897673) (lf 14161674320) (lf 7046897673) (lf 7046897673)) (lf 62127843434569) (lf 132507192107241) (lf 139648580960286))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9150404802561591132190) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11611234443) (lf 1099005866588143720) (lf 11611234443) (lf 11611234443)) (lf 53331750395977) (lf 132507057856689)) (node (node (lf 95117487743115) (lf 9150593965840568942644) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639475) (lf 87970325921804) (lf 3825639475) (lf 3825639475)) (lf 2023635) (lf 8523833451)) (node (node (lf 7748434236364146507923) (lf 1062965519663857672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434221) (lf 765703206855852070) (lf 434221) (lf 434221)) (lf 778271) (lf 3408201)) (node (node (lf 10551960965571011592206) (lf 122606552809508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 96768163708966) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063176) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (node (lf 7315267629) (lf 76974940848136) (lf 7315267629) (lf 7315267629)) (lf 132505178595529) (lf 66528306159701)) (node (node (lf 87420906365067) (lf 116561118134336) (lf 87420906365067) (lf 87420906365067)) (node (lf 134152566751380) (lf 8707655913298387664908) (lf 134152566751380) (lf 134152566751380)) (lf 5973286937) (lf 9408965512754617893054)) (node (node (lf 954862087250813074) (lf 116007872430092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1144019871287656606) (lf 1062946279820984368) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 123708011454623) (lf 1004399485335765034) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679437) (lf 8781695107665167712298) (lf 1679437) (lf 1679437)) (lf 16040943819) (lf 9150593946049359642640))) (node (node (node (lf 1677860873) (lf 136352864600136) (lf 1677860873) (lf 1677860873)) (node (lf 1062946280693907620) (lf 8560036922513145774088) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 696403) (lf 1103514964915290292)) (node (node (lf 44531361898505) (lf 139651399532616) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 9003074034455920082956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007691) (lf 3440925)) (node (node (lf 12282224791) (lf 1004396184921784334) (lf 12282224791) (lf 12282224791)) (node (lf 11953940565910847266820) (lf 15839002732) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7852564549) (lf 3457393)) (node (node (lf 125355869642884) (lf 1098994319367241776) (lf 125355869642884) (lf 125355869642884)) (node (lf 8117504253868195217548) (lf 1062953972912341048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080994218402152620) (lf 139648178307096))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (node (lf 131953275011216) (lf 127552476479496) (lf 131953275011216) (lf 131953275011216)) (lf 9003002018649834406036) (lf 2039929)) (node (node (lf 97317584773263) (lf 139653010145376) (lf 97317584773263) (lf 97317584773263)) (node (lf 8120639513) (lf 96766955749396) (lf 8120639513) (lf 8120639513)) (lf 1663131) (lf 3359031)) (node (node (lf 7969714099905612644488) (lf 1062965520469164052) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512007) (lf 8707655926492527198244) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3383707)) (node (node (lf 7046897703) (lf 1826872) (lf 7046897703) (lf 7046897703)) (node (lf 8781650092566125297862) (lf 127556503011396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144046262788374734) (lf 131951596797976)))) (node (node (node (node (lf 1138823) (lf 112160789856286) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1099008065611399276) (lf 1417261) (lf 1417261)) (lf 53331750395921) (lf 1085498367919587504)) (node (node (lf 112709673787525) (lf 9372062981116543303732) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825639461) (lf 738667308461096972) (lf 3825639461) (lf 3825639461)) (lf 2023623) (lf 2056435)) (node (node (lf 5704458261) (lf 14966390792) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 11141382182) (lf 69823350956087) (lf 69823350956087)) (lf 1826975) (lf 3440973)) (node (node (lf 88521357615247) (lf 1062972118612672548) (lf 88521357615247) (lf 88521357615247)) (node (lf 7969930299079227113608) (lf 104464745218086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117024664621465800) (lf 6715425569931664982032))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 87970057486344) (lf 59926403915789) (lf 59926403915789)) (lf 132505178579145) (lf 13724918087123332661300)) (node (node (lf 113810124972175) (lf 7600977402648716738632) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796967) (lf 882782497342423052) (lf 31339772796967) (lf 31339772796967)) (lf 16711885013) (lf 3547567)) (node (node (lf 2080579607) (lf 1044951121422778380) (lf 2080579607) (lf 2080579607)) (node (lf 4362543153) (lf 1098976176351641650) (lf 4362543153) (lf 4362543153)) (lf 1925349) (lf 3473761)) (node (node (lf 123708011454609) (lf 14161362986) (lf 123708011454609) (lf 123708011454609)) (node (lf 59928551661581) (lf 1044931877552980016) (lf 59928551661581) (lf 59928551661581)) (lf 9224444023324234301610) (lf 139647641436176))) (node (node (node (lf 84122371432583) (lf 136353133035596) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450033) (lf 8560054936911655288840) (lf 1450033) (lf 1450033)) (lf 1744981) (lf 8121147447)) (node (node (lf 44533509398541) (lf 8855446073854818779212) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 7674638246268285353998) (lf 66524816023607) (lf 66524816023607)) (lf 1827037) (lf 3473695)) (node (node (lf 31337759285257) (lf 1044957718626762766) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 6494001601647080685604) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3309941)) (node (node (lf 12215181446) (lf 1044957721042681906) (lf 12215181446) (lf 12215181446)) (node (lf 8707854109071898083468) (lf 13153894456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994217999302828) (lf 7527091320773662916632))) (node (node (node (lf 13624254603) (lf 2080894) (lf 13624254603) (lf 13624254603)) (node (lf 1378131176279400466) (lf 6272532573176966791180) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 729111) (lf 13872496543863466033208)) (node (node (lf 114908697043081) (lf 950336496316022792) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819194011) (lf 9932570644) (lf 12819194011) (lf 12819194011)) (lf 6510321741) (lf 3277117)) (node (node (lf 972865490711117960) (lf 14966587448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1646665) (lf 1062939679261130788) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3539327)) (node (node (lf 7046832165) (lf 1044951125180874820) (lf 7046832165) (lf 7046832165)) (node (lf 8781650092016033906830) (lf 129756331606096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946281) (lf 100066161770526)))) (node (node (node (node (lf 4630585349) (lf 131951999451166) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 5239505895649074839560) (lf 59926672416811) (lf 59926672416811)) (lf 62127843385361) (lf 1990771)) (node (node (lf 918813498284261508) (lf 9150503894947532996662) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852171301) (lf 91268860657676) (lf 7852171301) (lf 7852171301)) (lf 6510288981) (lf 14093884496544902398014)) (node (node (lf 117108257235091) (lf 122606285062156) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 882798996190953514) (lf 12953575583) (lf 12953575583)) (lf 1585320401457348696) (lf 3539279)) (node (node (lf 8191210140627843104910) (lf 1004399485067329574) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443753096) (lf 134151559610406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8255299691) (lf 9150404794865009737744))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 6125057697579801018376) (lf 130304007577771) (lf 130304007577771)) (lf 132505178579089) (lf 136905641205973)) (node (node (lf 927820697673220230) (lf 8265069196502723313736) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841239) (lf 9395699724) (lf 105015642841239) (lf 105015642841239)) (lf 15101272217) (lf 3522833)) (node (node (lf 3691241495) (lf 1071972719187050508) (lf 3691241495) (lf 3691241495)) (node (lf 12953567408) (lf 134151156957240) (lf 12953567408) (lf 12953567408)) (lf 1990891) (lf 3162467)) (node (node (lf 1008911880453079184) (lf 122607358115888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130305886871693) (lf 114361021104176) (lf 130305886871693) (lf 130305886871693)) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 110511187370117) (lf 136353267253326) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703057) (lf 936823494652919816) (lf 7583703057) (lf 7583703057)) (lf 102762974726248130400632852) (lf 16712130791)) (node (node (lf 10035389090457605750792) (lf 139651667968076) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543157) (lf 801728704534691860) (lf 4362543157) (lf 4362543157)) (lf 1810587) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 14966439950) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 954875284611965060) (lf 91270471270436) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443547845) (lf 3424633)) (node (node (lf 3288653861) (lf 114354779979832) (lf 3288653861) (lf 3288653861)) (node (lf 100948774286038799349235726) (lf 15838576696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192090831) (lf 9150485864056349065240))) (node (node (node (lf 11476885643) (lf 9150449850652492824628) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 78074720927756) (lf 12282405043) (lf 12282405043)) (lf 974871) (lf 1121531563521933528)) (node (node (lf 97317584773257) (lf 1004392885984198664) (lf 97317584773257) (lf 97317584773257)) (node (lf 104465551409306) (lf 130851816718356) (lf 104465551409306) (lf 104465551409306)) (lf 761933) (lf 3473729)) (node (node (lf 10671579275) (lf 134154579869812) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 8707800041680603316260) (lf 57729796874249) (lf 57729796874249)) (lf 8121098345) (lf 9150269686876188377104)) (node (node (lf 3825606665) (lf 1044957723055947856) (lf 3825606665) (lf 3825606665)) (node (lf 62127843434573) (lf 130857722298476) (lf 62127843434573) (lf 62127843434573)) (lf 62129856716849) (lf 131951999451166)))) (node (node (node (node (lf 9463472261) (lf 113261241024556) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 6493884492663606050824) (lf 7315234859) (lf 7315234859)) (lf 123709085573325) (lf 16846348531)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 8707628891700623392780) (lf 134702322573461) (lf 134702322573461)) (lf 6510288969) (lf 1148555360443678942)) (node (node (lf 117110136316053) (lf 1004396184787566604) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200686117023) (lf 1098971778305130538) (lf 140200686117023) (lf 140200686117023)) (lf 123709622460577) (lf 3359063)) (node (node (lf 106113677910169) (lf 1062965521677123622) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758980235) (lf 11408965674) (lf 13758980235) (lf 13758980235)) (lf 16846266603) (lf 9150485859658302554128))) (node (node (node (lf 11208417415) (lf 1572928) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 8707601867903835865096) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353681) (lf 1117027414004498644)) (node (node (lf 1187857) (lf 9150593976835685220424) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 107761535320076) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 761931) (lf 3473689)) (node (node (lf 12282175639) (lf 950340894765252622) (lf 12282175639) (lf 12282175639)) (node (lf 12953452704) (lf 1062977066146562152) (lf 12953452704) (lf 12953452704)) (lf 7852597349) (lf 3244397)) (node (node (lf 99517413499013) (lf 1044957720908464176) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960629957) (lf 130853695766576) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823949) (lf 123155503644696))) (node (node (node (lf 900799099506311300) (lf 131956428636256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132503030833297) (lf 104462731952136) (lf 132503030833297) (lf 132503030833297)) (lf 134705007206549) (lf 17114783975)) (node (node (lf 97316511015053) (lf 123159530176596) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279119897) (lf 9002749779680795328532) (lf 66524279119897) (lf 66524279119897)) (lf 1728715) (lf 3326251)) (node (node (lf 88520954912905) (lf 1004399483859370004) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 8707628904894762926116) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 3539321)) (node (node (lf 3825606695) (lf 129757338239032) (lf 3825606695) (lf 3825606695)) (node (lf 131405666967695) (lf 114361960628286) (lf 131405666967695) (lf 131405666967695)) (lf 140203773485263) (lf 116558433779736))) (node (node (node (lf 1140957189) (lf 109963242962996) (lf 1140957189) (lf 1140957189)) (node (lf 16308936883) (lf 738678309214519308) (lf 16308936883) (lf 16308936883)) (lf 1777863) (lf 136905708339416)) (node (node (lf 1204243) (lf 122604673761288) (lf 1204243) (lf 1204243)) (node (lf 137450900242586) (lf 90170691354660) (lf 137450900242586) (lf 137450900242586)) (lf 123160135106764) (lf 3178821)) (node (node (lf 221197) (lf 950352990869733412) (lf 221197) (lf 221197)) (node (lf 99135754527527676485861384) (lf 129753378816036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789404873) (lf 100065222246416)) (node (node (lf 1400875) (lf 14966980688) (lf 1400875) (lf 1400875)) (lf 44535523123217) (lf 132507192107185) (lf 9150395795362336374814))))) (node (node (node (node (node (lf 1106053) (lf 100066161770526) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 15570985064) (lf 15772000427) (lf 15772000427)) (lf 62127843418185) (lf 132507057660081)) (node (node (lf 112709673787531) (lf 9150666023434607001652) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187621) (lf 10738565132) (lf 3557187621) (lf 3557187621)) (lf 1728663) (lf 17114816755)) (node (node (lf 1220629) (lf 1062972116733624328) (lf 1220629) (lf 1220629)) (node (lf 173727132581932) (lf 91270202982438) (lf 173727132581932) (lf 173727132581932)) (lf 1843423) (lf 3424585)) (node (node (lf 10551960982613777399830) (lf 1004407181514620964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668971721) (lf 1044926379994841126) (lf 128107668971721) (lf 128107668971721)) (lf 1117024664621465828) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 6493893499862860808200) (lf 59926672416781) (lf 59926672416781)) (lf 132506252353743) (lf 66528306045013)) (node (node (lf 113809185431691) (lf 123158187999296) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098977826827436180) (lf 9002803818478277361676) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8120901657) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 122604942196748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 1071953479075741744) (lf 1581121) (lf 1581121)) (lf 1013431976446263456) (lf 3375457)) (node (node (lf 106113677861009) (lf 122606955462698) (lf 106113677861009) (lf 106113677861009)) (node (lf 59928820162629) (lf 127554758180906) (lf 59928820162629) (lf 59928820162629)) (lf 16040943787) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 1638472) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693907596) (lf 8707610875103090622472) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1745107) (lf 1117027413064843444)) (node (node (lf 44533509398543) (lf 8265069198701746569292) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825655861) (lf 129751768203276) (lf 3825655861) (lf 3825655861)) (lf 614427) (lf 3359007)) (node (node (lf 12282159239) (lf 1004399483456716814) (lf 12282159239) (lf 12282159239)) (node (lf 117111747322053) (lf 15973220462) (lf 117111747322053) (lf 117111747322053)) (lf 15906709733) (lf 3482023)) (node (node (lf 125356406513796) (lf 11811840048) (lf 125356406513796) (lf 125356406513796)) (node (lf 8707800064226900869260) (lf 12751192120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8855504637150434525356) (lf 7084360455804573614104))) (node (node (node (lf 9597722763) (lf 1966192) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564863632) (lf 129751499767816) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 9002984002601856041108) (lf 66528306077753)) (node (node (lf 114909770817679) (lf 136355548954736) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819259563) (lf 97866467393556) (lf 12819259563) (lf 12819259563)) (lf 2056347) (lf 3424567)) (node (node (lf 972865490711134356) (lf 1098994317488193556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503843527) (lf 96768029491236) (lf 15503843527) (lf 15503843527)) (lf 16040911047) (lf 3441023)) (node (node (lf 7046750217) (lf 14161526846) (lf 7046750217) (lf 7046750217)) (node (lf 8191291231262545068174) (lf 129755526299716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788341966) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 15839420524) (lf 26941055131685) (lf 26941055131685)) (lf 62127843418129) (lf 1085498367919390896)) (node (node (lf 112711552868493) (lf 139650057355316) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639445) (lf 7674584201973245181964) (lf 3825639445) (lf 3825639445)) (lf 1630359) (lf 2056427)) (node (node (lf 5704425477) (lf 1004380791624548364) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956063) (lf 792727003643379754) (lf 69823350956063) (lf 69823350956063)) (lf 1843297) (lf 3359055)) (node (node (lf 105014166282383) (lf 1071979317867429924) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560226109437932765320) (lf 107763280150566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1117024664621449416) (lf 8855247882485865283600))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 1062937482117349384) (lf 7315234829) (lf 7315234829)) (lf 114912724066449) (lf 136905641320661)) (node (node (lf 113810124955787) (lf 8265060189303468556360) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 936825693676175372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564368537) (lf 3375377)) (node (node (lf 3691192343) (lf 1044957718492545036) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047669808) (lf 11946688562) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990885) (lf 3490145)) (node (node (lf 864779649745617040) (lf 14966669354) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 100344237589254090412032012) (lf 11811618864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613) (lf 86871619387416))) (node (node (node (lf 110510650499207) (lf 1671244) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703085) (lf 792708304966385672) (lf 7583703085) (lf 7583703085)) (lf 64327135043605) (lf 8523800631)) (node (node (lf 44533509398537) (lf 123158993305676) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 9529917454) (lf 3825655833) (lf 3825655833)) (lf 1810643) (lf 3490079)) (node (node (lf 10330428896601853558792) (lf 1062965520066510862) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111747289221) (lf 747687701855387684) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 3252619)) (node (node (lf 15436529831) (lf 14161428530) (lf 15436529831) (lf 15436529831)) (node (lf 61028331806795) (lf 13959299128) (lf 61028331806795) (lf 61028331806795)) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 8264961099116549947444) (lf 10403045515) (lf 10403045515)) (node (lf 1378164161762459699) (lf 6493893502061884063756) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 778263) (lf 113643491687329514818043960)) (node (node (lf 97317584773261) (lf 1004379691844468744) (lf 97317584773261) (lf 97317584773261)) (node (lf 16845889707) (lf 107762072190996) (lf 16845889707) (lf 16845889707)) (lf 794717) (lf 3375425)) (node (node (lf 1269787) (lf 116011631378500) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 1098968476816965668) (lf 57729259986953) (lf 57729259986953)) (lf 9076870068535266164902) (lf 83572547584016)) (node (node (lf 3825508361) (lf 1062965523690389572) (lf 3825508361) (lf 3825508361)) (node (lf 1712209) (lf 8781713156148537688168) (lf 1712209) (lf 1712209)) (lf 62129856946257) (lf 105563719991326)))) (node (node (node (node (lf 2483134469) (lf 136350046027806) (lf 2483134469) (lf 2483134469)) (node (lf 3020251173) (lf 720652915320127496) (lf 3020251173) (lf 3020251173)) (lf 62128917192721) (lf 7852679219)) (node (node (lf 7527046280383705464964) (lf 112162400469046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852171285) (lf 6494019602851450667020) (lf 7852171285) (lf 7852171285)) (lf 5973385289) (lf 14093884496544365527102)) (node (node (lf 117110136283283) (lf 950349690724188172) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 936842191719497770) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348688) (lf 3244369)) (node (node (lf 8191210140627843072142) (lf 122606687027238) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302231115) (lf 8707655929791062081578) (lf 5302231115) (lf 5302231115)) (lf 7449960523) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 6272631650169745866760) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353737) (lf 136905641205941)) (node (node (lf 927828394321764490) (lf 8855365006862502707272) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322675) (lf 8707718963693170966540) (lf 135802505322675) (lf 135802505322675)) (lf 16711885001) (lf 3375385)) (node (node (lf 10268893331) (lf 1098994316951322636) (lf 10268893331) (lf 10268893331)) (node (lf 12953567392) (lf 1310776) (lf 12953567392) (lf 12953567392)) (lf 133056612319460) (lf 3260771)) (node (node (lf 1008911880453030032) (lf 1004407182319927344) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912724033677) (lf 127555160834096) (lf 114912724033677) (lf 114912724033677)) (lf 13429720636300764741676) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 1687630) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446929) (lf 1044909887320424456) (lf 62126769446929) (lf 62126769446929)) (lf 134704738771141) (lf 16712130743)) (node (node (lf 10035389090457605734408) (lf 8855446074954330406990) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524816023605) (lf 87970862792724) (lf 66524816023605) (lf 66524816023605)) (lf 1827019) (lf 3162411)) (node (node (lf 10330573028832560971784) (lf 116009215361044) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1026932878649892996) (lf 6494019616045590200356) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547813) (lf 3449251)) (node (node (lf 3825524773) (lf 122609505796152) (lf 3825524773) (lf 3825524773)) (node (lf 100949364644900102929465358) (lf 15972810808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735783) (lf 109961363914776))) (node (node (node (lf 13624500363) (lf 105565196386356) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 6493920523659648335884) (lf 100617462112403) (lf 100617462112403)) (lf 103367511432038938879508502) (lf 136905708437736)) (node (node (lf 114910844559497) (lf 950356287525617672) (lf 114910844559497) (lf 114910844559497)) (node (lf 137451705614506) (lf 747687708834709540) (lf 137451705614506) (lf 137451705614506)) (lf 15101305045) (lf 3506497)) (node (node (lf 1302683) (lf 1728672) (lf 1302683) (lf 1302683)) (node (lf 99135754527527676485877828) (lf 114360215797796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7584161865) (lf 83572547584016)) (node (node (lf 7046897713) (lf 1062965524495695952) (lf 7046897713) (lf 7046897713)) (node (lf 44535523155985) (lf 134156257230956) (lf 44535523155985) (lf 44535523155985)) (lf 62129722695729) (lf 136350046027806)))) (node (node (node (node (lf 10000343173) (lf 1409068) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 630578718380752904) (lf 59926403964941) (lf 59926403964941)) (lf 132505178595533) (lf 16846315699)) (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 93467883945996) (lf 134702322458773) (lf 134702322458773)) (lf 8120967257) (lf 1148555360443547838)) (node (node (lf 117110136283269) (lf 950356287794053132) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292319) (lf 11409817642) (lf 12819292319) (lf 12819292319)) (lf 1013431976714764496) (lf 3424599)) (node (node (lf 123705863954585) (lf 1071979318001647654) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772278987) (lf 8707718980185845383210) (lf 15772278987) (lf 15772278987)) (lf 15906726091) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 139650862661696) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 90169080578056) (lf 130304007577765) (lf 130304007577765)) (lf 8855378520966094717072) (lf 1117027414004498612)) (node (node (lf 9346855575561) (lf 123158724870216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 114358605185036) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1007709) (lf 3490073)) (node (node (lf 10671546515) (lf 950349690858405902) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 1071984265401319528) (lf 1613893) (lf 1613893)) (lf 7852630117) (lf 3342701)) (node (node (lf 125906229502117) (lf 1062965522348212272) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 134152230699056) (lf 130305886822541) (lf 130305886822541)) (lf 132507057823917) (lf 131951596797976))) (node (node (node (lf 900803498022609030) (lf 136354475212896) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607889) (lf 107761266884616) (lf 132504104607889) (lf 132504104607889)) (lf 134704470204565) (lf 17114783927)) (node (node (lf 88520417992841) (lf 136353669906516) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362543129) (lf 90169885884436) (lf 4362543129) (lf 4362543129)) (lf 2056403) (lf 3162419)) (node (node (lf 119307817394325) (lf 116008409301012) (lf 119307817394325) (lf 119307817394325)) (node (lf 5302198343) (lf 93469494558756) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 3187075)) (node (node (lf 3288653833) (lf 130856849883192) (lf 3288653833) (lf 3288653833)) (node (lf 131405532717255) (lf 129755123646526) (lf 131405532717255) (lf 131405532717255)) (lf 140203773452495) (lf 9150593950447406153752))) (node (node (node (lf 3020038157) (lf 112162266251316) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 747685508469276684) (lf 16308953267) (lf 16308953267)) (lf 2023641) (lf 136905574121688)) (node (node (lf 3422773267) (lf 950367282642059272) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372394033306) (lf 1044925284241702948) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 794719) (lf 3227973)) (node (node (lf 172045) (lf 1004396186398179364) (lf 172045) (lf 172045)) (node (lf 128107132035271) (lf 134151425392676) (lf 128107132035271) (lf 128107132035271)) (lf 136905372803301) (lf 105562780467216)) (node (node (lf 163834346438699) (lf 1062977069569114216) (lf 163834346438699) (lf 163834346438699)) (lf 62128917192783) (lf 132507192074449) (lf 98966650126366))))) (node (node (node (node (node (lf 1138821) (lf 105563719991326) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 15571083368) (lf 15771984011) (lf 15771984011)) (lf 44535388905489) (lf 132506789224625)) (node (node (lf 112711552835723) (lf 131953475846196) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187605) (lf 6125057699778824273932) (lf 3557187605) (lf 3557187605)) (lf 2023647) (lf 17114816747)) (node (node (lf 1677893651) (lf 1071979315988381704) (lf 1677893651) (lf 1677893651)) (node (lf 1564735) (lf 1044926383753330726) (lf 1564735) (lf 1564735)) (lf 1827023) (lf 3457353)) (node (node (lf 10551960982613777399822) (lf 1044957720103157796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035209) (lf 1062940778772758566) (lf 128107132035209) (lf 128107132035209)) (lf 1080992019110461640) (lf 1179664))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 81372987424776) (lf 3020201997) (lf 3020201997)) (lf 123709085573265) (lf 66528305913909)) (node (node (lf 87420906365063) (lf 136352327729216) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152566636692) (lf 96766418878476) (lf 134152566636692) (lf 134152566636692)) (lf 15101272277) (lf 3293443)) (node (node (lf 954862087049461892) (lf 950367282910494732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592313) (lf 11812470832) (lf 4362592313) (lf 4362592313)) (lf 1594336947366314084) (lf 3408225)) (node (node (lf 123705863905425) (lf 1062965521945559082) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 129753781469226) (lf 44535388872717) (lf 44535388872717)) (lf 16846250155) (lf 131951059927056))) (node (node (node (lf 4899086345) (lf 116561923440716) (lf 4899086345) (lf 4899086345)) (node (lf 1062944631225090188) (lf 91268592222216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1990867) (lf 2023543)) (node (node (lf 26939175837705) (lf 8855365009061525962828) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 134149814779916) (lf 4362543159) (lf 4362543159)) (lf 1007643) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 122605076414478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 112713432342661) (lf 16375873652) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 3178869)) (node (node (lf 1026919682631049348) (lf 14161412144) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854109071898132620) (lf 936856480001851448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218401956012) (lf 9150395792063801491480))) (node (node (node (lf 10403029131) (lf 2031736) (lf 10403029131) (lf 10403029131)) (node (lf 131954281685136) (lf 134149546344456) (lf 131954281685136) (lf 131954281685136)) (lf 9003002017000365523092) (lf 13872496543863466164312)) (node (node (lf 88520417976457) (lf 139654083887216) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819259547) (lf 1062930883168108564) (lf 12819259547) (lf 12819259547)) (lf 9224371956932425629850) (lf 3506487)) (node (node (lf 972861642219094152) (lf 14161182740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893165191) (lf 97867541135396) (lf 13893165191) (lf 13893165191)) (lf 16040911015) (lf 3473791)) (node (node (lf 3825606693) (lf 14966833214) (lf 3825606693) (lf 3825606693)) (node (lf 8781650092566125297806) (lf 8707908152260916215888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144045712696983758) (lf 139648178307096)))) (node (node (node (node (lf 1204363) (lf 116558836432926) (lf 1204363) (lf 1204363)) (node (lf 3288703019) (lf 15973736558) (lf 3288703019) (lf 3288703019)) (lf 62128917192777) (lf 1085498367650955440)) (node (node (lf 112711552835717) (lf 105565330604086) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204085) (lf 8707601870102859120652) (lf 7852204085) (lf 7852204085)) (lf 2023575) (lf 2089087)) (node (node (lf 5704687637) (lf 950340894631034892) (lf 5704687637) (lf 5704687637)) (node (lf 69823216672799) (lf 801734202898137130) (lf 69823216672799) (lf 69823216672799)) (lf 12986944728738600517712) (lf 3440975)) (node (node (lf 8191075032088930599054) (lf 14161313828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262138234951729288) (lf 127554489745446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976939) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 1071944681372106760) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353741) (lf 136905641320629)) (node (node (lf 113810124955783) (lf 8855355999663247949896) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104703966975552176150) (lf 1062926485121597452) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101272265) (lf 3440913)) (node (node (lf 2080563219) (lf 1062965519932293132) (lf 2080563219) (lf 2080563219)) (node (lf 106115691323553) (lf 127554087092280) (lf 106115691323553) (lf 106115691323553)) (lf 1925351) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 1004400585250062384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 8707746005082144538672) (lf 114912724082829) (lf 114912724082829)) (lf 62129722466349) (lf 6715326495137909162008))) (node (node (node (lf 110511187370119) (lf 139651667968076) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477585) (lf 8560081958509419560968) (lf 4362477585) (lf 4362477585)) (lf 102762974726248130400632900) (lf 16712130803)) (node (node (lf 10035244958226898321416) (lf 131955086458956) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120639543) (lf 114358739402766) (lf 8120639543) (lf 8120639543)) (lf 1810635) (lf 3522847)) (node (node (lf 10330573011789929414664) (lf 1071979316391034894) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377182341) (lf 8560036937906308562980) (lf 125908377182341) (lf 125908377182341)) (lf 15906676933) (lf 3375481)) (node (node (lf 15436406918) (lf 122608297689144) (lf 15436406918) (lf 15436406918)) (node (lf 61028331806735) (lf 15570108472) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 9150449835259330035736))) (node (node (node (lf 11476787339) (lf 9150404814656219037748) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158069854226) (lf 639588116658765836) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 974919) (lf 13872496543862660726840)) (node (node (lf 114909770817677) (lf 1004380791356112904) (lf 114909770817677) (lf 114909770817677)) (node (lf 12013887643) (lf 114359142055956) (lf 12013887643) (lf 12013887643)) (lf 6241820749) (lf 3408193)) (node (node (lf 253979) (lf 127558315409512) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 11006312484) (lf 44535120437257) (lf 44535120437257)) (lf 1908841) (lf 6715299469142098378768)) (node (node (lf 7046897701) (lf 1098994320709419076) (lf 7046897701) (lf 7046897701)) (node (lf 44535523156041) (lf 129757942218856) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946225) (lf 112160789856286)))) (node (node (node (node (lf 4630618117) (lf 139648580960286) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 6051162634893771505672) (lf 59926403964965) (lf 59926403964965)) (lf 101553901283135817486237712) (lf 16846332147)) (node (node (lf 918828891648401546) (lf 116560447045686) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 7010528436916257636364) (lf 99517816152213) (lf 99517816152213)) (lf 8120901717) (lf 14093884494345342271550)) (node (node (lf 99516071190661) (lf 1004392886252634124) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691372703) (lf 1044928582776586282) (lf 106115691372703) (lf 106115691372703)) (lf 1585320401457315920) (lf 3375445)) (node (node (lf 8191210140077751713934) (lf 1004407181648838694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 96768432144426) (lf 13893214411) (lf 13893214411)) (lf 7449960491) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 139650191573046) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 738665109437841416) (lf 130303739125925) (lf 130303739125925)) (lf 123709085524113) (lf 136905641074869)) (node (node (lf 927828394321764486) (lf 113263120072776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322663) (lf 104463000387596) (lf 135802505322663) (lf 135802505322663)) (lf 14564270233) (lf 3408153)) (node (node (lf 10671562903) (lf 14161117196) (lf 10671562903) (lf 10671562903)) (node (lf 106115624206496) (lf 12751994942) (lf 106115624206496) (lf 106115624206496)) (lf 1876069) (lf 3309923)) (node (node (lf 1351717) (lf 950367285326413872) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 9003074054247129382960) (lf 121510062301325) (lf 121510062301325)) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 684626317392527492) (lf 139651802185806) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 1062924286098341896) (lf 106114751766673) (lf 106114751766673)) (lf 134704738771093) (lf 17114783987)) (node (node (lf 79724190736521) (lf 131955220676686) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 10738630676) (lf 3825639449) (lf 3825639449)) (lf 2056415) (lf 3244331)) (node (node (lf 88520954929301) (lf 950350790772703252) (lf 88520954929301) (lf 88520954929301)) (node (lf 1026937276696404100) (lf 765702100364902436) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15369543845) (lf 3473785)) (node (node (lf 2617548809) (lf 127558314950712) (lf 2617548809) (lf 2617548809)) (node (lf 100949364644900102929432590) (lf 16375513144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063) (lf 112160387203096))) (node (node (node (lf 7453250302387237781643) (lf 8855337974269622157364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 8707529812508821061644) (lf 133602945179827) (lf 133602945179827)) (lf 1777875) (lf 136905708437720)) (node (node (lf 114910844690577) (lf 1004399483054063624) (lf 114910844690577) (lf 114910844690577)) (node (lf 137451705614490) (lf 765702107344224292) (lf 137451705614490) (lf 137451705614490)) (lf 15101305037) (lf 3522881)) (node (node (lf 1269907) (lf 1826976) (lf 1269907) (lf 1269907)) (node (lf 99135164195684672269221896) (lf 8781695104366632828964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8121032777) (lf 86871082516496)) (node (node (lf 7046832137) (lf 1098994321514725456) (lf 7046832137) (lf 7046832137)) (lf 53331750412361) (lf 13577312605488242360368) (lf 1294366)))) (node (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 8559919828922833928200) (lf 3288703013) (lf 3288703013)) (lf 114912858316945) (lf 9224480056519836713138)) (node (node (lf 17043571204107) (lf 139650191573046) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517749035156) (lf 7231916387398939181068) (lf 99517749035156) (lf 99517749035156)) (lf 6510288921) (lf 1148555359906676926)) (node (node (lf 810731505810817156) (lf 1004399483322499084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325175) (lf 96767761121328) (lf 17114325175) (lf 17114325175)) (lf 8302034753247350751392) (lf 3359067)) (node (node (lf 106113677910161) (lf 14161330214) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893197963) (lf 107763548586026) (lf 13893197963) (lf 13893197963)) (lf 15906726059) (lf 9150503874056812068880))) (node (node (node (lf 7305658333200028598407) (lf 112163608428616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 6494001586253917896712) (lf 130303739076749) (lf 130303739076749)) (lf 8855446076609906966672) (lf 1117027414004367540)) (node (node (lf 44531361898509) (lf 131954818023496) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 127552744914956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761883) (lf 3522841)) (node (node (lf 12282159251) (lf 1004392886386851854) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 15570567272) (lf 46734412161093) (lf 46734412161093)) (lf 7315693637) (lf 3285391)) (node (node (lf 98967590576260) (lf 1062972119417978928) (lf 98967590576260) (lf 98967590576260)) (node (lf 130306960629901) (lf 11945836594) (lf 130306960629901) (lf 130306960629901)) (lf 132507057627309) (lf 136349643374616))) (node (node (node (lf 900803498022609028) (lf 1835104) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105564995944592) (lf 114358336749576) (lf 105564995944592) (lf 105564995944592)) (lf 9003002018649834406084) (lf 16577781943)) (node (node (lf 97316511015049) (lf 9150666047623862812768) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120705081) (lf 93468420816916) (lf 8120705081) (lf 8120705081)) (lf 1728667) (lf 3227955)) (node (node (lf 119307817394313) (lf 950373880517230612) (lf 119307817394313) (lf 119307817394313)) (node (lf 13893181639) (lf 792723698129174564) (lf 13893181639) (lf 13893181639)) (lf 16577798375) (lf 3416479)) (node (node (lf 7046832167) (lf 134154579509304) (lf 7046832167) (lf 7046832167)) (node (lf 131405532717199) (lf 130854635290686) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788374758) (lf 123155503644696))) (node (node (node (lf 5167521805) (lf 113261777895476) (lf 5167521805) (lf 5167521805)) (node (lf 1089971177462849682) (lf 765699906978791436) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777815) (lf 2056315)) (node (node (lf 10403094675) (lf 1004417075240370184) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 1062939682751217700) (lf 532533) (lf 532533)) (lf 778319) (lf 3260741)) (node (node (lf 1279072873453092876) (lf 950356289404665892) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 128107132035269) (lf 792724797640802342) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 109960827043856)) (node (node (lf 1342130966025822218) (lf 1062977070374420584) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 53331750412305) (lf 132507192074417) (lf 7379517371482252951582))))))
set_option maxRecDepth 524288 in
private def p19543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11cc65082bc9a77010c0a94bfd8a060c3c5fe4d178a12345a69cc1f9147934de221810508a534d601481c28df312340b146b38df21aca386c7630e1934ce00d80908d5f14140ce84b30a41055635780d2829b0554235814c88bf110c24b810f0c4e13c422943f5888a117a068c07f07ea0342647c445191d1d0e3a287429a6311fc24786769a5f04b46754d2d84e63262664c4fd199134ae376832c99ff126467f4d29826e142c0cc818f02d205940518d288bcb2e040fc85e49a5304446874cc9999233f2157c12d055e07940a94463888a118a3b4c5010ed1321e2528c869a4f1d443354d25823a04540084d238a16050c0ba81969a43123424582bc9a3f01fc0bf4d1d872e139a643c151190619aa15dc3110a0a321a15cc2b9091e0aea3b4c7690309346e25681649a33134426982f69977142c65d4d17863e321a64ec185193a0cb268ac31f1981344e02a8c229a23141467d4751983e1d42687c05100960042686c25d0675342e221833f089d1b8e3b186e28e371d8c38d84749a13195c32d8534999333241964cbd898e32f2683c505086a12bc28e4d05850a2bea37bc6f90ded340e3b387118e8a1c42680c04502a533fe085815099fb1274276851299f710ec2914c058a160c8460244638236118a67cc4a10ae219ba67bc2730545143e24d840f0a1d33d632a867699e713dc217851c99ab152c0e0472f8a161cba65cc49b08221442397c31318091cb62768cb88d8b1bb437a87630e5e1b143968cd5030931c62228c7099e332e40958731030a1b3e37c86ce99df13dc218851e99db0a4c5b346e58eaa1b92675c4ed093e32e40a88ce98e521ae63aa86b899cf194c327853499cb1bb437a87630e5e1b143968185097e144a64dcc9b0ec1338e284831b0322139434e4ccd999a1b12343c6870d0a14d2670c5450b0d311e2228c4699bf142434483210d45337622284f908c5336e222846288bf0d1422f4cd98a8a170a66bc44508bd303e397872c80bf303c0a8405d80ba001402f4ca58afa329233ec55d0a8a19f266ac46b0a25334e31786350a69334613982f28bab09cc17b45d18ba2175429a4ccf89720592666c7630e49328e25c8ca2996f141465b4ccb82e6028c0c74cb18932110c6584cc98e5a1cbc37a4cc7896a160433d4cc58ec61d82661c6550286330613982bc997f1404326830b0d2532f6280864d061e1a4a65dc31d0286301265cc49f0a2532de25584f50a4132d61af83908ebf0dec38cc7190e071d7c3814cb38886124c2298c2117fd32c62298151195f1c643af86b6995b1a243288cab8a120c5434e4ca98e321d7c3634ca78aba1a6a652c6510a1215e429a86870ba21a6a651c13b02c91b3639786cc99430c1c0c246c18ebe1b0264fc72d0e5e1d6264ec6c519371d8c3764c998276197415e4c97826e30122e5c5050b9532563288c938c6e32462558676991f13e41a28460991b01a46204c8b8ad615a42484c898b4a177a643c6890cba1a72642c0230131320e3ac86bd8e5e1af2640c069012131fe36e86d098fb15142c24c7b8a8e161204dc0db0121025e04b8007013531e625a849098ef123c0b34c758aa618f2639c59700c530ce2b1873c8e7f11ec23e8c328dd71cfc37541ff8aba177a031c06303fd31c627a846298df01bc10447018e461c02636c3b3077e139a635c023023d31a62c885b498cf17ac633436386c600421a1c44d0685319e2c785b098cb151c2c3467d8bf2161a33ac67508fa19f2631c5990b8531860bc81770021317e2a885c287771d3439d43b187760ec427346dd8eba1b7235fc1530d571aac35f4c5d8aba161a62dc55d0b091d2639f87488e7b00dc0e746a98d521cf262cc02d0aae07121f0c03907c215941b441fd8b2207f262bc5c118ab166c2ce84e698a714d400881c90a6a004432f81450581314662781c3079714a429583ca989f001400381cf189b14bc10446e18b3e0822352c6a50dc1312e016855706a93126016855706ad311e25584648dab1d7436a43cb839e002c10443c58796133c1e24c458e9a1bf2621c02d0aae070a620c5a50411172e27a84a70a3d171e2e3852b0b9530fe3b186c4816f138c1e140b5816a002c05b4c3d80ea139a61dca590cca299a61cc5990bcd30de324866f186b0cb43a987550de130ce282851b0d3613841f147078e8a1c1a2c6c505095e10dc28f458b8b1a14a42c54c318a0a11142538490985f14142588520985b141420d839707c9305e2838c16985716942f046618b4e082230dc49109ce186c29a86870cc130a617d8c278d1a1a2c29a439382e600421c6c39308f60e322d1c5a30b42139a612c4b702cd308e25b816898431c9c60fc75f0e313076360875f0e4d306e1ca83ac982b12bc2828421182a133c28e446d88e611b43494c198a0a108460bc35f07d130561af850508420f92609c6890d3d3046282842909ee147251fc3970781179651f8a4d03c6293a2f1c5e50a5e178a607c6c50ec61ad2606c4b902d11da634982f58d9a1cbc3b4416b8b52139a0b0c16b08fe0582179c2f509ca0bca605c5910b61302609e8171032d160e2a38582980f0954206807f01a13006281816f180130160ba819098071294168866a98030c245fe4bff89fa124c274851297fb04cc0c24bfb89d613f42058bf9893e143a033c06700d6139a5fbc10104fd) (ReplayFast.packedGroup 6 0xd7c21183909c63105428a4e2f9c0e0e22716c30f1a8138ae18882731a313086610845e9c530b8c094c0430299048e09480090245389e12e8e149c4b0c4c1994e2382161d4a710c1af1c3f09741994e1d84fa09cc3214059800e016270dc4b119e9386618882630665385e01280909c2b0c441994e138a8a19d26d9c3171b6534fe13986891bfa19741798d3f0d45317e2cf8c5e9c23158c0a281ce9c1f133c28e4d3b85c634ea706c0690411382e6db87249c13180c33a4e0780420d62702c5550c75380e02380d2999b33345ff42f585ea1a5a700c48f032d37fe2d4807504111b9e23f847d06223302366c6e70dca1b3465ec765197937f61398dfb8d120bda6e7c0a11b9e0f526fcc1c3000a073a6fbc1e917592ec60218bf88bbb2ec42268ae28bb717742ed85349be7153c1aa41738d361a742e683071be60f5a056c173015a063a5fec16f17f937d60b781849be71c4c36781868b07151c2c18df18a6218f26f7c55306a1307660e85129bdb303c28946178c2e18f26f5c065012137a609d81689bcf0d7c1f14d818e661c146c04de58c9e187a6f1c02706a5378624781649bbf138c1e34d8d9b1a114a6eec3570a9e0f1a6edc5771aa528fe20e8a3e8a2333342884dd98ca21a6a6ebc47b091a059a6eac4b902cd155e2ab83589ba7123c0b44dd1826e05a26e7c4c503053736360817e9b9704b41688cfe8ecf1c443b386968ebf0cfc277875f08a1349e693845289ff04ac050814f0d7213fa6d1c48f03210dde251862108ce0cf41bd8da306ed372601880589b8f0c846e2c6890d3934de3108d369b870f0401383569b83008c0484dbf995e053213bc65904ee187a6dec4c30d2136ee26386929b731ad46dbcc3f198a32f665e8bfc98cf129c6334db58a6a0e761ce85d307c536ce0ba82731a460bdc179868d18dd36c632486909b5f0bc42734c839b3a320c6a84dad82ea065a6d5c00f023d36a6298863a8e330dec227c719089d09d609f82749b4f01bc62044ff8d921c3c27f4da59b3a320c6014da388e219940a94da18c921a4a6abc6211aad0f7e2d183df074135461688d509b3f0e6c1e14d9d825a0b440a943d386ba0f4a6cdc02106a536662a685c29b2f0e642734d95896214923aec1450eb9364e258851c9b2304ac0b781829b1f1c9461f81829b1b307c39385129b1704f40084d8982ea063a13ac2750205361e2a983548c8b0e5c1f1463f8c8a14b431f4d6798960a9a38fc4f3021633fc19f8d668007000c38f4d8386da1c6a6a4c6b90e6612946a48cfe9b03360c3334d7f8e6635fc6c0833d0c42119a6c2c02d0aae071a6c1c46f06e936062b886709aff1c14399857106ea11bc3374d7389da35ca6bec273057135ee66b8cdb023a0d526bcccd71aef00ac1aa4d67995e114267ec5cf07a133ae32a867897f30b345fc4ce9803a00842304ce5828a32e601a849099670d2c66b4c6789ea14723b1c02908c91d7609f8010855f0b3415744ff89fe33a23aac4b91acd1d4e27e8cea8e8b13f467246c589fa1b1239bc4e919651cd627e8cb88a7313f467e45038a72319a0c3c503030d145e27e851687a713fc1e944538886114a227c443089d145627e85148d27140434941838a06060a0c4c50303111a5628086948d23140434846998a021a621ecc4ff07b10f5e27f83d687a313fc1e843d589fe0f52358c7450d6111d63aa84748e671d543a9471d8ec61c72390c75d0e41149e39a85268e431ccc293471f8e6e149a264c72109911c7638f84c888eb1c7423a450f89fa143a6bac133030b140c0c24d73893e144627e851087eb12a427c83f49ae304dc0c846978a021a5a601c64b1805329e2848ca699df14146774d5589723552688c1ab1a21304e2848c128c3f111c30f41038892040a291c5050a45148628285208a3f141428f451d8a0a1472233c44508cd1186222846088cb111423243e58a0e0f92292c5050a490f9e28383e687c7141c1f143e98a0e0fa21f5c50707d51a8e28486a28d37142434d469f8a121a7a606c13b181906562858194831f142c0c741918a1606420c9c50b03251a76284869c8d4314243504c1b895e306a691c31d1a4531461178c50982312bc6084c098a1630226b7c13502c5065e285819699d3060c26283d297f304b424f84fd02a633a45fc4d6d872e0f1a35fc6bf0e6135ae25a85810ce5329e32d8ca69997142c6654d2f863a050c15e4cf3889a270a60dc50509ee10a428f46fd89fa0b3469743bb87761bf2384c50519e51c0e1ae8c1b06ee1c0c3844d698276059a6b3c6510cee19ec3178ca48e5b13f4396466d8ea219b26b2c0a3014e00426b1c38d0716151c2b085849ac304dc602451389fa144a6afc48d072135760a98c830cdd356e0ce8cba992f14140ce8c969ab3140c09581849937326c1964d57820a336a382c7550e091d86674814c8e9b1d8c28087610d251b7e3a686de993f327c3374d558caa19ea67dc505034233ea6a9c2cf1aa3192c337408b81160042228c44308a132c608484f10c4e32c26a7c5050a4214746a6c43b0359352e0858cb0993b140c64e4d4988e619ba68fc4f31a3d351e16382510659351625c86769a8719ec2b084908e47194433b46a7854234d4151400380061c8c3534d2d863e34b26a0c4ed02de33c62818cf09a7f05e46204d3d82560542650c5030c8e)) (q (ReplayFast.packedGroup 6 0x1aa42da83a3075210fc4f948ef8a0e14144768905002a163c2a081b90da61aa42da83a3075210fc47f46eb928e24fc0f781ed12963b4447740e7907a141c28480e704ae09642f1894f045e1bac3fc8947123625024a7c2810a0e142412c85e304ae082c4a787f9128e250c2cb885112820754486823b127d214619280610db208023fcc5070ff221444adc5cf10a9253e192820b129e26a4375823d1412164436c80629237075449f46eb933a27740ea898c81cf26cc4c981e31376078447b85070a12141437589c10bc63b042fc85fd067609144dc885510be039c1ff87868dd720f44a28979064a082c14086d918e6246c375890182fa256a375c9931366121c2448297135e0afc15588348db31b643758304907b141c285809d016a095c4d9883d13260784480496b806e072a30fc4d7090e09ec30f483d8a0e142c41e8945016a1cf42b189bb136607e4480c8f701ba25a241ec83d1202252c2b181cf0066251c0f988ee920307d44a3483d8a0e142c05a873d0ac620f406e896f03ea25aa41ec83d1dae240241ec1f703e6275a3f6c5090a1620f42ea87ec90a3141c28587830fe6028442845b38b1e16ca3f6cedb0fda0c2c3f54edb861a3b66187882c9daf07d40fb88fa932f3b4c4cb45d589b2135c2ea49879dae07e40f689869daf24040f788f29cef007402d49958ac614d24bcce7712f226544d981d503da3b5a4bcce771302260c0ed81f312f23b44479499583a6079c0f489951da223ea76bce7713263b4447b4ed58066073a769c1cd0396158c01989009d9b00cc0e549a1865e25da485cecd134227244f181f303ea242c01981cf0ac6281a768c0331d9f158c0e74ecd9392076c4f14ecb899611e414b829919b53b26194832713651b4626c84d705f109b636886dd04d93b1e4f1832b13913b16282850b036506c628284890a1611e40d881b30096059a761c4d909ae121c28484890a160bdc15f832290af14242858eb506451fe628385090a161fe442b80a10f113ace28385090b4a3aca760c5070a1216942ae85e69d7f05bc276817e9d7b059c0d84ebb85320bea75ac4d909ae3ad275cc67b0cee15e46694eb7860e0be275ac27305f53ace2b385e69d630a5c17d491b9d5e268c11d891a9d5f08bc11a891e8173141c285806f006e02e273bce7713ae26cc0f589829d5b12cc2904eab897219ea73bce77137607bc4c04e7783ce07d44c34d818542117414f4cef8b3e08cc637475382120b5c3a948c78966069c67748b58c3209fa455c01b01ae39da1f8c3f1115e0fdc4634409881222aa456c3f307f222b2455c3fd081e22aa1f8c3f1080622d22ebc5d706ca0f8a1adc4f9072e10742dd834b078103fe1ad85cd07d501b607f806d002133f625085711b011d9e2e78cfd0c9a1d9a0b1c4ad00a204640b14383804215241c183549d53167c2a882370b892cf65a08b250bea2cf204cc235004a026237ec10b0df928e67548b69169e078451c4ea99d5207540f68a429d5329540eb8b849d4f1d0c3954ea59d4a2d941138aa69d4b087c1108a909d471e0c03f88489d433a7c5ae822715393a7e10c821515212a3610c821515193a7654c822716b13a6e542822716012a3e5478219044e2d6a547ca9b042a2a3a74cc0db01e20f9274bc007001e04825cec005001a048255acba5042a2de20c5c18b00da02c254bca97173a086455a4a97843608b454b4e9582b6015a749c55103853a4635987309d1f01fc06a4e8d859e3a12745c41b0a3929fe2aa81c094f729fc10a8a7a9d1300940df422596ca2a441128b7a9d0f2a145a1821d16393a1624e8573193e144a741c00f024d3a060338193012119b6313866c9cff15440e04e7d8046049a73dc47f19ad39e60138e7780ca024a73ac069012538e6014802d08c1382e099864b093a0c3c71c8c8f9c16144a601c7330d72300a643c4a907ea323c3108105190d3736363807f09e63732739c4a502a1355e25384f50a41300e2528d5718050f4626183d09aaf355c0a84c878c96321a738c6191cdf153431e4e6999ae39a466d4e6d82ea06ba735c63d0aa61182734c02b023d399e26884d305f10bd618782f517f9399664581d09acb0e7c00843938952323a0c9c023004e118209ec13d1aca04f40ca819302820e4a722c0251c89398e03280b29cc3127c2894cab8d1232aa72fc19f06260cda72ec4e10781396e189817505ed39660ba81929b1b11fc246838e999b33346ba40a986ce02a41f2413d82e204f40c844e989d2363272bc43901f1395618981929ca7006c0494e4d82ee09fa6c5c1411b1533f6202839506ba33f26d1c4f71c99017e085849902de017a671cda30a4211f423f8ce29b47134c268831b1b460c6c34e4e3589ee38d2728c4af086e1492336c4970cda114a6a5c4f1025a352a727c16f1ab1393621885229c9712bc21a852480bf04cc02f8d7489ff0d7427f4e498c96192444f4e47805215540e345618256017c6ac44ff808a13fa1c2c4bd0a250df61c2837d0921157e2b0855f09211d7e202875e99db085410f8b9697832f041448cec97832f045be4e458aa208fc0e34e43825a0542720c33f08a138fe25287330d7219bc23981509c7b001c1044e3b884a148a11cc2390dc138e625f84bd0ed12f061428bc09c6f081429a4c87825a321a71ac42f0a4538ce25785208847) (ReplayFast.packedGroup 6 0x28062a881c493ff167c2e049fb8a5e17024f9c2590675277623e847f0579276e29585330c79275e4e08e6e93ab00c402b463b8a5614cc31d49cf8aaa08ec0d842b584620252159c2b5056612424e5c47909cd268630c89a0938314b429985c0838f15440e3409580d202524dfc20305f126ee2aa81c49373153431d4527855a0ac4138855b0a4d26d63648cbc93670ab43108269054526be5cb821f16b926b618a8c129353096419945b98b7214d24d2c3150669268e18a83329343155431e499d8a121a2461e82f8932f001400380b0932712bc2108cb493230c343a6846b186d1fe609586490ff2263661f8cc513191fe617084a50e9e1ad433582950ff11d36324830d065a327437684c70e9926361868da1098e35624c5cc3f198a061c2638da0930f1294170866e81cf1294073498580d2004243acb63042a2e52044c8750c4e228a041c083011200424c1c4ad022635ba281cc7d0a8a140a081c27902052606552844d14e925f6295852f0b11040e09a81028df311f46f046a5827200fa338c47b0df1113e5eb8aeb089a2f2a1acc391071615241ac4375889e0dd2293c6a50a4d19a633484690ce125e623d851e92ef1404662871b098236824b7c4270a3e11ec23f83e509c6063a4b4c4ef1c81253e2768c8e9297192c7464947894a34ea3afc4950ebd25162528da4915b129464148198b3e20621f8c40907e10ff61fe88ac9287007474a4941863e37f249fc4a51aa124c62528d9c8e77154c39d492d89ee3a2a04cc0690131249600f81be8e4712c43914687826e1a1a3f6c4a70fd9247e0d18ce292370a74723472f8b9e0f4434a469f87d20f9c1b38d648d0f066c39743df8cb6195c34385d10d3d0f761ee85e080e3139c03883de922f197468a4913854e0a7c30c863a921b066409b81691996343a485c4a709ea335a483c4b1120b13dc2904901896e0e3a47fcd8d184523ee5468e9c91f311cc0c248f784ae0cea479c1b704522a3a477c2eb09cd20f632e883c90af015425b838a90a312ac230483d8276124240dc137199d206611985c48ff30b84739439f984e0bda052c0a5073e0f923f6c4f508c11cee22e83568b6b12f42638cf0891310fc4bc426b887e005405c881904d616d42448981042a08a44d18239137d122621f80150172206413585b50912083c111897d0472262a244c0150172087c40c426b802a02e440c843f04d6070c0128029003e12244b48221122509ae2a5826a887f136426b843f1d6e10fc4f389a110ad1b7e2b1854b1bf110fe36f873b0baa10fa39dc9e70dbf25dc19782e51d8625dc1978015017220646288ec501da03cc13682610c06165a136c26d122e08a449840b992ee02e4763423980d208e205cc0b901da1b7a375c5ab0a691b7e1928ec4841b009474941e98a56070a0e8c54b036300940e140fb932226b410689c8817325dc37580fb064a1b7c39d81d1091202e44da832b139d02e626c84d70a12142c0f4829705f602e40d8832283d307440f4473b928e0cac4a246df864a3b1407d86de8dd703ec4bb8ec90a0a142c19281b30dbf038c4a946d981c602d230fc563039916d62da891f043e245a2dac2270442260207dc0fb1d8d15064e48939042226b207dc977064a16d436c8ec501ee03ec19280150c3e141c49c8991141e27ec11385408db3136426b8ec501e6122414b82fb18a23b0a135c26b13911b4e2a586d089131414244850b08f23af2368c01f0385187e26b84d905f63acc761426d844e09b2309c2730645165e4c38597130516d636889e68b2f23ec0f889d68a830f3c40d45038a5e1712136c22d131507a60f4826d130207b447b426d83e6079c47941e99366260c0f488fa84d7278c0fa8a0683a3037476241b98ac600ce01981d0802b0054125890a8363121c24482c1057e03ee172885681cf04ac6ae401593c6039c2da88570b2e122424382e5057e3acc102820304160a0400a81bb037a08bc11b89af138226fc07d81cf0a6a187c14e81b112d103ee1548563039200444dd80fb0a0609ac36f873a802b26442cb8489090e039c2da885705ca0afc10282030552082c14081b703de07b44bc829f054208cc11886d3130e241447c88ed0ac6151c2a080150a6a06e4309826c8da700cc00e81cf0ac600444ff892d139603ec2a0801504d631fc0dc45b58baa165e07385090a160c8c2cb85b50fda1b4619389e28b6b273c4c281d503de07b44cb45978b2e136426b822f05f1165e26c84d712f21b4475782f7052e24022c7c86b12b6219226ac567039910fe284850b10d61fdc187883481cf2724073883d0502141c26c84d50a12095c12c85e3087e163c2cb89dd131a06ec11d85b500ee28040fc89070066072c02b8011022209d22dac5630a0e14242f184d709aa06f411e85850b56334c30f85348b2f20f4073858f050210fc192820b0b6a08ec3698943121a165c42846d384ae09643fc45b592fa16d4375458f850210fc283850904b2178c192820b036e1bac2c786d303de07b475a8ed28da726942dac6d918e5163e2c789dc887f141c28482590bc6095c105822f046608c421f89dd131a163e0f781ed14023b44483443f9322141c28288ef13b624942c78541002a06e436986a90b6a0e8c1d4843f13a923be283850503de07b44778033039e158c49689ff002a163c2a081b90da6))) (q (q (ReplayFast.packedGroup 6 0x1c626ecc1991ac10f8625c8651026e142c0ce8ead099a134426984911bb20f840c74eff833a105a36cc18d0db139560d18e549dfb04ec15e439f8622330409d8d7d0caa09cc3738cf5066a19ec31a8e6d0ac60e7a6ddcca3181a00740934b8b835e0cd20cac64f17ed01b6036819493cb27945468b8a9b2f365c29a45d78836175a660c6551981329601e81ce8d0b32943428dd888d314c432143858dda0e143628cc508d236ea0a8c12d05a2054253ac5bb0a69023e27a8ce914e9021e043808f00213bee32886a08dd7111c26d84dd0dd53be62a4835680c716440314ef7874a0dbc1a041fd8daa07f220bc4b30a490f3e2f683cf082d3bd607880969de716fc1e24ef18016001c02d4a8f8016001c02b4a89951e08b410d8a888b6717bc2d9426f8c2a09ba721c2c91c853bbe0d08e509ddb15242c44eeb886e12bc28e4ee9834e3ab2680c4a31a0136fe25b83630022013c1c54bd784e635f415e85690e792d9e0d48eac95cb36fc4b443d9884e0f6256ec1390332029c0c742918c9a2f5a142c28515ba0a1c5b3428585220a145724ee785362fda772c00d001e02ca5f9c5f10bea2fca771c1a50675363e0b78d8f0a293b8662c81c50a960e3a76fc1a511ed059619081751b8a304c2478da7032d01b625c816902ca00c400e806c9dbb007c700c54b038930de2248445024d21de2b9857710ed131614e8c36844b1314112407180e2380274ac46b08e20de2231c4ad08c539ae69681ac9b7b12b427c8e6b19b9166e2cf859b05f1340e1f183e706ce02c24b7cc410016073a31ec64310a218f228bcb5f16d2077c5a644c5843e08a41138aa2897f193415843ff888a111c32143d7833a04dc6c443d587ae0f542378dbc87b302ac4b781a1099e134c1f2848d031d060e1ff85170e4a12fc0c141898312061c2388473098a131c1ec8d030d312ba6344869a95b32ba41498ad89a5301fc381490d887636520b8cd2902e22432740c10b0ac138161538c4308c9380e70282a299670c4419a4377820a052c1bb4a0f857214c432c8a0e8cd3051415e45178e1a30fc33444bb849e380a0c1c5150a2e12ec0c14c878c6612ac659496f834225ba4b4c49512d1300e1688c02981f11147404acb85a2321a38cc4950e311c7e24c871e8e070fbc38148f99d2a0f0a429c3990b551da614c87458c32190a37ac0a110a51a560998768830711ac0c144bf897e14520c1c0a103060f52236cc3f198a1a5434b84c711f10e1618686ed0dea1d146628c0f070a11b2538c54d0c85031e53880c715953b6e4748e2d11393b5e224844704fd3b4e163832c8e431c84314472f8d2e11bc3974ec98c421cda75ec0431d792ec620a8bb08ed319343b44ebf895633725fcc04917f13af616681528aff15fc75e4095804a025275ec57b0a693816702829e9ba7105428b4691809e30922ebc39707cd107634885cd0c1d0d6e2228507072e10742eb835a9a3b141c68e434d869a11826e7cbd304362e6a6bfc25913452d1e24e85711d7a103c3948b471afd35761cc82088cd30284334475185c63a12334cdcf08e20f5a20cc3970832379a1adc35b1ab9117e313845f0ea219a260ec4ed183a3afa610cc2117fd32c623e8dd288a7042c22942db82560b6c6584ec799b6119c2548c4a87bf0f7c34e47c585c60b643e24ec5963a086c5a14ec382023b0601481268e7700ac39d4ebd881e145a75bc32b164d20ae17f882a9bdb37b437a47b5805206fa16ac2d50f69040e08881029d6b0bfc40f4ea79d4e17da759c16f02121582757c17d1509260e4c180109d3b153c2a68cd68e27008c09041838e261b3c0c14e958a9e170a749ce4710753a3629785c29d170d341e142778c6209da739c0310021376e2508dda81f310cc07c4e57825604cc3e6410382ee040a723c2df166937766ee83c29a2b34543c34c9d861204cc64e47218e421d1a0f4c02500d208d40f482089c8337e46a04e3f9a2e21aa71dc85501421e1a208c4330789035620880d49c5f0c8c68c4b47820a38fa4c6cb47167e199459a451f89ee10bc28f473f84060bea0c9c193012518fe39f85d9084a133c26883e309161a6a2dac49d061a1924095898d0b6a1c9431f8768915f15cc2bb88ae92f313dc20d89790c891ed617087b49bfb10dc2e5434b8696242a31fc4bf0a25185e31f84e109a2185c1a5854d078137e618488349be30b8469e4c7588c231d466d4de19a2e20d26d2c2ff1051367608587b49b1b0b7c7424d87861a19243a6846b0b51025611a80949adf197418f86a09acb153c1a8455784b6155a6a8c6210cd130d625784210a390d566258d5106a916a661a866a874316a41d04d5d984e139a6acc571127d31c62538c70985314d41028c289aa3153c1214d3b894e064c53a4d2788420d7c2578e2f1325345612a886499e31bc41964aa585c21294324830d15491cfe2ec84251c761cfc28e40a9884e02a2671c2a70a9a244a309c2fb0c260be2351c65b0d4532f601289ba996b14a46f84b6d85222db24fdc52913f5320e167886c98ff125c6934c73806202c22abc0551cad00b60168556987b14ac2978584986f00a40e24bd78d9a0c3c1564aa58cd61d3c61f8cc51b763562073c04301cd2a360e581cd0076322a53ac4a718e2361c3f64a0f839e00ec15e4a09843e2dea503c5af168522b602185731159) (ReplayFast.packedGroup 6 0x122c09d8ad9132e0afc13981271de2375a56cc00d001e02c254fc33f10f523be56c828d05160a3c56d4715865e038c13343cf85da23ba109c21306de311438a83ce9303260454f4a5582ea37ea1a8c3511bde3c3219bc311066d293e055819f062639621c2c30d070929362768d8e89d3124c2744151894a0542277c06f1de90dd6277837489ff128c27f4a4382763c8a228c49908a1023e253808e842714fc77b40638426018a4cec23718bd114e24c8452874308ec0e8420d847e083203ac0750741241627c8c868a4f1cf42978c6e88e311c429347c58622099a148c13305211bee0bc899c85ab0b543e245e589ea34ea288c6530ac63aaa100c4ed0a2101862c880610df61b5410045dd96d207945a6434d89f20d32220c5dd177910f621e89050881145e28b8a4d0bca07d40f98a42949b145c5208b7f03ee2e1228bc517149a07740ef8a54949b145c52681e51755145e0ed81e303c2293a0f5c1eb1646145c0ed81e316c107ae59e81eb03ce07bc5c04b3d969a2d2c0fa8b4e9647074c0ec8e80964329640eb8b6e8bdf14ac79845eb967a17ac2f785f1167517ae59185eb16412ce655e8beb04562dd22f6cb45167217b45a1417f980a123c66f410d891618f203dc4f100f604340bf44ff87f613fa7aac4b303593d4e2478dc68e1f1c3c3b283d09ea3335c14e846088cf0a5c14c846694f3113453c44e9821613a2792cf251cb13d3e1398e029ca306ac728418782de061a7a6c4f7034230ba7a5c3271c453d2627c88509c87042c7214f478602207272ac1751ca93d160d58d569de710cc0468ef29e0f10ac2df8f0695131fb448d890a91e723cc54445118a2237d27a1c1f303c22e0a7a0c4b10e113cfe31b8d4a9e6b12b42304d4b895a352a58ccb191e693cf60cf8d2a9b9b05bc6e68df49e77137426b84909e6f13dc28e45b98b7a16e26afcc23096e357a3b4c5550ed13bd60c68c729dcf046c1c947b98086011c3dc4ebf859e2cd268dc11b1a353af61668b349d2b16fc3064db183ce2e0a695c31306690e46096839092ef0c2c0968d0112ee1ad267cc17d15650e4602284a3059233c40a9436384aa0c2c1ea8d2a868f0e441c6834706c533a66728ce900ad1d660918aea87a30d741fc85cf07a236c235ec0450ae2104c67c87570eb21c1c35e8e949d0307545d54e078bc62eea390c45308a2150c3904d83825a192c49f8d83126136d621d85ca9a9b196413e82bc9a97046c2324d3f85963272397c3151a7d100608d8ebe831310040c443d5998a1c342e784010e5d062618685cf07aa02840c44d0d884a1492486c1a11219154e2588d07086a160466384f50cea122c2a94d0582561c7a5b3c4f716cd2c6e21384168aa70e2431e85531c0d2c5e245864f1b690dd624a833f07de0d741ba4b158592352a38cc0470ade1c62589c64f1a8905ae0b582fc962318647734b0789a216aa57acb0703de2bd2587c6530af219ea586cd0516512c0e0d28d0c95a30b4456841eb970a07ac5bf4af7834e2432568c16f09323a02514c49f0ad304b475e435b89f20d6a26ac1cd09aa15a435045318a621622336c10f0cd91c6627787188cdb13c43364417834e105a3a5c16f0ac11d266ab8d4d18cd1c0621a8c668deb16642fd8d988c5716642fd85c48687340c05a426f895a335a10bc6f50fe900ce0f28b048003086c58885ad042e2bdc315836b0e922c4c29f8f371636082c743802503a2088c14781c3037e2c5c58685290cca0d0c5688297161e185431487470e961b7438081e316062c541a08001002609bc51482a900652c562d687491626082c7438223161a0e8c1d28ef516290d0e0e88b1700320d0a79bc20b0aaa070c0128e868e93085c57b86ff8416310a315c21715ee16b4105862b162e0744743462b9e6e28a40fc8b108687310c589853f004a273c0df8b1b050211341a186ff0e9218ac3328b109e6f3cdc1118b0c9e6f085c57b820b003e16b474380e91e6d3ce600580909e6f3bc4048409b80ca026a10bc21716393cd657b821b15fd2c66114821516311e661d380c90f313cce10c822715ed3cc629986428ee3020403e87709e5f086458e479f80fa02043cf4f2d8a661722795c20b012d3ca61278ed29d27069c7494e959d2a3402601c1a119751dae08d8c708d9f04b460143d58d9e1dac36587110142173c1ea4f27895e10847078de69e4b06d40d981371b59017e18482c900bd3c8e32e82c088a3042c2284f21861a350278fc6511b893c7612b819f06613c6e0ba84e69cbf095c72f445389e2114a75fc6371d7d3c66278810b02fd3c5e3288dc6832305d409b81990321362609b81991b113c5625c81709e27058437c83871d553c4631b846281ab011406a4f0f813a033a678c6b919e13c362a486728c7b12d41c844c58aaa13141798e670532186462c863c9e1715542624f098c921a5a351c1cd09aa1a8a783c4f9068a0f0209ac6550972355433b85470e89044609a8111199d2b9616e810b00922b923b0c7610a25053e05e814e9e0b04146384c9d82de327241ec509107932e609c8cb89d1b14a474648a78c763662044c089114d039e2b982e301cd330e18e8cc29e071954649416582ca31e619081750d120be25b6c5870b0a195463c4ad995b20a545b64f018606208a029c04f00a63ab600889bf98c226fa38cc407067e)) (q (ReplayFast.packedGroup 6 0x19445a78d2d15d220c42ed8c010d961ac4344816f0176345446b8e3b01a205cc4678c11117d0df61be87f28537112c328829b0d121a6c5a78b1b0f190a6e14d878287c302bc40f8c5f1a2e3c7c18383e098bf32641be8dec963712e432887230cf6317c58d8df70c85329e17f878e87c30f8441a4c999a5a20d41be87f71e3e0c1c1f0cc01187e1bb46a3429b8ca212e433d8b4f0e46069c20b8ee9084e1344269869b194e35b40b0829b18560bea1bec4b90ca2142409b83e11dfe1abc266837c8f1b0bfc3c6481f90be207c05783251e2e06cc727844b1c66328c6dd8101063e3262727cd2d1c6538e6645873c904b0bfc412481f815e217c3288dd91a2e38e424984f10a261c9461f84b90cee188439b810f103e30043f44e399a5a3764719c49309e2144c3928c3f1c631fdc710cc01106937ee07a83c486fb0df433d4df78a661782057cf17015d37be2188f369bdb0bfc3fe4dc382563d2c6a04669863e19a2057c7f70f82017c6f040ad815a02bc0084db186423c9259ecb3d1c6536ae0d08c049b5339d41214c6f822e31ba4cac20513293676562821b153904a616b812897af050c691831317ad366627084e305ed0ce60cf82570671363e33a864f0c8505ce050835d07f605ca18bc317066535de0b38ed1058135c62768e309adb01542c34d3b83761d723a8c6490ea129d62db8a749a4f152c2aa86789a173a944a3c239135d11ce4a384730ea133d621989d28117388419a4085810a022a676ca8f1a65326e18582c9093e290419684bd1bd930167a98c0480e31a240ba850b0642371c0388c12948332fc1648c9a821b10ac08646d9977a1b620ecc1d9148127fe12482411d3a27fa62dc075079d2ef66258f508b0713d4253858316d22ef24adc95b10d51b6671c86d913763b1a4ebc4a713ae3a745de4b6389ee347230ec50b04fe3b5c30e8f1a85a70b4c4394b5b843a295a0dcc1b903d51d8624f876090e70b543e382dd10e514c6296853096ab11ec23e856c9537133c269807683cf2a6c62d8b9683732d540f381b916b62eb40e98b8896b707546d84b5596de2d940f981db147a06e45a941e796aa29640f38a5096ab07b46fb49af935e33b41078b6490eb21d45aa820f04462d6a5aacb6304362d5243ac21f045221d21f1c3e31b4e37fc1f24cdf8412001c0e14cd7894a3aca654c60d0aba1842229c4531952393a100c4030401316e10c8aa69537083c1108a9c8e2b1c54107822304422a6a410cd9d10410ce618b83388bf3195469882c083ff16642fc81fe983b127403e8c1c8abf157c2c44c23801e0024048475382561d4a606c0071d05047e0ad801d023d2c3612580cd0182031a582c5291b51161665683150b0a316c32d86a095fb094c4324a438ac63b5458643198632290a57acafd15ea2c12599c2cd10652bf65998b2f03aa2bf2599c1d903c62bea595c12b093e0802586c13b181a308c2c546699afa35bc13985670cd12be608d816095a7322c76a428b89de316c2f184ef1a4d0a1e6ab812685070a1c1418ad305160a3c57c8f0b16550a1e5948b0d050e0a2456a8f0b16652b4e594828d15a519a60e681cf0cba19a2643c52d038931be0d2805102c11a4609c869098bf1a246534c3389f212ac66b406d833604dc0368d7087bf1a241ef4beb8622069419a410d998e16040864be38caa35120bcc2091bfe05e4273406780ce3212038c48300e12f8624185a319cd2ef64858d7718e1206e0ce881a94ab0c8452a40178a7e005c1a040b380de02ca5cac54b0b0920fe5ca8849081e20fa5cac40308161dfa5a3c63919b50dde2078377168d2e366cc85c30aa22f025c2c4a71cd12e066f580051cc52dd60038daa8587322c1614b4d969a33d223fc47f169a34c25b4c5490a8e335a5b0c00900b51cd62768734969f19442588723169b151c33d4b4b895a31d259eceeb03592c8e2a8854d11dd23e647c85c693eb106c1cb8dc31ad9177e147828d0e6d0e9e1d385df13e9267e24184850579258e4b18a0b089a27b21d4c3a903b62d2a1d4c99f02fa0ea42b18b3c87533b5447881f312b90e9e1d383a8939b2c8c4e64b4b82fa257259ec96103ea2572591c4dd09be07ec13482fa957b137c26e8eb0954719ec3204a95889a22024f4c44508923b024e5c5fb134f16642f04993804630da4bdc01b0892019473948f591ea262410d897a91eb08a410a89a6829725640a588f48f3311dc4e5421381860e9410947158e2a08b410d8a948e2b2a8c10c8b948db3312c7858cd68bbf0eac4f444ef8a5214ac2ef43a9875227b2159c1bd048d063636c82b3031a038c19781b3084a099a191c4951a150ad6082896885670acc0c680e3065e1b640d9863f04cd0ace071818d065e06b40c6832f06461b6428380e3027606cc259851d099a134426982b502ce13bc38a835f05660bea38ac031132e016a1b7cabd15762f841d48be4856b0cbc071818d036612cc28e84d309a2133436c892d18ce0c8c09d871515b2265c093815b04e6264c15a8039016201bc17d42b786de1e6215ac32315b2265c09382730a0e124415b82fb056a265c1a982fb19de2c8c55e884c96472e3452e81e517c52af655e8beb074e2b1255ec3a507562af256dc06f01611c5619786d901c6063461987150c0e17fc0d681b30c7e319c79384b30646147426783e31a06) (q (ReplayFast.packedGroup 6 0x216416e82ff0f820dd441441538e5a1ca435c87250dc6127c18582c9025a326c25f81dd02a50b76203885f05fe20a466182dd025a20d216ec2dd106a1cb439486b9093e054c39286e30616326c0ee84be8833111474e8c568807100c5fc44079e2e21aa1bac1370332046c66743519b0a1d8a193c34908c90ac602f8858852331542e1416d82da05ec7878196839309a4148405f80be219a07ec4c9054102be1398cd1057227744cf8205191614d202fc05f1b4902b602a84390c79017e02f80b90f8a12e407e80ad015e3d0457b8b0f03920ac432a813b04e62f8c6aa82bf039e124476a8005001613340b380931b260a74191c6070c020b1e11282b584922072158caf7106a0c347a0855309e2193460081330d8e1b2461f8c1f0dca1bb4794879d0f420ad43ce87a1058e26cc19141c99e82154c57b84f108961de4405880900fe125419f81c917c63554310871883933d044058af70ef2154c40484070ebe011c381880d084a294c6cd8bc6815f017c08180b9097203f405783250562195409d8273057e124426e84df17c63d1c30982050406334c0e4801105eb045c0dd829e85631f1407e87f710be0a6e24981d3929e20d20c7cce71d7104d624882c080bf02b407e80af10d604d402f818f0f5a19545ff87290d72042c27486211ad620844048049029904d605780ad01fa21ac2788325026a19540e984b11e82154c6a78b0f0cf619dc267856f0c420a6c18684530faa1f5c19182ff06ea1c5c3e487d9187e334c21281870ba602741f3429b8f662024572880a83a7204418689170f7504d605780ad01fa21ac09a8f410aa60a6c186891708961f3472b87d50fae19346db86cd067e0b1c1588717179632740e98969005a378c0be8a8a85371a4c14d87ae831f3c843e0405f8a1a017c3e68f21100904d602f889a81fb03f40568135026e067435784d3031e392c48684b9103637440188e76826b03f417a844b19860c7409a42f585ea02bc435885f17fe1cc437b8787106a0c2c79442f5903e03f63e080ad05ea3d0407e85530896330c0918cc31e820c9c17f810b1e82195422584b106a2330c54f8aec864f0bfc43e40fd815a0bd47a080af064e104c20c82ff01fa21c220cc28101fa2254572889081fb140424c8443162a04b43c682c90c9a0c2c34d86b50d6e1ae438d85430dc6331460f84bf01fa0ab2209c71f113d0c9e7a0855285eb369417a8cc310690bd63e0812d0592388c42f42a98c9a0bd207ec55b01f909c609c804b02d102b64328da5015e15ac193827110d61e1c12a84b10a0a0c940568267055220d432a813b04e60afc4e38490881b13dc4fa42a984aa0aa41eac2c719390aa6326830b055209543af8d4706c61bb4379880d198a1ac434b85cd07aa202c2068c071d1e02740238c1910110f562eb8419013a12ec40440ad8206095425883251986325c1eb8137033a206c1838dd1022e01040568c1b1156099c5408b1f00fe0b1c44a40ad84aa027442280ad0826215406983d50d59132669b829e8837106c32244918922322c65242718f82369413880af10d6330c57187f684e302bc221854711ce1f8c41885010ffd03f630a84990a0213c422187210c521a0c3a386990dba165413880fd09911ffe09684990c9a1e3435a871b06160b2437184bf0ab62c5415686150d6e307c66284f105fe1ffc65f45478f8215ac057886b0a8e095441a859386161e341648cf08a8f140427884430eea1e5424c878d025a0b2458a830b0c9a164a193c56b08960c9419388250caa35545f185470276387469782bf0366290a412c8650f8a15ac42f8787104a20d412a8bff0e621bdc7694825861620d23e2c0af10d50c9e2b58825064a06d459a8eb7064e1f1459b48258ad6209202fc30b0d2605bc02f8ccd0fbd209619281b5166a20d416487c08ebf0b1c40245f38cee319433d456b8be612c44128655119e04ec46381a702d2328c689805100960414432804105fe3d1c2b5887b0ebe21f22b5cc61027609cc08182bf00223b54101856b1e760bea467c0af10d6233c3e08ae3861a245e0b7810b09320b742b048cf8be6209460187f68e3f234c3f3871f1185209641a85f3104a02bc43582ff119e36dc37688650616351a467c8cf10263c5444348cf8fee069c25883d907ae178c4ad8251164a037c6e84825815e21ac41a8865015e17cc412869300be1f02412c64d06160f644ad86970eca1ae43e0878d8932390a349c64d0616140427884430f6612640968b151c860b242c9c6b50d6e0bfc3718cc50e36307c25f82ad0d261a5c2ad86150b261c8238fc12d05921c7a2f9c0af08961e3432a885f0be612e46aa813b17c6151c3108e1d0e6e0afc08285111ada059a2f9c85f0be61fdc6e187c090430b743d945f385fe348c65d8cc30156039407188870bc617ca3c6c85f09262ffc3928729187e1ae43c68e31103f12e46c48199026e05a459a80df1d6d1e363c688348fff1a0c390478d9c861f0209ac655027604d415e45f38896048c4108aef15e617cc57144bb882612ea3afc5750ebd1d560ce8d60815f02bc43347238286245a34dc4f119fe32bc22843e18156196c61543b78642304a1d7cdc70642123c6d6417380363bc404940af82e602bc3aa8da486fb0ebc1db84e685371ffc572880082e702bc40f83e1104a0a6c1be87230c5e) (ReplayFast.packedGroup 6 0x18fc1d780bb09e2017c7a38c79040602cc16f800518fe024c67c42c9808a2162161c5cf0bee1d043868cc507a10ac671b82f884270c9416940138026084a156c65516990aa6664805e802f0eac00b4277891e11fa12ac2991341069e2788450831312b421c41878a72017a056c46f08e102a62528d82811f279c4f240718ca62c5a022cd57008a01c4164878700be0b7c05480451b4a13d4231862100be023c1278d86815301140ce87f6808b011402f87c105c2023c05687f6808b017c3e082e11b4a06840548189109a348c27a84a70f0e061c03f8639168e242c08e8e79069221146e48045143906261848186815320d40d0805f011e1f04170807109ea129c18586cf0de21b0c3b2870b065a32fc26384bd09861e1c054884d00fe347c08287ed18e20cf431083ad019a2512054c649094a0b8419280a915962154422835d12ed023e047886a830f05d427a84a70a0a11141398143063a02840aac68b04ed02b602f84a502de2a9418686211e0a1582054c35b09ca05d405481ac814302b432f82c2811f01c427a84a7088a1c243808155177a0284231811b0c7218c42f2808f0ba218fc384850518b62ba432d8f470b72091a0aac07118ce10ec380863f094e1c24050819d1a2e1fdc6fc8e3b030e0bfc365887b10fe21f438882ac814301c431f84a70e120c941ba8748811f129c27a8b4707bd01c64328071033a069c27a805f0562023c050825502aa118c310838304aa392440b880505960c2c1b185a9101a128461a880882ab13d40d3819d0142095402f831f1a7e3ad2050c05f0f561de43ca8ca71b6e0b2c69f82a908c61d3c2f88d50811f017c1588c6707da01c40ce81a709ea129c09d878704aa05540b78da508c6046c31087ed02ce0cf40208381011e24b40508189116e09cc1bd40a19186028446c41558276319c1f6805f09ea129c40b8ded08c6046c31087ed02ce0cf41c0808f101224b467e870f101902860508cfd02a90dee2b884a119fa0dec364870719421d5c33342b180e206740d382b10722095402f83830fed0e4602f87790f2a345469f43839a7e20d218fc19d1bd90ac602f80710cc60c94344819d034e13d42538505088a39ac6b7831f0cba20f409d85651dfa09f463a8119058200f463084e70b460f72038c38300e221943e0805f05c221ac32486bd18ce0ac421088448563178c4ad8bd480e30c941c180bb035a13d402f8663056201c21bac1750d120c841ba42b1835a0ac41c8438387061e1c63384f5094e06846f78eeb084e03dc0778395177a10042e382251039100627a84a713fd0e5602f866309ea160c4eb85e3072a221c40988e70ff21f8a1cac95b17762fcc5f842b1864205d434484f5088a0ac468e841887070e0c3c34391835a0c8434481750a0a13d422284e71a3a0e6420c8b85196a17841db4383834237843e084f5094e017c36786c918021fda1bac4f5088a1414273807505f10ac628284f5088a05d434484e707320e6c19084a70562362c0088dad007230c468483098c720d2a17ec2ef09cd0b260d38db4856304741a640a9886213d4222839716c602a40bb80851d163182089c39b07260d1421581131b7d0ab61ca8382827b32a430685e70b4a1a3417e405f80be219a056cc2702d614d202fc05f056202b427a8f111b4902b66d282b100be04f431b8c71023a242c27a84b1064a355c6338b3d035a37bc07780f7177a37cc1248f4680bf3694056805f1e062162056cda5027a0c9405681b300be0ab416e8858855b0c24347839102de0c3472b8185187e1c941ba84ab0c6e0ab42768f210a2614543ba849b081610043ea42ad9cae05bc18681850d921b9435c868f064a1e943ef889b0592193468082ad117a09a41fa88cd1b9a04147178cda86eb236c1ba889687230e4440843098886216464a87e70612238a221c817192a203a200c3f50fad0b7625c86370236100479f81610df20b72056c0ad1b490f4e2d58853099e35e466d438387de0f4a056c2b11e060ac431b83830886046c2008f3f1ace01542c08dd701590d5631b835488870ac409e844310be112c18487c088970e44221cc951b490e0e1c18da4887304641a6438585e6393417c4383856218dc1aa885f09da0ac409e83831e0610e418487e70fc61f3418583851a8d0c267908d410612227a21ccf0307231ecc4028153102d0e0e09e885f0fee19a40b784ed1c821f8c3e683090d8a351a1aacd3106a904f602f813d07220e0a203c44519d10e4642c84f50d5e21642038da509ea18dc485833d07223d046c98d07084a1e1c3e08845109a21543dc84a309e634a21c8ccc30f82345431b890b18e204143c38391106a0c2c1648a41065a131c37786c11a3e21321c8c345106a0c2c1c8884488333b94604438380be21641c1813706aa36921c1c13d064a06d465d8835080e217c0a987c086eb054c3ed43558c6e046c79f84011baa0e0c33a42dd870619e2159cc271b2d04f602f840705ba300c486868f064a21641aa88311d6a142c48684b109ea05d47a684190342172c6fe844507b2178c31b8d7b12162da41a785eb027a03c462d82b304c10d560d08dfd1e9a0f64486830b06aa0bfc443887f10fa1d9c43d43558342142c48684b109ea05d47a684190b9637f422283d90c6e2ef46bd890b069e04f462d8f4706aa03c412342dd80be))))) (q (q (q (ReplayFast.packedGroup 6 0x293c2f1858f168902362df808d086606821abca47147a075452c408f978a023c0ea8b7086a307340dc434988661834307857914e90d1e00188a8867b2b845d7844d176d0cb622284ab09210ca631b84ab19d50c9e1e0883e864310cc74a431f902620146ac8808863b12a4193430d98ce2162185c6070ce902e61ab80b8861312cc6f44301810a0f1217fced9100d0b866d38e5885bf02041f98be901e22b02065c0c50196284a064c0c914d90b5616a8a1c806728ac0198b2e85ab2d6c52442d385a6010c02387d285a71e6c024877285970b2c54c80c314d50b2e05e80c9159108ce2cf82330796170a164c4eb08050b0e294852f0b910ac62cf82370aa2337a157ca9b1a1d0aa61f888b911960fbc46a40dd88120372010c05d13aa12d40108388806b00d41c4405980160162152c54d1c2500f62a5861f0077158c767803d007509d62b3896e84d3001479c420984160822132c069046a385a100c49b0401093e00f89ba8427082c04841f78da21b4c0e0c5550ce9069e0e081bf0a5638f20d0c4d31bbd00ee01d8b6c825f04bc4d640d98f7203643b6419d85aa084c16b87ce833307340e58529000a070a0c8c1cb039a002c62641879c761fda0c2c4a70db105ee31d8b050bcd05c627b8a3e82db18b4648416389f22da20a9c1d1037e070c31a8674829315742a585888287106c23d892c805b00b41bf8c6680b7016c02e84b9197104f61178262826f08bc2d28cde825f1694070c2311c1900c601880e081cb14a40e740e38aa208f436840e181c2016a00dc01b13a903761fe88b3080a231206cc0490efd034e03e80810f41034629685330b85033e105826481730f141e184e3052102ae53f8351037d029e2968f2c81431f8c2d787d680f70c3c34a4079984e0ac202fc003107500be256813b1696336c32c86190579000e7a380d1019e000c02f8079014238fa001c0d1019e00bc6d28003064a061c3928cc500be13b427e8079029201ec139831d02ea348c65d82f7036a19fc07180e5015603642f180a7065236845ef895b11cd029e55389c51c0e2ecc0bd895b0e3a0f3446b402f805e345c068402f819e017c03c802f10d602862da87f6805f03440678da500060c940c387290e661c94662805f00f205240178649130e15bc139831d02ea348c65d82f7036a19fc12d80e5083900be06880cf1b4a02e40018325030e1c9c60f872900be13b403c82e1029200bc6918cbb10b206d40858d49034e039406e87610ade0cf41b8838d118500be0a1844504e605d46918cbb063a0bdc0da80e31a32334434580e50156029c05180dd01b204f469285bd046e09d405082a50022115401740d1906a033c0c387290d721ccc39286e3187e034c03c805f094a192c60080d10fee295413482ae81a7033c41a807902a621aa068c64b059619ba03cc7c11b4a034c09d80d102de033c0c38725187e13b402f827319420b7c180881d1d0a219402f80cf01a205bc06987c11b4a04ec16f807900060c9472381b3030e1c9461f827319421ca4399849d04b619bc3358bad0c420a8c0fb815b1875034e06781870e4a30fc71080d18fee01e63e080d1019e017c16f816300f20c1c0c8878680f3058c069824b1b4a040c0ba805f030e1ca4399849d0c9219bc2b78725198a3c242e685f1026e1e1c7a388650332332c56e8d0f025e01e4041860b0022155c6b28117037600ba0b1c24f01a736941548307061620d409b8dad0a16034a098c577117104be0b18982825b025c27c8c0e81a31f040688d171a460c7409b850b1056034e13989dd133e38e46be40d1819e1f0443580d101a503e6276894b0f05034e276805f1b8e191c6c6886481a337643c38da502060c946ec80031b6202743448321030e1cc435987290e66017c24e8f4714aa31e413d8203040a20d432582cb0cde15bc1278ddb108a12dc029842301a62154068884c81a712dc21580530afe0d1a067c00310bd02ce66e8c4a813f252c3db407b980a0ebc6e383b718f20f840da407984b6023407c404587f215c41614003816601e402f832500063a4c1868045030a2162001c05f05be1e1c05980790592093c186816f00be1d346c38991065a04bc09886230c4a1bb43778cc508da262c3608da10ab2027c03d8683000501e617f80790966033c3fb81711051033e03c8325019e34543fb819d04ce2c9a067c0790f0e1fdc6ad84b3033a147c426807f026e017c41a83d7059605a44558a8280f301e4022885900be02cc3fb87c103420b8465d88350616164c6e5812d0d6a1aac371875b097e077c49f4079808a216402f82ff05a61e1c3fb88290f82050c0858d23063a09cc04e824f1a32366471480430d6e1aec3608c1f0d62069c0b680d3019e0cf468f83ed00f20f0c42642d3808a216405987870f8220d41278592830b245c3e040b380be02cc1928e93061102ce0598e3f02de0b246fc8e57030a1b2435c87c100be125c0858df081670c7c05982d2863f02cc3d58817180602cc16487ab102e06847778da308250c26059878685a71e1c6d587f681670b4c0598181017621ac68a863f016a38ec1958acc85a702cc4358d1707aa20d2059c2c910d61fdc68b80b30eaa219441a805f115a1f02059c2ff0eaa20a4190863f07be0ebc05d804505a618847a38c79037a02cc5ce82a685a7371c23e87090c8e) (ReplayFast.packedGroup 6 0x12b427c8d1904fa119408c8bf71382061213ec27d069e009c08a427d812606142a78114849312b462c826f08ca346408c8c8717ed01e60cb813b01aa195431984d90582144403c41d38276142432e84910631073e0cb80d50caa132c26b84d90cf20b0417c8b691329065e13e8a0e832b12ac62c885108ca134c31989bb001222d4614418384fe2f020a8c877110a15d443c4133835e32ca059c22f0989027608d84ad04e638ac6b4829f168e1b42046c103023612b423182a7054613440dd80b30d223ab2023c3150d1203e4046825702a204cc351824b06aa1a2408181a109da1e144318d71082a1ca43988a4d0e0a1acc04e82170306010402981651086212c24d8397008d060e344811b020612b46eb81670d4a123c75686a105ea06ec0cb827b0bb5053e2c585850a52053a0aac54b0b09054607c83551065053e2c28c7b0639051624f812b0d7e398208ec2e3166504561208249040a1702059c29701661192057ccd1040a080c1398155015e0a7c150811d022a18e462940af99a2080c2ea81bb037a1d74057413f878208e41e1403d862209cc15c85d5088a18dc194803d0541023608d84ad1ad204ec22285090cba0c646728c8b039d005621980150b7e3bcc046861119520d14776410f859e2f12006c00d16c103f6753851281f3216407e810f09260c5c07c84ed0a2604fc39b86270c421f044338859092632b45f180fe81fb20a407c81a1028a03f44d685cd0bb21fdc0c1885481fb051465684ed01fa219c4a5886481fb03f40a28d2d1069051642c8493067204a60d084ed0fee03fe41a8c8f10d5011e20a8253008e15d409480ff06f103f607e885917fe124c07c87c1027f1ca435c87270d821c9461f816f021604ac6c8814f1e3103f60d0835b0fd103e642c813f01f203f4610878481f30c5c09f80f910b20684276850d028a043c39b85df0c420a2419682e11a8a2bac0ca8bbe828b32b4249850d0f22323c3c583110caa32cc0d784b905c204ec6aa81051aed04fe07c885901fa043c39b85df05260a243ac81a516522bec7618ad481fb20a407cc78701f2051412e89a310b20c5c5ff872502de097407e81a517d60cc41838c3f1aea20d207ec13f062e21645ff87290d7213b407e829b0f86042c0a8889e827f216418b8bff0e4a30fc0b7825d027e06945f58331060e35d444e413f862e216424984ed01fa21a44a7883281fb0c4442c849304e61b9c6be85d5133e144c3938c1f01fa283c7a78b9d0052073c090813f191503e61b8832701f20c9c42c81d30ef50dc60a28785064f0dc40d28859062e2ffc3928c3f02de0c9c19c8834864f0c9c6ba4371828a0ce442c831717fe1ca435c837f106204cc1b88dcb0fc50dc61b887e086ff13b41bf894b06fe0ce418b88590f6e04ac1718e2286ff0c5c42c8339113a04cc3df8371859a388a1adc85906b60ce642c81d3892613b413983111afa33445ff8727183e03f46288332828b0c5c42c8cad10d613b42498bff03a61c9c60f827306221b9c6be865505e603f46608d27028a073c297833919bd0d8e13983110dce35f432a85d5133e19ec156803a86b706843d686fd0fd50ce61018d3a865b048c0d78ad6864f0c1c19a43218faa08043eb431b9e16093c0b0431783421fda170cec917c50686010805e82273b9c25b842b09f20d141fa81130786185c783812c830b36a412441298a1e103c2ba8ea6821b2cd459682ab161504267578ad680431a1c010409f94462acc0fc8abe8043027c3e0872d0e521ae40108109025100860108828813f027c3c340d58caa0cb4160409f9e7a017a046c4ab088a02340c2890509f20dc42d18eb88043017c18980211352027a010c81d013e389412e80210f821e1c03e82e300860b82010c09f1c4a09743e0824b10ce1e1c03e80d5013e09743c3824b008606841898845109a331c2c0842b021a123c24580211b590b865598ced14b10aa655f8ab30cca2b1a0d0cbfb1d22059206ac7351d2203520b2c40b1d1d027e04f81a102ea250441881650f7a1cb4394817f8d7228a20b2c09f03420594170878282cb027c0d0831b02fe067c3c1409f8342027c0b28723082a02ec27682a91ae61ca435c835b06c50aa61ae87cc832f18e408e82a682cb0aa40d0409f8342027c0b282e109da065c391878512961e520cbc72d0e561d0c18d86511df60c5c33b869d066617342d086751a6212d426884e109ca092c2b7867d0aba31740cb85f70bc215241ed832685c30c6c78e416582ca068204fc1a105c20aa43b6809f0f7d0b860d082a909da1cbc18d817f033e0ce20bfc17f05c231e2154c31b1e3d096e1cd8d5c82a700940a9418584b60c8206ec0dd0551035e27a8184805b00b4625401b81ae006a0b6c64f02d90dee7658488831314ac1e941138312044a0b5c68d02d50dd6521861e86e3121c5f0421d8ca6350a030c21d00c10d8e239889c86bb252c3f243398ee6252c3b7409f89da0ce404f41a18342092c71241a186ba06843de872d0e521ae424f8bd7106215a43c141a18342067c593825710390d760d0881d06c61f041b8835d10690dc639687290d7213b4661837111d211cc3d543718ea2219a1b1c19f04ae2c9a0a0c96b039605046d643178c4218dc27488588343068418b883510ca0d7627687c106b72ec43c343178416098c18b41a1833e)) (q (ReplayFast.packedGroup 6 0x43c00d81a501f21f0424f894f051200f441a4119811a32b443540ff8b1a133c145408d81fe006c12b83330622006c12b8333060e023208ac7df0f9a1f9c70587b2811b006c76f827d011a217a087c8f70035040e42f80ff803606ac47b40fd9dbe006a073c01b04ae268a023c0470f1100863ee80210f6102ce0d087a2815f15d446040939712291c0f68b52811f064c40a401d9c4a0072046cd410fed016e6c7867a80a728444f8844d12cd011e1a7877680770a9c08082a0803b06bc19d401b8f0e014c00d80470352141418889a9011a010c00e84b11c36195433d82ad066602cc0cb805b0c860ffc27a840700760d5a00ec0470036068c3fb80470f0e014c15d808d10d60c444d4801c811b011c00d81a90f81014e00d80470352014c65687c10f0e20d402181a303520b3452c805d151e30447298ab302fa01fc0a687ef1b72213a029c01b008e068c0d4805304b2024c3e08787011e023441b408f8086068c0d482cd14b20174547808e8127006c023805304b2068c0d481150f82024c419877b106232ac32380e70fd5024e0d181a9059a1e1c0218a5900ba023e6398c11182a2b347298217156622b4751407980f207840f68b8f172a2d4a03cca4714c607545ca8a3c80a7068c0d489a30f82014c04780790086047452c805d151e31cc21a8acd018a2f32047c5050eee023c4f0831910b2129c27a8709151a341c06b81b8811f0b8c166879280a706a40d187c10f0e0cc40468afd00a5023644e832d100901e6029883305c62eb2029c2cd1759011e029885f008e006c0d784b901f2023409d831100f2073a046c047195a03e400d81af09721e1c046832f06ca1fdc0478835061e21aa046c0f906aa12e400d808d195a04a419987f708d60c1c6fa8c3f0e4a35c4432408d82da2c3c0e68351032a056c08c8e010a2d011e02380538042217a023c85f003606bc02380f900a6023412c8867062203e405784ed10d6192441482d91d0a2192046ce15008d014e256844503a5011e023801b00a60cbc04688e11136045c087408d80a60964023886701fe13b44a5827f0fe5014e42f804710ce006c0d780f9095a111429c849d0e521ccc04680531069023629c87310d66127407c84ad088a27245d68a8d059e2e0c0dc8f430ef6078c5288165176a056c0ac854b0abe0ae41c9880080a70b3c6a989e303be2a345c44047803606bc6bf8093011a014c42e80470fe9014e00d808d135a1734655865b0c8e092c04983150d121a8c6bf8787035e014c16788310ae620bc276849d01f9014e081814f1712216c2b98bcf0b162e540298b20811b024c18a86890d4635fc00d81af011a03e4193885d02c60b3c41741639afe0c5434486a302062dfc42d8573175616142c581bd00a62d7c0eb8a5881270c5434486a31afe1e1c00d81af012632ac3238657070a08c4117817302c62274162882682c7058c1b8417397122dbc55981d702fa29640ad8aea82c7053c16782d910e1053e19c886481270c5434486a31afe006c0d7808d01f2217407c8371052502362568445062a35fc34485090126023408d8639029e145c0f581bb098a095410282f718c2342465c40939afe0c5408a84ad0492024c0b181ea82d3075451e405b998238446be403196f22f3c0f68a62803b219c14d8864803732cc4d2805b13e600c40b488310f821dec021817f02e6395400d82e31065006e51589d500360074541817d15a905fe2828d9509622cd44ba8a31151a0174585838703c62cfa0b9c8370fd60a6c419416980623af43e0405b906a016c0188ebd0f75045e430830f0fe1016e02d803103421f0439682e10e5205fc3bb405b995a34ac018805a81ff13b424e80ff1009016e19a8b35060e016c3e682e311323504401405b859e0b343f24031866a0c441ae81c9196e32b461784cd066a134c26884cf1b2a241c4f98687006205cc28284b9087a05a402d4031932e0a0c018811682d312e416e8b1105f608140b4848d091e09dc1f58c5d0cf505a628284b902d2087400e800d19a60a1a16ec6770cea122c329858709de0faa02dc4b90df205846678d450be6016c13b846882e70cec61784d309a2133428284b9151a36547898345045e3ac418d405b89721be4789805b02e617cc17a81bb05ca27ec1234117822212e40b08cb102d2045c6a2813900222c4439f428395b2265c018828702c10726659835d10be03e40108cad05ba20d43fb8829058a0a0c0e4886a863712e418d86750cee3b74658437185b2320a018c0b5084200c21b2c0b3011a09220b1c1630b090d76659886706b73afc41a434f861e1dea1a2cb0b1602075459a4115862a1a2408a428b886e0a2c6f34339893a15cc64f8dd2866323a444f87e7115a239a196c8310537192407340fd882a03f2149c8590526117c14d864b10d90ca61f283e706ca3222193c78104a6216a18cc10b09320c6218eca6714ba113451343199a7a1ad461f878917fa1dea18bc7c1093e20d41878eb310510b8627680ff093e1f0215cc4ed01fd0a263e08753105109fe276849d01fd09f614487cc849312b413f8248822b002c00389be81270454049827c853719b441142938ae6216a144c7df0fc613b41ae41939db61f9208ac19313fd024e27c8d191cce22d41018009012606142a6811484ff316478589bb08c2002445a8d1884fb) (q (ReplayFast.packedGroup 6 0x34ca06ac58b1822140a057c0af0442088c55c8ac3089a29da057c33d045a2602056c5a50a69028605080a9808a217a03dc16f02561294324850105a20c3c03d8db7136a1b343a584c10d061a043a7810708ea19ac337853b0159028679e804500960284017811481430124017886b05c614e439486b90e661c9407c849d0c921404335866f0c420fd40508809100a0c7c054893108660dcc4e940a181f214e43948733093a1924335862107ea19bc35c870509f21c9427685011c5a04ac0a28d3d11220dcc1b683770e3633d4418404991a6011405088cd03420122050c04b0fad0126466880b005e38b444a4045808a035412e8864808b035412e81ab002a01146d185c6808b394406a825d01fe178c00a881d0092162c022843109ee256c0578bed0452086c5bb8ba3188637fc09f40458092394406a825d01fe178c12581ab002a20744ad810d168216bc46888b1008a2322024c0a11ca2035412e80ff0bc606ac00a881d1b2a241c07a895b168216bc4588049145d028672880d504ba03fc2f1824b0356012c00a881d0fb2256c3f387d5008a1f9448385c70142040a086c8d911a6256c2d782de82070b7c3eb40ff81aa09747a281ab084e36540818c1b01fd040e00a80d504ba06ac2138f450206171c6ca83d910b2012c40e858b021a218c42487bd10821fcc1718d04821b21340578845080a16bc5f3410392f213bc631840c81bf02bc4728577117d02be2b980ae81ab06ac19d4081802a342c40e4051946a2d240f08b56809700540258051034a12e40b08cb101022c0c10b40b9845a2dac5a881e1147502de11480b714ae075452240b783da075c5c340819a4e34d203cc079045228840f68aae80f3285c54381e11515016e50b81d514310156530822d0436287c0708a4a80a30154637804b1dc62c0c0d28015103a085c0e185290aa2152c0288bef179e086c03c8c51174901460d2801516063b8c02a804b042e310c63781c30a9623fc0b0829715f22074028830916ce105c0cc80f1013e0204457810d1125015677180b701e2016c02581a51abe016c02a8b03002a054440e40b780b601540258ee31606069400a881d016e005440e8c430f6a19c44808150816f035474f817f044e28f45ae81e504662d4a02dcb03002a207466a8c3d00b633640bf405b960630f4771801519aa207410280e1020901567718015103a015402d8e8916f1016e0db8229156a2fbc2cf80e080ab005440e8abf045a089c5f78e7f16f1014607c80b70aea15cc45d404b9dc6037c0288055009603d40748b03034a005440e8335082e016c00d8c430da224941088555087e352c27d8e87002a37fc630831505da0ca427380dd13f102de09888de80b72c0c02a805b0b163b8c0d2801501c63a3476a8af480b73b8c07a841701be01540748b03002a20740fb821d054a016c2e2862b103216741f380dd11f5016e5818ee3043a00540818b031dc6015407a821d0972069406f80e9002a19d433d848f0df21cec02d8d1b09f202dc0cb405b897219ec2438483054a014402a805b099e02e202dc67500aa12e433d86f90e760a941e185c300b6167c08882ae843b00540fb80e902fe207210bc09306ea00c6018821703de07c452c42179a722dba108c0e91bf505461818150840b31f4281858b06c20ef41dc88568403005470641eb802a3a9440e41df936e33cc4ac41d38882072410881cf958e29e455d41c997522b7c2268b9e837726ac0dcc9c7042224da0cbc4451d1a03442a68e6f08ae0a4424385f282d311e424386768127024c59081e102d1065600a8193103905fe0bf8a91045a2dea0bfc22902fd064e5808215163905fe1138ac482e720c42d7889482cb090c43a881c82c7134472e4159802a26bc40e414f84522d920a6c4b918ee3aaa099c715048a2072087c10f172e086c5dc412987723cda08ec24711e62072087c20f04462e9a082c10516f6086c5ae4105842a08a45d340fb85ca03ea06aca23152207c455f40ab844e08645ae408f83c229f2017c02f1c2a097407c8015103a02744148363011d027600a810e812f08b45dc402f862200bc00a8db30a1a2e2c00a802f013a03e2017c50d034204cc00a881d03420c4409d8d4d01f212b408e8445002a02ac06a8105005e36f40b384cb012e034c5698a911566075454941058342041409440d5895a04ec1888655161e035416083030e7a141c4a98e3b0ff904a6181878f0ffa3074444411d802a3862087c3031039040e74685451ad903f610b878481cf08946408874811f005418886e71afa334465982731c5609d42938d211b320fac19980ed01e603dc1198c5116720f1c1508d811ac60fc2038c01504c500f67998a7a80372c045a1822b15090056081810f01ce006c01e8257011e0ccc581830701f20c4431b8c93002a19d42be858101fa211403888050592202a038cb2b025608041f683f700e2232207ec7b31cae0c82047c01b04ae00f44d180fd034a13b4713808f10d6127441a8c8f0fed03f600d825713460cdc07e835b011d039e081801b04ae03f407381a11c2a04743fe88710f9222341668316823b00f400d82571c2a26a418381a101ce03f408e849f05ae3acc3fb411d83421f9c3e687b3058a0c5a08cc88b0ff621bc71687c6821f397c00d408d89f209ba01ec01b1cbe040c3fb8119011a) (ReplayFast.packedGroup 6 0x21640d18133001a01d41998505008e146402a863b015e2e7474b8029002211241e740558a9609f400a40478c1a32a42d289a30bcd00260048603035601ec00a8f2b02fe06a4004860718ce0c3430185ff065e06ac03d80151e56068c016823b046e152c12183df034a265c0398d7d152e011c02a82d5002608641654073834a00a4331827d1afa18ec02a8013045a2f445e4844d15cd004e5578ab114de2aac50e8013155901561b782e3059e1f2a004c32f035600540d181a9026a003405a86ff034e09d442c8009173a3a5c14b802918c2080c17b40098dfe09d40d38c511afa0ac411e86630a0a01540d28247026e09f400280090c1214bc299863b028e146421a851b1c0604e41b482ef140a186a02ac6ff04ea069c62882b1047a198c282852b0a5a15541048e0300e62a3c1788139140a01542738519071a036209ccc3b089e19940f28b92816b04d40d5807b002a3cac0d48663016a05fc2cf827f027e3a5c5918ce3105102d60d5807b002a3cac05a8c6681af155406b863b04f904d60d5807b002a3cac0d48663026a1bfc13a81391b3a181405380e313720e3406c8c3b143d04ee10d8ac4827308643b882e3173504d60d5807b002a3cac055c0ab02573a7c54e40ab81560052085c59f017902e608589ae812f025c553407980f202dc05c410b8572043a066cb4304522c02064c25b0029031e0a98014817b082400a40bb83ce04aa05ac60502fd01ee05a8f41018e1ea406380bd0006032405a842f0f2e1c2418680bb0ef201ec16d87950dce1e3a063c4f71a22017a03dc30f05a2335c03d40bd816a02f427b87ab1a220d1a05ac0b50176017a05fc9ab041e086c4de40bb834638d205ac0bb09ee10bc05a8397182202fc00a870918ce11ec6168997018d02fe05d80be818f08cc6ee40b5818e02ec05a84f7085e21546838acf07f62112063c0bb030d02f63848e35096602f40638325035a1c2423e8dc6818f10bc63384f71a0e18fc42c80c902160334063891f108a215427f87f6818f1c2421780bd08fa13dc6e380c6819b1c2405e847d19561e5a064c70909661f0205fc709096606b471a40bd817a10bc63387090966000c42c84f719f6344423e87d1100e371468b830715a2223a05ecf41000613dc688883880fb01f45ab8229173101f610a821b16d501be037897f04462622037c21f045226f2006c425001a13dc0638397084a0054384847b04ed0036006805e8073123409c8adb07c9003600684250c7e141400a823d1e56319c13b885908f61234245848106ce0d7c686851d15b606a41f385a5046a001c74b805906a600e419785fb1a321244160806f0ed204d4023807d039d01be795817e80733cac308813f0aa23a92006c425001a005411e827706ce2b6c1f385a50bfe00e42a5827c801b109400685ff019a031c03784cf06850036212863f001a00e405e806f132e06140ff82b6817b109405e822507c902f60068039017a109423d8525035a12340c28007056a394c0118166817b109431f81ff019900e60ce8170801b000c2128095001a08f411b827706ce2b6c05e400d8072152c21280c9003e3b7405f800d182a0522006cc17001a1a7a064c0950006109405ec0bd0ef902fe21284b1019a16940c740bd817a297c06480be8073109403780b100720e744cb8c73037a152c700813b05b202b430642d98a9614c4258818e827712bc2bf83590276172a15bc343044b133c063c51d1eaa148a05fc0bf144902f605e80c68187030c4394171844a039c795802702e106762cf8545027d04ee0d686310ed504d65ed8bd914b60adc55b40cd87d20f9c23d8e0e806f019401b8010819303245868a5e819723ac47684e681932c3406540ad8aba02b2062c13b0caa12e409a40c38502067205fc0c5017e286a05ec0c30179031e06380cd01910b5e2268858859331542a7813e858b000c18240bd961a031c05e8aa0858714fc63442bb878a0f0c2a8839902290ae672281e685270a4c61c420b895618dc15640918416024207fc20b01fd035610580d4814f082c05342af84163a22073c20b01cd021e043881c830b061440e42ad8416381214dcead1039005600a881c8527082c161429184163a32145c20b1a65069e10581a68513082c1e541f7841607da134c20b04d106c610581b08333082c0cc41918416064212dc20b04b5034610580d082a7082c0a9428784163702096c20b02590a0e105829084ff082c370427d8416337a13bc20b07c5019e105806684eb082c54442638416385a0bcc20b02f109861058c2284bf082c66c4259841623e212bc20b171909261058b808137082c04d424784161b42122c20b0de9090e1058cd48483082c53f423f8416229a11ec20b1bfd071e10581c68107020c40e423b84161b7a11bc20b0da5074610581d0846b082c6204233841637aa118c20b124908be1058e7e8457082c48d421d84161a9a10bc20b190908461058c8c840b082c6274203841619820f6c23f1039075e11e881c838708d440e41bf847620720dec237103906de117881c834b082c0e14197841606fa0b7c20b04bd0586105826082a3082c13141458416171a09fc20b0b9104c60de881c8257090440e41158416170a088c203103904361888cd0820f0a6414b81d2812309a40488c6100d20be2081c9ab041e08544bf40ff81d2)))) (q (q (ReplayFast.packedGroup 6 0x21c107801503da27b429e807300fe020c60587390daa018c01b8948810717a41298082806f11244bd803711fa07744cc404d8892120423b838b071208dc02640878a86005c03b89ab004a013c107801503da04c40398963089a164403f808712f624ec03186db0d520b0c2d883a50bea257c1c38960810f11242408477071e0e2c47881070106030449d803703ba255a041c79704a21e9a03fc449090211dc026838b01de029a03bc05b01310136026808280e700540394017802e01862228858802f11dc2408061071e152c1c5805b06d601fc0ef8607002e01dc02d8477090201841c7854b071601fc0ef860701860224043401780fe077c49a80c30112005c4b140c39032075c10c89aa80ff092c03f83a91269018603080e300b60034095807300ff077c1d4807680c3016c2228089002a000c09588a3114201dc222800311460ea40ef807f074e03d43cb401793de24d400b83a900c2077c0db89aa81131114095885912c608b403bc90f089a249a039c4450006228a027c089003e065c0448edd088e11142418477009e1554551404f8112007c500807300ee022400f84490266030c02781008187005423b80891dba120c33980c28203044400840c3888a040406189de811304e400a8088827311dc2408243071d022623b8481071e152c1ff8088826b04d44b2828d13bd04d6147829512b9022603989e908ee11142418003025619dc044412b92ca05f449a41078bfa15ec3754077888a11247608073090211dc03b838f0716181c1218087802a041c07b826680ef01cc24084771dba08c41c4801501ea01dc0438107922205f44aa4087810e06d203bc01f09ba01cc26f8231036e136c224804f002201dc083818d0535041e1278106810f10d41334073890211dc4c98073074206fc118838e80e701cc157801480e7009424084771dc2120423b8edd071203ac02d8f2b012a26ac4bd8cbd010e391465e812b004a071429b8073088a120c23b867b0201021e222895903be021a095c44512c2280c4f58295152901ce50585f500e62542080c0030111021e4e18295110101ce2c880630db61aa42d8405b80e6016c157805b00e6136c266822f0791016e039805b0856136c2668087079226744d58219126d021e03981d100b60ee40438073020207a405f4101890611dc4e7867b088a27845028a1100a6199446e408780e6016c215842d010e04041dc8151017d040614b80730456136c26683c90aa20872043c07300b610b426d84cd04ca01d41e44073810e27a426d84cd00e60f242228447010e29c40808107888a25b44b982d712a9021e26d84cd00e60f240eb81bd157a021a080c05b085a005421481b30006068445240fd92b205f448e4087938e0ea449b4073889212140438073009e30940e184df09ba11142248eb11cf901ce00a805b085210b40da897480b7136c24084cd08ee0f041e1838b071208dc0f64043847204d2006c05b001a0054021825d0289010e06980148043041c05d400d801a04e400a8073004217ec0f3402180b6005409c800d008601cc0a3832f04ba008409f81a5000a001c080859d0c06181417982550552166c0ba818b1a0603f45394101898a3822059c32f03cd016e00a8139001a079a021c00d027204ac00a4021802a15440068139025500360a38139002a167c00681810346067c0cd81490296051409f85510a8a040470482a904fe0a2401080b300862a3c02d8a1c8297167c00a854d027d05262cf8015027e15342a28551028e00340cf8139054a052c3cf400d8292167c0068014829301cc0a4859f002a054c2fd8cef0c06181411e83e70272005409f854d054a052c07e879f14e5054e09c81ea82970aa41138b6f16fa19945bc41498b3e052409f8014829304e400a814504ba04062a881ea8077036401d8101178220a20a3c147002a167c09f855102723a6a0a3c01502723cbc5424139841a08e400a89af002a3cac0768194826b26ac10a898e8237046c79a41219e56005206cc2a711de20a206bc2a1105102d6530821b1495029e4b68955089a25ca03ecb31161201f405381d5046e2bfa047c9d903c6266a03ec08f166100ce01981d1014e01f41168a82814f2cc458481e1145900ce019807d011f2c240f18b3a80fb00041168265011e2852028c07d016e029c02881e104362d42055c0ab043608a45ac40ab974208545b940a7946a086c51d40758aa200a40d24073828a005202cc92f044e2622022c1ab134a011202ac0ab0029011e609869d046a120c37d402d847a0f3a004c0090676097403d80151e5600b4023898d0c06006a023c02d00120cec02386031319011e004833b005a097403d80151e56392c331898d12fa152c13e8e86805b002419d825d00f600547958e4b1aae198c02380d7005a3a1a023c0090676097403d80151e56355c331817f005b029c4dc400f8b3e00362a8813e8013198c004800f034606ac03d8015005a011c006859f134604fc14985450c1d011e0d5807b002a3cac00481e6805b198c004800f066606ac03d80151e5606a428c8435084a079c795850500ea09fc02c83cf088a3a5c49b82210ee2052c4d8400f835601ec00a8f2b034606a409982c7001a00b430586110b4a10d405e8c4b000e003c4d18275024205ec0578858805b06a40d5807b002a3cac163802d04ea) (ReplayFast.packedGroup 6 0x19546738c27025a00ac2ff809b01d207340c4803f130900ae0b2803700d20d2410b40118006074406c803b0056000c0e8801102ca15e42be8069184e01bc0b480d90046019c15082ef04f602b4306837d042d004600181d101b2008c01d85790afa17fc019806700ba01a40088713097201cc076827080cf00ec06c80891626049202ec8f502d2036402e806100fe309c429806680bb00ec38980d88067036401d802b97c61c4a001c5810afa017409880030caa386c047811d04da0364648867708ee00b401583c509f500ae0158ef8800704c402e81170d0a15e42be80330256309c001811d05ca049a001c57d034a00a4001412b80ba15f4099812b058d04c602e857d0c0e0c8c099812b834a090c01482e5054500ce02e81170af215f40198247023a0b946138127843a379404441178afa17fc09982c70b4a09f2019c05d0af2183412e832f039a00cc03c405d8af215f408b805d0666181c0e6817f046e06941218029041605fc37f8029078a0dbc423844f063a0784549822d1721004e1e280d3030e004c50981e114d1045e2be8655011e047406c803b1a6217e45f18c91057a08141398124811f0694121802919ed01760bf857d07be069401480970007045c2bc857d184e1bfc623824304d6005c0b78411047a0a8c698827305ca0bbc02e84e70006243427d40038006023c09387d1059a20b2093caa9045a2f0a08bc11d022e05840994115822a2e9c1168a9c822f04cc37f824302de082c1858411022a0dbc0e48846822b086409d4111951e0a2a02dc05b147204440ec8a36822307c42ee410783f22fba080c54d01fb167c08a40f5813a20a2077ce65012503ae5f7822916f102660bf8014812f026404b40e59e9230cc31b8c6a81c70c4c17940cf81ca06c2065c3031105008600a80c300422162061c4f908cd030608b889a817f01a46cf408d96ea0234606405b947207bc02d40b587620b22053c0ed1d8902661108223158902562f6886480bb375411b82a680af123c23e828b050e059a00fc6ff046e007a026c285053e20a201ac6550099007e00f805d00ae10d42578034810f086c5d48ba50cca021a047c2ff1151022601d81831051021e10d81c911b9020e5e9822d156501fe2678b0680e706c4031c069050e0362030c4b9031d016e0f181f91465014e06f80b4809f013c10d8ba4809f373c5fa866517dd0136258867a806f16942cc8164802f018401b81d700a6001c012827f009a00dc0eb8551088a005c62484df09ba111c241847713560bec02782990c82090c33d404f8432249c027890e80a700dc0eb85510349013601b807503ad00de2228449006e013401b8445002e312402d829900a5016e222805b0ed200da02dc1351051013e2268934809b00a414b8126806f283426f84dd006e314417d403789be13740268483090a0afc26d84cd088a005c62480370792013c02d8063055608b422280171892249c44a833f1121018e116892280b708b4490404f845a246201bc1bf004a137c26e84490902121417d803718a201a42958011048e026c01f403789be137407082fa803308bc0eb4017802e005402f40178dfe137c26e805b009e005c14b8019002a018c01b8073136e01fc1d5891d03860bea039c05b009e0a0400c80370106005404381c300e626aa043c32b0b5a22840fa81f3010e249c4f588fd070e0e9a043c3a5075624a4495838711d5020e00a89d100e626ac0e18923075601fe00188a080e70b140fe86e8806f018c0278019002e0a5c241848500e60afc01b89ab037a26f44ec81f503e627f47688902806f137426f804f002e0a5c01b4073809e005c14b84df09ba0bec0318019037a26f44ec807303b6266a039c48108ee187c766838e80c7013c00c8017052e137c26e804d836e0bea00cc04f002e0a5c14e848108ee013403b838f01c6018c116804f002e0a7414b804d00ee0064039808718a226aa03bc54b043901ce04789fc80c7013c00b829d009a006414b805b0906121449a89211246249c49780871356314415f8919055605cc44a8d6b074a227449486650c0e24aa026c019002e01d4026892f04462472026c221045a26f200cc05b090211dc00c8063017e025402680eb03a20e3a031c05b090211dc1d0838f071203ac795401980ea005e02784df09ba005c14c807700e611dc240807f07160e3c00c805b010624740dc822d1356018c4de408380e6005c03f847709020e2c1c7855500b6181c04180cf01ee244411680c312e1020e23b848100fe0e2c1c7860700e6016c0418150810f086c10c892e8107003407b8971045a244203bc07705f501fe00b8555048e01ce00c8073135606dc03b80fc80e7013c00b8299139900de0fd82fa8033013c00b829909be137417d80370752005c2aa80771246243c00c892f048e06f200cc92700320dac223848108ee088c29f8073071224a405683a512660d041dd85b280e70e1c0fa892a806f0ea426f84dd09b6133401b8077124607cc06540638c023aa201bc4dd09be013c75d801780e600dc4e18017121207cc4ef401780e600dc4f7801700ee26ac4e1820f03da282c29f896500320dac4bd895100c61b5c6228341074a27dc1c38a0303ea277a039c01700b6120423b83a1037e0e3c0748f2a806f005c03b803703be01cc10680be806f005c03b89ab004a)) (q (ReplayFast.packedGroup 6 0x9600a80010472064a011c0010472065400f8239021a00042448003001a0ef41d983bf002a008c153829f19c61534318844502361184736847b08fa1e6414182b305d20ccc12286030ada09a40e54023803e08e4086800d00020ef41df8015050e09a4032802302b6055c0ae802480530cbc4d74025821a122400a804301dd008e0d78e970626038c6d68b111cf5007e006800107720efc00a80f516ce364c6338ce304c21c4a00ec01d00ce282200ec0671771004e0008054801f005479580088007003c00e800300e1003e001801502a2000c000800f00260b1c00a8017854a03f2009c00f0972000400a8f2b00d2015c1438213069a0ccc17282010cee0a7c2f7400f80020562001c001002a000c199800501f60b9417382e90206059405d8c6d001900160268011006e0b1c01180e68007000400a809b0006003415285b70c0600144148ce71d5619ec255874502460a12002c015013618bc00186030bf600342db82a500020e7c0c7853516aa06440e580050016084c7504009802a00040bf400381ea0054000817f002a0004001831300da0e7c0a081110125000e00080990006000400a80ff00d20412001c0150002000c13480090396024a004c015073e0222001c015005609b40018311018a022a001c11d002a064403c4001802a1bfc000801f001200940148017065e10fc62881f7018e003c03e80ad1b32346401a80030aaa08ac13e81a5026e169c103816b000a396c73680b1097205340b386070072004a01ac0250012031c048400f803e0004014832f004a002400a800f018e07dc0a880030532346404f8d9280530054014854b034a0094003810b03a2025a014ce15002a009401481910a2d00a600480150382091a012c009000200540638025005201ec006813300b2000a014c009018e009400f800100fa00a4071832f035e04cc152800d0b6e0182012c0150012031c0008025016600a2012c02500120054148800d018e00046088ce10cea13141978082805301f417940258012031c04740098002005437f800900ee06a4012820d03a209941318f2b022201ac27b83c1085200d4029402580ee005437f827510b2002401480250dfe04cc03a823f03a500a600080770352005437f82750012003c0a88859002a1bfc04380af00523a5c0d2852b016d021e00a85550c76069400380b680ef002400080770042021c048c99d002a04f404b4087802a02cc1794077802a0834132810f004b00540048150803f005415780188013002400a801f0aa208bc1068021043a007c106801500020ac405984c4803f000400a801f0aaa06c4012813300b30cbc2624025802a007c2aa81a5000e002412081b104aa000437f827d040618ec72d81af023634641978096803f005400f810f04ca025a00fc0090002005437f832f003e0abc01281d104ca098c1348f2b0122033c1798163052e030c2158ef11b9e021c02c401f80020cbc00a801900420874151807705e614ac104800b12860142004c001002a1bfc07a8275035201ec00488590f3e007c0068f2b017a073c14b80bf80ee014205ec07b001a005437f827501ea155414c863b034a001c05b832f04120bca05bc0bd0265000600080b70675000600a81b10a56080400a820d066a0c440cc8001002902e619780b7802a2a141168219168602b458e4083801e079a039c1e7047a111427c84e700e6088449c40479a320bcc344804680e7271c4e481788043005400c8021010601f413980b70d0e068403940b78042005408a82e5066a025c05b808b035e03cc07b86ff06de0f140288155009102de00c8021002a0454172833505320a5c05b815f0dfe0ab442c81cf017202fc226822d17e902fe1168be4817308b457840b78096008400a8115012e314404180b701a6288c0f08a92816f005437f804b002a008404b83c500e2027e30380508043006414b8021087e02b405b83351cce027a05bc32f02110086006801506660b9417382e9037615041d88020815b15442cf804e813f027c27180ad0dfe0052056c00d002a0f0c07b860502a1027e2a8800d1cce005c00a82f90506138430286ff078501f600c8299052e005433a81690a96082c0d2800500fa026c084801502a2005c37f801904f20cbc07b809f001a267473382ba813f0c0408a84fb05de08f46d7409b8cea180c001407d802a0ccc17281e6803301f400c80150462090c0284089805e3c0203ec0150112071c003810b01710006000807c811f045400a4089812e005203fc10f002901ce44d87df05a22382033c223029d018e5ee822d156d01760768ea080b329945f781e51721014600a8083013e08b40838a64809f09f40db400f801e01ec4ce404188ba116c05f403784563a941158946806b00d400a8b671e5500d600a8f2b002a010403d8035041a04a425880d5006100d6608807b002a00d425880df0b162fbc114821b16f209945d24035802a0984134807b10ca09346088041006a037c01b858b176a03ac4e78265009d00d679b83b5182201ec07a8505018e039438982a7053e18d4028867b006a016c24784831cc9014600a85870ac6014405b82f1131e0bbc1be403782422d9c60882d280670414031817e80570164114822d122900465e080d6800719d400181d101b2008c01d85810af215f40b48d31002212ac648816d0916) (q (ReplayFast.packedGroup 5 0xc006809704ba0cbc4328a070091000e0028003000e008400484e109c6032417d40098016000c00380150012003c4ce80b903cd003e004800b062a001c000801504ba16dc0f382eb05da01cc07c80a88013002c18a8003000e005437f8009079213e407c400b801600140018007004236641798d19002a003c4ce86ff0791002e005800f9c3e0002005c335002a0014001800700420004199804705e631440068019033e03cc6be800b0aaa013c007863700c603e4060400f800e30f4028400b800a000c0038021003202fc00a4007800607a4003400981520002003c001002a001c053807f000f0834001c00500020054001825d000e0c543448dc51826345c26a847d091e122c32d8009025e03a407880db05f200fc271817718c23a640428027134e0e2c06e80aa8013000412e80150012047417c8e67001a16644e584e3083e0962004c00104ba005411a8c2b014a03dc20f800d0035001e0008003002a001c189819f1cb2036c051803d04fe006a003c00100060054003800b00120334076817e80130004001801504ba005c004400b8002005402e81928013000400683a30142001400a804b019600bc04e8118800f0004001825d002a001c07680f301323a842cf80fd04be0a2402d40078002000c12e8015000e2c6400d821101e20252003c3350002000c12e80150326005417281010541001602280008007020400e80148003000400a8007020a000400a800306660b940024003802a002411e8007000200cc001817f00d23cac0708287040618ec4ed804d088a0dec27c82fc8013001c0008015020a001c00780f50a0a001c000801509ee00240348211047a080c0a1800b00220cd40d1828704920a7c17784e7030e2534114893c8023141400a832f005a11dc290400b802a0ccc037802c80130024003c001002a003400f800701ea2d9c03d80130b3e040407e8209054e0d2c74b4007800e0cec0058603066a0c4400f8001002a3a840c88af48017001c19a801f00020054750859f05ca040412b80d6800f007c0128071003e0094011859f000e000c0068001002a16ec30182090062002c2448943151e3bc40898912800f007c00080151d42000c0088e71003e00940068001002a167c17882ef0052036401d86030412047c003808d181a30dc22c8597016900a600180111ce2000400a80d1105223bc0448bf68023007c012832f00020054179859f0022095c41440118b3e003400a804d0022181410480411819009600081ea8047004c00fc025000208e400a801f00520bca00fc0250046007c001800d00020ef41d983bf002a39c404482610c3a06bc1378e7d01b1) (ReplayFast.packedGroup 0 0x5f00020054003800b062a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19543 : (runProg 6 (evenMask 217) (s19543,get4 s19543 0) p19543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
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
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u20 := (R (R (R (R (R Z5338 u23 23) u62 62) u84 84) u87 87) u126 126)
  have good : Claims4 f s19543 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5250,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1067 u17 17) u29 29),Z6680,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,Z2059,Z2878⟩,⟨⟨(R u14 Z267 14),(R (R Z5641 u62 62) u126 126),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,(R Z6920 u16 16),Z1307,Z1307⟩,(R u107 Z2232 107),(R u45 Z3117 45)⟩,⟨⟨(R u65 Z440 65),Z6012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u14 Z1533 14) 30),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3639⟩,⟨⟨Z724,Z6304,Z724,Z724⟩,⟨Z1876,Z7507,Z1876,Z1876⟩,Z2671,(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5515 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1109 30),Z6727,(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2080,Z2946⟩,⟨⟨Z309,(R (R Z5766 u62 62) u126 126),Z309,Z309⟩,⟨(R (R Z1355 u92 92) u94 94),Z6976,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u43 Z2250 43),(R Z3262 u128 128)⟩,⟨⟨(R Z507 u78 78),Z6058,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1614 93),(R Z7338 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R Z2484 u128 128),Z3737⟩,⟨⟨Z812,(R (R Z6400 u64 64) u128 128),Z812,Z812⟩,⟨(R Z1939 u97 97),Z7619,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2718 113),(R (R Z4881 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5555 u23 23) u87 87),Z141,Z141⟩,⟨(R Z1142 u94 94),(R Z6796 u92 92),(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2100,Z2996⟩,⟨⟨Z359,(R (R Z5814 u62 62) u126 126),Z359,Z359⟩,⟨(R Z1411 u92 92),Z7031,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2307 45),Z3452⟩,⟨⟨(R u107 Z556 107),Z6116,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1754 u33 33),(R Z7392 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2529 49),Z3826⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6484,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1990,(R (R Z7732 u64 64) u128 128),Z1990,Z1990⟩,(R Z2781 u126 126),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5580 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1249 u84 84) u87 87),Z6874,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,Z2203,Z3047⟩,⟨⟨Z386,(R (R Z5866 u62 62) u126 126),Z386,Z386⟩,⟨Z1432,Z7234,Z1432,Z1432⟩,(R u109 Z2325 109),Z3559⟩,⟨⟨(R Z612 u92 92),Z6214,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1818 107),Z7429,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3880⟩,⟨⟨(R u20 Z997 20),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2041,(R (R Z7822 u64 64) u128 128),Z2041,Z2041⟩,(R Z2836 u87 87),Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5283 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6692,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2063,(R Z2887 u128 128)⟩,⟨⟨Z285,(R (R Z5650 u62 62) u126 126),Z285,Z285⟩,⟨(R u30 Z1314 30),Z6933,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2237 107),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z471 14),Z6022,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1578,(R Z7316 u16 16),Z1578,Z1578⟩,(R u109 (R u107 Z2420 107) 109),Z3672⟩,⟨⟨(R Z749 u16 16),Z6334,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1884,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1884,Z1884⟩,(R Z2678 u84 84),(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1113 30),(R Z6766 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2086,(R Z2968 u62 62)⟩,⟨⟨Z333,(R (R Z5788 u62 62) u126 126),Z333,Z333⟩,⟨Z1360,(R Z6993 u92 92),Z1360,Z1360⟩,(R u107 Z2270 107),Z3328⟩,⟨⟨(R Z511 u78 78),Z6078,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1627 30),(R (R Z7343 u16 16) u92 92),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨Z822,Z6440,Z822,Z822⟩,⟨Z1959,(R (R Z7632 u64 64) u128 128),Z1959,Z1959⟩,(R u113 Z2726 113),(R (R Z4901 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5562 u23 23) u87 87),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1147 u94 94),(R Z6808 u92 92),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3005 43)⟩,⟨⟨Z366,(R (R Z5821 u62 62) u126 126),Z366,Z366⟩,⟨Z1419,Z7101,Z1419,Z1419⟩,(R u45 Z2312 45),Z3463⟩,⟨⟨Z565,Z6142,Z565,Z565⟩,⟨Z1771,Z7398,Z1771,Z1771⟩,(R u113 Z2551 113),Z3847⟩,⟨⟨Z982,(R (R Z6492 u64 64) u128 128),Z982,Z982⟩,⟨Z1994,(R Z7750 u92 92),Z1994,Z1994⟩,(R Z2785 u126 126),(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5585 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z6887,Z1254,Z1254⟩,(R u43 Z2213 43),(R Z3074 u64 64)⟩,⟨⟨Z391,(R (R Z5872 u62 62) u126 126),Z391,Z391⟩,⟨(R u93 Z1505 93),(R Z7255 u92 92),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u45 Z2330 45),Z3598⟩,⟨⟨(R Z616 u92 92),(R Z6248 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1833 u97 97),(R Z7448 u92 92),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2616 113),Z3885⟩,⟨⟨(R u20 Z1001 20),Z6630,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2047,Z7837,Z2047,Z2047⟩,Z2840,(R (R Z5222 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5305 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1098,(R (R Z6710 u64 64) u128 128),Z1098,Z1098⟩,Z2067,(R Z2892 u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z5678 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z6945 u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2241 107),(R Z3232 u64 64)⟩,⟨⟨Z488,(R Z6038 u16 16),Z488,Z488⟩,⟨(R u93 Z1599 93),(R (R Z7322 u16 16) u92 92),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R Z2457 u16 16),Z3684⟩,⟨⟨Z773,(R (R Z6348 u64 64) u128 128),Z773,Z773⟩,⟨Z1888,(R (R Z7563 u64 64) u128 128),Z1888,Z1888⟩,(R u49 Z2688 49),Z4837⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5528 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1124,Z1124⟩,Z2090,Z2982⟩,⟨⟨(R Z347 u87 87),(R (R Z5794 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1385,(R Z6998 u92 92),Z1385,Z1385⟩,(R u107 Z2274 107),Z3395⟩,⟨⟨(R u43 Z530 43),Z6088,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z7358 u16 16) u92 92),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨(R Z826 u78 78),(R Z6454 u92 92),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1975,(R (R Z7672 u64 64) u128 128),Z1975,Z1975⟩,(R Z2756 u62 62),Z4934⟩⟩,⟨⟨⟨Z178,(R (R Z5568 u23 23) u87 87),Z178,Z178⟩,⟨(R u20 Z1219 20),(R (R Z6828 u64 64) u128 128),(R u20 Z1219 20),(R u20 Z1219 20)⟩,Z2177,(R u107 Z3031 107)⟩,⟨⟨(R Z377 u16 16),(R (R Z5835 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1423,(R Z7175 u16 16),Z1423,Z1423⟩,(R u109 Z2316 109),Z3488⟩,⟨⟨(R Z588 u16 16),Z6162,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1778 u97 97),Z7407,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2555 113),Z3859⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z6542 u92 92),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2017,(R Z7764 u92 92),Z2017,Z2017⟩,Z2815,(R (R Z5019 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5596 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1279 u17 17) u29 29),Z6895,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,(R u43 Z2223 43),(R Z3078 u64 64)⟩,⟨⟨Z395,Z5962,Z395,Z395⟩,⟨(R u93 Z1510 93),(R (R Z7289 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u45 (R u14 Z2336 14) 45),Z3616⟩,⟨⟨(R u109 Z657 109),(R Z6278 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,(R (R Z7467 u64 64) u128 128),Z1853,Z1853⟩,Z2645,Z4743⟩,⟨⟨(R u20 Z1005 20),(R (R Z6650 u64 64) u128 128),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2051,(R (R Z7847 u64 64) u128 128),Z2051,Z2051⟩,Z2847,(R (R Z5230 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5421 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1103 30),Z6717,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2076,(R u113 Z2928 113)⟩,⟨⟨(R Z298 u78 78),Z5699,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,Z6965,Z1342,Z1342⟩,(R u43 Z2246 43),Z3237⟩,⟨⟨Z500,Z6046,Z500,Z500⟩,⟨Z1605,(R Z7328 u16 16),Z1605,Z1605⟩,Z2476,Z3708⟩,⟨⟨Z808,Z6374,Z808,Z808⟩,⟨(R u109 Z1924 109),(R Z7593 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2708 113),Z4868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5548 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z6788,Z1131,Z1131⟩,Z2094,Z2992⟩,⟨⟨(R Z352 u87 87),Z5807,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),Z7018,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2278 107),Z3434⟩,⟨⟨(R u107 Z547 107),(R (R Z6100 u64 64) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u49 Z2523 49),Z3810⟩,⟨⟨(R Z908 u17 17),Z6472,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1985,(R (R Z7684 u64 64) u128 128),Z1985,Z1985⟩,Z2764,(R (R Z4970 u23 23) u87 87)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),Z189,Z189⟩,⟨Z1242,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1242,Z1242⟩,Z2199,(R u107 Z3041 107)⟩,⟨⟨Z381,(R (R Z5852 u62 62) u126 126),Z381,Z381⟩,⟨(R u20 Z1428 20),(R Z7192 u92 92),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u109 Z2321 109),Z3522⟩,⟨⟨Z596,Z6186,Z596,Z596⟩,⟨(R Z1782 u97 97),Z7417,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2576 49),Z3863⟩,⟨⟨(R u20 Z993 20),(R Z6554 u92 92),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2022,(R (R Z7802 u64 64) u128 128),Z2022,Z2022⟩,Z2821,(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨Z247,Z5622,Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u107 Z2227 107),(R Z3102 u92 92)⟩,⟨⟨Z405,Z5988,Z405,Z405⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z7296 u16 16),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u109 Z2360 109),Z3620⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6296,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1862,(R (R Z7482 u64 64) u128 128),Z1862,Z1862⟩,Z2659,(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R u20 Z1009 20),(R (R Z6670 u64 64) u128 128),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2055,Z2867,(R (R Z5234 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5255,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1076 93),Z6682,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2060,Z2879⟩,⟨⟨Z276,Z5644,Z276,Z276⟩,⟨(R u30 Z1308 30),(R (R Z6922 u16 16) u92 92),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2233 107),(R u45 Z3119 45)⟩,⟨⟨Z455,Z6014,Z455,Z455⟩,⟨(R u30 (R u14 Z1536 14) 30),(R Z7307 u16 16),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3653⟩,⟨⟨(R Z746 u16 16),(R Z6312 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R (R Z7511 u64 64) u128 128),Z1879,Z1879⟩,Z2675,(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5516 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1110 30),(R (R Z6730 u64 64) u128 128),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2081,Z2949⟩,⟨⟨Z328,(R (R Z5777 u62 62) u126 126),Z328,Z328⟩,⟨(R (R Z1356 u92 92) u94 94),Z6978,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u43 Z2251 43),Z3263⟩,⟨⟨(R Z508 u78 78),(R Z6062 u92 92),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1623 u87 87),(R Z7339 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R Z2485 u128 128),Z3756⟩,⟨⟨Z813,Z6404,Z813,Z813⟩,⟨Z1943,Z7624,Z1943,Z1943⟩,(R u113 Z2719 113),Z4895⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5556 u23 23) u87 87),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1143 u94 94),Z6801,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2997 u126 126)⟩,⟨⟨Z360,(R (R Z5816 u62 62) u126 126),Z360,Z360⟩,⟨Z1412,Z7032,Z1412,Z1412⟩,(R u45 Z2309 45),Z3454⟩,⟨⟨(R u107 Z557 107),Z6120,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1755 u33 33),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2530 49),Z3829⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6486,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1991,(R Z7744 u92 92),Z1991,Z1991⟩,(R Z2782 u126 126),(R (R Z4978 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5581 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z6877 u64 64) u128 128),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,Z2204,Z3052⟩,⟨⟨Z387,(R (R Z5868 u62 62) u126 126),Z387,Z387⟩,⟨(R u20 Z1433 20),(R (R Z7237 u64 64) u128 128),(R u20 Z1433 20),(R u20 Z1433 20)⟩,(R u109 Z2326 109),Z3572⟩,⟨⟨Z613,Z6218,Z613,Z613⟩,⟨(R u107 Z1819 107),Z7430,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨(R u20 Z998 20),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2043,(R (R Z7826 u64 64) u128 128),Z2043,Z2043⟩,(R Z2837 u87 87),(R (R Z5052 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5290 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z6694,Z1095,Z1095⟩,Z2064,(R Z2888 u128 128)⟩,⟨⟨Z286,Z5651,Z286,Z286⟩,⟨(R u30 Z1318 30),(R Z6936 u92 92),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2238 107),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z472 14),(R (R Z6028 u64 64) u128 128),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1579,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1579,Z1579⟩,(R u109 (R u107 Z2421 107) 109),Z3674⟩,⟨⟨Z752,Z6336,Z752,Z752⟩,⟨Z1885,(R (R Z7545 u64 64) u128 128),Z1885,Z1885⟩,(R Z2679 u84 84),Z4826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5520 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z6769 u16 16) u92 92),Z1114,Z1114⟩,Z2087,(R Z2972 u62 62)⟩,⟨⟨Z335,Z5789,Z335,Z335⟩,⟨Z1362,(R Z6994 u92 92),Z1362,Z1362⟩,(R u107 Z2271 107),Z3339⟩,⟨⟨(R u43 Z519 43),Z6082,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1636 30),(R Z7351 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨Z823,(R (R Z6446 u64 64) u128 128),Z823,Z823⟩,⟨Z1962,(R Z7647 u92 92),Z1962,Z1962⟩,Z2731,(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z5563 u23 23) u87 87),Z172,Z172⟩,⟨Z1201,Z6813,Z1201,Z1201⟩,Z2155,(R u43 Z3009 43)⟩,⟨⟨Z369,Z5828,Z369,Z369⟩,⟨Z1420,Z7112,Z1420,Z1420⟩,(R u109 Z2313 109),Z3464⟩,⟨⟨Z579,Z6152,Z579,Z579⟩,⟨Z1774,Z7399,Z1774,Z1774⟩,(R u113 Z2552 113),Z3848⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6516,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z1995,(R (R (R Z7753 u64 64) u92 92) u128 128),Z1995,Z1995⟩,(R Z2786 u126 126),Z4994⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1275 u17 17) u29 29),Z6888,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,(R u43 Z2214 43),(R Z3075 u64 64)⟩,⟨⟨Z392,Z5954,Z392,Z392⟩,⟨(R u93 Z1506 93),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u45 Z2331 45),Z3602⟩,⟨⟨(R Z617 u92 92),(R (R Z6256 u16 16) u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1837,(R Z7449 u92 92),Z1837,Z1837⟩,(R u113 Z2617 113),Z3886⟩,⟨⟨(R u20 Z1002 20),Z6634,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2048,(R (R Z7839 u64 64) u128 128),Z2048,Z2048⟩,Z2841,(R (R Z5223 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5308 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,Z6713,Z1099,Z1099⟩,Z2068,Z2893⟩,⟨⟨(R Z295 u78 78),Z5684,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1325 30),(R (R Z6958 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u43 Z2243 43),(R Z3234 u64 64)⟩,⟨⟨Z489,(R Z6040 u16 16),Z489,Z489⟩,⟨(R u93 Z1601 93),(R Z7325 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R (R Z2458 u16 16) u64 64),Z3688⟩,⟨⟨Z774,Z6356,Z774,Z774⟩,⟨Z1889,(R (R Z7566 u64 64) u128 128),Z1889,Z1889⟩,(R u49 Z2692 49),Z4846⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5529 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z6779,Z1125,Z1125⟩,Z2091,Z2986⟩,⟨⟨(R Z349 u87 87),Z5797,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1398,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1398,Z1398⟩,(R u107 Z2275 107),Z3399⟩,⟨⟨(R u43 Z531 43),Z6090,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z7360 u16 16) u92 92),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,(R u113 Z2515 113),Z3765⟩,⟨⟨(R Z827 u78 78),(R Z6456 u92 92),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1979,(R (R Z7677 u64 64) u128 128),Z1979,Z1979⟩,Z2757,(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z5569 u23 23) u87 87),Z182,Z182⟩,⟨(R u20 Z1220 20),(R Z6842 u92 92),(R u20 Z1220 20),(R u20 Z1220 20)⟩,Z2178,(R u107 Z3033 107)⟩,⟨⟨(R Z378 u16 16),(R (R Z5837 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1424 20),(R Z7177 u16 16),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2317 109),Z3496⟩,⟨⟨(R Z590 u16 16),(R (R Z6168 u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1779 u97 97),(R (R Z7410 u64 64) u128 128),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨(R u20 Z990 20),(R Z6545 u92 92),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2018,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2018,Z2018⟩,Z2816,Z5026⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5614,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1281 93),(R (R Z6900 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u43 Z2224 43),(R Z3099 u128 128)⟩,⟨⟨Z396,Z5972,Z396,Z396⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z7291 u64 64) u128 128),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u45 (R u14 Z2338 14) 45),Z3617⟩,⟨⟨(R u109 Z659 109),(R Z6286 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,Z7475,Z1856,Z1856⟩,(R u20 Z2646 20),Z4748⟩,⟨⟨(R u20 Z1006 20),Z6656,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2052,(R (R Z7850 u64 64) u128 128),Z2052,Z2052⟩,Z2850,(R (R Z5231 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5424 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1104 30),Z6719,(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2077,(R u113 Z2930 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z5700 u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,Z6967,Z1343,Z1343⟩,(R u43 Z2247 43),(R Z3258 u128 128)⟩,⟨⟨Z501,Z6052,Z501,Z501⟩,⟨Z1608,(R Z7330 u16 16),Z1608,Z1608⟩,Z2479,Z3716⟩,⟨⟨Z809,Z6386,Z809,Z809⟩,⟨(R u109 Z1925 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2712 113),Z4873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,Z6789,Z1133,Z1133⟩,Z2095,(R Z2993 u126 126)⟩,⟨⟨Z353,Z5808,Z353,Z353⟩,⟨(R Z1408 u92 92),(R (R Z7021 u64 64) u128 128),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2299 45),Z3436⟩,⟨⟨(R u107 Z548 107),Z6102,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z7388 u16 16),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨Z926,Z6476,Z926,Z926⟩,⟨Z1986,(R (R Z7686 u64 64) u128 128),Z1986,Z1986⟩,Z2772,(R (R Z4974 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5577 u23 23) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1243,(R (R Z6862 u64 64) u128 128),Z1243,Z1243⟩,Z2200,(R u107 Z3042 107)⟩,⟨⟨Z382,(R (R Z5855 u62 62) u126 126),Z382,Z382⟩,⟨Z1429,Z7200,Z1429,Z1429⟩,(R u109 Z2322 109),Z3525⟩,⟨⟨Z602,Z6188,Z602,Z602⟩,⟨Z1784,Z7419,Z1784,Z1784⟩,(R u49 Z2591 49),Z3864⟩,⟨⟨(R u20 Z994 20),(R Z6556 u92 92),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2032,(R (R Z7807 u64 64) u128 128),Z2032,Z2032⟩,Z2827,(R (R Z5045 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u14 Z258 14),(R (R Z5623 u62 62) u126 126),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1287 93),(R Z6917 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u107 Z2228 107),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z406,(R Z5992 u92 92),Z406,Z406⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R Z7297 u16 16) u92 92),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R (R Z2381 u78 78) u126 126),Z3632⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z6298,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1863,(R (R Z7485 u64 64) u128 128),Z1863,Z1863⟩,Z2660,(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z1042,(R (R Z6672 u64 64) u128 128),Z1042,Z1042⟩,Z2056,Z2870,Z5244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5256 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2061,Z2882⟩,⟨⟨Z277,Z5647,Z277,Z277⟩,⟨(R u30 Z1312 30),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2234 107),(R u109 Z3143 109)⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R Z7310 u16 16) u92 92),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,(R u109 (R u107 Z2409 107) 109),Z3654⟩,⟨⟨(R Z747 u16 16),Z6320,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1880,(R Z7526 u92 92),Z1880,Z1880⟩,(R Z2676 u84 84),(R (R Z4823 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5517 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,Z6736,Z1111,Z1111⟩,Z2083,Z2960⟩,⟨⟨Z330,(R (R Z5781 u62 62) u126 126),Z330,Z330⟩,⟨(R Z1358 u94 94),Z6980,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2252 43),Z3324⟩,⟨⟨Z509,(R Z6064 u92 92),Z509,Z509⟩,⟨Z1625,(R Z7340 u16 16),Z1625,Z1625⟩,(R Z2486 u128 128),Z3758⟩,⟨⟨Z820,(R Z6412 u92 92),Z820,Z820⟩,⟨Z1955,(R (R Z7626 u64 64) u128 128),Z1955,Z1955⟩,(R u113 Z2720 113),(R (R Z4896 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126),Z159,Z159⟩,⟨(R Z1145 u94 94),Z6802,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2998 u126 126)⟩,⟨⟨Z363,Z5818,Z363,Z363⟩,⟨(R u20 Z1415 20),(R (R Z7033 u64 64) u128 128),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2310 45),Z3460⟩,⟨⟨(R u107 Z558 107),Z6124,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1768,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2549 113),Z3830⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z6489 u64 64) u128 128),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1992,(R (R (R Z7747 u64 64) u92 92) u128 128),Z1992,Z1992⟩,Z2783,Z4981⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5582 u23 23) u62 62) u87 87) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1251 u87 87),(R (R Z6880 u64 64) u128 128),(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2205,Z3067⟩,⟨⟨Z388,(R (R Z5869 u62 62) u126 126),Z388,Z388⟩,⟨(R u93 Z1503 93),(R (R Z7247 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u109 Z2327 109),Z3575⟩,⟨⟨(R Z614 u92 92),Z6226,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z7433 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨(R u20 Z999 20),(R (R Z6626 u64 64) u128 128),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2044,(R (R Z7829 u64 64) u128 128),Z2044,Z2044⟩,(R Z2838 u87 87),(R (R Z5054 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5296 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,(R (R Z6698 u64 64) u128 128),Z1096,Z1096⟩,Z2065,(R Z2890 u128 128)⟩,⟨⟨Z289,(R (R Z5652 u62 62) u126 126),Z289,Z289⟩,⟨(R u30 Z1319 30),Z6940,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2239 107),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u14 Z477 14),Z6032,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1582,(R Z7320 u16 16),Z1582,Z1582⟩,Z2435,Z3680⟩,⟨⟨Z758,Z6340,Z758,Z758⟩,⟨Z1886,(R (R Z7551 u64 64) u128 128),Z1886,Z1886⟩,(R Z2680 u84 84),Z4834⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5522 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1115 30),(R Z6775 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2088,Z2975⟩,⟨⟨Z341,Z5791,Z341,Z341⟩,⟨Z1383,(R Z6995 u92 92),Z1383,Z1383⟩,(R u107 Z2272 107),Z3392⟩,⟨⟨(R u43 Z522 43),Z6084,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨(R Z824 u78 78),(R (R Z6448 u64 64) u128 128),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1965,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1965,Z1965⟩,Z2734,(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),Z174,Z174⟩,⟨(R u20 Z1214 20),(R Z6819 u92 92),(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2175,(R u43 Z3018 43)⟩,⟨⟨Z372,(R (R Z5830 u62 62) u126 126),Z372,Z372⟩,⟨(R u20 Z1421 20),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2314 109),Z3465⟩,⟨⟨(R Z586 u16 16),Z6154,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1775,(R Z7401 u92 92),Z1775,Z1775⟩,(R u113 Z2553 113),Z3854⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R (R Z6530 u64 64) u128 128),(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z1999,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1999,Z1999⟩,Z2787,(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5593,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1276 u17 17) u29 29),Z6889,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,(R u43 Z2221 43),Z3076⟩,⟨⟨Z393,Z5956,Z393,Z393⟩,⟨(R u93 Z1507 93),(R (R Z7277 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u45 (R u14 Z2333 14) 45),Z3614⟩,⟨⟨Z618,(R Z6266 u16 16),Z618,Z618⟩,⟨Z1847,(R Z7451 u92 92),Z1847,Z1847⟩,Z2626,(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R u20 Z1003 20),Z6638,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2049,Z7843,Z2049,Z2049⟩,Z2843,(R (R Z5225 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5310 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1100 30),(R Z6715 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2069,(R u49 Z2902 49)⟩,⟨⟨Z296,(R (R Z5685 u62 62) u126 126),Z296,Z296⟩,⟨(R u30 Z1326 30),Z6959,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u43 Z2244 43),(R Z3235 u64 64)⟩,⟨⟨Z495,Z6042,Z495,Z495⟩,⟨(R u93 Z1602 93),(R Z7326 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R (R Z2459 u16 16) u64 64),Z3691⟩,⟨⟨Z775,(R Z6364 u92 92),Z775,Z775⟩,⟨(R u45 Z1892 45),Z7574,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2693 49),(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z6780,Z1127,Z1127⟩,Z2092,Z2987⟩,⟨⟨(R Z350 u87 87),Z5798,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1399,Z7012,Z1399,Z1399⟩,(R u107 Z2276 107),Z3432⟩,⟨⟨(R u107 Z542 107),Z6094,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3771⟩,⟨⟨(R Z829 u78 78),Z6464,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1982,(R (R Z7681 u64 64) u128 128),Z1982,Z1982⟩,(R Z2759 u62 62),(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),Z185,Z185⟩,⟨Z1221,(R Z6843 u92 92),Z1221,Z1221⟩,Z2195,(R u107 Z3035 107)⟩,⟨⟨(R Z379 u16 16),Z5843,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1426,(R (R Z7178 u16 16) u92 92),Z1426,Z1426⟩,(R u109 Z2319 109),Z3517⟩,⟨⟨(R Z591 u16 16),(R Z6170 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1780 u97 97),Z7411,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R u20 Z991 20),(R Z6548 u92 92),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2020,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2020,Z2020⟩,Z2818,(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5615 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,Z6905,Z1283,Z1283⟩,(R u43 Z2225 43),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z398,Z5982,Z398,Z398⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z7293 u16 16),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u109 Z2356 109),Z3618⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1858,(R (R Z7478 u64 64) u128 128),Z1858,Z1858⟩,(R u20 Z2647 20),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R u20 Z1007 20),Z6658,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2053,(R (R Z7851 u64 64) u128 128),Z2053,Z2053⟩,Z2853,(R (R Z5232 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z6721 u92 92),Z1105,Z1105⟩,Z2078,(R u113 Z2937 113)⟩,⟨⟨Z300,(R (R Z5705 u62 62) u126 126),Z300,Z300⟩,⟨Z1353,(R (R Z6970 u64 64) u128 128),Z1353,Z1353⟩,(R u43 Z2248 43),(R Z3260 u128 128)⟩,⟨⟨Z505,Z6054,Z505,Z505⟩,⟨(R u93 Z1610 93),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R Z2482 u128 128),Z3719⟩,⟨⟨Z810,Z6392,Z810,Z810⟩,⟨(R u109 Z1930 109),Z7608,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2713 113),(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5550 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z6792 u64 64) u128 128),Z1134,Z1134⟩,Z2098,(R Z2994 u126 126)⟩,⟨⟨Z354,(R (R Z5809 u62 62) u126 126),Z354,Z354⟩,⟨(R Z1409 u92 92),(R (R Z7026 u64 64) u128 128),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2300 45),Z3437⟩,⟨⟨(R u107 Z551 107),Z6110,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z7389 u16 16),Z1731,Z1731⟩,(R u49 Z2527 49),Z3817⟩,⟨⟨Z927,Z6478,Z927,Z927⟩,⟨Z1988,(R (R Z7687 u64 64) u128 128),Z1988,Z1988⟩,Z2773,(R (R Z4975 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5578 u23 23) u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1247,(R (R Z6868 u64 64) u128 128),Z1247,Z1247⟩,Z2201,(R u107 Z3044 107)⟩,⟨⟨Z384,(R (R Z5860 u62 62) u126 126),Z384,Z384⟩,⟨(R u20 Z1430 20),(R (R Z7201 u64 64) u128 128),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2323 109),Z3553⟩,⟨⟨Z604,(R Z6194 u92 92),Z604,Z604⟩,⟨(R u43 Z1789 43),(R (R Z7422 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z3866⟩,⟨⟨(R u20 Z995 20),(R Z6560 u92 92),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2034,(R (R Z7814 u64 64) u128 128),Z2034,Z2034⟩,Z2830,Z5048⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z5630 u62 62) u126 126),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R Z6918 u16 16),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2229 107),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u1 Z423 1),Z6002,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1518 93),(R Z7302 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3635⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z6300,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1869,(R (R Z7488 u64 64) u128 128),Z1869,Z1869⟩,Z2665,(R (R Z4816 u23 23) u87 87)⟩,⟨⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z6674,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,Z2057,Z2872,(R (R Z5245 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5275 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2062,Z2885⟩,⟨⟨Z283,(R (R Z5648 u62 62) u126 126),Z283,Z283⟩,⟨(R u30 Z1313 30),Z6932,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2236 107),(R u109 Z3145 109)⟩,⟨⟨(R u14 Z460 14),Z6020,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1572,(R Z7315 u16 16),Z1572,Z1572⟩,(R u109 (R u107 Z2419 107) 109),Z3656⟩,⟨⟨(R Z748 u16 16),Z6332,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1882,(R Z7527 u92 92),Z1882,Z1882⟩,(R Z2677 u84 84),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5518 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1112 30),(R (R Z6763 u64 64) u128 128),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2084,Z2962⟩,⟨⟨Z331,(R (R Z5786 u62 62) u126 126),Z331,Z331⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z6981 u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u107 Z2269 107),Z3325⟩,⟨⟨(R Z510 u78 78),Z6074,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1626 30),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3759⟩,⟨⟨Z821,Z6434,Z821,Z821⟩,⟨Z1956,(R (R Z7629 u64 64) u128 128),Z1956,Z1956⟩,(R u113 Z2725 113),(R (R Z4899 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5560 u23 23) u87 87),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1146 u94 94),(R (R Z6805 u64 64) u128 128),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 (R u107 Z2140 107) 109),Z2999⟩,⟨⟨Z365,Z5819,Z365,Z365⟩,⟨(R u20 Z1418 20),(R (R Z7036 u64 64) u128 128),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2311 45),Z3462⟩,⟨⟨Z559,(R Z6132 u92 92),Z559,Z559⟩,⟨Z1770,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2550 113),Z3842⟩,⟨⟨(R Z934 u81 81),(R (R Z6490 u64 64) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1993,(R Z7748 u92 92),Z1993,Z1993⟩,(R Z2784 u126 126),Z4988⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z6883 u64 64) u128 128),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,Z2206,(R Z3073 u64 64)⟩,⟨⟨Z390,(R (R Z5871 u62 62) u126 126),Z390,Z390⟩,⟨(R u93 Z1504 93),(R Z7253 u92 92),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u109 Z2328 109),Z3578⟩,⟨⟨(R Z615 u92 92),(R (R Z6230 u64 64) u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z7443 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2614 113),Z3884⟩,⟨⟨(R u20 Z1000 20),(R (R Z6628 u64 64) u128 128),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2046,Z7833,Z2046,Z2046⟩,(R Z2839 u87 87),(R (R Z5056 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5301 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1097 30),(R (R Z6708 u64 64) u128 128),(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z2066,(R Z2891 u128 128)⟩,⟨⟨Z292,(R (R Z5670 u62 62) u126 126),Z292,Z292⟩,⟨(R u30 Z1320 30),Z6942,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u107 Z2240 107),Z3211⟩,⟨⟨(R u14 Z478 14),Z6034,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1591,(R Z7321 u16 16),Z1591,Z1591⟩,(R Z2456 u64 64),Z3683⟩,⟨⟨Z772,(R (R Z6346 u64 64) u128 128),Z772,Z772⟩,⟨Z1887,(R (R Z7560 u64 64) u128 128),Z1887,Z1887⟩,(R u49 Z2682 49),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R Z5527 u23 23) u87 87),Z87,Z87⟩,⟨Z1122,(R Z6776 u16 16),Z1122,Z1122⟩,Z2089,Z2976⟩,⟨⟨Z344,Z5792,Z344,Z344⟩,⟨Z1384,(R Z6997 u92 92),Z1384,Z1384⟩,(R u107 Z2273 107),Z3394⟩,⟨⟨(R u43 Z525 43),Z6086,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1659,(R (R Z7357 u16 16) u92 92),Z1659,Z1659⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R Z825 u78 78),Z6452,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1973,Z7669,Z1973,Z1973⟩,Z2750,Z4925⟩⟩,⟨⟨⟨Z176,(R (R Z5565 u23 23) u87 87),Z176,Z176⟩,⟨(R u20 Z1218 20),Z6824,(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2176,(R u107 Z3028 107)⟩,⟨⟨(R Z374 u16 16),(R (R Z5833 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1422 20),(R (R Z7162 u64 64) u128 128),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u109 Z2315 109),Z3467⟩,⟨⟨(R Z587 u16 16),Z6160,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1777,Z7406,Z1777,Z1777⟩,(R u113 Z2554 113),Z3858⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R Z6540 u92 92),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z2006,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2006,Z2006⟩,Z2795,Z5018⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u17 17),(R Z6891 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u43 Z2222 43),(R Z3077 u64 64)⟩,⟨⟨Z394,Z5960,Z394,Z394⟩,⟨(R u93 Z1509 93),(R (R Z7282 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u45 Z2334 45),Z3615⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6276 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1850,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1850,Z1850⟩,Z2628,Z4739⟩,⟨⟨(R u20 Z1004 20),Z6646,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2050,(R (R Z7845 u64 64) u128 128),Z2050,Z2050⟩,Z2844,(R (R Z5227 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5312 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z6716,Z1102,Z1102⟩,Z2072,(R u113 Z2924 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z5696 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,Z6963,Z1341,Z1341⟩,(R u43 Z2245 43),(R Z3236 u64 64)⟩,⟨⟨Z499,Z6044,Z499,Z499⟩,⟨Z1604,(R Z7327 u16 16),Z1604,Z1604⟩,(R (R Z2460 u16 16) u64 64),Z3707⟩,⟨⟨Z776,Z6372,Z776,Z776⟩,⟨(R u109 Z1918 109),(R (R Z7577 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2694 49),(R (R Z4866 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5531 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z6783 u92 92),Z1128,Z1128⟩,Z2093,Z2988⟩,⟨⟨(R Z351 u87 87),(R (R Z5800 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1404,(R (R Z7015 u64 64) u128 128),Z1404,Z1404⟩,(R u107 Z2277 107),Z3433⟩,⟨⟨(R u107 Z545 107),(R (R Z6098 u64 64) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2522,Z3773⟩,⟨⟨Z883,Z6466,Z883,Z883⟩,⟨Z1984,Z7683,Z1984,Z1984⟩,Z2763,(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5571 u23 23) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1241,(R Z6844 u92 92),Z1241,Z1241⟩,Z2197,(R u107 Z3037 107)⟩,⟨⟨Z380,(R (R Z5848 u62 62) u126 126),Z380,Z380⟩,⟨(R u20 Z1427 20),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2320 109),Z3521⟩,⟨⟨Z592,Z6178,Z592,Z592⟩,⟨(R Z1781 u97 97),(R Z7413 u92 92),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2558 113),Z3862⟩,⟨⟨(R u20 Z992 20),(R Z6552 u92 92),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2021,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2021,Z2021⟩,Z2819,(R (R Z5034 u62 62) u126 126)⟩⟩,⟨⟨⟨Z244,Z5621,Z244,Z244⟩,⟨Z1284,Z6913,Z1284,Z1284⟩,(R u107 Z2226 107),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z399,Z5984,Z399,Z399⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z7294 u16 16),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u109 Z2357 109),Z3619⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1859,Z7480,Z1859,Z1859⟩,(R u20 Z2648 20),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨(R u20 Z1008 20),Z6666,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2054,(R Z2865 u64 64),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5509 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1106 30),Z6726,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2079,Z2942⟩,⟨⟨Z302,(R (R Z5707 u62 62) u126 126),Z302,Z302⟩,⟨(R (R Z1354 u92 92) u94 94),Z6975,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u43 Z2249 43),(R Z3261 u128 128)⟩,⟨⟨(R Z506 u78 78),Z6056,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1611 93),(R (R Z7333 u16 16) u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2483,Z3733⟩,⟨⟨Z811,(R (R Z6398 u64 64) u128 128),Z811,Z811⟩,⟨(R u109 Z1931 109),(R (R Z7617 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113),Z4880⟩⟩,⟨⟨⟨Z139,(R (R Z5551 u23 23) u87 87),Z139,Z139⟩,⟨Z1140,Z6794,Z1140,Z1140⟩,Z2099,(R Z2995 u126 126)⟩,⟨⟨Z357,(R (R Z5812 u62 62) u126 126),Z357,Z357⟩,⟨(R Z1410 u92 92),(R (R Z7030 u64 64) u128 128),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2301 45),Z3439⟩,⟨⟨(R u107 Z554 107),Z6112,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6480,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1989,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1989,Z1989⟩,Z2776,(R (R Z4976 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z6873 u64 64) u128 128),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,Z2202,(R u107 Z3045 107)⟩,⟨⟨Z385,Z5863,Z385,Z385⟩,⟨(R u20 Z1431 20),(R (R Z7226 u64 64) u128 128),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u109 Z2324 109),Z3557⟩,⟨⟨Z609,Z6210,Z609,Z609⟩,⟨(R u107 Z1815 107),(R Z7424 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨(R u20 Z996 20),(R Z6562 u92 92),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2038,(R (R Z7816 u64 64) u128 128),Z2038,Z2038⟩,(R Z2835 u87 87),(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z5636 u62 62) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1304 u81 81),(R Z6919 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u107 Z2230 107),Z3105⟩,⟨⟨(R u65 Z437 65),Z6008,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u14 Z1531 14) 30),(R Z7303 u16 16),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3637⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6302,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1875,(R Z7502 u92 92),Z1875,Z1875⟩,Z2666,(R (R Z4817 u23 23) u87 87)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),Z6676,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2058,Z2873,Z5249⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19543 ok19543)
