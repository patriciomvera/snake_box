import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s15054 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13422362682) (lf 155655) (lf 155655)) (node (lf 7852171315) (lf 8707601871202370748430) (lf 7852171315) (lf 7852171315)) (lf 1876069) (lf 3391829)) (node (node (lf 11476787339) (lf 950350790235832332) (lf 11476787339) (lf 11476787339)) (node (lf 69823350956063) (lf 1044926379994841126) (lf 69823350956063) (lf 69823350956063)) (lf 7584194637) (lf 136349106503696)) (node (node (lf 10671562903) (lf 1071972721200316458) (lf 10671562903) (lf 10671562903)) (lf 5302231115) (lf 112434676557187076642734132) (lf 1144027563506122780)) (node (node (lf 126456052375714) (lf 7674611221371986198536) (lf 126456052375714) (lf 126456052375714)) (lf 103367511432038938879508502) (lf 141304358887615) (lf 100059450884136))) (node (node (node (lf 872488965) (lf 9372026958916594040896) (lf 872488965) (lf 872488965)) (node (lf 134152566751380) (lf 936830091722686484) (lf 134152566751380) (lf 134152566751380)) (lf 16443547845) (lf 3482023)) (node (node (lf 43432789811215) (lf 1153037512479866892) (lf 43432789811215) (lf 43432789811215)) (node (lf 139650796011678) (lf 8560145027595900534826) (lf 139650796011678) (lf 139650796011678)) (lf 62129856929839) (lf 10200924184)) (node (node (lf 972861642219094152) (lf 950373883738456132) (lf 972861642219094152) (lf 972861642219094152)) (lf 8707854109071898132620) (lf 8523800631) (lf 1116979577059868702)) (node (node (lf 11476942986) (lf 8781587002582412951560) (lf 11476942986) (lf 11476942986)) (lf 8120901717) (lf 141304358904001) (lf 16107044904))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (node (lf 1107986125593821334) (lf 7010528450110397169700) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 66528037642313) (lf 3539327)) (node (node (lf 44531361898505) (lf 950367283447365652) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681115943859833552900) (lf 1098982770468175928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129856946257) (lf 3087335452)) (node (node (lf 999886538786652302) (lf 6051162634893771505672) (lf 999886538786652302) (lf 999886538786652302)) (lf 62127843434569) (lf 9445854497302812360920) (lf 9371765731446508404766)) (node (node (lf 61026049810471) (lf 7674584201973245181964) (lf 61026049810471) (lf 61026049810471)) (lf 2056415) (lf 3244301) (lf 139646432919598))) (node (node (node (lf 110511187370119) (lf 116007603994632) (lf 110511187370119) (lf 110511187370119)) (node (lf 532539) (lf 1153011673150717988) (lf 532539) (lf 532539)) (lf 1117024664621449416) (lf 9663905808)) (node (node (lf 83418980840616371656237060) (lf 950352991003951142) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 13893165191) (lf 16175177961) (lf 1116991671687872540)) (node (node (lf 1400995) (lf 6272631650169745866760) (lf 1400995) (lf 1400995)) (lf 1080978823360118928) (lf 141304224768237) (lf 131951999451166)) (node (node (lf 92487031319406406334308386) (lf 855760899175546892) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1827023) (lf 3162419) (lf 8855337974269622157364)))) (node (node (node (node (lf 1204357) (lf 16643981370) (lf 1204357) (lf 1204357)) (node (lf 7852204085) (lf 8781415869095107444750) (lf 7852204085) (lf 7852204085)) (lf 7852630117) (lf 3162467)) (node (node (lf 1946296333) (lf 122604942196748) (lf 1946296333) (lf 1946296333)) (node (lf 34638576082975) (lf 1153012772662345766) (lf 34638576082975) (lf 34638576082975)) (lf 132507057873101) (lf 900803493189877784)) (node (node (lf 12282159251) (lf 1153044111562899498) (lf 12282159251) (lf 12282159251)) (lf 59928820162629) (lf 139104933028069) (lf 16912449564)) (node (node (lf 22542605918217) (lf 936823494652919816) (lf 22542605918217) (lf 22542605918217)) (lf 2023641) (lf 2105473) (lf 139646432919592))) (node (node (node (lf 2483134469) (lf 9298077857433082495048) (lf 2483134469) (lf 2483134469)) (node (lf 34638441930791) (lf 9445777882225291624468) (lf 34638441930791) (lf 34638441930791)) (lf 7449944167) (lf 3309941)) (node (node (lf 87420906365067) (lf 950352989393338382) (lf 87420906365067) (lf 87420906365067)) (node (lf 532537) (lf 8707908131370195288106) (lf 532537) (lf 532537)) (lf 61029808201775) (lf 105563317338136)) (node (node (lf 10671579283) (lf 1044951125986181200) (lf 10671579283) (lf 10671579283)) (lf 100949364644900102929465414) (lf 16712130743) (lf 864777994169073694)) (node (node (lf 128654337392778) (lf 9445777875628221857800) (lf 128654337392778) (lf 128654337392778)) (lf 16711885013) (lf 141303956250817) (lf 1144046255204073512))) (node (node (node (lf 2617319431) (lf 139654083887216) (lf 2617319431) (lf 2617319431)) (node (lf 31339772715033) (lf 8781415881189735350308) (lf 31339772715033) (lf 31339772715033)) (lf 108807751488355205487820840) (lf 1335354)) (node (node (lf 14026940559) (lf 116009483042852) (lf 14026940559) (lf 14026940559)) (node (lf 125908377247941) (lf 1071984262045827128) (lf 125908377247941) (lf 125908377247941)) (lf 70926084186217) (lf 113254932480028)) (node (node (lf 2080612377) (lf 7674476113383164837896) (lf 2080612377) (lf 2080612377)) (lf 44535388905489) (lf 1153058410315186392) (lf 1080950779504181278)) (node (node (lf 34637770711055) (lf 9445471633052583362572) (lf 34637770711055) (lf 34637770711055)) (lf 1728667) (lf 3490079) (lf 1116998268757737518))) (node (node (node (lf 900799099506311300) (lf 936823494854443016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1024059) (lf 8560172045895129923620) (lf 1024059) (lf 1024059)) (lf 16846266603) (lf 9664004112)) (node (node (lf 99516071190661) (lf 950357389318963242) (lf 99516071190661) (lf 99516071190661)) (lf 44535120437257) (lf 16175145169) (lf 1116992771199516700)) (node (node (lf 88255274414891845003001860) (lf 8560027915313891016712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1728707) (lf 139104664527069) (lf 9150666011339979096094)) (node (node (lf 133602945163411) (lf 8707718963693170966540) (lf 133602945163411) (lf 133602945163411)) (lf 106994141370981130044981282) (lf 3211577) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 9150485886046581620800) (lf 1204359) (lf 1204359)) (node (lf 7852171301) (lf 738671706507608084) (lf 7852171301) (lf 7852171301)) (lf 6778560549) (lf 3260777)) (node (node (lf 112709673787531) (lf 950373879980359692) (lf 112709673787531) (lf 112709673787531)) (node (lf 69823216672815) (lf 801734195918815274) (lf 69823216672815) (lf 69823216672815)) (lf 139104127590605) (lf 1134990677302804504)) (node (node (lf 1253401) (lf 127558314950712) (lf 1253401) (lf 1253401)) (lf 130305886871693) (lf 136905641205941) (lf 86864505929758)) (node (node (lf 57727112241161) (lf 1152996279987929096) (lf 57727112241161) (lf 57727112241161)) (lf 1728663) (lf 70927023808625) (lf 918844280247222312))) (node (node (node (lf 9463472261) (lf 113263388508236) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 7231871364596804927524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 3449251)) (node (node (lf 113810124955787) (lf 1004407180038225934) (lf 113810124955787) (lf 113810124955787)) (node (lf 565315) (lf 9445804915917683802154) (lf 565315) (lf 565315)) (lf 132507192058063) (lf 9298077831044803428376)) (node (node (lf 237589) (lf 1153037517043269712) (lf 237589) (lf 237589)) (lf 8191291231262545068174) (lf 16577781943) (lf 1134993975837835294)) (node (node (lf 352269) (lf 666609714423037964) (lf 352269) (lf 352269)) (lf 16711884953) (lf 3187075) (lf 864791188308672558))) (node (node (node (lf 11208351879) (lf 950336496316022792) (lf 11208351879) (lf 11208351879)) (node (lf 66524279021593) (lf 9002812838871671652388) (lf 66524279021593) (lf 66524279021593)) (lf 132506789404873) (lf 13691543628)) (node (node (lf 936828446616682632) (lf 950373881590972452) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8412634141899923931268) (lf 1153051255569743928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13577380161132323209296) (lf 139646432772124)) (node (node (lf 1946361873) (lf 6272532570977943535624) (lf 1946361873) (lf 1946361873)) (lf 114912858317001) (lf 16980599027) (lf 9371810767442782191646)) (node (node (lf 16174817425) (lf 6567806579146423091212) (lf 16174817425) (lf 16174817425)) (lf 9224371956932425629850) (lf 3309861) (lf 13825065006))) (node (node (node (lf 1138699) (lf 1044957718224109576) (lf 1138699) (lf 1138699)) (node (lf 8389042205) (lf 8781695104366632828964) (lf 8389042205) (lf 8389042205)) (lf 16040943787) (lf 9664053264)) (node (node (lf 810731505810817156) (lf 1004407181917274154) (lf 810731505810817156) (lf 810731505810817156)) (lf 128107668906181) (lf 8255348851) (lf 136347495383068)) (node (node (lf 1026919682161262724) (lf 7674593206973476683784) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 64327135043605) (lf 1153060609606910172) (lf 113254932529192)) (node (node (lf 1089971177395601554) (lf 8707908114877520871436) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1876131) (lf 3547567) (lf 7600923349557583544374)))) (node (node (node (node (lf 1597579) (lf 131954281152576) (lf 1597579) (lf 1597579)) (node (lf 134702322573461) (lf 9002776801278559600660) (lf 134702322573461) (lf 134702322573461)) (lf 15638241445) (lf 3285391)) (node (node (lf 112159649513604) (lf 1062965519932293132) (lf 112159649513604) (lf 112159649513604)) (node (lf 140200686117047) (lf 1044928579018096682) (lf 140200686117047) (lf 140200686117047)) (lf 1135037413930598604) (lf 918817891967893528)) (node (node (lf 3825410057) (lf 950367286265937982) (lf 3825410057) (lf 3825410057)) (lf 130306960629901) (lf 9150688575524852891828) (lf 900806791724859422)) (node (node (lf 57728185999369) (lf 7674728314962298044424) (lf 57728185999369) (lf 57728185999369)) (lf 2023623) (lf 141304359002361) (lf 1080976068271767592))) (node (node (node (lf 10000375941) (lf 9150666036628746534988) (lf 10000375941) (lf 10000375941)) (node (lf 135802505322663) (lf 8781397866791225835556) (lf 135802505322663) (lf 135802505322663)) (lf 16040911015) (lf 3359103)) (node (node (lf 927828394321764486) (lf 1071979316391034894) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1613893) (lf 1098976173398360114) (lf 1613893) (lf 1613893)) (lf 1144046262788341966) (lf 136349643374616)) (node (node (lf 4228112399) (lf 1153051261945249900) (lf 4228112399) (lf 4228112399)) (lf 1712209) (lf 66528306077753) (lf 9150395795362336374814)) (node (node (lf 892965) (lf 6272631652368769122316) (lf 892965) (lf 892965)) (lf 1810635) (lf 3350935) (lf 113254932627502))) (node (node (node (lf 1122313) (lf 1004392885984198664) (lf 1122313) (lf 1122313)) (node (lf 94300641436780481642561560) (lf 1044925280483213348) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1117024664621465828) (lf 684626310076760080)) (node (node (lf 12013756563) (lf 1071972720797663268) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 9445795923012080205892) (lf 13893181639) (lf 13893181639)) (lf 16175194349) (lf 376860)) (node (node (lf 352291) (lf 6272559592575707807752) (lf 352291) (lf 352291)) (lf 114912858284177) (lf 2072701) (lf 112160789856286)) (node (node (lf 16107700368) (lf 8560054939110678544396) (lf 16107700368) (lf 16107700368)) (lf 16980353229) (lf 3424553) (lf 16912449582))) (node (node (node (lf 10403029131) (lf 1004380791624548364) (lf 10403029131) (lf 10403029131)) (node (lf 35738356244511) (lf 9445795905419894161444) (lf 35738356244511) (lf 35738356244511)) (lf 1941613) (lf 109960827043856)) (node (node (lf 954862087250813060) (lf 1044951123436044330) (lf 954862087250813060) (lf 954862087250813060)) (lf 8560226109437932765320) (lf 2007157) (lf 1080973869248479260)) (node (node (lf 88859811084653856798556166) (lf 9445480638052814864392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9003002018649834406084) (lf 115457138711704186634747998) (lf 900818886352863272)) (node (node (lf 31339638579221) (lf 6125057700878335901710) (lf 31339638579221) (lf 31339638579221)) (lf 1892515) (lf 3359055) (lf 139650191573046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13825065018) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 8781388847497343172622) (lf 64324987412501) (lf 64324987412501)) (lf 7852597349) (lf 3424599)) (node (node (lf 11476885643) (lf 950352989259120652) (lf 11476885643) (lf 11476885643)) (node (lf 34638576148527) (lf 1062940778772758566) (lf 34638576148527) (lf 34638576148527)) (lf 8389501005) (lf 138548129792016)) (node (node (lf 10268893319) (lf 1071979318270083114) (lf 10268893319) (lf 10268893319)) (lf 13893214411) (lf 139104933028083) (lf 14227767324)) (node (node (lf 126455045701766) (lf 8560054936911655288840) (lf 126455045701766) (lf 126455045701766)) (lf 1777875) (lf 9445881521099734106334) (lf 12214255656))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 134152566636692) (lf 1062930883168108564) (lf 134152566636692) (lf 134152566636692)) (lf 16443547813) (lf 3178869)) (node (node (lf 43433863553039) (lf 1153044109549633548) (lf 43433863553039) (lf 43433863553039)) (node (lf 1581121) (lf 8707718980185845383210) (lf 1581121) (lf 1581121)) (lf 69826572574799) (lf 98966247473176)) (node (node (lf 118757524684936) (lf 1044951125180874820) (lf 118757524684936) (lf 118757524684936)) (lf 8707854107422429315212) (lf 16712130803) (lf 1144001175226744862)) (node (node (lf 15704875170) (lf 9002947931467330224136) (lf 15704875170) (lf 15704875170)) (lf 5973385241) (lf 141304224751857) (lf 16643981352))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220062870) (lf 7674611236765148987428) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66528037642281) (lf 1597468)) (node (node (lf 5435957263) (lf 950373880517230612) (lf 5435957263) (lf 5435957263)) (node (lf 117111747322053) (lf 1044942872669356088) (lf 117111747322053) (lf 117111747322053)) (lf 70926084202601) (lf 98959536488476)) (node (node (lf 999903581552459926) (lf 6124949611188743929864) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535523123217) (lf 1153058410315284712) (lf 864777994169171998)) (node (node (lf 34637770743823) (lf 8560027917512914272268) (lf 34637770743823) (lf 34637770743823)) (lf 1826971) (lf 3293455) (lf 927847081589604398))) (node (node (node (lf 84122371432581) (lf 122604673761288) (lf 84122371432581) (lf 84122371432581)) (node (lf 483381) (lf 8560145024297365651492) (lf 483381) (lf 483381)) (lf 1925227) (lf 711647909048991760)) (node (node (lf 99516071190675) (lf 1004396186532397094) (lf 99516071190675) (lf 99516071190675)) (lf 1646665) (lf 17248952557) (lf 100059450884124)) (node (node (lf 1466531) (lf 738665109437841416) (lf 1466531) (lf 1466531)) (lf 1080978823225868432) (lf 139105067245805) (lf 136350046027806)) (node (node (lf 92487031301390908245950482) (lf 1044912086343680012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 2089183) (lf 3326259) (lf 9150485879449511854132)))) (node (node (node (node (lf 1335429) (lf 16912449594) (lf 1335429) (lf 1335429)) (node (lf 31339638464533) (lf 1044913185855307790) (lf 31339638464533) (lf 31339638464533)) (lf 7315693637) (lf 3342691)) (node (node (lf 5167521805) (lf 950363984375562252) (lf 5167521805) (lf 5167521805)) (node (lf 69823216705583) (lf 8707908129171172032550) (lf 69823216705583) (lf 69823216705583)) (lf 139104127639757) (lf 918817891967795224)) (node (node (lf 10671546503) (lf 122608297689144) (lf 10671546503) (lf 10671546503)) (lf 44535388872717) (lf 139104933028053) (lf 17046683676)) (node (node (lf 57727112241189) (lf 1044909887320424456) (lf 57727112241189) (lf 57727112241189)) (lf 1777815) (lf 70927023841401) (lf 927847081589604392))) (node (node (node (lf 4630618117) (lf 113263120072776) (lf 4630618117) (lf 4630618117)) (node (lf 31339772698647) (lf 9003074038853966594068) (lf 31339772698647) (lf 31339772698647)) (lf 7047274535) (lf 3252619)) (node (node (lf 87420906365063) (lf 1004396184921784334) (lf 87420906365063) (lf 87420906365063)) (node (lf 8657575993) (lf 9003056036550084984874) (lf 8657575993) (lf 8657575993)) (lf 69826438094895) (lf 109961363914776)) (node (node (lf 10671579275) (lf 1062965524495695952) (lf 10671579275) (lf 10671579275)) (lf 100948774286038799349235726) (lf 16577880247) (lf 927828389891784734)) (node (node (lf 352293) (lf 6051171644292049518604) (lf 352293) (lf 352293)) (lf 14564368537) (lf 1157564759124410608) (lf 1135043453861691432))) (node (node (node (lf 2617368583) (lf 138555109113976) (lf 2617368583) (lf 2617368583)) (node (lf 66524279136297) (lf 9445498667844487168036) (lf 66524279136297) (lf 66524279136297)) (lf 108807456308923179341512744) (lf 1597498)) (node (node (lf 9731940489) (lf 122606552809508) (lf 9731940489) (lf 9731940489)) (node (lf 117111747289221) (lf 1099005860212703288) (lf 117111747289221) (lf 117111747289221)) (lf 62129722695761) (lf 327708)) (node (node (lf 2080612369) (lf 8559919828922833928200) (lf 2080612369) (lf 2080612369)) (lf 62127843418129) (lf 1153058410180968664) (lf 1144001175226892318)) (node (node (lf 61026049777679) (lf 6272640659568023879692) (lf 61026049777679) (lf 61026049777679)) (lf 2056395) (lf 3178789) (lf 1144019866924613678))) (node (node (node (lf 900803497552822404) (lf 950373879711924232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8389091357) (lf 8560226089090658467876) (lf 8389091357) (lf 8389091357)) (lf 15906726091) (lf 1143993478645350416)) (node (node (lf 117108257235077) (lf 116009885696042) (lf 117108257235077) (lf 117108257235077)) (lf 57730333745221) (lf 17248952529) (lf 1144014369366392860)) (node (node (lf 98967120789636) (lf 8707601867903835865096) (lf 98967120789636) (lf 98967120789636)) (lf 1990867) (lf 9445872513900345131228) (lf 100059182383144)) (node (node (lf 819754100241744018) (lf 9445615748240659480588) (lf 819754100241744018) (lf 819754100241744018)) (lf 1892581) (lf 3277113) (lf 9150666023434607001652)))) (node (node (node (node (lf 1597575) (lf 112163071557696) (lf 1597575) (lf 1597575)) (node (lf 7852171285) (lf 9002749779680795328532) (lf 7852171285) (lf 7852171285)) (lf 15906709733) (lf 3342697)) (node (node (lf 112709673787525) (lf 1004417075508805644) (lf 112709673787525) (lf 112709673787525)) (node (lf 69823216672799) (lf 8560090984400371990570) (lf 69823216672799) (lf 69823216672799)) (lf 1135039063399416036) (lf 86871619387416)) (node (node (lf 1677893641) (lf 129757338239032) (lf 1677893641) (lf 1677893641)) (lf 130306155323589) (lf 139104664330421) (lf 810734797835272222)) (node (node (lf 31338833158153) (lf 7674701293364533772296) (lf 31338833158153) (lf 31338833158153)) (lf 1827015) (lf 70927023808577) (lf 13422362664))) (node (node (node (lf 10000343173) (lf 131955086458956) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407757334) (lf 7674593222366639472676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257863) (lf 3187075)) (node (node (lf 711647915559436422) (lf 1004417075643023374) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1614019) (lf 1044932977064607794) (lf 1614019) (lf 1614019)) (lf 1144046262788374758) (lf 113259898847256)) (node (node (lf 237581) (lf 1153049062116687976) (lf 237581) (lf 237581)) (lf 8781650092566125297806) (lf 2039929) (lf 1144001175226794014)) (node (node (lf 892971) (lf 8559955859918876213260) (lf 892971) (lf 892971)) (lf 1007691) (lf 3219847) (lf 12214255662))) (node (node (node (lf 11208417415) (lf 1004379691844468744) (lf 11208417415) (lf 11208417415)) (node (lf 94298575369917379513745432) (lf 855774093315080228) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 136905372803301) (lf 13825761358)) (node (node (lf 3422724115) (lf 1044957720103157796) (lf 3422724115) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 8560226103384309628990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13577380161132188991568) (lf 100059182383132)) (node (node (lf 4362313753) (lf 7010402333927667777544) (lf 4362313753) (lf 4362313753)) (lf 132505178595533) (lf 16980599019) (lf 109961766567966)) (node (node (lf 1966272) (lf 765688906225369100) (lf 1966272) (lf 1966272)) (lf 6241820701) (lf 3326245) (lf 14227767342))) (node (node (node (lf 1006739467) (lf 1062965519663857672) (lf 1006739467) (lf 1006739467)) (node (lf 1024029) (lf 9003056033251550101540) (lf 1024029) (lf 1024029)) (lf 16846250155) (lf 98965710602256)) (node (node (lf 954846693886673028) (lf 950367284923760682) (lf 954846693886673028) (lf 954846693886673028)) (lf 128106595131529) (lf 7852679219) (lf 139646432919580)) (node (node (lf 1026919682161262724) (lf 8560036922513145774088) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 102762974726248130400632852) (lf 1139548161054703836) (lf 376872)) (node (node (lf 1482805) (lf 9445777877827245113356) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 3178821) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 134702322458773) (lf 801722101290909716) (lf 134702322458773) (lf 134702322458773)) (lf 16443613413) (lf 3309935)) (node (node (lf 112159850864772) (lf 1062972117002059788) (lf 112159850864772) (lf 112159850864772)) (node (lf 140200686117023) (lf 1062942977796014122) (lf 140200686117023) (lf 140200686117023)) (lf 1135039063399366860) (lf 927825091356852248)) (node (node (lf 84122707067016) (lf 1062972120357503038) (lf 84122707067016) (lf 84122707067016)) (lf 8707854109071898132676) (lf 9298262528114529304756) (lf 927828389891735582)) (node (node (lf 10920940888539839889416) (lf 8781532959386884407304) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630359) (lf 141304359002353) (lf 1080977167783411752))) (node (node (node (lf 11074117765) (lf 131955220676686) (lf 11074117765) (lf 11074117765)) (node (lf 855784546461073558) (lf 9445480653445977653284) (lf 855784546461073558) (lf 855784546461073558)) (lf 16577781927) (lf 3383707)) (node (node (lf 927828394254614662) (lf 1153044109683851278) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 46734412161093) (lf 9445777898717966041138) (lf 46734412161093) (lf 46734412161093)) (lf 1144045712696983758) (lf 139648178307096)) (node (node (lf 86441664369572064459407374) (lf 1153055659186454644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 44535523156041) (lf 70926621024313) (lf 819741997492781086)) (node (node (lf 7315169293) (lf 6567779557548658819084) (lf 7315169293) (lf 7315169293)) (lf 2056413) (lf 3449251) (lf 475182))) (node (node (node (lf 79790579942186610048679940) (lf 950350789967396872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228341811) (lf 1062939679261130788) (lf 4228341811) (lf 4228341811)) (lf 1080992019110461640) (lf 7526956208386795044880)) (node (node (lf 7748434236364146507923) (lf 1071979317867429924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503794375) (lf 9445795929609149972560) (lf 15503794375) (lf 15503794375)) (lf 16175194345) (lf 139646432821276)) (node (node (lf 417827) (lf 7674512142180183867400) (lf 417827) (lf 417827)) (lf 132505178579145) (lf 8658067573) (lf 113260301500446)) (node (node (lf 32439284441139) (lf 8707628891700623392780) (lf 32439284441139) (lf 32439284441139)) (lf 778319) (lf 3195179) (lf 17046683694))) (node (node (node (lf 11476770955) (lf 950340894631034892) (lf 11476770955) (lf 11476770955)) (node (lf 69823350956091) (lf 8560054953404329705510) (lf 69823350956091) (lf 69823350956091)) (lf 7584194667) (lf 112159850332176)) (node (node (lf 3691192343) (lf 1044957720505810986) (lf 3691192343) (lf 3691192343)) (lf 8560262138234951729288) (lf 68727597867093) (lf 1117002666804314140)) (node (node (lf 88859811120682653817520134) (lf 765686707202113544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8117540287063797563540) (lf 115457138711704186634616894) (lf 12080021544)) (node (node (lf 64325255864371) (lf 6272631653468280750094) (lf 64325255864371) (lf 64325255864371)) (lf 1990891) (lf 3440975) (lf 927847081589604410))))) (node (node (node (node (node (lf 1106053) (lf 14227767354) (lf 1106053) (lf 1106053)) (node (lf 3825639461) (lf 8560054940210190172174) (lf 3825639461) (lf 3825639461)) (lf 7047258181) (lf 3318163)) (node (node (lf 13624500363) (lf 1004396184787566604) (lf 13624500363) (lf 13624500363)) (node (lf 34638576148511) (lf 1071947978161717286) (lf 34638576148511) (lf 34638576148511)) (lf 110016824881924623630630988) (lf 139647641436176)) (node (node (lf 12282175639) (lf 1098994318964588586) (lf 12282175639) (lf 12282175639)) (lf 13758980235) (lf 139104664576213) (lf 16107044892)) (node (node (lf 1035927981061849222) (lf 8781415865796572561416) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1827033) (lf 9445881521099733975230) (lf 1144014369366392872))) (node (node (node (lf 4630585349) (lf 8855355999663247949896) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1098959680723943444) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 3195253)) (node (node (lf 43433863667727) (lf 1004392886386851854) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362592313) (lf 8707800044979138199594) (lf 4362592313) (lf 4362592313)) (lf 69826572574767) (lf 100065759117336)) (node (node (lf 118757524668552) (lf 1062965523690389572) (lf 118757524668552) (lf 118757524668552)) (lf 8707854109071898083468) (lf 17114800375) (lf 819741997224280094)) (node (node (lf 128654337392778) (lf 9445669789237164769288) (lf 128654337392778) (lf 128654337392778)) (lf 8120901657) (lf 141304224751809) (lf 16912449576))) (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (node (lf 31339772813353) (lf 8560054952304818077732) (lf 31339772813353) (lf 31339772813353)) (lf 62129453998121) (lf 105557613084718)) (node (node (lf 9731956877) (lf 950352990869733412) (lf 9731956877) (lf 9731956877)) (node (lf 112713432342661) (lf 1071971067906097208) (lf 112713432342661) (lf 112713432342661)) (lf 62129856913489) (lf 3892641820)) (node (node (lf 999903581552459918) (lf 6272523563778688778248) (lf 999903581552459918) (lf 999903581552459918)) (lf 62127843434513) (lf 1153058410315284696) (lf 927828389891883038)) (node (node (lf 61027123585067) (lf 8707601870102859120652) (lf 61027123585067) (lf 61027123585067)) (lf 1728715) (lf 3195157) (lf 12885426222))) (node (node (node (lf 110511187435657) (lf 950363984107126792) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959857181) (lf 8707718976887310499876) (lf 3959857181) (lf 3959857181)) (lf 7449960491) (lf 86871082516496)) (node (node (lf 117108257235091) (lf 950373881725190182) (lf 117108257235091) (lf 117108257235091)) (lf 57729259987013) (lf 16175177937) (lf 918834384642424860)) (node (node (lf 1351717) (lf 7010501413119470108680) (lf 1351717) (lf 1351717)) (lf 696403) (lf 141304224719085) (lf 138549069316126)) (node (node (lf 100617462112403) (lf 1062926485121597452) (lf 100617462112403) (lf 100617462112403)) (lf 1826975) (lf 3506487) (lf 112162266251316)))) (node (node (node (node (lf 1597573) (lf 17046683706) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 9445804900524521013262) (lf 64325255864341) (lf 64325255864341)) (lf 7315693605) (lf 3178857)) (node (node (lf 5167620109) (lf 1004407179904008204) (lf 5167620109) (lf 5167620109)) (node (lf 69823216705567) (lf 9445777892120896274470) (lf 69823216705567) (lf 69823216705567)) (lf 139104396091621) (lf 10200776728)) (node (node (lf 12282224791) (lf 116011630624824) (lf 12282224791) (lf 12282224791)) (lf 59928820162573) (lf 139104933028021) (lf 1117024657037197340)) (node (node (lf 31338833174537) (lf 1062924286098341896) (lf 31338833174537) (lf 31338833174537)) (lf 1728711) (lf 70927023841393) (lf 12885426216))) (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 6272640672762163413028) (lf 65424767508519) (lf 65424767508519)) (lf 7449927719) (lf 3375481)) (node (node (lf 113809185431687) (lf 122605076414478) (lf 113809185431687) (lf 113809185431687)) (node (lf 17248559295) (lf 9445777894319919530026) (lf 17248559295) (lf 17248559295)) (lf 110620845065368920025317422) (lf 8855337958876459368472)) (node (node (lf 86871821664394) (lf 1062972121565462608) (lf 86871821664394) (lf 86871821664394)) (lf 113813078204559) (lf 17114783975) (lf 10603577374)) (node (node (lf 2885984269) (lf 8707502790911056789516) (lf 2885984269) (lf 2885984269)) (lf 16711885001) (lf 1157564758855909568) (lf 1144050653250650152))) (node (node (node (lf 9597689991) (lf 139654620758136) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136281) (lf 801730897383931940) (lf 66524279136281) (lf 66524279136281)) (lf 108807751456828358694338600) (lf 927847081589628992)) (node (node (lf 14026940557) (lf 1004407181514620964) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172896167502018) (lf 1153049056546455608) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 70926084186193) (lf 131948911853596)) (node (node (lf 4362330141) (lf 8707493781512778776584) (lf 4362330141) (lf 4362330141)) (lf 62127843385361) (lf 8523833403) (lf 7600923336363444011038)) (node (node (lf 61027123585039) (lf 747674507715854348) (lf 61027123585039) (lf 61027123585039)) (lf 1663131) (lf 3195173) (lf 13422362670))) (node (node (node (lf 900803498022609030) (lf 936823495659749384) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 532509) (lf 8707800041680603316260) (lf 532509) (lf 532509)) (lf 15906726059) (lf 79168729890832)) (node (node (lf 117110136316053) (lf 122606955462698) (lf 117110136316053) (lf 117110136316053)) (lf 57729259970569) (lf 9445818464107210014928) (lf 475164)) (node (node (lf 125356406513826) (lf 9445471630853560107016) (lf 125356406513826) (lf 125356406513826)) (lf 1728659) (lf 1153060609606975724) (lf 3892690984)) (node (node (lf 8929043885775664726162) (lf 8707800028486463782924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925349) (lf 3309881) (lf 12214288438)))) (node (node (node (node (lf 1204363) (lf 9150512907644345892928) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 6567806583544469602324) (lf 99517816152213) (lf 99517816152213)) (lf 16443580645) (lf 3195245)) (node (node (lf 79174300680324) (lf 1044951121422778380) (lf 79174300680324) (lf 79174300680324)) (node (lf 69823216607263) (lf 9002812842170206535722) (lf 69823216607263) (lf 69823216607263)) (lf 1080994218402152652) (lf 83565971046424)) (node (node (lf 3825410069) (lf 134155384815672) (lf 3825410069) (lf 3825410069)) (lf 130306155323533) (lf 9298276040563618513108) (lf 86865311236126)) (node (node (lf 57728185999397) (lf 8560145008904202862600) (lf 57728185999397) (lf 57728185999397)) (lf 2023647) (lf 70926889590897) (lf 1117002666804314152))) (node (node (node (lf 11074084997) (lf 138552156323916) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841255) (lf 8560036937906308562980) (lf 105015642841255) (lf 105015642841255)) (lf 15638257831) (lf 3219847)) (node (node (lf 927820697673220230) (lf 1044957718626762766) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1630403) (lf 1062947375842525234) (lf 1630403) (lf 1630403)) (lf 1080995317913796814) (lf 116558433779736)) (node (node (lf 1946329101) (lf 1071986468652433516) (lf 1946329101) (lf 1946329101)) (lf 8781650092566125265038) (lf 70926621122665) (lf 6715425577628246376478)) (node (node (lf 7315218445) (lf 9445399575458545303564) (lf 7315218445) (lf 7315218445)) (lf 1827037) (lf 3285391) (lf 1144014369366392878))) (node (node (node (lf 13356032135) (lf 1004380791356112904) (lf 13356032135) (lf 13356032135)) (node (lf 94300641436780481776877608) (lf 882795691481956388) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 132506789388489) (lf 14228414548)) (node (node (lf 10403094675) (lf 1062965521542905892) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172895966150788) (lf 8707908142365311565886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192107241) (lf 3892690972)) (node (node (lf 303139) (lf 7674485120582419595272) (lf 303139) (lf 303139)) (lf 114912858316945) (lf 17114816755) (lf 8855337962174994251806)) (node (node (lf 1966224) (lf 7010528436916257636364) (lf 1966224) (lf 1966224)) (lf 14832804045) (lf 3162407) (lf 16107044910))) (node (node (node (lf 2885804043) (lf 1071972718918615048) (lf 2885804043) (lf 2885804043)) (node (lf 1564735) (lf 9445777891021384646692) (lf 1564735) (lf 1564735)) (lf 15772246187) (lf 100065222246416)) (node (node (lf 954862087250813074) (lf 950373881993625642) (lf 954862087250813074) (lf 954862087250813074)) (lf 8560262142083443769540) (lf 16443662515) (lf 12885426204)) (node (node (lf 1368103) (lf 8707610875103090622472) (lf 1368103) (lf 1368103)) (lf 134704738771093) (lf 1153060609204256988) (lf 131948911902760)) (node (node (lf 3825639475) (lf 8781713105571002810380) (lf 3825639475) (lf 3825639475)) (lf 1990887) (lf 3227973) (lf 136351656640566)))) (node (node (node (node (lf 7158066364012550996100) (lf 138551351017536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517749035156) (lf 8707664924895688933396) (lf 99517749035156) (lf 99517749035156)) (lf 15906676933) (lf 3375473)) (node (node (lf 1171471) (lf 1071972719187050508) (lf 1171471) (lf 1171471)) (node (lf 140200551833759) (lf 1098971775351849002) (lf 140200551833759) (lf 140200551833759)) (lf 1957999) (lf 954846689523728408)) (node (node (lf 972861642219094152) (lf 1071972722542493758) (lf 972861642219094152) (lf 972861642219094152)) (lf 8117504253868195217548) (lf 8523817079) (lf 10603528222)) (node (node (lf 3959808043) (lf 8560226073697495678984) (lf 3959808043) (lf 3959808043)) (lf 2023575) (lf 141304359002305) (lf 1144027563506122792))) (node (node (node (lf 13221601413) (lf 136353267253326) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161190) (lf 6567806592340562624548) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15503777959) (lf 3441023)) (node (node (lf 1187857) (lf 950349691261059092) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 9003074055346641010738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974385) (lf 9298239960631389061144)) (node (node (lf 105014032031887) (lf 1153055659991761012) (lf 105014032031887) (lf 105014032031887)) (lf 62127843434573) (lf 113643749955258445950943320) (lf 100066161770526)) (node (node (lf 892941) (lf 738667308461096972) (lf 892941) (lf 892941)) (lf 1810587) (lf 3178761) (lf 131948912001070))) (node (node (node (lf 79791760605864921497911300) (lf 950352988990685192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228341803) (lf 1071946878650089508) (lf 4228341803) (lf 4228341803)) (lf 1117020816129425608) (lf 83572547584016)) (node (node (lf 1220629) (lf 1153037514090479652) (lf 1220629) (lf 1220629)) (node (lf 13490512007) (lf 9445795942803289505896) (lf 13490512007) (lf 13490512007)) (lf 17248952559) (lf 819754091852234780)) (node (node (lf 1351843) (lf 8707529810309797806088) (lf 1351843) (lf 1351843)) (lf 114912724066449) (lf 8658067565) (lf 9298086841542593069086)) (node (node (lf 63225878470707) (lf 8781415867995595816972) (lf 63225878470707) (lf 63225878470707)) (lf 1040479) (lf 3309867) (lf 1144052852273938478))) (node (node (node (lf 13624254603) (lf 950349690724188172) (lf 13624254603) (lf 13624254603)) (node (lf 35738356146207) (lf 8781415882289246978086) (lf 35738356146207) (lf 35738356146207)) (lf 68727060930637) (lf 113259361976336)) (node (node (lf 3691241495) (lf 1062965521945559082) (lf 3691241495) (lf 3691241495)) (lf 8560262142083443769480) (lf 112434676557187077582389300) (lf 13690830876)) (node (node (lf 127005875298439) (lf 7010528434717234380808) (lf 127005875298439) (lf 127005875298439)) (lf 9003002018649834406036) (lf 115457138711704186097745982) (lf 1080962874132037672)) (node (node (lf 3557187621) (lf 738668407972724750) (lf 3557187621) (lf 3557187621)) (lf 1925283) (lf 3178833) (lf 12885426234))))) (node (node (node (node (node (lf 1138821) (lf 16107044922) (lf 1138821) (lf 1138821)) (node (lf 3825639445) (lf 8707628892800135020558) (lf 3825639445) (lf 3825639445)) (lf 7047258149) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 116007872430092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 69823216705591) (lf 1098969576328593446) (lf 69823216705591) (lf 69823216705591)) (lf 139104396091627) (lf 83565568294936)) (node (node (lf 10671546515) (lf 1153037514493132842) (lf 10671546515) (lf 10671546515)) (lf 1679437) (lf 139104664576181) (lf 16643981340)) (node (node (lf 31338833174565) (lf 7674647250169005228040) (lf 31338833174565) (lf 31338833174565)) (lf 1777863) (lf 9408965512754617893054) (lf 475176))) (node (node (node (lf 1409392645) (lf 9150503904843137646664) (lf 1409392645) (lf 1409392645)) (node (lf 31339772796967) (lf 8781587009179482718228) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3277173)) (node (node (lf 81605370723237347941498886) (lf 1004393985898496014) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 532543) (lf 8781587021274110623786) (lf 532543) (lf 532543)) (lf 62129856700463) (lf 10201022488)) (node (node (lf 3959676955) (lf 1153037516237963332) (lf 3959676955) (lf 3959676955)) (lf 61028331806735) (lf 16712130791) (lf 86865311285278)) (node (node (lf 128654337392778) (lf 8707908112678497615880) (lf 128654337392778) (lf 128654337392778)) (lf 14564368585) (lf 141304224686273) (lf 17046683688))) (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (node (lf 31339772813337) (lf 8707628904894762926116) (lf 31339772813337) (lf 31339772813337)) (lf 66527500509225) (lf 12080930868)) (node (node (lf 9731956873) (lf 1004396186398179364) (lf 9731956873) (lf 9731956873)) (node (lf 125908377215173) (lf 1062977062656868408) (lf 125908377215173) (lf 125908377215173)) (lf 70926084202577) (lf 109955994943516)) (node (node (lf 999903581552427150) (lf 630578718380752904) (lf 999903581552427150) (lf 999903581552427150)) (lf 62127843418185) (lf 1121531563521933528) (lf 10603675678)) (node (node (lf 61026049810447) (lf 8781388846397831544844) (lf 61026049810447) (lf 61026049810447)) (lf 2056403) (lf 3293461) (lf 1080969471201902638))) (node (node (node (lf 684626317392527492) (lf 950367282642059272) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 483357) (lf 9002866882067200196644) (lf 483357) (lf 483357)) (lf 16040960235) (lf 9297870661063897497616)) (node (node (lf 117110136283283) (lf 1062972118746890278) (lf 117110136283283) (lf 117110136283283)) (lf 57729796874309) (lf 17248952553) (lf 12214255644)) (node (node (lf 3557105701) (lf 7674584199774221926408) (lf 3557105701) (lf 3557105701)) (lf 1745107) (lf 141304224653533) (lf 139648580960286)) (node (node (lf 133602945179827) (lf 8560145011103226118156) (lf 133602945179827) (lf 133602945179827)) (lf 942187) (lf 3522871) (lf 113261777895476)))) (node (node (node (node (lf 1138823) (lf 109964048269376) (lf 1138823) (lf 1138823)) (node (lf 3557072917) (lf 6567779561946705330196) (lf 3557072917) (lf 3557072917)) (lf 7852564549) (lf 3211625)) (node (node (lf 81000833945388945089052676) (lf 950367282910494732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307647519) (lf 9445804913718660546598) (lf 34638307647519) (lf 34638307647519)) (lf 139104396091597) (lf 1080947480969052184)) (node (node (lf 12282159239) (lf 116012436029496) (lf 12282159239) (lf 12282159239)) (lf 59928551661581) (lf 136905641205973) (lf 1144046255204073500)) (node (node (lf 57728185999399) (lf 1098953083654176776) (lf 57728185999399) (lf 57728185999399)) (lf 2023635) (lf 70927023841345) (lf 1144019866924613672))) (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (node (lf 34638307680295) (lf 747687701855387684) (lf 34638307680295) (lf 34638307680295)) (lf 16040927463) (lf 3408249)) (node (node (lf 113810124972175) (lf 950363984509779982) (lf 113810124972175) (lf 113810124972175)) (node (lf 17181450430) (lf 9445795908718429044778) (lf 17181450430) (lf 17181450430)) (lf 110621361574202983892762670) (lf 8855355973274968883224)) (node (node (lf 1946329101) (lf 1071972723750453328) (lf 1946329101) (lf 1946329101)) (lf 8781650092566125297862) (lf 17114783927) (lf 1080950779504082974)) (node (node (lf 7315218469) (lf 6124985642184786214924) (lf 7315218469) (lf 7315218469)) (lf 14564270233) (lf 3162371) (lf 100059450884142))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (node (lf 66524279119913) (lf 8781451909986754379812) (lf 66524279119913) (lf 66524279119913)) (lf 136905372803303) (lf 13423108168)) (node (node (lf 14026940553) (lf 950367284521107492) (lf 14026940553) (lf 14026940553)) (node (lf 7822338331541218279556) (lf 1099008059235991608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 70926084153425) (lf 136347495235612)) (node (node (lf 2080579601) (lf 6051171642093026263048) (lf 2080579601) (lf 2080579601)) (lf 101553901283135817486237712) (lf 17114833147) (lf 105563719991326)) (node (node (lf 11142328850567594852366) (lf 8560036924712169029644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 2056347) (lf 3260709) (lf 13690830894))) (node (node (node (lf 900803498022609028) (lf 1044951121154342920) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 434205) (lf 8707908128071660404772) (lf 434205) (lf 434205)) (lf 16846282987) (lf 927820693310390288)) (node (node (lf 117110136283269) (lf 950363986388828202) (lf 117110136283269) (lf 117110136283269)) (lf 57729796874249) (lf 1990771) (lf 131948912001052)) (node (node (lf 125355399856260) (lf 747672308692598792) (lf 125355399856260) (lf 125355399856260)) (lf 1744981) (lf 1153060609606975708) (lf 105557411610664)) (node (node (lf 1089970077883973778) (lf 9445669791436188024844) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990885) (lf 3350935) (lf 1144014369366425654)))) (node (node (node (node (lf 1335435) (lf 9371873836529263165504) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 765693304271880212) (lf 134702322573477) (lf 134702322573477)) (lf 15638241477) (lf 3162479)) (node (node (lf 112159850864778) (lf 1044957718492545036) (lf 112159850864778) (lf 112159850864778)) (node (lf 106115691372703) (lf 855777391849963562) (lf 106115691372703) (lf 106115691372703)) (lf 1135039063399416012) (lf 810731499300388888)) (node (node (lf 31337759285257) (lf 140751649374264) (lf 31337759285257) (lf 31337759285257)) (lf 130305886822541) (lf 9298276040563618513076) (lf 864777994169024542)) (node (node (lf 57727112224777) (lf 8781505937789120135176) (lf 57727112224777) (lf 57727112224777)) (lf 1826967) (lf 70926889590849) (lf 13690830888))) (node (node (node (lf 13221568645) (lf 139651667968076) (lf 13221568645) (lf 13221568645)) (node (lf 105015642742935) (lf 8707610890496253411364) (lf 105015642742935) (lf 105015642742935)) (lf 16040911047) (lf 3416479)) (node (node (lf 927828394321764490) (lf 1062972117136277518) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1663171) (lf 1071954575231483954) (lf 1663171) (lf 1663171)) (lf 1144046262788374734) (lf 131951596797976)) (node (node (lf 1302559) (lf 1099008066416705644) (lf 1302559) (lf 1302559)) (lf 8781650092016033906830) (lf 70926621122617) (lf 98966650126366)) (node (node (lf 303117) (lf 6125057699778824273932) (lf 303117) (lf 303117)) (lf 1810643) (lf 3318163) (lf 105557411708974))) (node (node (node (lf 7305658333200028598407) (lf 950349690455752712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 94300641436780481776877592) (lf 936838887815708708) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 136905372803273) (lf 16107462768)) (node (node (lf 12013707411) (lf 1062972118612672548) (lf 12013707411) (lf 12013707411)) (node (lf 5302198343) (lf 9445669822222513602628) (lf 5302198343) (lf 5302198343)) (lf 141303419363565) (lf 113254932529180)) (node (node (lf 319523) (lf 8781289765007005958152) (lf 319523) (lf 319523)) (lf 132505178595529) (lf 17114816747) (lf 9150485867354883948574)) (node (node (lf 16107700368) (lf 7674611223571009454092) (lf 16107700368) (lf 16107700368)) (lf 16980353237) (lf 3211559) (lf 16643981358))) (node (node (node (lf 9597722763) (lf 1153037512211431432) (lf 9597722763) (lf 9597722763)) (node (lf 35738356244527) (lf 8781713118765142343716) (lf 35738356244527) (lf 35738356244527)) (lf 9224444023324234301610) (lf 9664151568)) (node (node (lf 954862087049461892) (lf 1004417077522071594) (lf 954862087049461892) (lf 954862087049461892)) (lf 7969930299079227113608) (lf 9224480056519836713138) (lf 13422362652)) (node (node (lf 30239724216359) (lf 8781397851398063046664) (lf 30239724216359) (lf 30239724216359)) (lf 134704470204565) (lf 70927023726655) (lf 139646432821288)) (node (node (lf 31339638579237) (lf 9445795892225754628108) (lf 31339638579237) (lf 31339638579237)) (lf 1892547) (lf 3260741) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (node (lf 134152566751396) (lf 9002812830075578630164) (lf 134152566751396) (lf 134152566751396)) (lf 15906676901) (lf 3441009)) (node (node (lf 25840603766799) (lf 1071979316256817164) (lf 25840603766799) (lf 25840603766799)) (node (lf 139650863194270) (lf 1153014971685601322) (lf 139650863194270) (lf 139650863194270)) (lf 62129856929871) (lf 10200875032)) (node (node (lf 118757524684948) (lf 1071979319612260414) (lf 118757524684948) (lf 118757524684948)) (lf 8707800064226900869260) (lf 8121147447) (lf 1080950779504033822)) (node (node (lf 90068884532267569981440010) (lf 8707800026287440527368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9076798002143725928598) (lf 141304358969537) (lf 1117009263874179112))) (node (node (node (lf 11074183301) (lf 139651802185806) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220161174) (lf 765702100364902436) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9076870068535266164902) (lf 3473791)) (node (node (lf 44531361898509) (lf 950352989795991572) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681115941660810297348) (lf 1044939574134423608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856946281) (lf 10603446300)) (node (node (lf 105014031999119) (lf 5460866824533992112136) (lf 105014031999119) (lf 105014031999119)) (lf 44535523155985) (lf 113643749955258445145505848) (lf 9150404802561591132190)) (node (node (lf 25841409253391) (lf 7010501415318493364236) (lf 25841409253391) (lf 25841409253391)) (lf 1827019) (lf 3293449) (lf 138546787074094))) (node (node (node (lf 84122371432583) (lf 1004396184519131144) (lf 84122371432583) (lf 84122371432583)) (node (lf 3959840811) (lf 1098968476816965668) (lf 3959840811) (lf 3959840811)) (lf 1117024664621465800) (lf 711647907975233552)) (node (node (lf 83418980840614172431630340) (lf 1153044111160246308) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 15503843527) (lf 141303419347177) (lf 12080021532)) (node (node (lf 1368227) (lf 6125057697579801018376) (lf 1368227) (lf 1368227)) (lf 132505178579089) (lf 8389566573) (lf 116558836432926)) (node (node (lf 92484965266054652776169490) (lf 9445498654650347634700) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 778271) (lf 3457327) (lf 12080070708))) (node (node (node (lf 10403045515) (lf 1004392886252634124) (lf 10403045515) (lf 10403045515)) (node (lf 69823350956079) (lf 9445498668943998795814) (lf 69823350956079) (lf 69823350956079)) (lf 8389533805) (lf 131951059927056)) (node (node (lf 10268893331) (lf 1062972119015325738) (lf 10268893331) (lf 10268893331)) (lf 8560262142083443753096) (lf 112434528969722038816768052) (lf 13825064988)) (node (node (lf 100066766635142) (lf 7231889363602151653384) (lf 100066766635142) (lf 100066766635142)) (lf 9003002017000365523092) (lf 115457138711701987074490430) (lf 1116991671687872552)) (node (node (lf 3557187605) (lf 8560027918612425900046) (lf 3557187605) (lf 3557187605)) (lf 8929278100447367282850) (lf 3244369) (lf 1144019866924613690))))))
set_option maxRecDepth 524288 in
private def p15054 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c42f344fd8c7618e2278c3d9091e15c2277c42f0b0512fe082811e895f181c2e4449b87aa0b0c1bd405d80ba12162ea86330b7910f621e843b073d11f623884b288c70ff41f9804f0305113601c8098885700e45708094881f104c22c440988261252172c16305c9026e0e88097812e001c04d4403875a0e7a172c00105ca259a1f3c4e1082610d422c432b82c60caa0f8c16303e10e0621a817286df10bc259432b81ae08643b4431981020692180c09905d70c4418c83d085cb06dc0d581b9129226044cf82d580f606a2160c2dd00390afe06b81ef82c607ba15cc41508b50a96020837701ed095e0208aea84ab150c1c4854a845b0f642b7422b85660c5c16a41e38ada0eec2ba41d785660b520bdc42f08b105ae0ae803b02d505ce028818281c305fc0c0800f03ad037e0ae817281a70574021842502e100b61f485b90c15009e234846b07a1000e23384b2800305744c4840912b600040f9849a800300040ef898102ba037c204895b0846268c000847508320be40bd8989133a14e420083eb03be26040f18999005a0ac40ae818103060114028895500ea009c12e8993046a261c06984f3000613fc11585ae804f0894204895b0846268c000847508320be40bd8989133a14e420081e301c2264c11a802683bf05740ef41e382ba05644c081df83be05bc1f681a283bf0014003818303af0fcc0d240e1800205740708007001e05bc1f5818281c3102423a899901c2268c4c4815d03ae00ec0b78419083e26744cf853903be078a013c98709e6009c27f85e1045718cc31141e392b60dc42078989054a157c28086250b6617a4571825683bf0fac000815d12f9075e4a8898481c30574211816f000e00ec4a481bd0362267c0d48980804f034c0ef400181c226040eb894903c600044d1842302ba009a0f1c15d034a11b415f41d78002268c0e9c4230097057402540e18002268c211815d01bf06c44a4804b807605ba013c00702dd007e23681a2800325c4204895b1312057400082291326009c4ce841908ea05bc4cc801f00760dc44a4898509c214dc15681d2804f2624114899302ae10ac0c780270ab2157c2ad899f134a107c15684e30926118c233846d134226040e080df12aa01d402585d70b66176c134819e81bf075c06281b11291009e4c4818f085614e4201840912b6037c22682e302f6140431185b10baa262429c84030812256c0c7842b01be1134171817b0a0218a42db85c70c4e16d42fb8449045a08ac11484f9004e078c070899883c70acc021842505a10386204895b05c605ec4c4818f080621b443482b1057200b417582e505820e0430185bb0bf618f40708481133d038630b8609097a10ac201815710da107c24a846308ce11b41f489a113021c8427884c3009615ec25783010655009e204895b060e009c4cc82b1005a0b02013c9890452264c204895b10d60acc021842505a60f541be83a903c6267c18b8949004e04d457180e083c712f426484bf134a268415685810b5905ee1b7837113320acc021842505a5037e4c485390806078c4c3840912b6057430785b30c2a189428084fd06de0dc41f384ef13320acc021842505aa0c1c06f899f090a06f40d984bf129226044d0807b0971037e1128317129206c40f88981002a06a2000c9710812256c4c4847513320ac4207802d06e225fc4ce85390856063c4cb85010ab200042ea85b10be618341608449060e12f423e8497133d00064c4818f0856055c4ad817b0002095425e84490c1e16cc2e28ae301bd09564ad898903a60a8c12a8ae30bda037c2db85c6932f063c21586250b6617a4307825508920a8c25e81d292a325240ae895092ff057420c816f007625fc4c2c2bf129125fe20c815d02de00ec4a4800712a306a40d889808a6f103c1588989134a156c29b85010c4e16d42fb82c1037a06c4183899f130218ae2368494857f06f44cf41e382ae10244ad898901a613cc11381e30bc216c42f9862308ea2664158840f005a0dc427f82bf0a6614e429b82e3133a2694273845e8813057401f8409133e107c0b74409807e26240ae81bd1292255c0f982150436261c4d1855f02b613cc204816f07d60fb420c899d0a7213f431185b10baa1784315897112fa078412f8951130125f611281808c57056c0c782270c55255e01f895382ba05aa4a8c07b034918ae0bd800103c50c961c58242863f0c941dc831e8b8317042fac62b0be911d60ae8043084a05ba0d3c03b0129021623a8085034d1da627a81ee893707e41068987134605ce21184f503de00240b94497892e0fb424d404b82b2012c0df817881730f3418e40b7816e003c05c4757809210ac0bc4755810206a623681a88e331c643aa8957038626123aac1cd038a254238cc97d12a6071c4cb446188c21c643ab84430ea91c8639081c113420b9c4cd472193020b9c4bf446188c21c84220871e88c31114223876888bf11841f5845e83b313ac0ec433587c20cd2445c88b111a0e7a17fc12b003905ee215817a85f30bfc1c382f895d70acc1bb842105a92ba61d781208c6f0ebc09146018c6e180219ac2d906692b9e181831a897311c40d444b789720fcc25b41258762048a08dc1250716046a256c42908ca12b2572c48b09220ffa130c26d04c21bb2571c95b022a2622570c07900fa0f4256fc0d703d9) (q (ReplayFast.packedGroup 6 0xf841f184d9096d2bc606280b682f310b40bc429387c60f94149466d87c20f9439387b9014219b2577c0810971265636581490d3d1b0638886c102921a524b2c43902e517061d88548811f023c0ca81931329023e531819912c900ae01582bd0b82023a50dcaef1436083c5264aef83fe07f450845f78b4a17da1edc51d0b220f6a576c4f503d92bae19e8341104528f61d483d70a160b72258c4b105be0cba30cc3d90c310bce1798417006e0b4a2a0c413083615022a6c0d500fe00721eec54d07b928d60868297028d262e22184410f25256e3b1895b0e0d25ce221824b02ee2a024b4c97314b228d40c6896892e7262c0c3819312e5262e4c581891501274620e842103c51be637c84430d8d1df636684410d8d1de63be84410ef111c62388868937726ec0d581b713a126ee51e81b113752b9e0d881ab1381275e4eb81b714852b8e1118a4781ae07c24edc13908c127164e281b1036e291a4e2c9db0356271256fca35035629ea514c007002a03ca008c005002203ca4f4caad035629d24eac9d5154606c44f449d5836606f44ea49e1836227824d2c41f02dd268e33486cb02a21a7a12fc25b04be2a824cbc9970dbd267e211816c933b21b422c499b8b3a0aba4ccc00b0129265e0a587369327052c3a3498988e2068a4c3c809033a1f5a4c2c41f02d903de01c80f69303010400e497f807e010c1bd43b387da12d2194c3b3065125f620d85168adb0b742b6804101e1126e1d3849a85ff0e9c17e40ab820e02ac085c107028e051408582fe92e301dc05a496787960c6a094c38b07360bea056c2e1015a0cc2083c129020e050a4adc1490d7125560988a288f5f0fec24a473b807e1c96211817085270a4c392829505161cea392c725051a1eba149c6bb050e0a4c39341e18882078235dc28f05060a443a546858d761d9c0a7868492a301040eb46b58b22201a1d2c3a1074a1ad24a4c43308620e7a436c41510d919063208680927b24e42af893c8c831ae40a7876289ff13fc3204633891e18ca07cc3d9091e0c6a07ac0f9001203d22bfc4a50afd21b620981e28ed3169c286876903c521a603d81a48c1b013c306476989c209523abc03703ad0f7614583dc8b8b119c1ff42d1883a0b42058c12b0162050229ec5c50a791d5621082cc8e43040c034463f80ee025231ec2d9065d18ee08281228c731084169463585a61074190463386a62b9a2ccc5990a9e18c629285828bcf0e1c2f34425884a075a317c39d024518b623384948c2f0a740a1435786ae185a314c52f053a161a30cc55307a10f7625283dc89ef00e404a41098a56079c27b40db8212036a30bc2d90661184e20d849287bf0e6c198410f821e0f7a302c147028a0e741e7858683cb044c4c640db83ca036a2ebc303065d15f603d80988af3153c2c1445386060cc2227c033006e0dea164c2c905b90f7e084801c86e7113c22942c786ce0b1a0f0c5910bad01be1f2806e81c30584070401f82c2007a0cfc1910ead056e0ad81e082f3055c0bc415982b2067a15ec2b105790d961b2837282770f7c09d43dd87ba15f21edc3dd0af10ca61ed832882d305540b445cd8c6a17322ecc6310bb117be2f786128b8718142e145bf8c0a16fa2f5c6190bd50fa631983e88c1318cc30b43e98c120fa22acc3a707aa1562313c101028515fe1ee857e89df0f8c27745f3876217ca0f5c16303d50c660b0831882e7057c0b9462582c21d5206fc21701bd12e60b084b882e305740b842cd85660b32169c2b305a513de1b584f681b70db406d416d82ba05b20b7c15d02dd06160af8184834305840d0418382be060a0c0c15f030105fe0af817e86ff0d9c1bf437b86ce0dea167c2b3059d0b4615982d086630f8419841a382c2068a0d2c16103490cce1f08332865f0f84197433787c20cda2c3c3e30b0d160e1f1858283db058c0f6462382c62b7a310c1050249051e1f2814682830f940a0414387ca050a2c2c2990b090b560b082d48703057c1c0408582c2021230ac2db073d05161f281448c1b00c4033460b87ea1162277c52d09dd181e1ce811e815702a4055801c8c070e6c17e45b182ba16c22a9c5530aa20ffa300c3bd079e15ca2fdc48f03c517e629485f78a1a15122bdc54d07ba0a1c290857a8be714a42a445f18a1a095229fc24b0a3e14fa11ec3ab04790de6049801c858f0de42ac82c7092917a60ae821e8443087c2f48220847b144c11e45ed833225b22f4c03f02dd179e1cd811c8bc318ec2fc45df8a1a15ba2edc0310129175e1ee851d0bad06a60b081a88baf1294268857f09fa18722acc3670ab1126e1b3849a86fb0e2c1ce8544847b0d9c1eb837c846705dc11940ef8c7e18842ef40e781de039c00e423b84760e7411e45858a5e16122eac1050b930eac08f458587c616742c245c780ca18da2e2c6010c5d16f6031805f003916ee1d7811e8b7313f431645b7891e0d7c19045858a9e16121bec0ed06f916d621a845a8b6715442b744878a521512229c45307fe121c2a9856a8b6310640b645af80ca116a2abc3cf0add15562ab855507fd16b600a80988aeb104c22d456d86ce0df22acc2c306f1152e1aa83030639150e209849285bb0d9c1bc41eb81ae07aa037c10b05ba0e7a036c06d000a01ba123c3b1023d08c612382308a6f0f9414b810d028514061d884be89ff) (ReplayFast.packedGroup 6 0xe9c163444f889e047203dc07b0039156e50081ab140d150615a8369073d149637c84470ef913d620784130ea111761f683f308b912ee1c18391023d11e61c4860688df26140b684230ad5118e1c7836b03de09021f3c2fd05ee105c0eb43b586960cf433e43978446087427a81f084f3053413c439396022bfa1bbc3a51085085e210821686bf00d44a942b7821a185a10dc21b0e750a9e111821d09ea1452149c5a50a1a078a13fc5250b3e1702094c3af05f503e6094863680332b9c4eb400d801a006404a809906be03e213dc1650372271207cc2b3056e03e213bc2b3056e0f642478322845708ac0fa81fd14b908ae5278205156d085e1bb82d283cf10bc23783fe838b003c04a41c3807a1074115401384f61aa413a82930e8609fc0af8395072e08fc0f38af5038a22940e188ed118e064c57e819510be23ec23184130025070e57a81c310e2085c0d5825d036219b4065887e842f17440d583e107c6236c0d9825d11ae1f043dc84e109461ef20e2c27b07821aa413a8af504ee0a4c3a1827f072a0e5c11f83e3076a0e1425d890b042e151c0e2847902de0fac20f81830ae6003c0278731054e156c48985ab03a202541c9819907cd11e601d8035054e0e4c1f38199036222221f3c1b110a50e4e0d88896854f217c47d819911d909fe13f8af5054e05cc1c083eb02de1742149c3e307ca0a4c3da87410d760a243f742a787c20f940028007017509ee3548397070a09ec15388ab04fe2bc442f8123110a23b408c81330d190a9e13d82a715f62c1c1f38af10726032c23c8af31172150427081d48a8322ec45683e1072a0f8c1c288b50a9214ec3eb884d095620f223cc1b3116d0e4e57888bb115a0e5c1c28855024604641c983e107c60f9434286a10d6606cc25588b715e622e21c9caf107c20f8c06681d1116612dc1c988b887cf06c41f083e3072e0f941c288791146222413f80b70192214c09181d11126046425b889f0727131c35b42a791622bc40d8888c84f702743548393072a0e1413d87c50f8e240c0e387ff11da24244788afb08f223fc2ae88c7036e221415385490bee150427084350926125c22d8463062e0c5417b42a7854e07cc1f283e711f610a4261853b032a101c224860f0c2217342f5816904b2008c088885f019619022aec90911da0e541cb83e5070a107c485816f0a9223ec01f853b023e256a23cc09d0d52240c3ff81c7121223b41e083b508f206f40dc855d0ae22214463875d12161e9447d81990d06032c42f47c784f61f1435483e107820f8c1da84b715e62bf42b889390f8e23c447f855d15f61d740e886828f8f06fc0d98af311ce12ec46b47c58d522c1c47887dd07c20f8c26e84b684f71aa4438891f04f62be419387c509461f1c27184eb125a06cc47b47c58d520a9c1c9839507c60e5c1c287c50f951f1e35482a707260e541cb83850f8e1f1615688f103622334445427b8d5209ec4848939036206ac45189a511bd09ee1e083e3076a1f1413d856f0a1a1f6c3eb85910fa909ee3ec83e304f61f6a3e2c2a70fa207443e247d187c20f943968671014302843e8487187c20f041ca83e3076a0e1425b8af309ba136c2b889390a9221c43ec491f8d52240e48181b1035606cc44f88db134a24d2485c435083205bc002818289770f841f18439030612ec002890a8fbb071c48f47bf913e06dc46d473187c60f9439887dd051a1efa3a0c3e307ca1ed435d82930e8120562558814961306840d180071215020604081a08d531aa400381a08d53007c48886a902de226e1f681a28ebb0f841f2809f01461d72354c6a910fe06e444d4b0787c60f94156829e95e30f841f28af095fb06ac0dc88fe833f055c0cf460d8196183257bc00b01310a9e1f283e305460a7c1534939921206cc49c491b883205ba466caf712360b5447881ab119a269601d89a495ef06cc0dc88f1119a01ec0d2803b12170fb40b742a7854e0aa4485491180f60682471c4190095054e0a9869291a710d40c048638832216601a816e8d5306dc35445d190b2218c46545bf8ba216fc02d486390c6065c488475187e61252354c1bd11ad137e21a84df081d09e60a486a884ef0f8c1f2827704f21d4457e48a78872060206dc0e301b5229645688a5032a064c45a893d10a91ffe3ff81cb038222aa3ffc8a7038e238a3a1c395072e090a399c05102fd09e6399827784ee09e2399c3e307ca2bf43a182950ffd0a0625187d084f716343ea427987c60f9413c87c105021c9a13cc3e307ca09e413d87328f6b0f8c1f282930e662bdc3da44ad864e12b2438c3e30fb6162c3eb485990b206640c988d290b321c40ca8858922b00cc0344913922a157c4894013886a004a582c04f03052c0e027817e927b013c49bc4350305156e49e855d0ab624da580c3e107c61dc43bb83e107c61dc4253879c8ee31294251877095ff0f841f187a90eeb1dd4255879a95eb0f8c57a8aff052a0a243c44aff87c60f94391828b0e2907160e288ab039a240a0e2c1c5038622e2009c18300260ffa0bec01d02fa090257ec3e307ca1edc394828d0f9505e602481788ea30a2414587508e97013c21c818284ff0f841f280c7016d09de1f183e504fe09f413b874a8b2f165c4274afb87c60f9414f4af987c21f4257bc2850f812bd61f183e50eda1ddc146871095e7))) (q (q (ReplayFast.packedGroup 6 0xcbc064805100ee16fa0fbc49d078a0e3439384ab094a1d143a484eb065d07b6176879482230dac0f9820b03ee22fc15f88e8805305d401481f308c607b2014c36b06da00a4112822703e223a2014c1b7110600a42e785eb030e0d9c1b682a9059e094c45f81110f310b3e15484fa805f0f141b383b70c6a0b3a014c36708221fbc017802911e6220c0e1859688230d9c208840d11e623f40e185bf836e220a0f6c1f303ee07b44744597837206ac47e458b87061742196c1890046082c08b85bf0fdd0af6060830905790c3e187892080ff0cbc03f832c8a670fac1f684b2861b0c3449243d18a66165c25c858b10390d2e411834b0cf10d5e1ab89eb15ae0c3456c432d87c20e3419683d08973165c2c9858f10950d5e1ab8adb061627da1abc309061e27ba109c213040e08141048a1283ff07540ff808501020cca0ffcaef097202141ab81fe857b0af417485f50bfe0d3a2fdc0d701e5102e0828838857b102c15e45c18b4e17ea231c36d08c50b261ea82c887430f6437b42c787ae0b1a1b2c3a106c9118e1c884628a4f149c21a85c085ff00c431f42d1807a070c18b82ff05a114d65308a590a6a297a341c16712c6192e52c8191145d190e34181510e110b2e1ea82ca8c070204301460b8a5216aa301c14502560682212c10d084913ee08a825284f31d7c3b284fb0ec5054e13c86bf02a61d3a2f1c3ef0c15056e2f1815a84f709ec32545e5904e1e9a13dc2670c8509de13d87f6801b003413b43db8b4a0b841ed43c1878e0f041cf4597909a165c40f45c988360ffa2bdc7d10349148631b83af0c0513fe01f816e885b03b42e443db8b4a143414981d10a2208b4110c5e502af17a4110402d82ae10b4016432995762b341138a8c85af04cc09889b28463169c17040fb850e148407d857a83b70b5c1a084a306520f6a084c507021103ee27f80fb03b608c2392c08f157d16b601c85ad01e50ad623382b50c59196e4bf87248a132a0450581bf1531115e22b83b10b820e6412a82f505fa142c28487568c670f6431945e5948e07c4111800902dd08b62a8822d0c1d15e61fa853103de08fa257c0650b8e018408d80ff130103f62f284af01f914b60c088a70a5a15e232cc1810e6605fc1fb8005021517764c2899f03c502ce23384d9092901fe09e807f016602da0acc075038e0c9c2ee81588b770eac16e40698196013c306818500d204142dd44098062032c31f408b89c21022044c08b0112023432d408b8cb2022c34542b7856e0f3c31448398a5e090a084c55102111c561eb83d0852b0a54144828b0e450a5638a82950f11209e2c887a086370f54161831a848f03fc07182468fbb013c48a477d8202050239dc73b0f4620e422288268c2f0fac3be44318c2e184a201c45b08b214a420143a987520f5c21846f9815e28d2280c29703e113be2a784ee8427140410986f884031f74100820904222932350c72d02921a82438c7bb10bf099c36c485590b2046a429c105047d21262d285f0889f113c0a3484380aa060a218c56f04aa1514218855280c3040c03086368a231444260c41304a90af618482e905790d3e2608327069d20f606680968fff1384207420f812a01e40a041ff801e001c03441fd83fe083c10881fd143d07fe3ff81ff042629423ffca0f0402284a3fec00f000e019a3fbc9c5037a06cc4dc45dd814e170c2ee47f3880e05a23f7c18702d1067e1d7819f003a018417b47e18536266a390c11f0e42046a3bcc4e108bd19b63fb85950fe515362c585951091113e1d88123023e0134019854c827719b43bc84470fc1049e1d580eb089d03f609380fd050a04ea2fdc5130bf51f763ee8a51040a2ae23eec1f503fa297a170c297055d02ce197833305c202ca3e8c00f030511ce23981a281e3035407842338a3e092c11947c78a5e161a280ca2504222842195c3b1020a188428085290be6121c195893d0481143e58281228593143c1d482c886e7168c1b947c58f220c720f6c36d06d607b23e0c2df066111563b780a50f15114622a845107fd1ef6182808686f70c0c19942cb85960dea31ecad103662a7a1a8c30306a218f22dbc3d90b6d18be31782610a7b099c3fe43658a7a0d923dcc2df073d14fe221853e8b37153c2cd84f084f309e431747b5883a075a317c2610de9085e020821687130e2431746f782121a6e5728572829b053437b46958d2a029434d47af820a171a119c0fd051e08ca3ccc03901e51e4620e849288a70d54229477d87e6124a3aec3fd09251d0e0e885ab055d1d06031811a8c6b18d418e40e981d2046a028c05101651cee39d8825088e1e6239dc44308821e4230ac4fb10150b062988614839f107416640ef81de073a15ac3eb0969067e15a82c080bb067c024805c854f088c20d82a68e630d6419a46f9841e297a295c3f107f21162212c243047614ac0f7404380861092277c4ef13391aee1f683f308b11aa6571821e8d0b01dc059467d87e20ff424a460f87de1eba0f2c60f03c919b625e84430ef119061c4838b047d145e1f683fb0a2d185e1f683fb0a2918465638a5b032e2632307c11502322572303c421007a075a2e8c38507a107960f28a228b9b173414682950f75173640682890fb515ae052867c864b0e24192455d853602bc0a24363883a254216cc333066e0b641b142c78ae6) (ReplayFast.packedGroup 6 0x223c184811082870f041cf805d018e032417b8001018a0f141db831d03a215040a181fd022e1f3c4098823036a24941748872836b19442c483c506d60edc0da81bb003a2bbc18c832f09da160c418845d106e163c255883511b20dcc286846e83fb032449581b5035f020400e4143822e050c27381af124221ac49482ed104506be0fe886712460bbc4114143822e249c43b893102230ba44114001818a03241e283b7063a031c31284e1003a044420f816f007e04740d78143124200044618929022604bc176868882870a9c433892311820bbc0a142a7861607f641182e905ce21ba0d7c89110a2223c43d82e90287044c3554111878a0edc18e811111222144447887d112a0ba40cb8792822306b442b88d1119e0ba4185882280bb07441cf83b70192031406383c9078a0dac1b38541078211d402e85b70642138c26c84e1083a12242c185d705fa0b4c00280070016010405d83ff028610fc0bf82350a920a9c28a811103fa24ec4508917126604cc29c86e080bb11d406280c9035e00dc040801d00ba06d40d688d4835f0f141b5836709b6138420b8081059a075c23b800b08a1017644c81af10f90086010805c861f106422d429f855a160414f430d8832116217dc3d906390b3e1d682f685570ddc1d283a30d7109d613a86928553084c15f8200854705243b042958c7e00144b8425984b21cda146c14904eb052c32e425982921a8a0a8c1510cc9094e141872c844f0d54197420b82921d1a0fbc1510ced07c60a486a683db0a64157414f829e19820eec38b06fa10542a441d98f8a125a08bc117061e24aa0b4c38f072208fa09ac2a70aca088a090c46708361594249403786ce0e341c187b5039e00dc17e411786160c32014c12302d1007600e885d005223141c8838303ba086c45f81d3110604d44758121022e076434341dd803a24140ee8029118a00fc482885d071a0e3c1c1847502de23cc475841911f2151c17d8539033207b20eec8eb003a22fc1c883830242007442e8117005223141b3847511e60dc434e81d9831a0664470890b11f100764758029118a0f1c1c783b70706007410d890510b2218c1f5841f11f2151c2b988fd0a72157c3d5818f160a238200ec8bf11d600a4462803506ce0e3c1c1885910c611d421188f911e624142a383710a721e7c0c788e1097600720b4c36706da03ca033c0370f6901462178050805300a4475401d86d20db40af804f003a0f241e2860d00ce031c043411187a212e440d405186d60da420985c48053044401488e102be0dac1b48051120210e43a5885d0046064c0ec82a30b2e119c1ff84010826106c0b488f9120a173c29c85eb023209620ecc2a90052238402889010e96217421c815f06d60da41c6838f0706165c23383ff0826106c20e88f9120a151c47982fb0a720bb4408415589b2119c25a4051805223841e2838d093a014409b815503b207741c0817311f2109c0ca827511ea0cbc26280b7018e0b3a0eec1d900a2127401488e1078a0e34454833703e223e421a8b0510ba064c0ee41f1871a0f1424e833711520764028819503bb0aa422a41d982aa014424e802911c20f1c1c782ad11de161c09c88a9070223e40ca8137052a1ddc146876c82ab014424e802911c20f141c68391070605541c0893d11520cdc42e81230326046434a41558706241c1c7822680a3127401488e1078e0f141c6838f070601440aa8337070223e40ca81d9120e160c2a481f683b312740aa8051005223841c683c5066e0cbc1c088f9032a03241e483c7071e1ccc0ec82ad0a6e161c391415580a207c4105885d032605543ce87770952129c3d482cf09ce23e20aac20b10ba064c02881f1093a00a447083c7071e161c156815511f2139c46986290e221c6c253871e82ab082c42e8193004601440f8811102aa101c21482cf0fe6172c2e985ef05520772105c05103e2127401488e1078e0e3c5828b03086a23e40ca820b0b0e18a415682a90e2d082e3ce8777094e082c3d441f1893a00a447083c7071e0e0c483858303e22c1421a88f90a9206540fbc53b0f5907c648382ab093a0f1c1c78583071a0e0c42e819303721e3c3ce877711fa129c3d481d109ca138433588f505fa0d0c3c941dd885212741e3836b06da0e3c0fb858704a61f0c3228729093e0fa414e87b103e207743db4253893a0e3c1e3858706d60db425084a70c9a1d341f4829d0fe207c43fd81dd83ba23a20fbc4290f96205c2538821089613ac17788f480a3014424e83c5071a07dc4838253066e0cbc13ac0c903b1094e02881f7120e094c47c819504ea0aa43b742cf880e04441b382ce84eb094c47c84ab094a09d2167c85d00461fcc2e985ef0892112c29c82e305de0bb448288f511e61d54189859684eb0654105879a84a700a4470843509ce2c1442e81930ee21dd20fbc02911c20aac0fb8253086a2c1442e81930ede12ac3c542538b120e3c1c188f90a9214ec40a87c883ef0aac2c4849d005223841e2838d071e0e0c19b838111f2152429d881a80a3127401488e1078a0e341c7838300a223bc156890703ee0cdc1c0822791f215240ca853b0f4507de01488e107920e440fb81410a6e1cca0fbc87109561d6a028c49d07920e4413a8577120e050c0fb828b00a21cac251872f0417138c2cb4051805223841e2838d066e)) (q (ReplayFast.packedGroup 6 0x46a1dbc3ab0a1d034e1d580d30cb616ea1d9c3b30d7a120c35743b388fe120435840f781ae03da164c2c907210ea60a58680874b2bec2bc43a38a3a15fc2dc853e873f111c4164017802e266215ec00705790c4e35382650d45076e1a0844103b50af6182863483b7128c268861d0bc213f40ed429d8b4a0c4a02ec29d00b9009601282bc859713141654049842a0122090c4d7024107761ce81dc81d70eac0754069806201a21c8c50b07510d6e2d1845685670acc257431b82be1962116c22d03c50b2e0e384ac833f123c1ad819f06350b0e1f085310f71067e182849b05860d6c072819e81d703ac1654381804e124a1bbc37704810dfe13386a68207040c02f812286f30f642a54377873e0dce21e88428573151415c854882f710bc1d9817a86e31554318431f819e0c7a1b7c80710020d04401436b815e114a1b4c3b10b4a0a4c2fb85f1028614442d7838881d3018c074436187f20ff425a42d985b20d821a9c3b9079615ba1a1c2550a46146a0fec3530c6627440fe432d865a2012197c98908e618c2196c2670e050c6615f824086270f642a785de861f0d7429043098832108c2a342ff8b4a14341be82fe860302441bc42ff8b4a14a42fc87690a1a0a4c12a8243075a14442da42ef8b4a0b82176c2ed037206f44e142ed93e206dc53742e9831625ba166c0390066034215ac7a3056a1e32162c98f03222a1a15dc0ad06060a9a15ac5930f4d0a9e002800f01310a7e1dc83bd010d09f6131826f0dd9082e10586ec84b3007c239857084530f5c2a885050add05662328158841f005c57b417182e21734396828b0ecd07f61e584b10aa507c600a8009013106ee12c86de836b0d9c38a41af803a24740e388ae835b1a8436c417983e21d1a0b8c5cd0e8d053613d80aa825f00fc3a04115825e044c08a897a825f256408c8a16825b00c417f820e823b0f5c1bf4117822e285c54e82031521045e08b8a1903f22a5208bc20d03f6285206cc0d90259044623384d506dd03b600480d90601025600a8009012902d61d88486811710d4582808a811b0a64205408b820a188431b845e80bb14bc0868243056e25940a3405b81da046a026c04d016e02d409586270ff901462f287a2805f00bc38e4049807e0afc1f7817080871c4c34b81490d85008e01187a48083041c0868147084a15e40b94037806e1dac3b682870eed00de01b828b05061e1201bc78105221e22017c6cb029619a2014c101089e189a011c2730d95008607a85fb043d002e570844c80030e7c0628001004200a4005847510f9002e021802f018a031c42880c9017a002c020887b022601440118899006e214444882fd112a132c17786ac806f10341c0888100920cb44434023804600da028c0c5018e2144020887b02260edc00580c9112202f41e28321058a008c44a82ef0d55008e312801d00460e040288881113a01240c481c100b612140bc402f818a031c06483c5076e00bc190862503560072021c0c7024500a6010839f018e010c02e8041005101760638475023a0edc06280c9078a0c84312801d018e01740d6885680bb0edc06280c9078a0c84312801d035a0174088404380420e7c06480c5018e00bc0208043011501760d6805c808704741b38043011a06bc0d68857022322f4089868c81170e7c06280210192031c0178041000e0d9c02186fd00ba06840d6801c80bb04bc45e402f86ce0f9c01740218002031406380c9017a0e7c1e283b705ee0c740a68111124221ac02e808b12520bb4010811712561cec412847f099220a42d289308043189400e814302e62394010892f035a02cc20f88d082870fac3a8402183220704010408b8192031c06283c5076e0c7417b81430116045a0a1c0c90702239406381b480bb031c064839f022221ac4908001029a03141e283b7063a0bdc02e882305da24a441980c7019203141e283b7063a0bdc0a141b590d6048c4878119031a1a62045c625003a06b4468830f07e6022a0a1c0c9028624ac0da842f061e06ec46841b5878a0cbc4978831094e1f3a0a1c651070223943128051003a24bc0e087ce80bb031c064839f022221ac4908001029a03141e283b7063a0bdc1b38117028606d440781fd00ba0ad20fec3c5065e24bc41584a70f9906d6312801d06ce0bb415d89290caa0e0402888e5125e07043e94143905a0aec4204111873e00040a680c501920f141db831d018e0bdc0888143036a219c177892303fa045c19d83471076195c028832e83fb031c43382ef1246031406483c5076e0c744198aeb10261944418832f015e1f3c0288759124a09f42668919053e249a0dac0c9018e03141e283b7063a0c2c17482e710de20cc06280c9078a0edc18e80c715d6204c3288831065e02bc3e780510eb221cc13e84cd10ca0a7c43b4111873e00040a680c501920f141db831d018e0bdc08888670246243409981190d121a2c1a3868e8223031c185811110460b9c4378381036a21dc4198651099a131c439805110e906d642d82ad10ca090c430813304521b920a6c0c501920f141db831d018e0bdc4488851111e0ba40a1814d11320c2441284cb099a11fc44a88a11052169422f414d8c4a00743e6819d1001050e416880f15d620ac02ec0af029a1d4a000c39f076e032406280c7078a017417b831d0002050c44888511132) (ReplayFast.packedGroup 6 0x6e401e411383e607aa069c0d30412081453340758762151a037c1931305014e1b3861702a2106c4be837507020e5415c4047836228fa01ec1bd1379009606680cb05f211d446488cb14ae00f4012806f14b60e9c0e1403d819a032c46488cb00de29640668a5701960be41c382d114b6132c06289fd00a61cc41e58a5c804b031406680cb05f211d44fe88cb1192258c52c82e300de0e9c1d68025007a297423884dd147e14d44c3403d88ea00f4193811303ae0fa451f80750596071c30d85c3008d044e05e8307069e17f43048911059628fa037c18505f9014e23881b3147d009606280cb03a60e0c4b188c9119627f420a806f14aa009452e84db00a501be20a843503a6232c464815f007a0bc408980910566014c13d815f03a2054c4698937015608e40374113818a074c4fe80cb12c6181c12b811b1422044c1c284db0e62297419386b2870b105422c850b07650e0e06682f90842012c0d98911147d0dde2138377031a10921bbc991031229820a7c26704d2053a18cc2ad06310d1652481b713b90c6618c833f835606c44e44203840627240de8a78840706e41014319855a08364ef81b71495080e0db89f683f729b40db89ec83f307ec0fc8ab504062b3a0fcc1fb041a07e455e41fb945628740fd8a228587266c0b8427184e2202a160c48707f609541be8383070a0e1c20142bf857e20ec160833f10650b0633f82bf876a0afc1a2867a857f0ed441842b582262882121c64904c6191a120c3bb12cd08464bb8a85032628e20edc1b71489072e36f82670fbd05f653081ab153d049e20887e1082d039652981ab152d0236082808d0c16090a069ca5304222b0205bc0b714f206cc52540b7835606e455740a58d8e1b2436781db0da1003605287af03aa02943d783670756041416083c3077e0f9416183f907e6049c11e800d034602dc04b80870baa14c41fc83f707ea041407282bf02f90296052853107ea049c08283ab047a034c31d82410e41034e15f8720814b04141d58367058614c41fa823d07ae034c0e58585056a074431d85d5018e032c18c84b7087a1efc1c98281114a1f5441d80a50ec1072e2ea823d020a0d9c1d580e503950c8e0d1827683970fd415f83228383070451681c713f107060e581c113f50c8e29883a506ed049e1eb8105024d0c4e0d989fa85770aec4d581bd14010aee0dc81b713590a2e4dc89d3032a2762077c4a5033a0f7414580ee852311cc19140f581ea084a0f2c11503660792141c617082616ba127c98908e61f1a120c7dd0481091614882830dc5043e08786dd049e1ba2087c24504961b8207dc31304ca03ea00dc0090036035c08742278606089a103c2bb0cf20f0433f40a19436081410381f5141d027e04f80a0846708cc404431386261a321a4c5b30d51052e0a5870485770aec41683491065109e5448979032628ea162c2c515950ee61dc824f048a1cfa1dcc73504961ce20f5c20103d6084a1a1c3430a9103ee373870b01f61bb2186c22301ae087a147c28f031a064c546830d14750a3e4bc89a9030e0c344b6428787720a1c14587b284a7094c3a382530f760a3c3f64425830e25b2144ca75159a064c4d442858f7619dc04f874684671ad440640fd8466027c07e425384a61cf414487b284a70a14129429185061b4c14586ea8507109414182910de5109636a82870db509c64038595101109ae33687f484cb09ac40582650fd109ae138826b0fbd0b7e198833305be11f20a7c6430d2105260a78148851b265438e414f851a053c34642a385461ada0a4c1490d7d105e383870b0b221c12208c7070e121654382413b82761dfc3f584450fc510361ec869a806700d4019822282c7058c2f443b781d205321a5c131026626d215ac101052e041c2128579076d04761de855681d7144c08e84750445014615a8050801b003407541fd83fa13c21a3c59f065d0cee1a3833a857702f41a541db8b22076a0cfc2bb038903b600a80ec80ff01fc19940eb81d6067a0fec00d03f9022e04588d286d307441b443a385220e8a191c3d9010a007c0d181a11222020c19183ed000e06d416943a98e0e0ea43b141f78d4e07dc376412d820204b427b811a881703fc4a4437382ee067453f436b833a0452057c0af06d60e6c0a3418587360dca036cb050876013c49b818500d9101e1f58406856b074415a42a385461c12203c3f309310dc61fd8370880b0a7c2de433b905a20cc19d883a87ff140c11643fb8836130202ac3151079014e4698435126e015402943e987d60fb42bd43e1839a19ba0c2c5f30a4e06120e2c00503890d361a687d4878f216443183c687a3052c3b043cb864e20ea1e3c42304a909b640c826d0e0903061e380c080a7014c201406d8a920eb403643c7878e21342c6884a878f16442ca884e869b1f5c2ca87d886970d341a5430b86921e4a173c18102fe0fac002816e83cf154443681e680d7003c003806a821f043c12040c1908a153442340a7883e05bc00381a8808f011c06080a6817f107c42c407380e602fc173830b080a00aa13ac2750946129436b40fb81f61b7a1a3caeb10560d1c41843c1868e19ea140c3c1094a0a021e0c83f094e1f6a1dcc80d0ff20a0c3ed42758e1e1b6c25387008293052413a415187de0fec249414982920542195c2ad06550d7e1af8953007e)))) (q (q (ReplayFast.packedGroup 6 0xf40d9807b147d036e13d8a37037a06cc029807b1459030613d896b037a06cc029896100f7058403d4063861213fa02dc053037225340c989e480a725044db818d137900960e8802501b6014c00d80e90026018c012858903a203dc0f1805b01820c3c02f8291018d030608d825701f1016e0e8802500a6006c2c482af01c2046c071805b01d2018c22f852b11a626741d7806100e610cc06040f981f2017c176857d018d03de0e8802500a6006c2c482af01c2046c02d806301ee0d8c0a184f501f2060408240f783a2009400d8589055e038403180f709de14b4187810580be25a207bc02503a202aa070c2990157105c045c2670465014e03180250b12006c0e88053039609bc20b81ed09de14b40a94053804a07440294063825e00942c481d102de107c21181e301b5009600d81d100c603a402d811b01c6009422f852b01160ebc2e380610736030448d807380e602ac0c9818d136e06f40d88a37003e28b2055c0ab036e06f40d8896b003e2582055c941030e250a039c03d015601cc4a340c184f6033418083e6815700f403989bd03122732039c1b70362041452d402581560ab4031801b03a2030403980e101ee06440cb8a53145e057c1db8025137a00f40d88611020b007c51f4025818a00944ed89fc81ef258c0d581b7037225ec4a382d50c21038603980c101560ab4031801b03a2023c0cc8195031e257c0af83b701c225ac00f89610362250406280cd129e14844ed40e1803606f40d9894112222582039c0c10036074423a80728183018c074801b018225a40b783ed083e033c068818d158e06f40d989e310d22a62068c9a7037a06cc4a588691305033e54581bd0366273c4348a7a818302ac156801b00c6046c1c481d102be0edc0608725019e060407083eb07e6031c161849280df06ac03740cf8036018c1c4811b01560ab4060872502be0edc02d81d1020a08fc10c82ad065a05c42ce824f018e185c0b980cf1556281409c8278819f06ac12e89870c2a29ca063c0c714de06ac55440c7837206cc52240c1842a214c17340ab80c603a400d81d1041205bc1f5841f083202ac56e8acd03660a3c0ef8aac81570744031801b041211d4074816f083201ce07c805e80c701cc031801b03a202ac09d801b02361ebc07c852106ba095c04340ab88ea255c2f38129027501ce00d81d10b62117c03980ab067e080c27a835d039603440b38625149502ae0e8845f0f5e1aec2d883230b6207442a18565010f044c0e5407383a2117c1d785e30b62006c066811b0b8e0e6c07f82f7054a019615481ca80c7018c032807302d629d2039c165037227a416a8adc80cb006c1af8065035606e403981930c220b5454c4073934e0b544c1406584f6090c156801b023600e4055835f0712031452c8a6313fe04e41dc81050c7608fc1d580f680c70d7c04382ec80a70994208401b83a2032c067806500c6031c00d8053021e030405f82ad00be169430b8b0500e6047c4de8141831e26da08fc19503162732039c133036206dc08f8a3313f228b4039846d0f2228c208fc27b031e294c51f89fd02c204e40e480ab0e59043e029801b00ca07443bc85a50505030605f8087810e02364e181ab003e0a2a043c1b1036e007c522405380c6019406780cb00a609dc042808703ae0c841ea889b05a5017e02f8445088620ba043c0cb019e014c0fd8277010a031c03281d106762624199405384f621641f58b050196006c156806302ba02ac0e88b0913aa0b0c04682528037019406780cb03a2014c00d808708ea21640eb842303c62c2406080db8822099c13840c188be0d5c39d8aad036227ca043c45f04060bb40fd84cf00bf0e7c422401b803e006c02f81d10196033c157805300ca117c05f80db0c2e2c1406081d90926031c18c829f010d03062368467063203041a6829904d609c40bb8269033a2b7c53e84c3108d036e13d805f003602fc0e8806500a6117c067806301960f6431a823d0452090c0e58ae502ce0034137813b021e296202fc01b017e033c03280cb03a20f340428303060a006402f86570c9e0d04329405f84f6033c065801910e20744032805308be017c2de80b901b605fc1b7818504ce05dc0e38ade817309f40e5408784f60fc420d84910b7a10441868264803709ec0e8867d0c1e125c0a1801b08d617241a9401b83a2050c58284970c1e19f405f80cf018e019406580b90836007c13d811d019e031c03280cb03a20064043833b0b7a0cc407f830d070e0e6408f81cb0036291c10040b9816618ac05c4053819e031c0318065019607441e3820507f6014c24a80b30c5611ac05cc33306760062029c27b03a2019403180cf040a0fec1d880cb00a60a0c2d783d907f20b2431a82bd078a0efc20585bc80a707440328063019e08141d882af018e032c12a854904fe0e7423c8217028228f421683d50172014a0a0c5f3076215241ce8239079a0504150423984f6095403283b10a9211e410b83fb05f60c74249834307fa11b41238404840b0f1c06380cf019609dc042834705be07ec19d81d7064208e41ea820483f707ec0dc81bd138108e606780cb03ae0c841ea82f284130ddc0458289041206540cb8990841317b453042058c7209520ebc0cb063d04ee09d826f038f149438684450df5061637382670fd9054e0878682807b) (q (ReplayFast.packedGroup 6 0xaec09780c314ca042409c81cd0c06198a097c2bb037a030c4e389bf064e0f82095c03d05da06540cc8941037a25aa08fc339057e0cd41034119828e0f341ef4117822e06dc0d8810b031e28b208bc0df023e0502086c0bf021a046a02bc3870716015a060c55b0372045a059c08901820464059818d036628da094c129036606e45214129954a06ac53641238cbe09cc333411992c206cc4b541178626156a086c41f09fd03de54c81b10356278c4d28a5881a303440d880f6821728fc0db89d2821327d40db8a7681ef06ac4e140ed892e11ac1a9841b092903ae04d827681c3080c176853b007b00f44f281b714b5037e4e981ab137903460ed89d8819f033c0d981ab14c9033e52081b9154500c60188039023501e61868078815307cc154403f826e00fa053c163048502961b680ec813309d401d409189c609da044c089147e06e454d4089835606cc52d4079855207ac0f4820080cf25440e7806715d1012e054804a80d30984028853d0de9014600380fe8097024409587bc807f09b43b0803f054501261e483c3079e01e421585db023500fe00d814b0cfd00ee3828267100d00d62d284de805b256c22182a2804b1a7c3c1824d0f4500261338706800f009400382e7161200242ee81e30436108c0e9803b10b201440f281f704ce1a32004c2ad001200940ae807d00360534584803f006a079402c4009804a002442c842303c6167401682ad01962c24024402d804a002442c842300d2078a004c07b004a001c173800908ea012c4ab803f042a086c149816f03c60fac1f68401083216742d384b3005901ee017801b051900b60ea82ad0036256c1518443019e03440c68abf158e2b0c1628ab3159211ec15884f304b608bc016815a80972c2408d8009037606b40a481d1004a0a4c146800705ce11d403d804b11c60fb421181e3019a03142ce82ad05f214cc02f8719019e0634284407b823606b403d828c804b001c1738475083e26144d280a702de216401f8099055e15942d2899b0112074407582210bc6183c1bc80e105f2037c012836f04ce029436640e1855e16944cd81d106720d7401280df80be0b5c12289e703622a82012c2af0b4a16244cd8037004a061204cc089055a014203dc07b026604c44d889af031a24fa03dc11b0dce1a340bb8249022a06c44e64051823601ec0e8811b01d61f841ed887105560264028834b0d8a0dac3434099813208cc1a586e30dde1bcc1d186f08133046c133819d024e04541b986a48113046c0fb8871033a0454352869f02ee272c0ea848f011101f615780698b4e075201dc21b08462152003c03b083e05bc00381a9130a00fc42c811b134a11d4034814904620752034c11b00d20a5c03dc1ad00f604540ce820a80f71a34085869280d3046c2c282ff055e15940ab806912b60a340b88059022a09444f0406983a2046c29b8a350df20f3406482fb09ea0be419d82e500b2046415a405986fe1a3201dc5850076037c211899f02de012c002801300b208ec320816903be27540b88183021a10f202cc03b133e108c025821b10b214341568b09052e046c4ad8149051a0744070834b0c7a0944346403b9612078c156803b0c0214dc2c2804982e2275201dc6010a6e045c0f185a70b4a161423a815d0096238c1f583ed10d200ec03d809700360a340b882ad0196033407b82f900bd00ee23a858503c616942d386010a6e045c01d807d0036025c120807700960fb443483eb11c616241568099009208ec1928215097d012602c8339075200bc0b2817500d2012408484430e0a0f4433f41098336176430f80f7021206cc12e84d3100d04265498a0504be04e43a340f795aa06cc5504099823618ec024864080fb01dc03e804b07da0fac471847502920a3404884b302e20ab406580cd05f20ccc02f833b15a500ee02583eb0076180429b8117021211d40ae81a7013203dc0668240822f00241af81ba801307cc0b6895307de00240f781f312a6001c0b683ed133e255c4c281a503f206cc08b410f81260532085c137020b099c0bc40ff81fe040e38482690dd903fe13980f984ce202a07bc27b081903a613d837081cf09ec0f340e384f60c02014c27b0051037613d839080f709ec1d0407584f61862031c27b0215016e13d855280a709ec0734047867e0832012c7a30f42262c22f87930ee61b2c01281e10f4e16744aa402581ba08943c987a10ee60cb436583d30f46117c4c5851f03c20d943d384f90b3a14b41168a470651006e00d86cb04ce1e1a00dc1d1003600941d886210206048c1c4811b02fe03fc031805b00f6011c0b380530bee072a029c27b036e06ac06d8301023e02342a1846d128a064c4e9404784f601ec00d80250762040c08d862102fe048c07f838900c6016c0e8804701b60c0402981b1016611b4309854300e9036e1f8875c81672584516818d147d011e13d807b003600941d88103023618840bf812301fe0e24031805b03a216941ff85f70c46090c0e5801f060226ec02981f5008d01ee00d80250762040c08d862102fe048c07f838900c6016c1cd81d1092e050c30785a506d2072c31181dd06fa0ae40b380b30c56095c167822b01920704438405b818201ec01c805b037a296c51b818d12d503060dc80c1131a061c4ba40c183260624541407b84f6030406d818d14b6) (ReplayFast.packedGroup 6 0x25a40ca800c8023123c000400d831e06644af400b80060aba002c00b061a035c10081ca8003007c00280010022169c0e8848d00420abc00384e109ca034400c8023004a045c015806d009e060c3ee8b0307ea00340058235043a1462012c797061619a2011c0d1004600fc4d14021800a0004008800709c2139401085a7008e034424681d1055e008c030835b004a045c36587a3026614ec06f4025875e060c0bf8237001a0b6c03382f48047268c0a48117052e2c0a010c00703a200fc29089a2802b09a413986ec8023005400081d1021a004200ac4070002001427080d10046045c582802a8023053c0fb40018002125c0028003000e011a000c497000e00040a18497000a0084316800f004e00ec00a84c701a200640a18025029215d41ac8010804f003c2cc80250546130c22c80d0804b006c0ea4021800a162407680010c1e125c209841b01a2047400a83e30b0a153c0da86a9015200bc4cb801b0ce50056002803b098600f40074001892e00143f080030002125420f804707f60052007c3450362003a00ac08b024d003e0d589c68003000c24b860f055e0a5c0008569001e1aa4032400f800e125a000c003055e21c423480ed092e1f841f28005001e04f409f858b004e0e3c1c6801d000206c40d5819d114221f411981f7017e0492007c005092e000c15780ed08d2119c2b78871052e1f8401d8143001e001c0c08319002a130c263801101a200641ac8574802b014c1a281bf036206ac4db4011850200ea007c46708d2047c16c807f003202fc10d811b03ee06741338099154d001604b80cb134a025c00d809b092e050c00780050b4a0b04177850d04fa06ea002c0970136003c0a1801b054e03143ff8183146a0012007c2d5001e026c0a18497012e006c15387ff030600443f08005800a01ea008c0030136025c15381430306003c00d80ab06ee00940be400f8136050c24b80970036083c0f882a70b4a0fec06e80ed0c5a070c2d680e900aa031419981830076003c00886cb01320844562818d134100460988281144d003e01d85a506760eb417b83990a8a17dc57680a10fce0cf43f2400b8446084c0e540038006169407f4003801e24440014005805a25a2001c003055a00143a1806903a2003c06580c50022005401485670ac2006c01980e501a6008401e84f5011e010c3608013044606bc0054021802201ec001800f01260ab403480150066034c07281d10196031400880290036023c22f85590376008409a4033800a00440b840298036013200ac0110006003c06282ad000a1d0c00d80690aca0132008c003001e031406582ad000a1d0c0348a35063600442b280288023001400181d1001e03141568145079e0ef451a874300d2029c2b98113021e183c35481ca801f000c15680050e86006c0e88069001e159400a8011006601040434033855a000c002874300d2074400d800f0aca029c00a8011029a16240198037007e00d40394037803600ec0228037004a0392022ca35013a1e9c3c380ef0ee50046008800e807f0344015c02b032a06ac085402b805606c406f8199128100ae085819912c100462b2856100b2034435d845f022213d41a882c706ba00ac017830d026a004407980bb059900be07a81ba802b000c15680050e8601a40e8801b001e15942b38561010a06a43018015010600ac2c5856d002606d2015ca29026a084c0dd400f84ee068c30186bb00b20bb2002c00303a201a4156859f000a003c35d81a2801f180c4cd802f1222006c0e880bd05da06a423684970c2e003c0388493060e060c200841d051a02344b481b7026601ac53482e3005500be301801b03a20162002c59f055a266c00181d100d2001406680c904ee125c30b835506ba055420780d1005e1814230402f807e262c02f87a2800b167c156899b0006006c0e880bd00d200bc00280cb018a012c026861702aa103c02c80f700f6023c4b4806f030629145388a6b13fe011412e8158809b022406780c1051a256c09c82510d25012e06280cb028a051c1e7838b07360e742c3817b05fa0d840878497067604a2002c59f055a266c00181d100d209dc24b80db02a2185c20780d100c6041c02e804b029a06040028117009a02a4354877a80c709dc4cd8617081e034400d8059805a0a32017c59f055a266c00181d100d200bc13b84970c2e0c0c057840f015a03440c1811700f500be00182ad018a00bc08c855c805f0ab4034800303a2167c06580c5033e266c00d802f092e036c1bd80e3024201e418681ba805f0a3401680b3126e031a014c0cf016600da001c02f122200bc0e280030d0a01dc09684f7081207dc02c8115033a217a001c2ad00d200bc014809700c6000c0678171028e28d4080828703ed000e18184e300aa0cc41bd8437000500a601480638b420752014c2ad00fa00bc03482ad0052075427585a9002e0a544888089019e04a406081390186027c01880630245027e0a489a3146a1a041258674805300bc03482ad0b12138c16a80db0b560a5401d809f020e00a40318a3500720e5c07d409f896e0a040298091812219942b586708123027c39680a30eb5014e50181ab1411013606d81210c2610c428b82b700a60e5a01ec5330c5900be0ea8069055a138c26e84e709d6024401e8603005d00f6176803d03f6065409581ff009a))) (q (q (ReplayFast.packedGroup 4 0x2a009c267001a16143f0858904c6001c009801700761c1c36c86e70d961afc0e880fd0cc1005e006826304ce162400385850a5a004c3f084bd09de217c373801712e61b2a00bc1d50036256a009c32f000a0004007c2930395003613381028017001c002c3d9017218bc001800f000a166c24781d10b82005c0fe82950182003404a800b072e0a8400c8798801b000c1708090800b02e43178003001e001400680ab016e0c541888491003a00ec00983d90016007c00d80310092005c31f82eb00ea00842b184b70692087c11a887105022a3c55881bf1419007e005831700260f6400f85070ac60bac5708025043a029428080d8804b00e4012401f8016000c1ec8349061a029c111821f05c208d43cc814905ba007c071400587b20a4c28683170692088c51e8004801b003c317800301720a740ea899b0536161406584ef00f614b4006400f8c5e000c05c8277091e003c14e81d513360a6c00d805909de0342007c2770922123c3178003008e02e41ec803b01562124286800b0ade0d24053832b00b6039c17081490866003c113828080430c0c3e0401d80420072012c0d501e6144c07840238406244405b40218356237200fc0c50196015a002c005016a1e62006c00d12d2007c1748962803f065c32540198062012431f877c801b) (ReplayFast.packedGroup 2 0x24376801501f2003405587e1020a264c00d8676801b005400486ed01f209bc0074005802a0024376800501f100261318267001a001c00486df05260016000848b03460012004c013001a001c1338589015600440e88009002e03ac04b80851312020415d80e10db2198427480a306661bfa00bc3d904b2)) (q (ReplayFast.packedGroup 1 0x2a002c01500121bb407c8007002a002437680f90b12001400681d10cee005c3dd80eb012e02144c481a101020aec14280a310060cdc1cd80b0801b) (ReplayFast.packedGroup 0 0x317800300a200040028022800303fc000848b0346)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15054 : (runProg 6 (evenMask 217) (s15054,get4 s15054 0) p15054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h48 h78 h84 h87 h88 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15054 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1314 30),Z7078,(R u30 Z1314 30),(R u30 Z1314 30)⟩,Z2522,Z3708⟩,⟨⟨(R u65 Z232 65),Z6046,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1582,(R Z7526 u92 92),Z1582,Z1582⟩,(R u22 Z2750 22),(R (R Z4895 u48 48) u112 112)⟩,⟨⟨(R u107 Z545 107),Z6438,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u45 Z1892 45),Z2972,(R Z5177 u78 78)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6812,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u43 Z2225 43),Z3246,(R (R Z5352 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5785,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7251 u92 92),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u113 Z2556 113),Z3830⟩,⟨⟨Z309,Z6098,Z309,Z309⟩,⟨(R (R Z1624 u87 87) u93 93),Z7607,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2791,(R (R (R Z4974 u48 48) u87 87) u112 112)⟩,⟨⟨(R Z615 u92 92),Z6630,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1993,(R u43 Z3018 43),(R Z5205 u84 84)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z6871,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,(R u43 Z2245 43),Z3299,(R (R (R Z5408 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5853 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1410 u92 92),Z7415,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2645,Z3886⟩,⟨⟨Z360,Z6206,Z360,Z360⟩,⟨Z1756,(R Z7746 u92 92),Z1756,Z1756⟩,Z2843,(R (R (R Z5074 u78 78) u84 84) u87 87)⟩,⟨⟨(R Z772 u80 80),Z6716,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2055,Z3099,Z5257⟩,⟨⟨Z1161,Z6940,Z1161,Z1161⟩,(R u109 Z2320 109),Z3375,(R (R Z5541 u87 87) u93 93)⟩⟩,⟨⟨⟨Z176,(R Z5990 u92 92),Z176,Z176⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z7452 u92 92),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,(R Z2680 u84 84),(R (R (R Z4763 u48 48) u78 78) u112 112)⟩,⟨⟨Z485,Z6350,Z485,Z485⟩,(R u107 Z1828 107),(R u88 Z2879 88),(R Z5124 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6780,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2099 u112 112),Z3186,(R (R Z5303 u48 48) u112 112)⟩,⟨⟨Z1276,(R Z6993 u92 92),Z1276,Z1276⟩,(R u109 (R u107 Z2419 107) 109),Z3553,Z5621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5744 u48 48) u93 93) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1320 30),Z7104,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u49 Z2527 49),Z3765⟩,⟨⟨(R u22 Z261 22),(R Z6064 u92 92),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1586,(R Z7530 u92 92),Z1586,Z1586⟩,Z2763,(R Z4912 u78 78)⟩,⟨⟨(R u107 Z554 107),Z6448,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1955,Z2983,(R (R (R Z5185 u48 48) u78 78) u112 112)⟩,⟨⟨Z992,(R Z6842 u92 92),Z992,Z992⟩,(R u107 Z2229 107),Z3264,(R (R Z5372 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1365,Z7286,Z1365,Z1365⟩,(R u49 Z2576 49),Z3848⟩,⟨⟨Z328,Z6118,Z328,Z328⟩,⟨(R u30 (R u16 Z1637 16) 30),Z7623,(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,Z2806,(R (R Z5016 u48 48) u112 112)⟩,⟨⟨(R u109 Z657 109),Z6654,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2017,(R u107 Z3035 107),(R Z5225 u87 87)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6877,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u107 Z2271 107),Z3308,(R Z5414 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5865 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1421,Z7420,Z1421,Z1421⟩,Z2650,(R (R (R Z4534 u48 48) u93 93) u112 112)⟩,⟨⟨(R u88 Z389 88),(R Z6310 u92 92),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1774,(R Z7760 u92 92),Z1774,Z1774⟩,Z2851,(R (R Z5081 u78 78) u84 84)⟩,⟨⟨(R u16 Z778 16),Z6725,(R u16 Z778 16),(R u16 Z778 16)⟩,Z2062,(R Z3103 u92 92),(R Z5264 u93 93)⟩,⟨⟨Z1165,Z6945,Z1165,Z1165⟩,(R u109 Z2324 109),Z3465,(R Z5548 u87 87)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6005,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z7469,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,(R u113 Z2712 113),(R (R (R Z4794 u48 48) u84 84) u112 112)⟩,⟨⟨Z499,Z6406,Z499,Z499⟩,Z1850,(R u88 Z2885 88),(R Z5135 u78 78)⟩,⟨⟨Z907,Z6788,Z907,Z907⟩,(R u109 (R u107 Z2139 107) 109),Z3201,Z5307⟩,⟨⟨Z1296,Z7012,Z1296,Z1296⟩,(R u49 Z2505 49),Z3582,(R (R Z5645 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1325 30),(R Z7192 u92 92),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u49 Z2532 49),Z3797⟩,⟨⟨Z277,Z6078,Z277,Z277⟩,⟨Z1590,(R Z7578 u92 92),Z1590,Z1590⟩,Z2777,(R Z4919 u78 78)⟩,⟨⟨Z565,(R Z6552 u92 92),Z565,Z565⟩,Z1979,Z2987,(R (R Z5194 u84 84) u87 87)⟩,⟨⟨Z999,(R Z6847 u92 92),Z999,Z999⟩,(R u107 Z2234 107),Z3269,(R Z5382 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5818 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,Z7404,Z1383,Z1383⟩,(R u113 Z2603 113),Z3861⟩,⟨⟨Z341,Z6140,Z341,Z341⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7631,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2819,Z5034⟩,⟨⟨(R u30 (R u16 Z683 16) 30),Z6670,(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,Z2044,(R u107 Z3045 107),(R Z5233 u87 87)⟩,⟨⟨(R u30 (R u22 Z1103 22) 30),(R Z6907 u92 92),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,(R u107 Z2278 107),Z3318,(R Z5522 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5954,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1433,Z7442,Z1433,Z1433⟩,Z2660,(R (R Z4630 u48 48) u112 112)⟩,⟨⟨(R Z401 u80 80),Z6326,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1780,(R Z7765 u92 92),Z1780,Z1780⟩,(R Z2865 u24 24),(R (R Z5087 u78 78) u84 84)⟩,⟨⟨(R u16 Z788 16),Z6735,(R u16 Z788 16),(R u16 Z788 16)⟩,Z2076,(R u109 Z3137 109),Z5276⟩,⟨⟨(R u88 Z1247 88),Z6960,(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u109 Z2328 109),Z3495,(R (R (R Z5567 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨Z194,Z6012,Z194,Z194⟩,⟨(R u30 Z1538 30),Z7480,(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2720 113),(R (R (R Z4821 u48 48) u87 87) u112 112)⟩,⟨⟨(R Z506 u78 78),Z6420,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1877,(R u49 Z2898 49),(R (R Z5145 u78 78) u93 93)⟩,⟨⟨(R Z933 u84 84),Z6800,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2175,(R Z3208 u94 94),(R (R Z5333 u84 84) u87 87)⟩,⟨⟨(R Z1306 u93 93),Z7027,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u113 Z2510 113),Z3620,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5779 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z7225,Z1343,Z1343⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6086,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1605,(R Z7592 u92 92),Z1605,Z1605⟩,(R Z2785 u86 86),(R Z4944 u84 84)⟩,⟨⟨(R u16 Z582 16),Z6602,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1989,Z2996,(R Z5199 u84 84)⟩,⟨⟨Z1009,Z6863,Z1009,Z1009⟩,(R u107 Z2238 107),Z3291,(R Z5393 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1404,Z7408,Z1404,Z1404⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨(R Z351 u87 87),Z6160,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1731,(R Z7695 u92 92),Z1731,Z1731⟩,(R Z2838 u87 87),(R (R Z5048 u48 48) u112 112)⟩,⟨⟨(R u16 Z732 16),Z6700,(R u16 Z732 16),(R u16 Z732 16)⟩,Z2049,Z3067,Z5244⟩,⟨⟨(R u30 (R u22 Z1113 22) 30),Z6933,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,(R u109 Z2315 109),Z3328,(R (R Z5535 u87 87) u93 93)⟩⟩,⟨⟨⟨Z141,Z5972,Z141,Z141⟩,⟨Z1439,(R Z7448 u92 92),Z1439,Z1439⟩,(R Z2676 u84 84),(R Z4733 u78 78)⟩,⟨⟨(R u65 Z449 65),Z6338,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1815 107),Z7829,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u88 Z2870 88),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6751,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2082,Z3158,(R (R Z5287 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),Z6966,(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,(R u109 Z2363 109),Z3510,(R (R (R Z5579 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1575,Z7485,Z1575,Z1575⟩,Z2734,(R (R Z4871 u48 48) u112 112)⟩,⟨⟨(R Z511 u78 78),Z6430,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1886,Z2946,(R Z5161 u78 78)⟩,⟨⟨Z959,Z6805,Z959,Z959⟩,Z2202,Z3232,(R Z5343 u84 84)⟩,⟨⟨Z1310,Z7068,Z1310,Z1310⟩,(R u113 Z2514 113),Z3680,(R (R Z5701 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5733 u48 48) u93 93) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1317,Z7079,Z1317,Z1317⟩,(R u49 Z2524 49),Z3719⟩,⟨⟨(R u65 Z237 65),Z6050,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1583,(R Z7527 u92 92),Z1583,Z1583⟩,(R u22 Z2754 22),(R (R Z4896 u48 48) u112 112)⟩,⟨⟨(R u107 Z547 107),Z6440,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u109 Z1918 109),Z2973,(R (R (R Z5178 u48 48) u78 78) u112 112)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6813,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u107 Z2226 107),Z3258,(R (R (R Z5358 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5791 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7253 u92 92),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u113 Z2557 113),Z3842⟩,⟨⟨Z310,Z6100,Z310,Z310⟩,⟨Z1625,Z7608,Z1625,Z1625⟩,Z2795,(R (R Z4986 u48 48) u112 112)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6634,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1994,(R u107 Z3028 107),(R Z5207 u84 84)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z6872,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,(R u43 Z2246 43),Z3301,(R (R (R Z5409 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5854 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1411 u92 92),Z7417,(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2646,(R (R (R Z4172 u48 48) u78 78) u112 112)⟩,⟨⟨(R u16 Z362 16),Z6210,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1768,(R Z7749 u92 92),Z1768,Z1768⟩,Z2845,(R (R Z5075 u78 78) u84 84)⟩,⟨⟨(R Z773 u80 80),Z6717,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2056,(R Z3100 u92 92),(R Z5258 u93 93)⟩,⟨⟨Z1162,Z6941,Z1162,Z1162⟩,(R u109 Z2321 109),Z3388,(R Z5544 u87 87)⟩⟩,⟨⟨⟨Z178,(R Z5992 u92 92),Z178,Z178⟩,⟨(R u30 (R u22 Z1524 22) 30),Z7463,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,Z2681,(R Z4770 u87 87)⟩,⟨⟨Z488,Z6352,Z488,Z488⟩,Z1837,(R u88 Z2881 88),(R (R Z5127 u78 78) u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6783 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2101 u112 112),Z3189,(R (R Z5304 u48 48) u112 112)⟩,⟨⟨Z1278,(R Z6996 u92 92),Z1278,Z1278⟩,(R u109 (R u107 Z2420 107) 109),Z3561,Z5622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5745 u48 48) u93 93) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1321,(R Z7132 u92 92),Z1321,Z1321⟩,(R u49 Z2528 49),Z3774⟩,⟨⟨(R u22 Z263 22),Z6070,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1587,Z7557,Z1587,Z1587⟩,Z2768,(R Z4913 u78 78)⟩,⟨⟨(R u107 Z556 107),(R Z6540 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1956,Z2984,(R (R (R Z5186 u48 48) u78 78) u112 112)⟩,⟨⟨Z993,(R Z6843 u92 92),Z993,Z993⟩,(R u107 Z2230 107),Z3265,(R Z5375 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5797 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1368,Z7288,Z1368,Z1368⟩,(R u49 Z2579 49),Z3854⟩,⟨⟨Z331,Z6120,Z331,Z331⟩,⟨(R u30 Z1638 30),Z7625,(R u30 Z1638 30),(R u30 Z1638 30)⟩,Z2807,(R (R Z5024 u48 48) u112 112)⟩,⟨⟨(R u109 Z659 109),Z6658,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2018,(R u107 Z3041 107),(R Z5228 u87 87)⟩,⟨⟨(R u30 (R u22 Z1100 22) 30),Z6886,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,(R u107 Z2272 107),(R Z3311 u112 112),(R Z5415 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5866 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1422,Z7422,Z1422,Z1422⟩,Z2651,(R (R (R Z4536 u48 48) u93 93) u112 112)⟩,⟨⟨(R u88 Z391 88),(R Z6312 u92 92),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1775,(R Z7761 u92 92),Z1775,Z1775⟩,Z2852,(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112)⟩,⟨⟨(R u16 Z779 16),Z6726,(R u16 Z779 16),(R u16 Z779 16)⟩,Z2065,(R Z3104 u92 92),(R Z5267 u93 93)⟩,⟨⟨Z1167,Z6946,Z1167,Z1167⟩,(R u109 Z2325 109),Z3488,(R Z5550 u87 87)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6006,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1529 30),Z7474,(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u113 Z2713 113),(R Z4798 u84 84)⟩,⟨⟨Z500,(R Z6410 u92 92),Z500,Z500⟩,Z1851,(R u88 Z2886 88),(R Z5137 u78 78)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6789,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u109 (R u107 Z2140 107) 109),Z3205,(R (R Z5328 u84 84) u87 87)⟩,⟨⟨(R Z1301 u93 93),Z7021,(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u113 Z2506 113),Z3585,Z5647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5763 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1326 30),Z7200,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨Z286,Z6080,Z286,Z286⟩,⟨Z1591,Z7583,Z1591,Z1591⟩,(R Z2782 u86 86),(R (R Z4932 u48 48) u112 112)⟩,⟨⟨(R u16 Z576 16),(R Z6556 u92 92),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1981,Z2991,(R Z5195 u84 84)⟩,⟨⟨Z1003,Z6857,Z1003,Z1003⟩,(R u107 Z2235 107),Z3271,(R (R (R Z5385 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5828 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1385,Z7405,Z1385,Z1385⟩,(R u113 Z2604 113),Z3866⟩,⟨⟨(R Z347 u87 87),Z6148,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7692 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2835 u87 87),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R u30 (R u16 Z685 16) 30),Z6686,(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,Z2046,Z3052,(R Z5234 u87 87)⟩,⟨⟨(R u30 (R u22 Z1104 22) 30),Z6912,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,(R u45 Z2309 45),Z3320,(R (R (R Z5527 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5956,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1434,(R Z7445 u92 92),Z1434,Z1434⟩,Z2665,(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u1 Z414 1),Z6332,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1781,Z7803,Z1781,Z1781⟩,(R Z2866 u24 24),(R (R Z5103 u78 78) u87 87)⟩,⟨⟨(R u16 Z789 16),Z6740,(R u16 Z789 16),(R u16 Z789 16)⟩,Z2078,(R u109 Z3139 109),(R (R Z5280 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88),(R Z6961 u92 92),(R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88)⟩,(R u45 Z2336 45),Z3496,(R (R (R Z5572 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6014,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 (R u22 Z1539 22) 30),Z7481,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,(R u113 Z2725 113),(R (R Z4833 u48 48) u112 112)⟩,⟨⟨(R Z507 u78 78),Z6422,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1879,(R u49 Z2902 49),(R (R Z5147 u78 78) u93 93)⟩,⟨⟨(R Z934 u86 86),Z6801,(R Z934 u86 86),(R Z934 u86 86)⟩,Z2178,(R Z3209 u94 94),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112)⟩,⟨⟨Z1307,Z7030,Z1307,Z1307⟩,(R u113 Z2511 113),Z3632,(R (R Z5698 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5780 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1353,(R Z7238 u92 92),Z1353,Z1353⟩,(R u113 Z2553 113),Z3824⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z6088,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1608,(R Z7593 u92 92),Z1608,Z1608⟩,(R Z2786 u86 86),(R Z4945 u84 84)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6616,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1990,Z2997,(R Z5201 u84 84)⟩,⟨⟨(R Z1012 u24 24),Z6866,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u107 Z2239 107),Z3292,(R Z5399 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5843 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1407 u92 92),Z7410,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨(R Z352 u87 87),Z6168,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1742,Z7726,Z1742,Z1742⟩,(R Z2839 u87 87),(R (R Z5050 u48 48) u112 112)⟩,⟨⟨Z750,Z6710,Z750,Z750⟩,Z2050,Z3070,(R Z5247 u93 93)⟩,⟨⟨(R u22 Z1114 22),Z6935,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 Z2316 109),Z3333,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112)⟩⟩,⟨⟨⟨Z162,Z5974,Z162,Z162⟩,⟨(R u30 Z1467 30),(R Z7449 u92 92),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R Z2677 u84 84),Z4743⟩,⟨⟨Z455,Z6340,Z455,Z455⟩,⟨(R u107 Z1818 107),Z7839,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u88 Z2873 88),(R (R Z5114 u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6758,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2087,(R u30 Z3171 30),(R (R Z5293 u48 48) u112 112)⟩,⟨⟨Z1255,Z6967,Z1255,Z1255⟩,(R u45 (R u43 Z2393 43) 45),Z3519,(R (R (R Z5580 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6034,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1576,Z7496,Z1576,Z1576⟩,(R u22 Z2738 22),(R (R Z4878 u48 48) u112 112)⟩,⟨⟨(R u43 Z522 43),Z6432,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1887,Z2958,(R Z5162 u78 78)⟩,⟨⟨Z960,(R Z6808 u92 92),Z960,Z960⟩,Z2203,Z3234,(R (R (R Z5347 u48 48) u84 84) u112 112)⟩,⟨⟨Z1311,Z7069,Z1311,Z1311⟩,(R u113 Z2515 113),Z3683,(R Z5710 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1318 30),Z7102,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨(R u65 Z239 65),Z6052,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1584,(R Z7528 u92 92),Z1584,Z1584⟩,Z2755,(R (R Z4897 u48 48) u112 112)⟩,⟨⟨(R u107 Z548 107),Z6442,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u109 Z1925 109),Z2978,(R (R (R Z5183 u48 48) u78 78) u112 112)⟩,⟨⟨(R Z988 u87 87),Z6815,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2227 107),Z3260,(R Z5362 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5792,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z7255 u92 92),Z1360,Z1360⟩,(R u113 Z2558 113),Z3843⟩,⟨⟨Z320,Z6112,Z320,Z320⟩,⟨(R u30 Z1626 30),Z7619,(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2796,(R (R Z4997 u48 48) u112 112)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6638,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1995,(R u107 Z3031 107),(R Z5223 u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6873,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u43 Z2252 43),Z3303,(R (R (R Z5410 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5863 u48 48) u112 112),Z88,Z88⟩,⟨Z1415,Z7418,Z1415,Z1415⟩,Z2647,(R Z4383 u87 87)⟩,⟨⟨(R u88 Z382 88),Z6298,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1770,(R Z7756 u92 92),Z1770,Z1770⟩,Z2846,(R (R (R Z5077 u78 78) u84 84) u93 93)⟩,⟨⟨(R Z774 u80 80),Z6718,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2059,(R Z3101 u92 92),(R Z5261 u93 93)⟩,⟨⟨Z1163,Z6942,Z1163,Z1163⟩,(R u109 Z2322 109),Z3413,(R (R (R Z5546 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨Z185,Z5998,Z185,Z185⟩,⟨(R u30 Z1525 30),Z7464,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u49 Z2694 49),(R (R Z4779 u48 48) u112 112)⟩,⟨⟨Z489,Z6378,Z489,Z489⟩,Z1840,(R u88 Z2882 88),(R Z5130 u78 78)⟩,⟨⟨Z883,Z6785,Z883,Z883⟩,(R u45 (R u43 Z2103 43) 45),Z3195,(R (R Z5305 u48 48) u112 112)⟩,⟨⟨Z1283,(R Z6997 u92 92),Z1283,Z1283⟩,(R u109 (R u107 Z2421 107) 109),Z3578,(R (R Z5627 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,Z7171,Z1323,Z1323⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u22 Z267 22),Z6072,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1588,Z7560,Z1588,Z1588⟩,Z2771,(R (R (R Z4916 u48 48) u78 78) u112 112)⟩,⟨⟨(R u107 Z557 107),(R Z6542 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1959,Z2985,(R Z5187 u78 78)⟩,⟨⟨Z997,(R Z6844 u92 92),Z997,Z997⟩,(R u107 Z2232 107),Z3266,(R (R (R Z5377 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5807 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,Z7398,Z1369,Z1369⟩,(R u49 Z2588 49),Z3858⟩,⟨⟨Z333,(R Z6132 u92 92),Z333,Z333⟩,⟨(R u88 Z1660 88),Z7626,(R u88 Z1660 88),(R u88 Z1660 88)⟩,Z2810,Z5025⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6660,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z2035,(R u107 Z3042 107),(R (R (R Z5230 u48 48) u87 87) u112 112)⟩,⟨⟨(R u22 Z1101 22),Z6897,(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2276 107),(R Z3315 u112 112),(R Z5416 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5867 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1423,(R Z7434 u92 92),Z1423,Z1423⟩,Z2652,Z4563⟩,⟨⟨(R u88 Z395 88),Z6320,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1778,(R Z7762 u92 92),Z1778,Z1778⟩,Z2854,(R (R Z5084 u78 78) u84 84)⟩,⟨⟨(R u16 Z780 16),Z6727,(R u16 Z780 16),(R u16 Z780 16)⟩,Z2068,(R u45 Z3121 45),Z5270⟩,⟨⟨Z1168,(R Z6949 u92 92),Z1168,Z1168⟩,(R u109 Z2326 109),Z3489,(R (R (R Z5554 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6007,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z7475,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,(R u113 Z2714 113),(R (R Z4815 u87 87) u93 93)⟩,⟨⟨Z501,(R Z6412 u92 92),Z501,Z501⟩,Z1853,Z2887,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6792,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3206 u94 94),(R (R (R Z5329 u84 84) u87 87) u93 93)⟩,⟨⟨Z1304,Z7023,Z1304,Z1304⟩,(R u113 Z2507 113),Z3586,(R (R (R Z5658 u48 48) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z7216,Z1341,Z1341⟩,(R u113 Z2550 113),Z3811⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6082,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1592,Z7586,Z1592,Z1592⟩,(R Z2783 u86 86),(R (R Z4938 u84 84) u87 87)⟩,⟨⟨(R u16 Z577 16),(R Z6564 u92 92),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1985,Z2993,(R (R Z5197 u84 84) u93 93)⟩,⟨⟨Z1004,Z6858,Z1004,Z1004⟩,(R u107 Z2236 107),Z3275,(R Z5387 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5830 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1397,Z7406,Z1397,Z1397⟩,(R u113 Z2605 113),Z3868⟩,⟨⟨(R Z349 u87 87),Z6152,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7693 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2836 u87 87),(R (R Z5042 u48 48) u112 112)⟩,⟨⟨(R u30 Z688 30),Z6692,(R u30 Z688 30),(R u30 Z688 30)⟩,Z2047,Z3063,Z5235⟩,⟨⟨(R u22 Z1105 22),Z6916,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u109 Z2313 109),Z3324,(R Z5531 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5960,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1435,(R Z7446 u92 92),Z1435,Z1435⟩,Z2666,(R (R Z4674 u48 48) u112 112)⟩,⟨⟨(R u65 Z437 65),Z6334,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1782,Z7808,Z1782,Z1782⟩,Z2867,(R (R (R Z5104 u78 78) u87 87) u93 93)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2079,(R u109 Z3143 109),Z5281⟩,⟨⟨(R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88),Z6963,(R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88)⟩,(R u109 Z2360 109),Z3498,(R (R (R Z5577 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6018,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1572,Z7482,Z1572,Z1572⟩,(R u113 Z2726 113),(R (R Z4844 u48 48) u112 112)⟩,⟨⟨(R Z508 u78 78),Z6426,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1884,(R u113 Z2928 113),(R (R (R Z5152 u48 48) u78 78) u112 112)⟩,⟨⟨Z936,Z6802,Z936,Z936⟩,Z2197,(R Z3210 u94 94),(R (R Z5336 u84 84) u87 87)⟩,⟨⟨(R u30 Z1308 30),Z7031,(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u113 Z2512 113),Z3635,(R (R Z5699 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5781 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z7244,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2554 113),Z3826⟩,⟨⟨Z300,Z6090,Z300,Z300⟩,⟨Z1617,(R Z7595 u92 92),Z1617,Z1617⟩,Z2787,(R Z4946 u84 84)⟩,⟨⟨(R Z613 u80 80),Z6618,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1991,(R u43 Z3005 43),(R (R (R Z5203 u48 48) u84 84) u112 112)⟩,⟨⟨(R u22 Z1044 22),Z6869,(R u22 Z1044 22),(R u22 Z1044 22)⟩,(R u107 Z2240 107),Z3294,(R Z5402 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5844 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1408 u92 92),Z7412,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2617 113),Z3883⟩,⟨⟨Z353,Z6174,Z353,Z353⟩,⟨Z1754,Z7728,Z1754,Z1754⟩,Z2840,Z5052⟩,⟨⟨Z764,Z6712,Z764,Z764⟩,Z2052,Z3073,(R (R Z5253 u48 48) u112 112)⟩,⟨⟨(R u30 (R u22 Z1115 22) 30),(R Z6936 u92 92),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,(R u109 Z2317 109),Z3351,(R (R Z5538 u87 87) u93 93)⟩⟩,⟨⟨⟨Z164,Z5978,Z164,Z164⟩,⟨(R u30 Z1468 30),(R Z7450 u92 92),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R Z2678 u84 84),(R (R Z4746 u48 48) u112 112)⟩,⟨⟨Z459,Z6346,Z459,Z459⟩,⟨(R u107 Z1819 107),Z7845,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u88 Z2875 88),(R Z5115 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6760,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2088,(R u30 Z3173 30),Z5296⟩,⟨⟨Z1267,Z6968,Z1267,Z1267⟩,(R u45 (R u43 Z2394 43) 45),Z3524,(R Z5586 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1580,Z7498,Z1580,Z1580⟩,Z2748,(R (R Z4884 u48 48) u112 112)⟩,⟨⟨(R u43 Z531 43),Z6434,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1888,Z2968,(R (R (R Z5167 u48 48) u78 78) u112 112)⟩,⟨⟨Z982,Z6810,Z982,Z982⟩,Z2204,Z3235,(R Z5348 u84 84)⟩,⟨⟨(R u30 Z1312 30),(R Z7072 u92 92),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u113 Z2517 113),Z3689,(R (R (R Z5712 u48 48) u93 93) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5743 u48 48) u93 93) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1319 30),Z7103,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨Z244,(R Z6062 u92 92),Z244,Z244⟩,⟨Z1585,(R Z7529 u92 92),Z1585,Z1585⟩,Z2762,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R u107 Z551 107),Z6446,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1943,Z2979,(R (R (R Z5184 u48 48) u78 78) u112 112)⟩,⟨⟨Z991,Z6833,Z991,Z991⟩,(R u107 Z2228 107),Z3263,(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1362,Z7280,Z1362,Z1362⟩,Z2575,Z3847⟩,⟨⟨Z323,Z6116,Z323,Z323⟩,⟨(R u30 (R u16 Z1628 16) 30),Z7620,(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,Z2797,(R (R (R Z5007 u48 48) u93 93) u112 112)⟩,⟨⟨(R u45 Z634 45),Z6650,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2006,(R u107 Z3033 107),(R (R Z5224 u87 87) u93 93)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z6874,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u107 Z2270 107),Z3305,(R (R (R Z5411 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5864 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1416,Z7419,Z1416,Z1416⟩,Z2648,(R (R Z4450 u48 48) u112 112)⟩,⟨⟨(R u88 Z385 88),Z6300,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1771,(R Z7759 u92 92),Z1771,Z1771⟩,Z2848,(R (R Z5079 u78 78) u84 84)⟩,⟨⟨(R Z775 u80 80),(R Z6721 u92 92),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2061,(R Z3102 u92 92),(R (R (R Z5263 u48 48) u93 93) u112 112)⟩,⟨⟨Z1164,Z6943,Z1164,Z1164⟩,(R u109 Z2323 109),Z3418,(R Z5547 u87 87)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6002,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 (R u22 Z1527 22) 30),Z7466,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,(R u113 Z2708 113),Z4782⟩,⟨⟨Z495,Z6388,Z495,Z495⟩,Z1849,(R u88 Z2884 88),(R (R (R Z5133 u48 48) u78 78) u112 112)⟩,⟨⟨(R u22 Z894 22),Z6787,(R u22 Z894 22),(R u22 Z894 22)⟩,(R u109 (R u107 Z2129 107) 109),Z3198,(R (R Z5306 u48 48) u112 112)⟩,⟨⟨Z1284,Z7011,Z1284,Z1284⟩,(R u49 Z2499 49),Z3579,(R (R Z5633 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5756 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1324 30),Z7191,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨Z269,Z6074,Z269,Z269⟩,⟨Z1589,Z7565,Z1589,Z1589⟩,Z2774,(R Z4917 u78 78)⟩,⟨⟨(R u107 Z558 107),(R Z6546 u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1962,Z2986,(R Z5189 u78 78)⟩,⟨⟨Z998,(R Z6846 u92 92),Z998,Z998⟩,(R u107 Z2233 107),Z3268,(R Z5381 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5808 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1371,(R Z7401 u92 92),Z1371,Z1371⟩,(R u113 Z2602 113),Z3859⟩,⟨⟨Z335,Z6138,Z335,Z335⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z7629,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,Z2813,Z5032⟩,⟨⟨(R u16 Z682 16),Z6662,(R u16 Z682 16),(R u16 Z682 16)⟩,Z2043,(R u107 Z3044 107),(R Z5231 u87 87)⟩,⟨⟨(R u22 Z1102 22),Z6903,(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2277 107),Z3317,(R (R Z5521 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5868 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1428,Z7441,Z1428,Z1428⟩,Z2659,(R (R Z4602 u48 48) u112 112)⟩,⟨⟨(R u88 Z398 88),Z6322,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1779,(R Z7764 u92 92),Z1779,Z1779⟩,Z2857,(R (R Z5085 u78 78) u84 84)⟩,⟨⟨(R u16 Z782 16),Z6733,(R u16 Z782 16),(R u16 Z782 16)⟩,Z2072,(R u109 Z3134 109),(R (R Z5272 u48 48) u112 112)⟩,⟨⟨(R Z1172 u24 24),Z6954,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2327 109),Z3493,(R (R (R Z5561 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z6010,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 (R u22 Z1536 22) 30),Z7479,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,(R u113 Z2718 113),(R Z4819 u87 87)⟩,⟨⟨Z505,Z6418,Z505,Z505⟩,Z1856,Z2893,(R (R Z5144 u78 78) u93 93)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z6796 u92 92),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2155,(R Z3207 u94 94),(R (R Z5330 u84 84) u87 87)⟩,⟨⟨(R Z1305 u93 93),Z7026,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u113 Z2508 113),Z3613,(R Z5662 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,(R Z7217 u92 92),Z1342,Z1342⟩,(R u113 Z2551 113),Z3818⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6084,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1604,(R Z7589 u92 92),Z1604,Z1604⟩,(R Z2784 u86 86),(R Z4939 u84 84)⟩,⟨⟨Z579,(R Z6566 u92 92),Z579,Z579⟩,Z1988,Z2994,(R Z5198 u84 84)⟩,⟨⟨Z1005,Z6860,Z1005,Z1005⟩,(R u107 Z2237 107),Z3277,(R (R (R Z5392 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5831 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1403,Z7407,Z1403,Z1403⟩,(R u113 Z2613 113),Z3875⟩,⟨⟨(R Z350 u87 87),Z6156,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7694 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2837 u87 87),(R (R Z5047 u48 48) u112 112)⟩,⟨⟨Z724,Z6696,Z724,Z724⟩,Z2048,Z3065,(R (R Z5242 u48 48) u112 112)⟩,⟨⟨(R u30 (R u22 Z1112 22) 30),Z6932,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,(R u109 Z2314 109),Z3326,(R (R Z5532 u87 87) u93 93)⟩⟩,⟨⟨⟨Z139,Z5970,Z139,Z139⟩,⟨Z1436,(R Z7447 u92 92),Z1436,Z1436⟩,Z2671,(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R u65 Z440 65),Z6336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u43 Z1789 43),Z7822,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2868,(R (R Z5108 u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2081,(R u109 Z3145 109),Z5282⟩,⟨⟨(R u88 (R (R Z1251 u86 86) u87 87) 88),Z6965,(R u88 (R (R Z1251 u86 86) u87 87) 88),(R u88 (R (R Z1251 u86 86) u87 87) 88)⟩,(R u109 Z2361 109),Z3500,(R (R (R Z5578 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6026,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1574,Z7483,Z1574,Z1574⟩,Z2731,(R (R (R Z4854 u48 48) u93 93) u112 112)⟩,⟨⟨(R Z510 u78 78),Z6428,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1885,Z2942,(R (R (R Z5160 u48 48) u78 78) u112 112)⟩,⟨⟨Z941,Z6803,Z941,Z941⟩,Z2201,Z3220,(R (R Z5339 u84 84) u87 87)⟩,⟨⟨Z1309,Z7033,Z1309,Z1309⟩,(R u113 Z2513 113),Z3637,(R (R Z5700 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5782 u48 48) u112 112),Z35,Z35⟩,⟨(R (R Z1355 u92 92) u94 94),Z7246,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2555 113),Z3828⟩,⟨⟨Z308,Z6092,Z308,Z308⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7596 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2790,(R (R (R Z4947 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6620,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1992,(R u43 Z3009 43),(R Z5204 u84 84)⟩,⟨⟨Z1068,Z6870,Z1068,Z1068⟩,(R u107 Z2241 107),Z3297,(R Z5405 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5846 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1409 u92 92),(R Z7413 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2626,Z3884⟩,⟨⟨Z357,Z6182,Z357,Z357⟩,⟨Z1755,(R Z7743 u92 92),Z1755,Z1755⟩,Z2841,(R (R (R Z5068 u48 48) u78 78) u112 112)⟩,⟨⟨Z767,Z6714,Z767,Z767⟩,Z2053,Z3077,Z5255⟩,⟨⟨Z1160,Z6938,Z1160,Z1160⟩,(R u109 Z2319 109),Z3357,(R (R Z5540 u87 87) u93 93)⟩⟩,⟨⟨⟨Z172,Z5980,Z172,Z172⟩,⟨(R u30 Z1471 30),(R Z7451 u92 92),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R Z2679 u84 84),(R Z4751 u78 78)⟩,⟨⟨Z483,Z6348,Z483,Z483⟩,(R u107 Z1827 107),Z2877,(R (R (R Z5122 u48 48) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6779,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2091,(R u30 Z3176 30),(R (R Z5298 u48 48) u112 112)⟩,⟨⟨Z1275,Z6970,Z1275,Z1275⟩,(R u45 (R u43 Z2395 43) 45),Z3540,(R (R (R Z5603 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6044,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1581,Z7500,Z1581,Z1581⟩,(R u22 Z2749 22),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u107 Z542 107),Z6436,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1889,Z2970,(R (R (R Z5173 u48 48) u78 78) u112 112)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6811,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2206,Z3236,(R Z5349 u84 84)⟩,⟨⟨(R u30 Z1313 30),Z7077,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u113 Z2521 113),Z3691,(R Z5716 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15054 ok15054)
