import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s28907 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3383707) (lf 1126030756914511954) (lf 106505)) (node (lf 131404458745999) (lf 7895981175048344272936) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 1071945231530573838) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452495) (lf 9224119711366920847372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82209907429036952849072140) (lf 8855148807692109463576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 10805493786) (lf 14564384969) (lf 14564384969)) (node (lf 8523833435) (lf 765702099425329172) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882882575) (lf 9371846792941266337816) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056829) (lf 9150666034429723279432) (lf 1056829) (lf 1056829)) (node (lf 17114587343) (lf 1126007669787672644) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 93466407550998) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123400) (lf 8043681221830785957916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 738678858701897736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 74774709698568) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 1125990074984349732) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926016521) (lf 7600770206279531741200) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 9150503887250951602216) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 141298653020180) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991998988336) (lf 882783596853755918) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238650343447) (lf 9150341748868272947224) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 1157555957124677668) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227553884) (lf 91267384262676) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319057) (lf 9371927857734559154200) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9298276018015710412876) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 1157552661139882058) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 91264968343578) (lf 3244315) (lf 3244315))) (node (node (lf 59926403964965) (lf 6346436652957855711262) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162635) (lf 141296371941384) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3227987) (lf 1062940778772971558) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95118293082253) (lf 9298077826646756917264) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058213) (lf 7527055302971760164908) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429617172) (lf 137449758998548) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980418773) (lf 7231889366900686536718) (lf 16980418773) (lf 16980418773))) (node (node (lf 972878685320454280) (lf 7895990173451506008088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1157554857747251238) (lf 6241869853) (lf 6241869853)) (node (lf 140204578824415) (lf 108859570569236) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 161631833489447) (lf 8855148809891132719132) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 9372081009808703979598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906709733) (lf 141302814392424) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 8781397866791225835556) (lf 3457321) (lf 3457321))) (node (node (lf 130304812884133) (lf 7600869293167915466782) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 882794047046451212) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1044909888260341768) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178857) (lf 1044928579018309674) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1216014783430770703) (lf 7600761203478323494936) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655849) (lf 8043699245025388494892) (lf 3825655849) (lf 3825655849)) (node (lf 122060287959238) (lf 90170758299674) (lf 122060287959238) (lf 122060287959238)) (node (lf 69826975031351) (lf 130849265860628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127537679366701088780) (lf 7896026202248525037592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1157554858015686698) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 130849803452436) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678565896) (lf 8043564128240474112028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 9372063014101892137072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1071984270166769830) (lf 7231754255613330292744) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359035) (lf 9224263839749136498724) (lf 3359035) (lf 3359035))) (node (node (lf 61026049777679) (lf 7600977379558972555294) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1157515273717448718) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 76971317051404) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 107760059039812) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 172045) (lf 3539327) (lf 1126030756914577518) (lf 172045)) (node (lf 8781505959783715618958) (lf 7379517376979811090472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 1125988427059118094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 9224254819355742208012) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059469) (lf 6346436649659320827928) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576050203) (lf 8043618181331607306286) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 1157516374705487908) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140411) (lf 90165456699412) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 104464343359630) (lf 7896134288639582126104) (lf 104464343359630) (lf 104464343359630)) (node (lf 1564861) (lf 9372062992111659581512) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 108862456348742) (lf 778321) (lf 778321)) (node (lf 3211543) (lf 1126007667169984534) (lf 3211543) (lf 3211543))) (node (node (lf 1342104577880981547) (lf 9371864809538799108124) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181424653697099) (lf 882794046778015752) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052579048063176) (lf 1071931485487054856) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195211) (lf 8781415882289246978086) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261243017) (lf 7527046280379342618640) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 8855364989270316662824) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 141300532297748) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107185) (lf 1071934784021889038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1252030385236410391) (lf 7379472332187444281368) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 765703206922960934) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498287898684) (lf 93463991631892) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 125905692598437) (lf 6198817663272125448220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 111061479899210) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 909834881834975258) (lf 3391773) (lf 3391773))) (node (node (lf 90671650296583557193433100) (lf 6862945487022662680606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 88520081440780) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 882780299258789896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 1071947978699030566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 94568470151309) (lf 9298086833846011674640) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685058213) (lf 9371729710346070769708) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 93469293232150) (lf 1761367) (lf 1761367)) (node (lf 138555109966004) (lf 882783600209592334) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 50031738740763) (lf 9297942723055982067736) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 8043699252721969889338) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1125991177113255974) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1071967769371164692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 9298140915524447191126) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 141303082827884) (lf 1941733) (lf 1941733)) (node (lf 3260715) (lf 765702102109732900) (lf 3260715) (lf 3260715))) (node (node (lf 8707709976289488486564) (lf 9371765731446508404766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1157536164304470028) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 76967290503180) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244399) (lf 1125993373518938154) (lf 3244399) (lf 3244399)))) (node (node (node (lf 113811198828687) (lf 6198817661073102192664) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 122060287959238) (lf 141298653020186) (lf 122060287959238) (lf 122060287959238)) (node (lf 13872528070710259286072) (lf 91262015455252) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120957017759884) (lf 9371765728147973521432) (lf 120957017759884) (lf 120957017759884)) (node (lf 12819292335) (lf 9372062984415078187066) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 141298653642794) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 765702099425329174) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 7896026204447548293148) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 88520216551438) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 639585915622244360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 9224281854147646013476) (lf 3440961) (lf 3440961))) (node (node (lf 131403519221931) (lf 8855364983772758523934) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 1157518572252381198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 6125057699778824273932) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506553) (lf 1044943973120802886) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 565269) (lf 6420169578360718196752) (lf 565269) (lf 565269)) (node (lf 3288702993) (lf 9371783751342576058408) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 8657256468) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762097385646) (lf 1044912086343893004) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252850316) (lf 6862945483724127797272) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 9298077843139431333934) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 1157533966891794468) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 90167872618516) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1318945) (lf 9298086838244058185752) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9298122895628379537484) (lf 2105535) (lf 2105535)) (node (lf 1056861) (lf 1071965573770756166) (lf 1056861) (lf 1056861)) (node (lf 3326231) (lf 130849266352150) (lf 3326231) (lf 3326231))) (node (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 909815644542287880) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579047833768) (lf 8560027915313891016712) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342667) (lf 8781532975879558823974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109962438312073) (lf 8043564121643404345360) (lf 109962438312073) (lf 109962438312073)) (node (lf 1532087) (lf 9371909852132142661672) (lf 1532087) (lf 1532087)) (node (lf 6107603027) (lf 17247649812) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464106941382832) (lf 7231862345302922264590) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48929945346069) (lf 9371720692151699734552) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 137453853442267) (lf 891803996489564198) (lf 137453853442267) (lf 137453853442267)) (node (lf 139105067180253) (lf 909834881834975252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1026919682631073957) (lf 6715326497336932417564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459212463857270853) (lf 8855419053356566134862) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 141303082745938) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 111058593857562) (lf 3490079) (lf 3490079))) (node (node (lf 130304007577771) (lf 8043555122140730982430) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 141296639590412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 891787498513547272) (lf 62129722466349) (lf 62129722466349)) (node (lf 3318163) (lf 8707746001783609655338) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828892453732493) (lf 9298275985030361579536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161687) (lf 8043618180232095678508) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641470535) (lf 17247649814) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135043460841767092) (lf 1071934784022396942) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1270064576834289691) (lf 7600869289869380583448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 9298086856935755857978) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 891806195512819754) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 129749620506644) (lf 1056893) (lf 1056893))) (node (node (lf 126456052433063) (lf 6862963500321660567580) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200129735) (lf 9372026971011221946454) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876133) (lf 1126030759531855982) (lf 1876133) (lf 1876133)) (node (lf 3440941) (lf 882795692421578788) (lf 3440941) (lf 3440941))) (node (node (lf 8707709976289488437388) (lf 7822257243650597011486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1157555955514064908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 765688905285664780) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375473) (lf 7453376426261984362564) (lf 3375473) (lf 3375473)))) (node (node (node (lf 927837191354318991) (lf 6715326495137909162008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 8043744281021662281772) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 141300532297754) (lf 8120901719) (lf 8120901719)) (node (lf 1153058409375531192) (lf 111055640674324) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1302559) (lf 8043618169236979400728) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9371864833728054919240) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 909834887673495620) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1125990074983677974) (lf 3514795) (lf 3514795))) (node (node (lf 97318121808009) (lf 7527109337371195686940) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 141303082745889) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 74768267247624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3547567) (lf 90167872995364) (lf 3547567) (lf 3547567))) (node (node (lf 96218744414351) (lf 8043744273325080887326) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1157533965415399438) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 8707601870102859120652) (lf 132507192058063) (lf 132507192058063)) (node (lf 3375485) (lf 1071967769908330570) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 2751602697) (lf 9371648630159615164432) (lf 2751602697) (lf 2751602697)) (node (lf 7583703057) (lf 9150485872852442087464) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 141298250317844) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695761) (lf 1125976880844521484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004497941) (lf 7822176175558769311768) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845889723) (lf 9298086850338686091310) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 90168611192868) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045110511911098) (lf 909818389160312852) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270353) (lf 9150548914451132366872) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9371927886321861476428) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1126008769299300422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 90167872618522) (lf 3473689) (lf 3473689))) (node (node (lf 128655344107691) (lf 9371927859933582409756) (lf 128655344107691) (lf 128655344107691)) (node (lf 128656686547147) (lf 1157554855733985288) (lf 128656686547147) (lf 128656686547147)) (node (lf 15906726091) (lf 747672310437429256) (lf 15906726091) (lf 15906726091)) (node (lf 3539277) (lf 909818389697478694) (lf 3539277) (lf 3539277)))) (node (node (node (lf 24740957921293) (lf 8043618164838932889616) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387141674337476628) (lf 9372026945722454507560) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 46734814781461) (lf 7919116308) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 738668412133474318) (lf 1007699) (lf 1007699))) (node (node (lf 101165808427144) (lf 7379481339386699038744) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107373) (lf 8043744286519220420662) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 91264968343585) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747998) (lf 1126007667169984532) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1368103) (lf 7600770212876601507868) (lf 1368103) (lf 1368103)) (node (lf 125358017413317) (lf 9150666037728258162766) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892581) (lf 137449758998610) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 137447141720090) (lf 3260711) (lf 3260711))) (node (node (lf 103915460059277) (lf 7600842271570151194654) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 747686058225090572) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314162220) (lf 1062924286098554888) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3473761) (lf 9224263843047671382058) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43433863553039) (lf 6198808653873847435288) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292327) (lf 9298059827641410191404) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 141303216979990) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 91262015422484) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069845) (lf 7379517368183718068248) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 9298122885732774887482) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 141298653347882) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 127551268519956) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241189) (lf 9297933718055750565916) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9298239996915272777818) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 630578715964833800) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 882795694837497892) (lf 3359023) (lf 3359023))) (node (node (lf 25841409253391) (lf 9150422816960100646942) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 88520215658510) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 76973732954124) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3482023) (lf 9224281871739832057924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 26939175854089) (lf 7600770210677578252312) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622761) (lf 9371909854331165917228) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 17247649818) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 130849265893396) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870927) (lf 8043681219631762702360) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 8855401035659521736776) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 1157552660737228868) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 91267384262678) (lf 3244303) (lf 3244303))) (node (node (lf 128104447385737) (lf 8855274910680699322396) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 725157614459142152) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 765686706262409224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227975) (lf 9224416962136467374116) (lf 3227975) (lf 3227975))) (node (node (lf 131403384971407) (lf 9371927861033094037534) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 141296774299662) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 6272640659568023879692) (lf 132507191861423) (lf 132507191861423)) (node (lf 3473789) (lf 1071986461069115474) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 172041) (lf 3408255) (lf 1071984262582747240) (lf 172041)) (node (lf 7010555477762724118670) (lf 8855211866882985787432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 1157555955648282638) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 765688907970199564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429036952849072136) (lf 9150296712871999160344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 9372080991117006307372) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 17247944730) (lf 16711885015) (lf 16711885015)) (node (lf 8523833403) (lf 882795691481792532) (lf 8523833403) (lf 8523833403))) (node (node (lf 52231030431767) (lf 7600977376260437671960) (lf 52231030431767) (lf 52231030431767)) (node (lf 466993) (lf 9298239987019668127816) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 1157562556342026308) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 891820483057057814) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 9150485866255372320796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 747686057956655112) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 1125974681820758024) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 7231889380094826070054) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926082057) (lf 7895918111459421437968) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 9298077839840896450600) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 107762944606228) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991730552880) (lf 891790796242714638) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47830836387863) (lf 9297915701458217795608) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 141298250989604) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227553852) (lf 1125991174495322132) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1351717) (lf 9372026936926361485336) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 9372062994310682837068) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 1157554860163170378) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 91267384262682) (lf 3277083) (lf 3277083))) (node (node (lf 59926403964941) (lf 6420223629252828135454) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 1125988426656464904) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 765686708946944008) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 1071947978161930278) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 1548469) (lf 7600842279266732589100) (lf 1548469) (lf 1548469)) (node (lf 14564368581) (lf 17247191062) (lf 14564368581) (lf 14564368581)) (node (lf 16980418741) (lf 765690007481827342) (lf 16980418741) (lf 16980418741))) (node (node (lf 32437673631771) (lf 8043564126041450856472) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1071947981584711718) (lf 6241820749) (lf 6241820749)) (node (lf 140204578824383) (lf 1126008766681628692) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631833538599) (lf 9150296715071022415900) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 9372026969911710318676) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908965) (lf 1126027460996972648) (lf 1908965) (lf 1908965)) (node (lf 3162411) (lf 747687706016137252) (lf 3162411) (lf 3162411))) (node (node (lf 130303739076749) (lf 8043591150937750011934) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1157532865769537548) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1062924286769856520) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211625) (lf 1062942977796227114) (lf 3211625) (lf 3211625)))) (node (node (node (lf 96217938927759) (lf 7895909108658213191704) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 8855355984270085161004) (lf 3825655833) (lf 3825655833)) (node (lf 122060287959238) (lf 141298250317850) (lf 122060287959238) (lf 122060287959238)) (node (lf 2039929) (lf 7919026196) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 8043600154838469885976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 1071950180607967274) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 1126030756914511892) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 9372081028500401651824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 630578720125583368) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 909817290185850916) (lf 3350935) (lf 3350935))) (node (node (lf 91277957943850287122137102) (lf 8043699237328807100446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 747686058359308302) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 738667307118837772) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 1126007667170099268) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 303117) (lf 7600743184681767469072) (lf 303117) (lf 303117)) (node (lf 3288719405) (lf 9371765736944066543656) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1157562552718147598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017710) (lf 909804096046317580) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 97316511015049) (lf 6420223625954293252120) (lf 97316511015049) (lf 97316511015049)) (node (lf 67624193450011) (lf 9297996778346138517550) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 1157518573728776228) (lf 14564368537) (lf 14564368537)) (node (lf 139105067163835) (lf 1044925280483049492) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 122056529404046) (lf 8043708241229526974488) (lf 122056529404046) (lf 122056529404046)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 1056863) (lf 141300532396102) (lf 1056863) (lf 1056863)) (node (lf 3227927) (lf 1071967769371164694) (lf 3227927) (lf 3227927))) (node (node (lf 163830319906859) (lf 8043708243428550230044) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459003467) (lf 1157532865501102088) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052579048063144) (lf 74774709747720) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 765703204037279782) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92369178460297) (lf 9371720687753653223440) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686377) (lf 9150512894450206359592) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 111061479538708) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 78073244581902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252047977422454807) (lf 7527046284777389129752) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 9298059833138968330294) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 1157518573862993958) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980599021) (lf 1071950177184858132) (lf 16980599021) (lf 16980599021))) (node (node (lf 125906229469349) (lf 6346391615862070296604) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167980613) (lf 9150548944137946316878) (lf 5167980613) (lf 5167980613)) (node (lf 1810593) (lf 141300801126474) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 107757643005978) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307651596) (lf 7379454321087469649950) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 76974471151628) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8781532959386884407304) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 9224443984833743274022) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112160656195725) (lf 9371909838938003128336) (lf 112160656195725) (lf 112160656195725)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 141300532297750) (lf 48934106587207) (lf 48934106587207)) (node (lf 138555109834932) (lf 9224254820455253835790) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1270046982769180699) (lf 9371729699350954491928) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564735) (lf 9298077849736501100602) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1157562554328760358) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708313116862) (lf 111058593857556) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100067236446375) (lf 7379454319987958022172) (lf 100067236446375) (lf 100067236446375)) (node (lf 127007486189767) (lf 9371927891819419615318) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 1126029660020228204) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 765702104525652004) (lf 3309867) (lf 3309867))) (node (node (lf 8707655931444491223180) (lf 7379535385880762466334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1157552656979132428) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 76967558938636) (lf 139104396091565) (lf 139104396091565)) (node (lf 3285391) (lf 1044928579958013994) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95668115996815) (lf 6346391613663047041048) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825541145) (lf 8855364991469339918380) (lf 3825541145) (lf 3825541145)) (node (lf 14899929286) (lf 107762944606234) (lf 14899929286) (lf 14899929286)) (node (lf 113643749955258445145505848) (lf 93461307146260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120958896832669) (lf 7379535382582227583000) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819292319) (lf 7600977402648716738632) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1157562554597195818) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 882795691481792534) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824393) (lf 8043600157037493141532) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 10805583892) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 7231763262812585050120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 1044925280483426340) (lf 3473729) (lf 3473729))) (node (node (lf 97318524477583) (lf 9150512888952648220702) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 882794047180668942) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 6272631652368769122316) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539321) (lf 1126008766682021958) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 565285) (lf 6862891436130552741904) (lf 565285) (lf 565285)) (node (lf 7583703085) (lf 7600959370658021179432) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 17247191060) (lf 7583965261) (lf 7583965261)) (node (lf 9372022478413690945710) (lf 1062926485121810444) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252850312) (lf 7379454317788934766616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107371) (lf 7896134300734210031662) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 909817295487451172) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447770) (lf 1125990074983677972) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270367) (lf 9371873814539030609944) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9371909871923351961676) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 1157555959406379078) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 882795691481792538) (lf 3375385) (lf 3375385))) (node (node (lf 129205167038635) (lf 8855419025868775440412) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 1157536164036034568) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052578913616040) (lf 738665113598590984) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 882796794349125670) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294652559497) (lf 8855220860888101011472) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12483739828) (lf 9298140890235679752232) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 141302814277652) (lf 6107619411) (lf 6107619411)) (node (lf 9445818463007429755056) (lf 7305649321597894688782) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107210772) (lf 6641611576436974796824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 9150512902146787754038) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051466) (lf 1157533967026012198) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513899808129212) (lf 107757643005972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125355869667493) (lf 6862900449926877265948) (lf 125355869667493) (lf 125355869667493)) (node (lf 117111747322053) (lf 9150566958536455831630) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 141303216980050) (lf 2105553) (lf 2105553)) (node (lf 3162407) (lf 129749620506650) (lf 3162407) (lf 3162407))) (node (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 141296639623180) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 909801897023062024) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 8781532978078582079530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1171471) (lf 9372062961325334003728) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 9371783753541599313964) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 141302814277654) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523817079) (lf 1071934784559497230) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9371873833230728282170) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1157533967294447658) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 130849266352148) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 7895981168451274506268) (lf 1384489) (lf 1384489)) (node (lf 126458200178887) (lf 9298276023513268551766) (lf 126458200178887) (lf 126458200178887)) (node (lf 15369543845) (lf 1157562559160598638) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325))) (node (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 88520082243596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 882782497342128140) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408241) (lf 9224263857341322543172) (lf 3408241) (lf 3408241)))) (node (node (node (lf 113261375897743) (lf 6862900447727854010392) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639145) (lf 8855401020266358947884) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 111061479538714) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 5503139860) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 7527172385566955733016) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 8855365006862502707272) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1157536168062566468) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 765703198936973334) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 7600896313666168111132) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 17247944737) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 74768535683080) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178821) (lf 1125990074984054820) (lf 3178821) (lf 3178821))) (node (node (lf 131403384971431) (lf 8855419026968287068190) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439695047) (lf 909815644944941070) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058031) (lf 8781388846397831544844) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391869) (lf 1126010965705277514) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 4899086345) (lf 6420178585559972954128) (lf 4899086345) (lf 4899086345)) (node (lf 11879702701) (lf 9298059825442386935848) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 91270269943828) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695729) (lf 1125976880844816396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 7895963151853741735960) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610987) (lf 9371873826633658515502) (lf 138001528610987) (lf 138001528610987)) (node (lf 52232909905947) (lf 141298250694692) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052309766652090) (lf 91264968343572) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319071) (lf 9298122867041077215256) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9150666036628746534988) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1157562556476244038) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 1125990074983677978) (lf 3490073) (lf 3490073))) (node (node (lf 128655344124075) (lf 9372026939125384740892) (lf 128655344124075) (lf 128655344124075)) (node (lf 128657491853515) (lf 1071945231127920648) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726059) (lf 8781397851398063046664) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 909818392113397798) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42333143965709) (lf 8043681215233716191248) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363464596172608667668) (lf 9298275998224501112872) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762089264516544363790356) (lf 10805493780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582613) (lf 7231871352502177021966) (lf 16980582613) (lf 16980582613))) (node (node (lf 118757994471560) (lf 7527055291976643887128) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 91268122820646) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 909835981346619412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324087980348211239) (lf 7822131141761518780444) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125358554284229) (lf 9298239990318203011150) (lf 125358554284229) (lf 125358554284229)) (node (lf 1925349) (lf 141304022384722) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 6272640672762163413028) (lf 3309863) (lf 3309863))) (node (node (lf 130303739125901) (lf 8043564129339985739806) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1157516373094875148) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441399271468) (lf 1071931485487513608) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3490145) (lf 909820588720734250) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43433863667727) (lf 6420169582758764707864) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465954168998) (lf 9371846803936382615596) (lf 104465954168998) (lf 104465954168998)) (node (lf 65427317907479) (lf 10805493782) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440148023) (lf 108856348950548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 7527091320773662916632) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 9371909862027747311674) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1044928582843695146) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 1126027458379579412) (lf 2105593) (lf 2105593))) (node (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9298276025712291807322) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 630578716099051528) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 9224254832549881741348) (lf 3391797) (lf 3391797))) (node (node (lf 61026049810471) (lf 9297996769550045495326) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 88520215674894) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 1125976880844013580) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3506545) (lf 1044942872669470788) (lf 3506545) (lf 3506545)))) (node (node (node (lf 44531361898505) (lf 7822131139562495524888) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622745) (lf 9371927868729675431980) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 141302814277658) (lf 5973286937) (lf 5973286937)) (node (lf 8389615707) (lf 7919058964) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 8855337958876459368472) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 9150548940839411433544) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 1157554859760517188) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 1125991174495322134) (lf 3293455) (lf 3293455))) (node (node (lf 6789194545579406164104) (lf 9150422815860589019164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 1157503178686709768) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 882780298318872584) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260743) (lf 1062939679932645412) (lf 3260743) (lf 3260743))) (node (node (lf 105015105872015) (lf 9150666011339979096094) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1044923633766301710) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 747674509460684812) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506557) (lf 129750291808338) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 303113) (lf 3441023) (lf 1126027458379694184) (lf 303113)) (node (lf 8781505959783715651750) (lf 8855220874082240544808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 88520216461326) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407143362735) (lf 882782498282045452) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 82209907429036952849055752) (lf 9297870665461944008728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 7600878309163263246382) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 137449758998554) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 891802890870751252) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798358) (lf 9371864807339775852568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 9372026963314640552008) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 909835987185123398) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 107757643005974) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 9371846795140289593372) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1157516372826439688) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 738665108095549448) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 7305676356389798494246) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 8043492064049366286352) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 9371864816135868874792) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 141300398063636) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279994892218925104) (lf 909805195020632078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447000599) (lf 9371702677753190219800) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 9372026952319524274228) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 1125990077601628196) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227422780) (lf 882798990016725012) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3020234789) (lf 9372062965723380514840) (lf 3020234789) (lf 3020234789)) (node (lf 2105505) (lf 9372081008709192351820) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 1071967772794011722) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 1125991174495322138) (lf 3293467) (lf 3293467))) (node (node (lf 33538124849165) (lf 6641584558137745408030) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 1157562552315494408) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 765686711362863112) (lf 16846250155) (lf 16846250155)) (node (lf 3293523) (lf 91267384623142) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552868493) (lf 8043708236831480463376) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482917) (lf 8855220876281263800364) (lf 1482917) (lf 1482917)) (node (lf 14832804037) (lf 90170758299670) (lf 14832804037) (lf 14832804037)) (node (lf 16980287669) (lf 882783597793673230) (lf 16980287669) (lf 16980287669))) (node (node (lf 50029859676187) (lf 8855220865286147522584) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1157555957258895398) (lf 8389369941) (lf 8389369941)) (node (lf 140203773386943) (lf 111056177938452) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100617059377319) (lf 9297870667660967264284) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 9372081013107238862932) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241477) (lf 1157562558757945448) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 7231889378995314442276) (lf 3195179) (lf 3195179))) (node (node (lf 130304812884109) (lf 7896026205547059920926) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 891801246301208588) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1071931486024613896) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178861) (lf 1071950177185185834) (lf 3178861) (lf 3178861)))) (node (node (node (lf 113810124972175) (lf 8043483061248158040088) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 9150503889449974857772) (lf 8120639543) (lf 8120639543)) (node (lf 14899937495) (lf 91270269943834) (lf 14899937495) (lf 14899937495)) (node (lf 66528440295481) (lf 137447140933652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736230924) (lf 9150404799263056248856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 1157555957527330858) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 137447141720084) (lf 3285391) (lf 3285391))) (node (node (lf 101716168335525) (lf 8043591149838238384156) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 9372081032898448162936) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 630578722541502472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 8707773020082839044132) (lf 3375425) (lf 3375425))) (node (node (lf 97318524510375) (lf 9371864810638310735902) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330831) (lf 1157516373229092878) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 882782497342177292) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 1126007667170394180) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 565261) (lf 7895891089861657165840) (lf 565261) (lf 565261)) (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 10804707348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 909804098462236684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 6641584554839210524696) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924883483) (lf 7600977388355065577518) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885001) (lf 882795697723179044) (lf 16711885001) (lf 16711885001)) (node (lf 139105067032763) (lf 1062939679260966932) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122058542678175) (lf 8855364980474223640600) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564849) (lf 8855365009061525962828) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1157552660871446598) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 127550328815638) (lf 3277079) (lf 3277079))) (node (node (lf 163831125213227) (lf 8043735265026314502172) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459019851) (lf 891801246032773128) (lf 181425459019851) (lf 181425459019851)) (node (lf 8855486620552901755048) (lf 7231862342004387381256) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260747) (lf 9224137740059081523238) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109961364504713) (lf 7527055287578597376016) (lf 109961364504713) (lf 109961364504713)) (node (lf 1499317) (lf 8855401018067335692328) (lf 1499317) (lf 1499317)) (node (lf 14027399313) (lf 111059332055060) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107210014928) (lf 1125977980355641358) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1252047979033116695) (lf 7600833261072361553944) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 9371846809433940754486) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051466) (lf 882796797234806822) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 16980599005) (lf 93466407550996) (lf 16980599005) (lf 16980599005))) (node (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704851525) (lf 9298122896727891165262) (lf 5704851525) (lf 5704851525)) (node (lf 1777873) (lf 1157562556744679498) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 107760058925082) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307602444) (lf 8043537107742221467678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 141296639574028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 882780301674709000) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 1125991174495977510) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112161729937549) (lf 9150666003643397701648) (lf 112161729937549) (lf 112161729937549)) (node (lf 31339772698647) (lf 9371765739143089799212) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 111061479538710) (lf 48934106587159) (lf 48934106587159)) (node (lf 136354744402100) (lf 909805195557945358) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 1270064574955225115) (lf 6715425574329711493144) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341815) (lf 9371864826031473524794) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 882798996258062378) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1126010965704917012) (lf 2105473) (lf 2105473))) (node (node (lf 126455515512999) (lf 8043537106642709839900) (lf 126455515512999) (lf 126455515512999)) (node (lf 117661570236615) (lf 9150666042126304673878) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906676901) (lf 1157562559026380908) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 7305793448880598712356) (lf 3326251) (lf 3326251))) (node (node (lf 8707709976289488486540) (lf 7527109338470707314718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1157554856002420748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 738667307118788620) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309935) (lf 1071950177722286122) (lf 3309935) (lf 3309935)))) (node (node (node (lf 113260302041231) (lf 6420178589958019465240) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639529) (lf 9298086849239174463532) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 141300398063642) (lf 1777753) (lf 1777753)) (node (lf 13872528070709319761976) (lf 107756703137812) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 990895282853224588) (lf 7600896311467144855576) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 9150503904843137646664) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 891820489163980868) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 90165456699414) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335497) (lf 9371765730346996776988) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 91270270689318) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 639585919380340744) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506497) (lf 1062939679261343780) (lf 3506497) (lf 3506497))) (node (node (lf 131403519221903) (lf 9298086841542593069086) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 1157532865903755278) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090799) (lf 7231862344203410636812) (lf 132507192090799) (lf 132507192090799)) (node (lf 3187075) (lf 1062960569982271562) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1122313) (lf 7600761199080276983824) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 7822320299542938452008) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 90170758299668) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 1071933684510769164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674638256168252833928) (lf 7527028270378879615000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845873339) (lf 8043708253324154880046) (lf 16845873339) (lf 16845873339)) (node (lf 51133398278171) (lf 1157536165915082788) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663447738) (lf 765703198936973332) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270365) (lf 7896161310237346398232) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 8855419052257054507084) (lf 1548465) (lf 1548465)) (node (lf 729121) (lf 108862456643654) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 909817289648668698) (lf 3408153) (lf 3408153))) (node (node (lf 102266259734699) (lf 9150566931048665137180) (lf 102266259734699) (lf 102266259734699)) (node (lf 1053962173398221003) (lf 88519813513224) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040960235) (lf 9224110701968642834440) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 891803991187963942) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 7896026197850478526480) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371927866530652176424) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 141303082745876) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1007735) (lf 7453223274187839537166) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210760) (lf 6715398552731947221016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216330) (lf 909818394999078950) (lf 137453719216330) (lf 137453719216330)) (node (lf 69827243729007) (lf 1071964470836232212) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 125356406538405) (lf 7379409283991684235292) (lf 125356406538405) (lf 125356406538405)) (node (lf 125907840344261) (lf 9298140911126400680014) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 10805493842) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 7919517722) (lf 3211559) (lf 3211559))) (node (node (lf 95119232770189) (lf 6862972508620426952734) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 738678858970333196) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868396) (lf 8781559980984648679432) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3408225) (lf 882798993372381226) (lf 3408225) (lf 3408225)))) (node (node (node (lf 25840603766799) (lf 9372080975723843518480) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544570728470) (lf 8855337969871575646252) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003847) (lf 141303082745878) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1125977980356444174) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 8043591147639215128600) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 8043735281518988918842) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 909820594022334506) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 7919517716) (lf 1056881) (lf 1056881))) (node (node (lf 26940786663461) (lf 8043555121041219354652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9372062999808240975958) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 137449758998646) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 8707745998485074772004) (lf 3506477) (lf 3506477))) (node (node (lf 26941189349391) (lf 8043618172535514284062) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1125988426924900364) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 76971317035020) (lf 139104127393965) (lf 139104127393965)) (node (lf 3441009) (lf 909834882371895364) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1187857) (lf 7379409281792660979736) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 9150548925446248644652) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 141300800765978) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 127550328356884) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696870935) (lf 7600959361861928157208) (lf 34636696870935) (lf 34636696870935)) (node (lf 9371806279240076607646) (lf 9150512912042392404040) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 107762944720964) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 891803990382395414) (lf 3383707) (lf 3383707))) (node (node (lf 101716168319113) (lf 7822257242551085383708) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 137449759055994) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 738665108095533064) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439))) (node (node (lf 105015105904783) (lf 9150566932148176764958) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 1157536164438687758) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 738667312621846540) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 127551268520018) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 22541666230281) (lf 6862900443329807499280) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 141298384551956) (lf 14027448525) (lf 14027448525)) (node (lf 62129722499121) (lf 78067070566414) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 8043537104443686584344) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856939) (lf 9298140893534214635566) (lf 16845856939) (lf 16845856939)) (node (lf 52232909840411) (lf 1157552658589745188) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 1062940778772611092) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 9371909843336049639448) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 9298239989218691383372) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 141300800831562) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 765703198936973338) (lf 3522841) (lf 3522841))) (node (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 128657491869899) (lf 1157555955245629448) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846282987) (lf 747672312853348360) (lf 16846282987) (lf 16846282987)) (node (lf 3457359) (lf 9224281855247157641254) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217707533) (lf 9150485859658302554128) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 9372062974519473537064) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731860) (lf 8658010132) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980582581) (lf 747675608972312590) (lf 16980582581) (lf 16980582581))) (node (node (lf 118759605141657) (lf 7600842268271616311320) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 9371927874227233570870) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 141298384912422) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 108857154650132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1324087980348211239) (lf 7895918118056491204636) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125358554316997) (lf 9298276019115222040654) (lf 125358554316997) (lf 125358554316997)) (node (lf 1925351) (lf 1157554862176436328) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247))) (node (node (lf 97318390243469) (lf 8855220868584682405918) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 765700456734605324) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 74774710206472) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 8707773023381373927466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1216014782356914191) (lf 6862891440528599253016) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1515577) (lf 7600977387255553949740) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 17247944726) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 111055640641556) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069837) (lf 7600878297068635340824) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1157552658992398378) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 129750291808276) (lf 2105585) (lf 2105585))) (node (node (lf 57727112224777) (lf 6862972507520915324956) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9372063002007264231514) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 891802891676336164) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810447) (lf 9371783745845017919518) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330891) (lf 88520215707662) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298226494919463764140) (lf 738667307118805004) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539313) (lf 1062957271447388228) (lf 3539313) (lf 3539313)))) (node (node (node (lf 26939175837705) (lf 7895918115857467949080) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 141303082745882) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 137447140966420) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431771) (lf 9150485864056349065240) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 9298122893429356281928) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 1157555959272161348) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 882798990016725014) (lf 3375377) (lf 3375377))) (node (node (lf 8560118009301034123428) (lf 9297996768450533867548) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 88519813005320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 909801896485748744) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293511) (lf 1071946879187402788) (lf 3293511) (lf 3293511))) (node (node (lf 131404458746023) (lf 9372026940224896368670) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 1157552657113350158) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 8781397853597086302220) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539325) (lf 1126029657402867794) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 565257) (lf 3506559) (lf 1126029657402949740) (lf 565257)) (node (lf 8781505959783715651726) (lf 7379508369780556333096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 141296774594574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 882782500697964556) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 79724190736521) (lf 9371657641756916432920) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064422427) (lf 9371765740242601426990) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 141304022384666) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 909817289648668692) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550765582) (lf 7822347312344609701912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9298276015816687157320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1157536168196784198) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 107760058925078) (lf 3522833) (lf 3522833))) (node (node (lf 1342104577880981547) (lf 8043699236229295472668) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 50033081294923) (lf 765700456466169864) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 74772293795848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162443) (lf 765703201621360678) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261177481) (lf 9371657637358869921808) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 7896134297435675148328) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 108862456250388) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 78070828662798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 6420241640352802766872) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 9372080995515052818484) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961290) (lf 1157562554194542628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 909820588183601172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 8043744299713359953998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 1157555959674814538) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 891820483057057818) (lf 3375389) (lf 3375389))) (node (node (lf 59926403915789) (lf 6715371534432717832222) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 725157614727577612) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 9224137723566407106568) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 1125991174495682598) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552966797) (lf 9150512881256066826256) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 9297942734051098345516) (lf 12416622757) (lf 12416622757)) (node (lf 120960776315076) (lf 141298250317846) (lf 120960776315076) (lf 120960776315076)) (node (lf 138555109966036) (lf 8781532962685419290638) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 50031738724379) (lf 9150368770466037219352) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 141298385207334) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118423230) (lf 1044946171204288532) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 127005338443943) (lf 9371657643955939688476) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167328839) (lf 8855419057754612645974) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241445) (lf 1157555961956515948) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 7453250307880231714852) (lf 3244331) (lf 3244331))) (node (node (lf 6936768500368374268044) (lf 8043600158137004769310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 909815644810723340) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1125974681821560840) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211631) (lf 93466407878698) (lf 3211631) (lf 3211631)))) (node (node (node (lf 113811198713999) (lf 9371648634557661675544) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 9298077842039919706156) (lf 3825639449) (lf 3825639449)) (node (lf 14497276102) (lf 141298384551962) (lf 14497276102) (lf 14497276102)) (node (lf 13872528070710259417144) (lf 90162369609748) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103364831715468) (lf 9297978751853001097240) (lf 103364831715468) (lf 103364831715468)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 93469293854762) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 5503139862) (lf 3318163) (lf 3318163))) (node (node (lf 92919941079177) (lf 6863008536317934354460) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 88520082333708) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 639585915219591176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 909817292601770020) (lf 3408193) (lf 3408193))) (node (node (lf 97318524510351) (lf 8043708244528061857822) (lf 97318524510351) (lf 97318524510351)) (node (lf 100948774286038799349235726) (lf 765700456868823054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 76971317084172) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473785) (lf 909835981883523142) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 303125) (lf 5829873768000938803216) (lf 303125) (lf 303125)) (node (lf 7583703087) (lf 9297996775047603634216) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 10804740116) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762365821102) (lf 9224281840953506480140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674566190327676371080) (lf 6715371531134182948888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091626) (lf 8855355985369596788782) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564270233) (lf 1157532867380150308) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 1071946878649925652) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 999903581619609742) (lf 9150512885654113337368) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564833) (lf 9298086866831360507980) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1157554859894734918) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 129749620506646) (lf 3293463) (lf 3293463))) (node (node (lf 163831125229611) (lf 9371900838335818137628) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416455883) (lf 1157533965012746248) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 738665111182671880) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293515) (lf 882796791933206566) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109962438246537) (lf 7600842263873569800208) (lf 109962438246537) (lf 109962438246537)) (node (lf 1532085) (lf 9150548923247225389096) (lf 1532085) (lf 1532085)) (node (lf 50033618231379) (lf 10805198868) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107209818288) (lf 78070828711950) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13745439023113) (lf 7895981166252251250712) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427466) (lf 1157532867514368038) (lf 122060556427466) (lf 122060556427466)) (node (lf 16980598973) (lf 1125993373518610452) (lf 16980598973) (lf 16980598973))) (node (node (lf 98967590600869) (lf 6641539521041959993372) (lf 98967590600869) (lf 98967590600869)) (node (lf 5704884293) (lf 9371909873022863589454) (lf 5704884293) (lf 5704884293)) (node (lf 2105561) (lf 141302814277714) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 1126007667169984538) (lf 3490077) (lf 3490077))) (node (node (lf 97318390292645) (lf 6862963501421172195358) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 88520081457164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 9224254817156718952456) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 882798990956462122) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112161730035853) (lf 9372026932528314974224) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 10805198870) (lf 48934106488855) (lf 48934106488855)) (node (lf 138553767657652) (lf 909805197973864462) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 1270064576834273307) (lf 7379508360984463310872) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 8043708259921224646714) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 1157532867782803498) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 127550328815636) (lf 1056895) (lf 1056895))) (node (node (lf 126456052383911) (lf 9371702679952213475356) (lf 126456052383911) (lf 126456052383911)) (node (lf 126457663258823) (lf 9298239994716249522262) (lf 126457663258823) (lf 126457663258823)) (node (lf 1876165) (lf 141303217045614) (lf 1876165) (lf 1876165)) (node (lf 3391789) (lf 7453367401470543560740) (lf 3391789) (lf 3391789))) (node (node (lf 8707709974640019669132) (lf 7600896314765679738910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1071945231396356108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 747674506507747340) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342703) (lf 1125993373519233066) (lf 3342703) (lf 3342703)))) (node (node (node (lf 113261375783055) (lf 6641539518842936737816) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 108862456250394) (lf 5973401685) (lf 5973401685)) (node (lf 16712016089) (lf 108856348983316) (lf 16712016089) (lf 16712016089))) (node (node (lf 990895282853224588) (lf 7896044216647034552344) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 9298077857433082495048) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1157533969039278148) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 90167872618518) (lf 3482023) (lf 3482023))) (node (node (lf 128104447402121) (lf 7379535384781250838556) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 93469293944874) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 639585921796259848) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522881) (lf 1071946878650302500) (lf 3522881) (lf 3522881))) (node (node (lf 105015105904807) (lf 8043735266125826129950) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 891801246435426318) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 738667310205927436) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 1071967769371230282) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1677860873) (lf 8043483056850111528976) (lf 1677860873) (lf 1677860873)) (node (lf 7583703081) (lf 7896107275837910876200) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 90168610816020) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 76973733462028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946361877) (lf 7600815246673852039192) (lf 1946361877) (lf 1946361877)) (node (lf 12819325099) (lf 8855364992568851546158) (lf 12819325099) (lf 12819325099)) (node (lf 51133398212635) (lf 90165456699425) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860663316666) (lf 882796790993436692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270361) (lf 8043744270026546003992) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9298140910026889052236) (lf 1548449) (lf 1548449)) (node (lf 1056849) (lf 141300532691014) (lf 1056849) (lf 1056849)) (node (lf 3424537) (lf 90165456699418) (lf 3424537) (lf 3424537))) (node (node (lf 128654538801323) (lf 9298140883638609985564) (lf 128654538801323) (lf 128654538801323)) (node (lf 119860593524939) (lf 1157552656710696968) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846266603) (lf 6272640657369000624136) (lf 16846266603) (lf 16846266603)) (node (lf 3490125) (lf 891803993603883046) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1946296333) (lf 9371765723749927010320) (lf 1946296333) (lf 1946296333)) (node (lf 11363464596172608667668) (lf 9298239969427482083368) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 130852689133588) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 738668409717555214) (lf 974931) (lf 974931))) (node (node (lf 84628054252200188107194376) (lf 6862972505321892069400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 9371900852629469298742) (lf 12685107381) (lf 12685107381)) (node (lf 137453853434058) (lf 1157536166049300518) (lf 137453853434058) (lf 137453853434058)) (node (lf 69826975227999) (lf 107760058925076) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125356406571173) (lf 7526983236581629083676) (lf 125356406571173) (lf 125356406571173)) (node (lf 116561924391109) (lf 9371927887421373104206) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 17247944786) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227943) (lf 137447141425178) (lf 3227943) (lf 3227943))) (node (node (lf 130303739125925) (lf 7379481342685233922078) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 1157515273583230988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639371844329504812) (lf 909801899438981128) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3440993) (lf 891806190211219498) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43432789811215) (lf 5829873772398985314328) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 9150485875051465343020) (lf 12416639143) (lf 12416639143)) (node (lf 47834326425623) (lf 130852689133590) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 90162369576980) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025429) (lf 6863008534118911098904) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1157536166317735978) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 137447141425172) (lf 2105599) (lf 2105599))) (node (node (lf 31338833174565) (lf 8855211860285916020764) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9372081014206750490710) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 141304022384758) (lf 15638257863) (lf 15638257863)) (node (lf 3522861) (lf 8781532974780047196196) (lf 3522861) (lf 3522861))) (node (node (lf 26941189316623) (lf 8855274911780210950174) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534087) (lf 1157562552583929868) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007368016167116) (lf 1062926485121302540) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457393) (lf 909834884787814468) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9346855575561) (lf 7526983234382605828120) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 9298122878036193493036) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 10805198874) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 129749620047892) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915351) (lf 7822320290746845429784) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 8043744296414825070664) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 141300398178372) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 91264968343574) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 8043618171436002656284) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 725156514947497992) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 747672307484491784) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 1044925281423130660) (lf 3211591) (lf 3211591))) (node (node (lf 131404458746027) (lf 9298140884738121613342) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 88520216166414) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 9224110704167666089996) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441021) (lf 1126027458379579474) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 40133852274697) (lf 7526983229984559317008) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 93469293232148) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991999184944) (lf 738668406630416398) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3557007381) (lf 8855193843688383250456) (lf 3557007381) (lf 3557007381)) (node (lf 1126004373065261226) (lf 9298239972726016966702) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626072694859) (lf 1157554857613033508) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 1071947978161569812) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319065) (lf 8855419023669752184856) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 1044946175029739594) (lf 1827025) (lf 1827025)) (node (lf 3195163) (lf 909818389160312858) (lf 3195163) (lf 3195163))) (node (node (lf 24741897609229) (lf 9372080982320913285148) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 88519813808136) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 9224119709167897591816) (lf 16040943819) (lf 16040943819)) (node (lf 3195219) (lf 1044926379995054118) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5167620109) (lf 7600977371862391160848) (lf 5167620109) (lf 5167620109)) (node (lf 1515701) (lf 9372080988917983051816) (lf 1515701) (lf 1515701)) (node (lf 12544200348022960848916) (lf 17247944724) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16711852213) (lf 747675611388231694) (lf 16711852213) (lf 16711852213))) (node (node (lf 972878685320454280) (lf 7822203197156533583896) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1157552658723962918) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 1071965570347876372) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 161631296618535) (lf 8043492070646436053020) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 9372062995410194464846) (lf 1630279) (lf 1630279)) (node (lf 15705358564) (lf 1157555961688080488) (lf 15705358564) (lf 15705358564)) (node (lf 3424553) (lf 747687703600218148) (lf 3424553) (lf 3424553))) (node (node (lf 103915460010125) (lf 6862999530218191224862) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1157518572118163468) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873069) (lf 1125974681821265928) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539297) (lf 909820591136653354) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1216014783430656015) (lf 7379400274593406222360) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655861) (lf 7896125292435443646508) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 137449758998550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 5503107092) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 7822239225953552613400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1062942981353209898) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 1126029657402867732) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678582280) (lf 7600842270470639566876) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877828) (lf 9298276037806919712880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 6124949611188743929864) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 891802894092255268) (lf 3359031) (lf 3359031))) (node (node (lf 34637770711055) (lf 8043681222930297585694) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 738678859104550926) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007367613317292) (lf 747674506507763724) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3252619) (lf 1071964470836346948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 44531361882121) (lf 8043492068447412797464) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416524441) (lf 9298239971626505338924) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 141303216979994) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 747687700647411732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 9298059816646293913624) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 9371909869724328706120) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 141300398473284) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 93463991631894) (lf 3408145) (lf 3408145))) (node (node (lf 8560118005452542083208) (lf 9371783744745506291740) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 88519813021704) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 74772293779464) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342663) (lf 9224443983734231646244) (lf 3342663) (lf 3342663))) (node (node (lf 131403384938639) (lf 7527046293573482151976) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1157554856136638478) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407411798191) (lf 747674511876603916) (lf 131407411798191) (lf 131407411798191)) (node (lf 3359103) (lf 130849803452498) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p28907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a14610c55f02a11b961cf80f3002e30841c587890f1a1b8437287090e4602a4068824b050a41b2610c19d01e6000c0038005184240d4616828520da092c05487090dc241c2836c245046540d675383bd1d4930b606881870e931c8c3e58748889f093406980750006001c00280c7089e0164024804b033a0e7c61084a10dee3aa2610cc211d0e0ef47414c2183a630847588ea51d723a5c0ee85a31d6a157429f8129029930861de85531d323b3475381dd09363b2260fcc1f18420c9a37bc389206a0632227c4c1018e093406980f300ea000c00380050092012c0ce839f089e12847448e9b1d663b5c2a9906507c23b4c24dc59d0aba14fa227c49301e6005c03d8119000641b41de8ec51d3230b4753849b030e1d1437086f70e12018405583d50892113c8348ebaa0db000c0038ea51d623ae40c385a30e8a0e7437083d50dee018205fc11f091e02fa835c11f017d41a62af8352a0cb018481cc3891f7b1bdc3f787889f631b7c3bc4f558ab614fa2dcc2b5210d093612680f30032005c2dc87c5800600046ec47ad80c21cdc36fc7df0df114462a9853e88bf169c1ce428f8b460e72126c019002e03cc2dc906b01a601e403a824d03a607840ef80590a22117c14780d300060014845428f802e0464147838c88a7114c2268518851f000c00087890f1a1b8437287090e460a3a22fc4a1094a006400b85b9003601d4002804900960e7c36f845f0eef0d0c386c7770dc21e241c446df836a3e04285c5a50a15117e0038fb5000600147e4870d0dbe117c7db470d8aa63d2236fc53f0b3a3aaa288c0d3000e0014024804b0a2206d47ac83bd1ecd14467df83bd1f690a3e06880a9054e0a3c28888010ec116e6129870c8a170a740cd43878b3a14fa126d0390032005c079906504a641ac0698075000e00141268f55094201240258387036a06ec7bd43879f6a0f2c7e1424d803241bc12682b520d603cc1c3445f8ab63f321c3c0050002000c08c80790032005c8328fbd01a601d483f424da072130400280010006046403c906b0032005c07990651f7a093c12680d3210e144407286f50e521cb43d686eb0dde1d9c3ca907d003203cc7d886d50a26142c00c801701e64194129807b00ea001c0008005070e41b436f87c50b723d5422f90690155117e1ed84a108bd0e1e1c383ac9f6301847b2c6f90dc61cdc09f4f558092012c7d881b503763d541de8f64a0730064079908d054e40e2846d06b003203cc81c80010006046403c8019002e419428886f50ec2093c0698075000a422c14746bf8d9e13b435f508b8c72012475481b51d1140e681c80d0a1131b3c35f45118e4e1d9428850878da2133418380e50ece42163fa8728a1071b543119081860e1f5c3ec876a9f7b0ac40d4874f0ea61bac37787670e5a1446288907c9f633ec40e183c11e8d3ec67de83bd1f611ebe0e18136894f034439186e50f1a0e32227c457089e129c28c87af10021eca83fd07f009540e681c871ea0ff0e7c2dd4739836a0122386c0a90e1a1b9439c8140a0fb09341278306a0f7154429f479b90021e6a83cc74320ef1fb43e25075a06a0e2a835d06b003241ce0ec903920e31d140c5506f8f8a1b7c836c733027d41ae0798017003207648328253033a01d40698003000201246ec50698e1a1b9439c813ea0cf1d6c3ae86eb0dda1d9c39583070a2314440725065827602a4831c73920c31f2c3864b418dba1b6436b8b410bca2cea82ec5290a4212c2501c1390dba1b6436b85290a420c8c1888a030b3a1a4c34a829d20ba1824305820307fa12ba3bec7b10ef9417e0ec818ea0bb280c29c905b8b3a1b6436b901f0d29281636e86db1409416622b8c5c8dd31ba43a65057871a40d40c750558dd21cf2829c73d068e413e374877ea0431fbc37b500d8dba1b6c2c4858b06aa054c1a1813f0efa1ec439d4a4786aa0d5c19c8cfe940b15a42b58b4c8f171f7c3c54a038db21b5c810869320421b6436b904f20a61a5414e8a0319fa15440098ca09407280c2a48cd9027240341888323040a1b7418f8d310a861544697817d193618540ac8a04940714a429084af0a8615242a8863706320c8c0e48139062208146a486dd0dae280c64e8cdd0342076c5248a47148a178c520838f1485280e18f8323027205f430a8a0302b2328a501c6dd0db21b5c5028a371472280c2f485b314520e3c50f5053a08e408429f50518a9e14fa827d0210a9e412e29f90478a72411c825504d877a0cf2825d0371936003c61850478a7240dc82350498c6e33a2823c6371946003c61f50458dba1b6482247a58f621e923d1c7cb0f4541160db85d8a087076c0c5504183c2050a81fcd4f07b2345a81ec5390dba1b6c299852f0aae0dfc2c9503b810e01ba81cd015027d2cfe32d8b3ea06f1b6c36c82450c912a7e819838c948f1b7436c8a9f148d40d63a590338f621e3a818c3a3071504f637087350279408636c86d70b4640848128696a05f0f64816c38d20570d1c814d01b0f111dce3f68772a04f0ccc1e64a9f8dba1b642d885b3153d40962948521095d291e52385ad1489408e1298140a04314ec80fc6db0db240761178648a0371fbc3bb47478fbe1d1a80cc143202f1d1480ac7ef0e69404e1ec8346a0231b7436b81f30c15403e0ed818ea01b34cc0ed8cbca01714cc297834906f9) (q (ReplayFast.packedGroup 6 0x13741d6c04701d90c06054830901e6005c00a8001000e000c08c807b00f206a483f810910ae047443780eb0972135426d84dd09be21fc43d8877110a0c0436890b70cfe1a943fb87f90dda1bbc3d48795087e12841d6442f88de10bc28c843b21771ed485cc7f50f4d42de165887301960b84173871f10e2221c370825f0d9e1c2418380ab0eda11bc27587bb8de21eec28c44a785c642dc4394301898602a41658109002a0004003811900f6005c00d80f3035241fc18082a310e6032c17082e705c61c7c4388887089e1b8402c8709015611bc27586610a321ecc3da86f50dd61ffc3c986bb075a129425350b785960ba41788871110e42d6367875c815303cc00b8015000a0004003807b00f2006400d81a920fe042442b811d10ea21a405482c101d6136c26e84df213221dc442886b21670acc83350ad898616c481a47518db21b6c36e88851106220426282b308ea16bc22081ad0f521f943a850998582088c84c8127008e323c0c190938afe0cf2054c015000a00040038003023201ec03c8019002e006c07981a920fe042443a886910ae21bc05490ad05420c5416282c910d6221483388772162428c7418183066a424a858c33321463a0a856c11d01d60c9c26e84df044621dc442886b055e419a849c5870ca141c62368481091a121c43e888310f609a426281f2a0cf13242d99035835a0ec43aa87978f7a1e5a74bc3072112305e3b28bab90021ffa054c003000a1b3436b86d90db6221c4428883055e09a411d875b0dd61d9c18382d305b2032c054871f0fde1c224d3c6cd0dae1b6436d8887110a220c16e89a5855e09a411b4109802a005c0d4907f00a6046c084810b05de0c2428d850301d609324d1c8b900b223d24d0c6590cc22462430cf7309423da23aec2a304be08da395c8cb00b2244a2dcc8b500b2237216ac8b300b22342126c85b00b2218211bc23b060e1d6c3fa876683e71b4c22087a70dd61ed43f0851908b619a20d4c0f3002e006403c811900a6000c000800503e619cc126825d06160c4c83785b910d209e4139886f10e20ab48488ca9053e061411b875d20ce1bb416a875110da06a40c8886a8b730c4c185825d04f609fc13a90931352269c4d2829f055a061411b875d20ce1bb416a8751134606a40c889a0849b07cc12680f30036005c00c80790232000c0038001000a005481a907f10d221d42dc8bad1ba637345d58ba91b9e154c0b181690e560c9c60b824510dd305e16582ad182e21ec26380e50e521bac3b3830704d2220c6e8c48d0ce1305e15682cb090e0ccc43b84cb01ca1ca43758767060e09a433888828e57427c15c81b310e60a346e847218fbe1c822dcc015002e40d4079801b000a00040038003023200640f9907f10ea21a41268079215a0b2c1868e97048a05ec0c18c170ac6161c12c888310e2099439585b910f619144424e97802a00140008003023201e400b801910d2006c43a830d059621bc1568e970306161c4418269211d3a5e00b886f055a0b2c0698079023201d400180070002001439c80491d2e3a94146887305c221c412f908e9d2f005c00c88690252006c43a86730232000c0038001002a3a5c19e904d20e20f2425184b510fd3a5e03a80d3002e006c43a801910d2000c00380151d2e012a395c475098e11043d387a90dd61bb43f0872b0cda0bf407250ad802a005c81a80d32159323e6478c8d064d42b600b801910d219cc03a8003000e00148598e83215a01240dc82b921623a02856cc1518320c9c111822b00a221ac44083c907963a3435990aca1671ce40248223037e19cc60f829f21630a344394de98a8a0cea0f9c24d01e6006c00b801900a6000c0008005002a07cc6f4830b20de42c44348dcf02ca3732858c31d215f09fc852c9ab213b123c05d4de983e6093407980170032046400180070002001400a9035213a41fc4348de9214a09146e650ad8b5e22126f4d0af024e425c6fb8de90b4a42b2857cddb2152373a856c29b215707bc0cd50a98532096411950a78abe14fa850c5970bb94276079907f10d2427485050a59b9a428e2a88136a1432eb46e98dcd1752373c2a98163064e427e1208136a13b41fc84c886f055a427416388850da21334072872f0de21fec352509d975a088c5d48326a137154c09b509984460afc0938bb5976e2ed4193509784460afc09381c6a1230ab48485071855a3a5c43d84c701ca1cac37687a9087d3a5e2128487066641c474b4ca5994a329c19350958fca1d7283ec5a50a7d40d6029811b021240d4063907ca1270a9c12e827b04fe09d44d289a721230b34847d067046d42362a0853ea1170afc1118326a10f15342a983cca0ff047c05c507d861e014c08582ef0a3a13e4281906b11860164485507182d20e0a837c11b02114196243842506660e0a81ac30f00a6042c17282ef0a3a140c8358e8591da016445b4ca9935209fc4394c1d8e5e0c1c378876c9837306c60e8326985b228c05f8a1a936f32a465583268dcb16747aa444f936e02fc43641f3849a034c07980750006001c002844f0092012c0da839f1d263a0c73f850b077a074c0f98e871d1e0f84832444f849a034c079801700ea113c024804b033a1b941cf8003000e00147448e811d0639fc1de8e8707161e243c786e10dce1c243a580ab0152062c22b824b03a6) (ReplayFast.packedGroup 6 0xc03d8079002e006c08580bf01720464029886f02fe074c10e84a706da21c4227824f1105113e05f811d0216005c03c81190006001436982690602113c439806105761be419386e30db21c2c44280ab055e1d721b6c21d028a080c10481810aaa16841b6444f84d21b4c08e830110e60aec19386d70db21b74443888511020b6432c82af0bc60bcc35f424f823a1b6c2c3832703061544162813682ff21bc08e81190792113c0bf852520e2221416480ea82ff21bc4d3841f023a037c43e817f215e220c369824e82ff037c43e886f10e205fc44186d3060221cc3ad88598576138608e80ea82ff107c2c38381069643040a88223214605fa21dc43b10ed093e127875b0a6d093e13486d309c213d4280887f110e195c16e824f04a221cc2dcc2a30d0a16e2128c11d05760b84193424f85ba09a43698223045621ac44082ab0bca3a5a06fc41f023a13ec1a4853707020dfc26d84dd212502e608e80b8817f042c054801b002e006403c81190006000405f825d01be094444989ab129609ec14180ff140e093c50c425184ba09e413f8281119e21d442f885b11f9037e05f825d021602a400b801900f204640018001002a037c738886910b2015407f80571116225c82f8251055a22341388de2a0bf107c18f831b0d9e1b4c36a88a51142227c3038e858b0218c2738c31d213928562a9813481bf02fc08580a9002e01e40018001000a037a42dc0ff049f0ab4369825081c3016402b886c81bf09fc139827906360c2c12e811900ea014c7338dcb02ca1ce47348e6b0406076445a885b1166093c156908e817f042c054801b002e006403d81190006000400a80df017e224c4d5894b20d60404236848b0922285450c84c70da6038205fc0df021602a400b80190006001c0028015017e21a402a8057111639c444b4e7785c60c9a738cc0f1cce304c7368553026a04cc10d82bf064e0ba46f1c88f014e226c608c481178713ec1a484689347086c0e6489186660dfa3d4c4f50a6d0f261e4813a8ec3076409f901720bd0bd620f84f505ea305c29b838f0e6b121c19e470989e614da319c6dd085618ca373cbc117860c9a370c33309ae0f3a2bec57d06db15fc29f41fd89ea107c188830f09a20e3c29b840b08120db40fe818087ff1b7431943c980b2015c22742f5899e134419e424d9832305419340df8f52042c054801b002e01e408c80750006001c000800501be21d402a88b9049a0874384889105ab0bc417182e92179037e05480750006000400280df049b399c3b08dca827721e402a88bc81bf268c188830f0f52042c054801b002e006403c807500a6000c0038001000a0054384819d1cce39b46e58c110e72070c0258e6b073e10941de83c91ce2093406f83d5182e0ffc1c4851d0a020e043c482f502d21b841258e690e6a076409d424d802e01e408c8003000a074c0c5874b0dce1e3c1c48057094e21ba06fc2cb0232093416a8de3055a037c2468729218e1bac1348e6f8ece0c1a4d1c0a900ea000c00080051cde39dc4d180491b9539de6318761176539be05480750006001c00080050e12088c448cc0f1cce304c4488dca8e9b18542f543ff883e39dc188830d06d20ffc73a86331cf2077430a88c485eb0f5400180071cda005418682f521820a141b4818d1cde1d3482783429bcb029c46e4de386220b2c08c824d05aa0ab406f87290dd61d9c1838269215e431a60bc41f218a14da45ac87100aa22d24d1c12718c2422a448c1bf064d1ea600a907e8ec3049c024472b830637a4789472782f6060c2ac81508e1301246f1909b1bc9042e02987a9021516e635d82f3982e0c1a148c1270305042e148906f0612046c085851b01d5042e08d805302150a4683782f305de0bac172831105961c2408d80a90036005c00c80790232000c00085b9112621644528891111e222c36782a700b2037c44b87270e52140c20f86f50dd61d843b3830704ca2284148848d0d0a19e429b889d09a6228a2dcd06f0e12046c054801b002e01e402980030002005484885b90a06042a2dcc2f305de0bac172830d059604642dc89a30e563a1412686cf054e037c39486eb0ece0c1c13290c70b0e09140c150c7921e01644635091a0de0bbc17582e50e12005c03c80530006000400290910a06431a85ed0bd1201431e08d810aa18b0d9c20450c3881210342cf860aa183107c1c0834b02a20602848c1190b723a1412682d504be4242837c05320dd249636786d3124942fe37987bea17b1b3c60e50af8b0e19c260ec8d9119e0c04475470980a6005438487a9861641ba3aec47102111c7e37687e281c3038428c87290fea1ed2384c11b017110be25d842e84a3307406f41a98ece032e3fa874e8153006c00b801900f201ec08c80530006001c00280f3035202a41858313063a41bc128885710d209e4139828110de21c444186d30602032c38f86e10e1202ac075875b8972135426d887f10f610be271842e86030b343ae4251863a005485741098da608ec3ad86eb0ece1f8418382510cd102a60d480f30036005c00c807900f6000c0038001000a005483f810910ae21a443a811d01520c241868311060203ac26d84dd09be21ec43b8885216e049c43582b30f5142de7418183206b150c19e47a9898642b4440842b0b0a18cc2d59034887f167c29f443b823a))) (q (q (ReplayFast.packedGroup 6 0x23f409588f708ea042415788ff09be0c4c270417f850209cc13c831f04ba04ac11b817f18220f2447088d3123211d408482ab055e22bc48d824f05460644477424f8502246413988e106360c4c1858203040e059430381c70392247402385d10cb20cf47ac417f850209cc13c831b06260c2c12e88d111ba243c48386d308ea0c0408488ed05560abc456817f122108de08e8449014e0f2446e88e508ea07cc20f86d309721314261836d11ce236c27a838f182e102c1e783cd0c0e011c2e788e9026e195c78c41fd80a60a04139827906360c4c185825d023221bc43888830da60c04654812b10f611d408482ab055e21ac442817f8322080c0b281c70392011c2e8833d1e2504ae189823681bf09cc05d80e1116a04ec06f8055014e22e460888c081bf02ec070813b04e622d41408279063e0c4c12e811910ea21bc44186d3060232a4095887b08ea0424155886b01be120443e81f3098610ea06fc41f01be07f443e842f10fd04ae26d88588177047413f8275025605fc50480a7142e121405d417f823a4272095c27f023a429205cc0bf021602a400d8017003201e403d811900a6000c0038001000a005409580b910d2224c02a80ff0202015c445889702fe093c36686d90db630b4450825f05b2226212fc6dd113e2eb460c8c250aa60ccc0998895038616b461a424f849e097c335825082ff22340bf86cd0db21b6c61689a5114105fe4468893083e0474127817f11320944236851d0a4a1204246889b114210bc134889d03e6131426188a3112a0e3c204840b182e0f341a585ff04cb173c29f42519132107c0fe8251113a10bc44d417f9126121c0bf424f8da6093c4504251883e047427d83490a6e0e041bf84dd2069093e20f86cf0daa229444f860704423a120bfc893083e047426d853709f6226c053888f05d205fc193821b025e399a0bfc89305420b141648889185a419c8588894825702fc08580a90036005c03c807b0232014c00180070002001400a80b902fe21d402a80ff0202015c45c88f5049e304c33582c1043a047419382f105c60ba448088eb11b204ac47e865904be23dc23a86bf11f207f4210841d11f623cc12888a9024e42da095c63f0255094615290ac82571cac095833b1cd9093e10e811d119e0b5412783270d9a1b6436d88ff134a23f2127c2d5043a0aec16282c911fe1b4460e8145040608242ff819882ff00540028001000e000c03d8079002e006c08580bf017205fc127866b00ae040407f811900a60944227826485b311d416c444f8a5211c21e4c8df014e2452132c21d0582047419382f105c60ba4857892507922f0c48988ed11ba243c32c826504be241c23a86bf121613542798537084a10ac481890d098614643d987b50f6e1bd437586ed0ffe1e4c3f190890b720ec21e4c2c1023a087419382f105c60ba48578925094e107c0fe825f06da238448c891d11de245448b847513421afa1b6c0a711be10bc47142518202015408c83c91786230412f88bf08de094436686d911920b6626282cb8a3242ec2204251883e07f4461842f0da21b4c464863d118d093e08c805304a219ac1b68871059621e45e1887d089e220c32d8c3f049e21f2165c36d10e2087416586cd0dae1b6436d86dd110e2214441888109da0b6413286590bc642243ff86f50eca1f4418386230566158c148886a85970db4438821d0582047419382cb05e20b8c443887309da1c2c85788830cb2097c43d84750df21afc43f84d50e111afe36784bb0d0a146435f86ba8e170b0408e821d064e0bc444386cf10fa097c43d842f10fe135423846f989da1b3c212842b10ee220426185e30a32422435fcbab0f65094608c83c904a219ae292847185821382128c41f178621f412888830da6097c43d842f10fe07f41888751213221aa12fc2c1046f047411b4251883e1b6c31f81fd0c7a21ec43f88850da210ba127c8830da6107c160811d03fa21fc217887b046f136c07541fd823a19aa0bfc015000a0004003800300f601e400b801b021602fc05c80a90232014c0bf80ff0202015c128824f08da14bc240848d090e11c4253836d043a04740fe88e11232097c3698301021223bc1508e7683fb087408e80a711ca237c3698269046e10bc19381f311c6130c0fe88da894f24241b68de4849f087435f824f083e113c5e184a705d21b8e0a2825a894f047425388e112321b4c18088ef05760b8c19386d7123a196461f44a7814e239411b84a70dae23a432b8c3e894f047419382f105c623a446b8657094e238c335c4d50f5108de13486d3054208da127c21d023a0db446e825f0dc6093c48786d3060223b415d83270db219ac48846e385e20b8c48990b511d91afe4688bc308e3234c05388cd06db0ba41b6425180aa047408c8053079222cc20f825108da1474292852f0902123424388c1118e22fc3698269085e07cc46184c50986232445d838f182e0f3c1e680470b9e04dc7894251883e015408080ff0232113c46386d304d22f0c46080a7116a11c412886d9119219ae157823684a30474128853688e3135426d88c3085e22fa128c47104d21b4c27a85011186232c32b84a7116e0944111822b114e231415583070eca1d9c3b486f50dd61bb43ff874f0fc642240d685b98c2a19aa253c2690da616e2227c6db215d05fe00a8005000e) (ReplayFast.packedGroup 6 0xdb636d86d90a9e191a031c5330206005429780630702158c2e783290dae1b7456083ad155e104c36c8ac50b5a13243668501006a0ec43c987950dd61bbc3e987f90c4a0bfc35440638b9e0ca416086d70dba2b0436c8ac5075a2abc2d68b710826132408180150db62b0c3668323063e0c441b48d3d0ace282c0c181810abe054428080350762103c3c986eb0dfe1ed43e9851900c620dc0268219010206d421740638dae14cc19283230126019c031836c8a031b5c1d68aaf0206005429983250646025428088368b9f14bc2948446875b040c00a86dd0db614cc29783ad0b9e0ccc1c1903d0a86162a2e7c6d70dba2b041d68a0b0206005436c8ac50a5e0c9418f86110b5e29342278837003a173a308c6d70db62b0c36e8ac1075a282c2b382c11a7a183e2a185b8875b040c00a82c10dae14bc192831f075a30d406088e9015e31522dcc6db0db2191a1d6c103002a0b0436b86dd15821b6456285330a5e14a42d78611149a113c41b83ad07a60e0c01a80470ac625b41ee840f8206005436b86db158614bc192831f08fa173a1eec6d90dae2b1415a84cd0dba2b0420d821902321b6c56186cd064a19b43f087e30dd61bb439487010f6e038c040851901f6014c00d89c8875b1b5c36e8ac10db22b142d78a4d0c22040c00a86db15861b342978529064a0c7c18c832906662adc23a84c507ba158c33687e10dd61e9c22080c111d2026c1d643dd8db21b5c56283330db60cd436e8ac1020600542d78a4d06460c7c30f818282070b0436b86db15861b7456086d9158a14cc2978323063e103c2b185671416040c5cc8383030616bc2d68553149a2abc09383330ca1040e36b86dd15821b6c561840f0ace282c2b182c10db22b1436685b90c1e00a401388e9106e045c23e841b02062abc26485ad0a0200d404286ff0e021c0c38286eb0dda1bbc37887930e2e1ee43ed83b1075e02d428c862106520f7455a900b1576116c6a445018dae1b7456086d9158a16b41608bcd00761afa081c6d70dba2b0436d8ac3081e159c5058027106e00a4474860f0b720b04299852902060f4c19983350a0219ac52680390d7f09744b6466b8dae1b7456086db1586159c50582c10db20c8c18c81d10c3f049c32845018db21b5c56286db05821b74560832306322f342d78651149a049c0e841038dae1b74560841b0db62b0c23e81170a520c9418c8035010a1c0438186ed0dde1c5c3b587b9016a0c0436c86d7158a1b3429083250622133415a8519060e040c08689c8881f14bc2948611081e140422346118dae1b6c561852f064a0c7c137860f0b9f0304474440f8db61b642078b970877150c323440f8dae1b6c5618ab708ea1b6456286cd0cda1f9c37787410fc61bb438086dd1582103c2d68aaf0b5e293416085330a520c8c18c85b908760f4c0e88335024605843288127141510ee01a8045106e046421d440f8dae1b6c56182c11732183c69e837106f61b7456085b9081e1f54376873f19f6173c23e88e90052282c00981608c1f09b41378a0b005223a22e7c2c1173234f41b8837b0dae1b7456085b9081e1f5437687e30db62b0c366866c881f0b0436b86dd15821b3429985290a42189430f8413081e106c2f08aaf156a20dc1e98087081916e610b82191416009c41b450185821b5c36e8ac10db22b141998aaf0b5a2e641bd8d3c8877106c04242c18a920b0436b86db15861b7436c852f0a52175c21d847508f22adc5568333088d12e62528d1c894f086420d862488771b7436c82c10bae176436b8529064a0c6421d83ad875a25b221dc43b0b561b5c36d8ac30dba2b0436c8ac50d9a14bc192831f099a0ad435484710fe60c0c136826f0dd6282c47487d3018218940148417155911c615a84cd0cda1aa4237c7e108db1fd43f9444f8a660c941918045012908d611a864888770b0436b86db15861b7456086d90a6614bc2b185670aca282c55685490bb2175c32382d906660df2217c62100a6178410343c98de61c7216cc6db0db20c8c18f853f0c92157c093817c85830b0429d86db0db2191c36b85ab0a5e14a422383cb05b22aba160c53b0db61b642cd8597049e191c2cc86d715861b7456085330a5214841918319038e0b042ef86e1155a12b42b28abd1a8a348424f8d2e86db2ad427789c885b31b5c36e8ac108261b6456280350db614a419283190c8e0b64180c0eb12d90b6626486cd0a5e14a415a86a90ff21bbc3ca83b105ab0ca422342c18db61b6436e85330a520c8c18c81c70bb2177c29e85990b120f3c155c3330c8d0a866708bcd033e327a12fc6110a7a183a12ec529064a0c6407742519a360f646a9424f8aa240da11bcd3103fb18dc6a441f38ab60d4a0bfc56713fd04be39e904f068904ae31c8d32821f1524085c6dd0db2166c2eb41098dae140429b40df8446049c39340bf8446049c0bd40bb81760aa4152895881772544159897c81731c7c3b440a9884a224203dc5210dae430a00dc3110a42043a00cc01b002e006403c807b0232014c0018007000a0054054810b017e047405c825d063e02ec06f88691126015402b888b112e417c20f812b11320944236851d0a4a1204246889b1142029c217888f113a09c40f984c3112a0e3c60b83cf008e04bc78940df8176097408c805304f209cc14080df03fa015c0bf88d9119e)) (q (ReplayFast.packedGroup 6 0x1b5c5d98c69190e318c0cf8a8314f619fc52948718db21b5c34b486f8db61b64299852907ee0e5c1ce853b0a7a16641a7864710d70ccc1e948698db21b5c29485210966165c34a485f8dba1b642a4859b0bb1216e840862490b326742b3894e90a709a436d86d715d2159c508484f818e030c4fc484386460c6408781d0906f0a340c647d1807600f44ad45db84d21b6c36b8b0910a61bcc51e450184d21b6c36b899d129e20642ed886684d31b7436b8529064a0c64280826901de266a3b3c24f03a109a636b86dd0a5e0c9418f8269017a248a134c6d70dba0c442908269064a04344fe852f014611945a8446f856a1334352846f0cd109a636c86d70dba2d8c15a84cd0d9a09a437587f30ece14045d887d10dae1b7428083190646093c0e88a81034e311a3e8c6d70dba09a437587f30db22d8c15a84cd0d9a1aa232dc5530675192e12e80de84d31b6436b86dd16c60ad408a85010db62d8436685330a5e0c9419187150fc209a455283ad124611f413780b50166005404d80951686213c00e801f14722c143258123024e2a0401c865b0fa20e0a32dc21106520ccc06f841520cd192e3668323063e1f440c142698dae1b6c36e8b610e2a09a41d6892284d309a408a847d013202ca280c6d90dae1b745b186db16c200d41d68923022e11f4137865b154a192c3fa85008c971b7436b83ad0c951f5e297852108c9196e36b86dd075a248c11687d70cb601023a0c7d90e811c9e08b87268cb71b5c36d86dd16c214bc2908c5d08ca196a3b4c307016a1da438bc7e50e2d14064cd84cd0132039428080b28fff1da418347f58a520c9418c80ea8c97248c3eb86db0db214bc294864b0c92153c22347d78dba1b5c2908325062208b4020810d014227f23eac5450b1106a60d483068fa3158c33640b98cda02e4183407b8dba1b5c299807b04bd1ea608b80b7010a1e9e38b87e50e011e4e2a783cc8f030774662475f90021d7a3b3c5ab0d511d763de871a8eb732cc66981db1a251bce2b486f28e171b7436b855d03fe182a1aecd0d1a420f6469f40e5856a0392096c35d025a33bc1ad8cf88deb1b7436b86f50aca1c2a37ac6dd0dae1bd4582475186460c7c14845db8ace176a3a7c6dd0db21cf62a485d88e571464394c7170fca1eda377c6ef0e051c9e05b850101c91c760b385ce87bb0c8c18c804b03a10d76096835d07b91afe6878d3108aa352212ec6dd0db21b5c12e86bf16c51c2e2b58a388e13352437cccff074634aa37ac56714391bce0108b968cb7196c5a846f18db61b6436b8b650cb62d5a376c5190cda1c7c3db46bf8b622a0a335c5510c91043e36e86d906460c64087840e84bb1b7436b825c87bb0d64686425d8b5a16cc540410b8dba1b6c299852f06460c7c0bd837f0ab2162206fc3dd0a861b5c36e86d90db62c8c2978521064a0c4406f858b0aae192411683ad00822414086846313ca2c4c050865b18b9037e127810b0dae1b7458f86d9164a19ac2d78a6907ba150c18c83230392097436d85330a5e14a4192831f0c92191c075822d088e012c19c837b012605ec0f880de8cd7042c11b465186f60ce230fc6dd0db615640b7858a84bb1b5c12e898902161b7458f86d9164a0c64191824f03a229a42d78611979a30d406a8c7c8bbf1bcc38345db803a2e5a1eec6db0dae2c8c36e8b1f0bb628942b3824f02160f7418c832303a214a4290832506220eb461980eb18f6314c0868905009602bc4f285df172d176e127810b07ba0c6419181d10dae1b6c59186dd163e1484192831f0622060c2ed8af10aca31ec1d68c53021a00b44f285df810e03cc5fe45db82160c64191824f03a214a4192802701d6012a1eec24f02161b5c36d8b230db22c9436e8b1f06460c7c53485af1a7a15942b38af1144a060c013884307ba2624026825c8b9f154409a45938b4240422c8c533064a0c8c01380948877151c36e86db0ab205a42c5410b8dba1b641918319081e10ec2a4810b049e071a21dc0350db21b7420781bb0b561b5c2948325063215242eb85970b3210ec07589888a031ca43fa871488771b5c36c8b250d9a14a429083190622045426682b50d521fec378872f01c60a7c2598acd018e2c62217c6ef0fad103e2ef853b0bb5043e08781c687bb034c0ce85af007201445e643018dba1b6c2c580290b110b062c985390b210ace290832506220432096cb8f17160d5c5cb41038cda0d8c3f387d90f01018e36e86db025a049c2c940418dae1b7456086db1586018c5568565082e1b6456286cd0a520c9418c8041149a084c2d782b30c4a1f4c37587f30d52133418040418206150c36d86d90dba018c2c486490ab2164c16086d706460c7c18c80bf024e00540e88041075a23a2020c0350dae1b7456086db1586018c556856508f2105c366826f0cda1f8c37683dd022e1c044b68041106e086404243dd806a1b5c36e8ac10db62b0c0318aad0aca11e436c8ac50d9a11c41ee85ad106e011455743ad8a5e0c9418f80bc82071b5c36e8ac10db22b1416086db1586018c55685651a7a16b455785af149a11e42978325063e0eb401a8045008e20dc4b6810307b90eb636b86dd15821b6c5618063155a15946198529064a0c645e580ef12da035463d436d8a9e0cea081c26f017a23a2031c6db0db214cc2978103002a018c1b6843b0705) (ReplayFast.packedGroup 6 0x29142f18a42906334ac416c6371a39207e134865314f91fce0b381328fc72f441d48d468fab293c3428a608fa318541ec8b388f0b41d40c645e78bd2179c134476798fe12946a9405b905a20fc02d881e8ea30a7434a472f9a5a18d469547298e4e209402d88308e4f015c02c89ba8e3718e466c4707962e2c542d78a608e071c0c675470581be1b7436c8b0d0bc629742d78b0e8e071ad467446f1822a026c13580b68c83190429f46eb8bd60e2481987cc8ccf13dc3654651a02e0622325c42509a214da311c6d50c4503be08e80ee8c2308940e6460f856a1a9a2c8c5450ca114062a5833888b7152c19e445384de11f428c87290165105e69f81db197d04be097814087a707c40cd43638dba1b6c2ab83690fa90b662a6904482c309b40b042d5877a012a11ac47d0836086408c8565003e02141b187070ee21e12081c09b098e1c9a075c7db01831ef438240a58432106c0404025804a140436c86d70a5e148418f8311014a187c0608371075a249c234825b05b1030618f86d90dae0c942978417004a029436d86d90c1e1b5c585801516ca09a4366852f0a5209bc16a8102814b009405280eb06d21b6429785010db614a42238646814b1b6436b86db064a0c7c29780c1124e140429084630c9202941168ac481d71b6c18f80250a021b7419182c10b12156481b817a804b0c94294831901d61b5c36c86db16ca09a4299852f004a0f4c1c18b0b0aca08d21e9c0250dae1b644cf86db16ca09a4299852f0a5200541e9826f08fa114c2b28567161628fc1be802700c6215401a821908361ea404d84471689114e012823487a71b6436b83250a5e0c7c20b42358db21b5c2978529088e0f4c5a240258dae1b6436d8b6504d21b34192852f063e0ca40128b0b046a0054081826f082f02f4493423584d21b6436b86db16ca159461983250a5e0c7c0608b9708a6249a012c6d70db208d4553899f0db62d9413483250a6614bc18f802501820e044938063082e013c3a88a3f0ace30cc5cb8453815e314a20bc5010db61b6415540258db21b5c36d8b65004a09b41378a3f0052249a012c36b002a1b6436b86db16ca09a4366852f0a420094493847d082e159c51f802710aa086420d84530cd211845ab845b164a0ccc5a2809b18621644614445b822a132c01d80850e0e1c0c3b887d90f7e1c6428c845b0169114e134841b04321b6436b86db16ca11f408a87e30fd21f943de87010e36021405b803b01362c941998b44882f1b6436b86db16ca0094493847d06d6005408a82690d9a14bc2908c331a5e19b404d87e30fd22d143f287bd06661edc38d8b25016a104c2658453082d00961b58015022a140436c86d70db62d9413486cd004a00a442a8a3f0432106c2b38d2f1a1a164433387e30c8e1f941998701164a00ec04245918db21b5c297852108aa105e2308b568207105c2b28479020508d628086db0db208d2280c5430a9e1b6436b86db16ca09a4299852f0a52111c5a283d30aca159c5858a3f06fa0e0c0148027002a249c42a821904d2106c36c86d70db62d941378475064a14a418c8063006a1ea404d80eb133d0f4e6198cf9087234ba16cc0a5158906960d08c9c81cb133407281a50d5109761b58338814b1b6436b86f1014a2d5a0d2c7fb03271ef4397410f86d600c2052c0a518b903b62d3853e80c71b6c36c831906221404031829f049e213c2948319064a03b413486dd0db61b6436b86cd03261d9c20780df082609743088bcd193e26744cf895b0fa20694264821310321644354406384d214cc2948a030c96018c08782d90b46165c1e842d98a6614a43a7853f0a9e0f4a087c6dd0db214e429e855f0aae156c2ec86ea80c714043258a0304d2018c2cb82d90abe155c0878cbe85b321e429f410f8ac609a42808a030c96018c2cb86db10f2043c2948319064a03b436b8323063e0c442af82d91776306c06a885880c71b6c36c88790c8e1924299852906460c641e981cd03a20ccc0c980630abe156c375ccc5197e1854660464b8ce6192c12788428c9709a406f84130a520c6419280ed0dba1b6c36c86d70d9a103c12e8611179a26744cf895b0fa213243508213103216463f986eb0fa618942b38565129e16444c2410f8a6614a40878a0318ce157c42f853f0a9e152443c83d30c95217e299852906460c642d285a30b2e0f440e6864b8c9631f2087c24f10be037c421810f04ba31f242fc3110632140414f86db0db21d9c427c53920391d9e29985290326217c1e883d30b4e41420c9c879032614fa2edc5db133225fc06489468bb7213c4ee80c515c51406438887720ba14a418c832501da1b5c29985010b36169c1e880df0bb6097463e86111a9a348c25289988bb721c4280859b06320c8c3b3450190e221dc82e86db0db20c8c1888199033621e4323853f0abe155c2ad820905b221bc127852906320c9407685330646210c37083ad0062025428085db0dea21d243cc323063215442a481d090ef1b6436b85a50d2921d65e58c7b01aa30ca438c8710a521b6436b852120ba1a542d184ae90e314a418c832501da1b5c290831110e2093c43a887715c625fc062810d13b921de18c824f0a520c9407686d710ee2664159884e90ef0c6419181c70db21b5c18f8311018e267c4ad867f19d62f5c0cf8ca490eb0c6419181c70db2)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0204ac1210129023e090808e81270484049409182420242074c11d01d1039e08e80e6821b046c08646318dba18c2317c6dd0c5d18b636e862c817b047c05e46cb8dae1b2a338c6db0ce11b2636b86c88d8f1b5c36346b38db21aca3f2c01b19a5164e2ae85928e7f1f9439f476f860e146485f876e8ecb1d941834801860e1dc43b747598ab6100c1a9456b810e0132085c43b208e1b7436d858b0c3e042a020c8010eb1006e00d85a50081006e450801b0082169c43d401b8a66006c29080410b4e101c454852f0a42118402085a70a66006c203853b0ad622cc4238887113a0f64446487b803621ec2948521095a14bc2308d4f119e300a020c041208e229a454c2b305b121ee45985290a4212b4299801b080e14bc23086d90dae211c44e83d9097221ea44ecd2b08aa3472446c533003614842038041208e238c806456b803622a46a940418ea2010445042d983e201ca020c2d90ad61d44665801b1aa622742998521111a103460583e3008122362d3904703e22224118819a808314bc29084610dba1b6c6ab8d4510be0104595888d1652159c0a28a26916714cc29084071a5a0944459489d8ad61d4445b82d9116a14cc00d8521080e22fc44e88b38a4214a4257852f08c234b469d885f1166321a45fc52f0a421184299801b080e07c42858d2d10be094446d48b78ad6006c3a88d52916b332c3a8c5a50ea1010602086db0dae22da457c59b0376066244ec8cd07b22fd2448d0290719221e29485210ce612b42978461119632dc1ec88b48ad7228c454856b110e14bc29084610ce6224482e87de912319cc00d90470a6614a429084b108be10340f8888f84620542444c1f102a1221e297852108c2006c29984071146211e29485210ce612b436b88b507b234ac25c86b5169515ae297852108c20b64191831f197e331c46586b51122227216cc2d9111e14ec3a8889685b315ac16c47e38a9e0df22b5c52f0a4211843f18673111e14ec29484b108be0e6c1ea8847115e228c1a388870efe415429d813906460c7c5028889027e05f40e98129032d0b66686801b1a2619cc447853b027214cc2978323063e345c2b586b505b2152c0be837d0de91f8e00d81390fc521ee45f8b368fc7148429784690a5219cc2598533080e1b7436b84b911461f8c45a8b4b0bc62d1a43ac87511061b6436b887a9153006c095456b9a26345c6868d1b0ad61ad4134488f8a52148482585a70b4a12b42cd852f08c2006c44b84b9203e1f7c462888f11be185435f48a78a8614fa37dc7b10df50c9622e834680371b5c82386dd0b42182430581f90ea20c9400d81d307aa164c454852f0a42118429484b11146229c69b8d5718ba320c07988e4914f228c18f831104b614bc290846311a2234c45348d198e2312c46880f31389234e469888a9123093c0be48478a6614bc19a837c8cc327ac02a884680831b6c36b8661167e0102330c6570cc22aca2b5cd130c2a343a2b4c6dd112215a42b5856715e515a636e86db167215a457a48af915e3502472c4a313e122de45b8b2e911f223c6a748e38a4214a4258852f08c21b7436d86d703a6236c42f84b916662cc459b86570bca353a46dc88d11b6354a448c6dd0db6224242fcd1b10be355a465c8cb198d237e6868d4108aa34ba46ec6391aa5235e18c831114060a7a466c8d7119a344a46dc5290a4212c445a48d98dba1b6454b85af15311e063c081d903c233923c0c7811955232e65984551979222636d88891195235e1f083e31a0d1d4636c86d70ea1234e129863718a1234665982531895233e290853300a610346a98d131a4e223c1ed88b4911f344c22a8d3291131b6c4478a05111123361ed8d269197223c57d8567142d12e646584b918f1232e251849f18e9232636d86d704d22d742b38a348fc734cc6a78cc50a5e148418f831104b611943f18c58918f14a429084b2918b1b7436c826916b219e456e48c39a7a0e8c67c48c1868e17ac3e48778917f1a0433a8b34916b1b6436b8b2d165e19dc59348878db21b5c57f8af70cee2bf23efc6d90dae221c4418adb0cee2b623e4c7df0f9122ce2508b268fc7094c22c8ab88ecf16b406f47078a52148425986dd0db2351c69387670fc61c1a450c8a11a35221e36c86d7110e2b5a451c8a3116a345a451c8b31145223636e86d7111a2a4a45dcce90c6e336245cc6db0dae09a45aa856515fd22de5588659165522d66858459189522ce22a845d18a1223e36e888e915f18dc69748ad9a420d7482b48a9980e18dc5fc48a78c6e32f2452d0250d25221636e86db0db22212451d0591a6d223e5168a0515f11bd636d86d704d21bd444785691611228631c8d0a913b1b6c36b826916aa159c518489b912e226631a86391a6d225e6ab86371a7522064408d44912b1b6436b8a9b1532224e33c867720ad22465148a2b0aca284a447c6db0dae1bd451e488d965e1794594478f8f1e1ec43a5867d031d1f1e3f787c69117414c0a148898aca28ba443cb490cf22d2a442cb5f146e15ac58148838d0a19fc012467d8d0619f401248818c6a350243dc875166e19e459a4879894234ea43bc539067121d636c86d7159e2b4c33b8ad090e31294571886f8cea2b8242fc4551a75216636c80df159619dc5644855874631b2427cd33108718dc6a748338bc620cc02b89bc907f) (ReplayFast.packedGroup 6 0x2a9c69347d18a66148420387d111392ab636c86d711492a9e2908a430a5e118444d86eb06aa411c36e86db0a6614fc2ce84070fa222e45958b4d0bc6213a3e8c12b0d7e1f446858aa58c6e345a3e8c6dd0db61f444274a9f836a04ca54ec59d1a9d1e063c08c02846f04ac11b4a9b8ca61aea549c12b06460c7c18c83111a9a32940d08cea951721ec3d942a185422a2c64581a3176d2a2e0d081a7177d2a0e29985210b2607c42054a478ca6355a375c56504d2226409590470a6614a429086531486006c6ab8d2b19d2345c1ad8ba10a7e291c2ce839f07a2353c203903f0dd6074c0ee903b180d2a068238d5720fa33a2521c355208e290a534c46506a1294e69683a31a05215642a8c74949b19d41344a49824e0722519c6d90dae28ca522c159027d28ce349869509260a1482b49fda08e0d3a4e4c087021a01b243aca1910e91d3e1a18d0c8d03042c6778771195d06ee0dd83ce825704ac36c86d713fa272451985970d021d3c34a819120911a0609581d30a921a02519c9c91132283e31b8d56939322644e48d3a93fb27f441848e78b2a14fa464c8e70711214e507885311062322507c6dd0db61b6451988830cee2b945738567141d28ce36c88c5148a159c51986791419291636d86d916b619e456f47038e063392521c7d706a1227644e8d06947f34fc1ab8d12947b411c36e86d706460c44102820307fa182251cc167025928d6079806093d7411c36e86d707ea1822095c54913d604aa518c1e1027d04ae823812b0b361c6a447c19b208e223a515c59b0376065a095c12b1393165c823871b8a9214fa095c8970e3627240954869a0660e2a38dc71b0ce61b7436c831906220a7c4348a2b110619dc57285e5151528ae36c88c50bca28ac544471b8ce60c64188829f0e3528be23687b28e371c6c29486730a4212b429784650fbe1b5c25c8ae3051a320c63c8459188528ae2f28a2a945b2a7c3a54a2b8cf22a72509ca131a8928a612d8232912b0f841ec8bf08eb7006c191831f06320c443ad889517d226dc3c08770912b289c44a87711995289e0ee81db17c91d6e3f2875b112a346a503c6dd0dae281a512c381067128760b3814c94330c64188829e942f165c8284a138d6a3502340c6dd0db2165c2eb85d9073e0674340818a9423165c83d4a0b9a42341c1ab8cf294130a1434a46818db21b5c3a590330716124c349467b8cf61a040124a0793fe20fc5244a0586460c7c18c8311193a323c1ab8c9093ff179c36e86d714d6179453749fd8a9227ae2cc904a93cb153429f49c9a08e1b7436b85950c152716191831f0306021c3fa804a937b16641cc49ab8ff61aa24d3c2770ce100a6014827f20d526962a7844306ce0cea4d0cbeb17da14da4cfc07300da087e10f8094933b0f641c4499b8d4a242e2368e6e91eb1f243c5874707c20774485818a8b1b151c0bc83710b1a04cc1a7822711e926262aa853e916b067445a47ed8fda06324bfc223039925b6086807292b30afc10d8326929f156c1a7494b98f231dc19349118aa624441158339084e0ffa09ec13d0e89249e2958535023a04841e6804a924b122c05e4923844e18ba489c5591225247638f866c91d71164475491b89ae0f4248cc421069d245627f8464922705a40a642f385e61af2488c5530c6608ac113813282ef05dc487c2470b9d16362a3817906e21632486c35508920d42473c8e70f21242e1c485b10bd51f3e37487ce920f0dec6f4490586ae240e0088e8a9203240400380031d0524066c680111ae923fe34c869505da199a3d8c3db0f620d0a47ec04b04360b140e448fb84fe05f247cc54f067123de7c781d91c8923d6210862e91e7167482848ef8c2a15c2476c6fb0e9523ae12980ac91d3094c0a148e78dd2062a472c36b0675238e1b2834e91bf07740c548cf8aae233a1a0c3d90681236e80b818a91a707640a148d1a032062a467c36906a1232e1cf8437067922fe2a2853e916f07640c548b582a604ca459c3db20560e22454c71d02ce09240a6814f05d20c9a450c69d0b7522362ce869b0d321b0c3578326910f091c0b285ce8fc31f8443dc46d0d4920ce0ff814c8fdf074c0c547ed833a04da3ecc59d0ab641ea3e5c2b903991f0e3dd88068f83154c19e47bd87b61c341a247b187120d541cf83388f070dac01645e987520e22238c621085e1eda237c5e91065114e368846e822b045c22940e5822a039209dc6d108e1040e23b810281c3038409d4771a08e4032378c4770de1183e368860e8eb7006c3ad466d8da619b2071c11501c51aee36786ba8d7b1b3c35e46b98d9e1ae2334c6d30cd11a8e36886a2810b0464042408182320202312c6d50c4902de08b80b68167045c05940b5822e02d2352c6d10d491aa636886a88d431b4435046a78da21a9a310c6d50c411d5e3b887568ec71ef43c147318f7a1cc2388c7630e211c963d887248e1f1ec4387479d8fb21e723cac7d90f291d4e3ec87528e471f2c39147bf8fde1f0a3dcc7ed0f8114663df85188f6f1ee428c47b58f6e14623d9c7b50a311db63d98518860f1db4183476b8ed60c1a089c6dd208e1b5c304410582260412041c1190105041e08981068ccf1b5c33346e18db63742052c1190149129e36a84a68603411c180407ba08e01ea054c487015102fe13c80be884b109437048478bce)) (q (ReplayFast.packedGroup 6 0x15a41348533020a14a4095854f079a08dc2a886dd0db60c8c18c85b10b661be43298a7d0ea207222d8c2690dba1b6c58d865311d915a6134854f0aa219d46818013194d11460828d2b04a3041441642178a9e061c082812b0dba1b642998529079a085c06f82510bc62c7210bc5430a6614a40c3821707c20f540c482370a5e1484191831f06320c441d183a913421b9c4fe89c9070509460c382370a660414294812b079a094413485510a86085c1f085e70dba1b6c50f8b1b151e11442b48653194515a629981050a5204ac1e686dd0a5e1484191831902b2004c4d08caf03e2072466781a114c5114629981050a5204ac1e686dd0db62c6c13486531a8110ce38f87b4842f061c1ea81890aa2041482386dd0db2325410b80250bc628dc1a78433002633ca219c1050a8a0dac690815d1725085e2a78237030e041409585330a520f3410b82518bc61d9a10bc269020a14cc294812b079a08dc36e86db04a216cc10b8b1a84a309a4082855102560c8c18c8251039219d43a88d2c84a309a436e86db14fa085e08286531a55062611b8551025604140c3853b0dba1b6436b85330a5e0c8c18c801b0392085c349869509260a1421985e7089611440d081890e9640cc12883d907160e8c2a78cee88a3006c66b83d90fc9112e64a83d9192110ce2a88319064604ac00d81c9020a14cc2908407046e061c36e86d90a5210cc5368b3b0c2a16c458783cd0a8a112a219c55106320c8c095801b039204142998521080e08dc0c38529086616cc38283cd066a15142b4844b834a3372219c6d70db214ec10b8695050a1a4c249855106320c8c095801b039204142998521080e08dc0c386dd0a5227fc53586150b5a1c141e68545115a337210bc105042e1cba128c54f0a860df41ae8a0b0c2a295210bc55106320c8c095801b039208dc0c386dd0db2085c1ec82510fca32440d08433004a178c53f4433820a08dc0c3854311720d7210bc55106320c8c095801b039204142998521080e08dc0c38529042e27fc42385b30f261c1210bc55106320c8c095801b039204142998521080e08dc36e86d9042e2a4c6758a6d14d616b44644217803619ec33e90570e0507f636e86db0db22c7451185671641061e0958d47020a349c36e86db0db214cc29483230632153c2a88cfd079a0e8c06f8d4f0c6a194c6a98b2116361d442d781c914c9041629d881f1306041400d89eb11ba1d44082c10502560c8c18c87d0820b260c29d8105030e27ac00d9048830f260c40f88dd103e04143a88ce4820b260c29d810513d6207c421410593062a9440f853b208e1b7436b8a4d130604ac0fe81050342061c2a88ca2830f18dc4c14105903e213c290852f0a7611840e989dd130604ac82386dd0dae18241fe83d5030e1afc22a845708a2112c603818b0e8a1d2c3a190210e4a41dc02f8061042e09a42db84150209085e09586bf13061b5c2d6841b020a037c1c7843314f504165b9881f0a761b6436b86cd05be422440387310f76041426684bf0d3e033c5048d56830f1b5c29d90470dba18241ea83fd030a28f44c1881f0db229cc53c81870b5a297c1c7869314e219dc50741878db629d436b8a790dba29cc0e9812b16e22ffc6a48659068e292c3bc81450dbe1d1c500805f00c2061c1368567042e106c16f82a92105277636c89dd0a5e148423088a314ed27764ee85510a86069609581a51a7927760c2853b0256411c36e86d70a520c644ee8a570c1628f42a882a1140a0ef4270804e940b158c09585330a5e0df450d8357140a068467d4a1b804a04ac36d86d9160e159c50d814514862aaa52bc81f0256351c0d085511941277640f853b208e1b7436b89dd149b182c42749dd8ac6061429d85330a5e28f44ee8a4d028a1f8c4424a4d8db21b6c36e8b5f004a04ac55f8a438cb228e66a481a1194527762b186dd0db214cc297855306fa2c0c51c88849307153c2a88cf70026326a40fc899103d225e13485ad0049207e40f853b0dae1b643498896903f08dc294852109621d4440f86370a9e1544476ccff0026328a40fc12b0dba1b6c191831919b234dc2a185511a5e072464d86150342207a45dc5431a891bee37d806091731854526489d91da018241ec67713b91f462a881c88e0704ac6708ce50e0609a42a1861519b91ef61de83988deb072402445b986660cd42dc46eb87b61dda2b6c56d046d186600d88ba8adb15b400d8cd90c6e18e4540456d8ada06841278ca30c6e326a2b6c83100361bac2b190470a6614bc2908619070214fc44c88970b3a101c427861504d2186c0c587450f7e1f1c2b6874d0ca640fa30dc12b208e0c8c18c81d313fe07240e68a1d2076289a30cc6190db61bac00d86d90c921bd43e88d168c331bac00d86db0db2192437a87d110621b7429985210c321ef458186750c3617841ec840715e51ef6375801b0db61b6432486f502560c8c18c86150ace1ef452c8a4914351ef63e886750c37411c29f8a9d1aad186609586dd0db61b6419183191602295c58386190c2a186c0e686750b5a00d45768047008a260c41e84cd056a1a943f887f917561bbc35c808109d61ef23e8c6db0a5e148432e865308c22bea37ac12b0dae0c8c18c86f51492296a375c89b14861bac1aa86dd0db614cc297852108c22ab42ce84070fa22d3445c8b2b0bc6) (ReplayFast.packedGroup 6 0x28920c4cd3f025634f466e832306222ff410381dd0311044e2ce8112825b00842b6801b1a8a231c43a407b825600842b68d3d0036337441886dd0a6614bc294832306320f341be8cf90746037c52e88c9161a2bac0e681d30bca28fc096903b00f5082e010856d1a1a20c436e86d706ba0f6c12f81ff17f90696010856d0036337412781a48217042c127817f80421b7482386db0b12162c191831f191205ec1bd8013195d042e01086dd0dae187c21d810b04be044c2ce81d303fe186400d820b152618d40bf420b80360c64191812b039220c41af820b16f60f6c5c7435f82561b7436c86d7119229ac5378a6d0b5a0d82105c831000a32441ed8be0821710ec010861f1062042c105844b07b200145c7420b8042187c21d820a8217008430f843b0216082e5ce80051941042e41880210c3e10ec30c812b0216327c0028b988217008408583290876187c00d820b0ef20d7c5c7800519210d7e01086dd208e1b6c2c482c186aa0d0a105c319064604ac0e486d90dae1d1c3c58389071a0ea41d0849304160a144418697152627fc0c5420b831e06341058847034242ca136c24b025d07f622e8253025d062636e86d91532061e46485ad152d05fe0958a38825306145138780820b2b840618996804311440c481870a761b5c36c86951176061c29d86dd0dae411c010860b02fe164c665812906460c7c18c8311194a074c30483d5020a291439d90330a9e07f41c44189820a04ac29985290f260b02094c12902fe041429d85330a5206220c3c12902fe041429d85330a52061c0c4d087036a0b040cc41878a9e09b4339817f0042164c082812b06460c7c16081870972150c0c4817d10a6230a160c12902fe14ec36e86d7208e008430581910fea013a136c105025614cc294879282ff05fc29d86d7208e1b74010860907aa182c0e98a330aa209b446483890f1e2a4a136c17f0a761b5c82386dd004218241ea860b03a628cc082826d0a9e07f2136c17f0a761b7436b90470042182c0e9860907aa041410b854f10aa1b5c29d90470dba008430483d50c16074c0bf8217025631f210bc4a5051a415a0fec12b14a635320c3c105118d05fe0c3812b020a14cc294852106320c440bf8c6919d612cc14f84a50f26062636c80df162e19e442c4187825633841d1854f199d04a6094817f8dae1b6429d8693020a4092094c1290a9e018a094c105025614cc29483d101be0c64191855103a21b6409488bb0a8634f464e8bcb034e19d4533412982560c64191855103a20414299852907a2008436e86db063e0c442b18189030e35346528bd70252069c2c98a6314ca05f40bf41898ac604ac18c832303a21b6418f81fd14ce05f42c982a0830f041409585330a520f4433a80de825314ec36e86d7208e008430581d30c120f540958d4d19d62f5c0d188c880c70c8c18f83190622018c1d486e70746018a010c5510041018e0958cfb074a2f32010c129004215fc299852f0fc6041436b86d90a7622942948105030e0c6401081290afe04ac18f832303060dac0e4802704da018c270805080c714a429084b306220c6414f83230256072418f82a100c61c1c0c48d03002632920c4c12b0d6a1c243ea418782520c7c01083230afe006c0c3817d020a14ec823819715061f5c1a94187804204a42bf812b063e0c8c0c1802704da14a418c84e107b904a60108105025614cc29481890252061c1e6854306bd061e010818902520c64191812b039215140c34189842e006c08280210a76411c2a882c103120d3a160c323063e150c0be42178aa2041410b8cd70256348c69385330a5232540d084790f2604ac08282171a46349c0108323063e150c69081830c2a15ac16083ab179111e6299852106460c442058207140d0eae09581051a460eac2a78cf2842f150c10b43619126353210bc12b0a9e154410b8c9f002633ea10bc5510a9e085c650801319f9085e1b08615042d0d862a8854f193a004c67c421780420c8c18f855102fa14cc08285290256153c1e6835f042e060c36e852106320c4413482c107460ea46478ccf0dce06842b5840b040e186c41f435f8042041409585330a420c8c18c81c906be006c20589fc86bf04ac18c8323138a0742160c02106460c7c0be8183020a04ac36e85330a420c4410b8a63054215ac20582070e0a179c54742518db61b6459085af14c9085e082853b003627f40c4ca83032d061e0108323063e05f4082853b003627f4541888e804308dc1288021030e185422883a30a86153c67c4021830e15a40128251046e185410b81890db61b64010826d161e2c841a48b110cae150c6a0426d820a04ac2998529066a0f32010c569004a061c12885e5042e041436e86db0db214cc29082c100422cf451d8aa1160e102c033802f0de62142010c569020a04ac36c85330a5200843c98aee8043061c11b82510c2a15a401285e50c2e085c0c4833f020a11e401087630fd2153c082812b0db214cc29483cd144609b4336402182561b6429985290a420d7c1b08329079a2c3c5488a230816019c010884084a314cc08286d90dba15a410b8b3b0db62d7c0128237025614a42a78543079a2c7437c8657169e094480583a3110a33e22b4c4510a660414294812b0a9e0f3410b8237030e150c2b486150b5e16b406f85e5119233743a88a128ad3))) (q (q (ReplayFast.packedGroup 6 0x14e42ee85d9084e18c2188c0ad068e0c06388877e85eb0b9427c810c858b021c2b5804b05670b1427042ab890619c2150c47f08c909a62ce8555114d094628685130a2a19e4169899a81c71334236908501961a9c071828d0355093e27e82ed0d8d08de2d3819b032e0ae411281d0846b0eec4de420f848608ca105c491017906c62df85ed0c5d06961ff862f0d6615dc2ce88a683270b0c29f859d0d6506261e58338830f065c171819882ff1554313860c82f7013c0258225012504b62cb908c803300644ac412b803222a2094c0191119045e00c864a8217006417a4101803214da07fc019064d008600c8197029a05440d88273064d006600c889b0b46008482540eb820a27da03dc0c512f9019e2b888b50b6d01961de859080370fdc1ce40198032314431b8c5c80331b6c36c8019003601943eb8b5280cb1b6c00c801b0dba01ec11b85ad0fae2d3200dc23700f6225c32e801b089a34da00dc89908922dcc00d904706a608dc03d889709d620c41d383a90742006436d86d90d9a14cc29087bb0f6e201c37786b90d76178417d82df05ba102c029808100ca16b4550806710a1019636e86db13f60194426407b849e006c823852f0a4229a42998529025601ec2dc83cc80f7006411b8899003604ac36e86db06460c6458d825103921d44653807b06c603aa03dc89906320c8c095823700321b7436d8b1b04a207243a88ca70036008403d825d01d7004c681407b86320c8c095823700321b7436d8b1b04a2072444c8021208e0c7c0c18a2120fa35145d2815d194d006600c807b00421b6c36c86d70a521484257901d0d2d037e49e80a110c501ee44c8a4680c7261c4f180c31591011e49589b1018e26ba021c05700aa2322012c087005900662908311075a043409585330a5208dc03183d1006a009444c86d700f6010c00c804710cd0066021807b025614cc294823700c60f4401a8269004a16bc44c86d70d9a045c137847d01be03ac07f81010032042c15a84cd01c6064c84283070c3a1eca085c95b008a206200cc10108fa045c2998529025608dc03183cd06520f4401a802504d21b5c3668219083608d408587b70dde0064042410b899a13144c28333131d03ae01a8047128d037e021807b025614cc294823700c60f4401a8269004a16bc36b80df1366251c02282b5099a209c07180a50dde1cb206fc47d04de14cc294812b046e018c1e8803504d2028c075804502160294380871f01be19a2085c6d70fae212a075c5330a5204ac11b806307a200d413480250b5e226436b895b008f0ad426680e303261fec35240438a6614a4095823700c60f3419483d1006a09a401285af00421b6c36c86d7008e010c458882b046a0aac52d407b8a520c642708529004a226441886d70a42037c257807b09422664490826f08fa114a06fc63700f7006c2998529025608dc03183cd06c609a444c80211a7634bc82d86151a65018e44b80de803700842b68187021601ec00d88310042411c36e86db0a5214842c5858902a60d5446b84b300c6074c075813f0e761df41a2889910bd0466146818e81d704ac36c8d0f0fca346c638828d094a2b840c788c50e9616b44344063821603ac031801b0a66008436e90470db61624297858b02f20dfc09586d702320f5412f85a9117d046608c88310216008436e90470db616241aa8d1b190e0d0c3bc878b10f20e3208cc83100f6042c01086dd208e1b6c2c48355023214a429084b302521de400d88d70db21b5c096828d10e104b61a18c70825320c43c584b90719046600d87e519d631a41a18113894a2242075c10b00f604e400d883100421b7436b85330a420c8c18884090406097c089812d02521d6c672406380360c64191812b039201ec09c80210ada20c482386dd0db614cc294831f00a604640c4858b0b1205fc0bd801506f60f342b580630542290441480df14c6083c2f2841b0c4603ac0414189804215b40c3c10b11010466085807b004215b40e98119110204e401090470dba1b6c191831f0b1616243b8817b19220dec00986808233006c0858a19021600842b685290a4212b4440801b06320c8c09581c900f604e44188021208e1b7436d86d90d9a14cc294831f0b1616240bf817b06020dec1e6856b00c60a8441488ab14c2037c5278a6514ce298c08c8411043211f413784e5097e0b4c154876e82ff008482386dd0db60c8c18f858b0b12009c0bd4129803604e419183110406008409586dd0db204a43b88a971532343c2d78186825b20c444a88cd1805044e00d807b02720c8c18882030a66148420480210ada20c40958cdd1a7a0d7420b88d90311042e501807b8db61b7482380210216162c191831f06320c4403d817f02f22e140018c1a80f7008408585330a4201ec204840706460c7c18c83110c3e10ec385859d02262e940028ca48227006c299852100f6101c204870b0b3a286446387d711461f7a085c07b004215b465f81a5004215b42998521080e1024385859d1a8a20c400d8cdd03fe04ac69e83d502261bdc1cf83a3021633e2089c28d18f5042e823814d004214cc29783390702009c159806a80f700842b6801b1062042c65f8cdd034a082c03d812d022634fc0c4835f03a6062c4648745073e406c19c83550e9d0d7e00d8021025614cc297831900de281c3088087089e) (ReplayFast.packedGroup 6 0x1ffc38b87670132078c05b47e58136005c05b47e380820a9c061875102361dc43e8c6a513ed19d629a83210b0a0ffa32ac01f0832162e05b84ad81aa021211dc11b0daa1b4c4f9876313e9078e020811b01861d9c0908017104902e62d1853e80831d9c18e81210236044408e8321127e205c16880b9132e010431e863b12ca26341518267013a11dc5b58147129a1d8c4c982190ffe1c5c84a80b70476005400f8123095a26020a3c01d042a19d405b40418a560c5c08e80b9132e1acc08d893f05a2048440b87670a6a0c844ca826f08fa162c1ff89930432106c3e8868700820a94151895512ca190c29f8147129a00742b3866d0fce091437781d1006a02120a3c31d062e0c8409381c902fa051c0cd4041823a048440b821908fa09bc369811110021d943f580410cda18342b38523061e1b2c2f0811d129a048440b8219023624fc18e865512d61f7c4b0805503c604e412d47df863a0c84301814520f605f23e8c11d0242205c19085350172265c3b3899504de11f42c583ff13260864369852b062e1acc08d893f05a21d44088869b0bb616942ce84f10ebe0a1c400880915351d7e6718cdb0c2a337a2c5c11d132a1b4c29583170d66046c49f82d10242205c08885350642158c13485430cda18bc3f589930432200415282a312aa25942d6869b0a7a1694524858a8b5b148c18787108173046c08e893f05a2048440b87670a6a1a74154875f132a09bc23e87d10d2e16b42b180b90422083410c895512c2264c2fb8922817311f413786d1022202e22d6c69d04de11f43e886970da2047409088170a46044429a8321061e0ffc4c98219083620042d690830faf178436545ad8ffa1a7434b87510d460474190853507fe264c2b289810ffa046c3a885ad00c61a942988523023a14d4295830f098a263419986cb079a0df41fa86dc8fa31b4408e8121102e046c49f87510a46044429a8321061e352c36385db09e21f442b183ff1326086430a82f28fa304743688121102e04443e88993043202e23e8c11b023a24fc2788535064218bc2f086bd123a20123afc69d0ece14c418e875f0d2e1f4433847d58c7e26323e8c751023a048440b86cd1746007c00e89810b0e2532366c121023e1b342c3802a8f8300cc00e8ba28ebf1a74291830f0d961b1c2ce869884ab1d7c12a47518a460c3c33986c70ea119a608886688f4f048408d881d0432275a3c9c11b023a2764062897a80f7046c08e807a8f1f046c08e811f10ba031443946698f761fa43344781814a0354059477f932a030c4fa4771818613344fb47678236047408f887f018621923b1c5350642160c1ff4751823604743a885da8eb7020c377876a8ea314ac18b86730d661d3c33b886e8e9f046c08e86850cf203aa33bc11b023a19dc03dc07b13b51c361de87bd073617b4085833886830f6419d833d06aa0e7c38683408deb0c8418b811d02421bd23a1c2f10c061b2a397c21b03a1187e30f8e568df70a4c0cc45af8df616ba396c1f102990ec6005801307611c4636382690d951c2e2d383988e13089404a470788861114080470587760e6a381c5a103f2066a0f9c1f3022e253a225c3e103c2112a37dc351083e0d4a0c7c89d031d1be62cb86ab0d3110862f884210c6107d61b5835083cf07d40f380fe8de70ef41cb411387b2044c80946dd8b3e0e7236dc23509ea0e6a36cc5a50d56152434c869520fa0bc430186668daf048408e804a8b9f09142e746cd8242047c01646bf8242046c03646b98242047c015469f8242046c1fb806c8d1f0d540164681990a18d4640467d8242046c08e804b071e01b233dc2450c9d19d638b87fe8cbb0ad4352465b8242047c0a9801d00662dda325c275029d18ce1b8834e8c3f387c0798e66862b208c050880c839f32d41298c4c8397072c18a81ce8c3b15044c4461b806200ac240842d0201186610c841b0c45185e2fb86ca88d709bc23e80b50f4e020a233c46b0a3a119a308c273043a05140c0460d84de19a2305c3bd10ed1826243847f06a106f60de81bf01fd17b61fb8398849f0d4c306825f0b3a093a2f3c42b123218c2193c63312320ffa110c221064e10ac19145b98aba20ca2d9c59f07fa0e62138c14f05d209c400c45b18df61f322d7c38306a1134e26986b28a5f1acc3274187836a065c0cc81870a5d164e27b868f0d8d15fe17882e7033514de24684890cb50eae2d382e9075514a62a985a70a5204dc0998199056e14da2bbc5a70adb0e642a987c107360ce424384f5099e107c0804569869e0d4c08bc4f3022d14be0da8a9f0a2a14bc09b45338332065c09981370a520adc299452f856e14ba29bc5a7082e065c299c2e30a5f087407f4529826e09e4099452182ea04d228ac1b5153e09e409b442b885618c2282c55d03fe054227cc4d7020112e60b6814a895b161c0c1444f83e216842ae844f07a511e616380fe88a7066c15c8196822f120408b436787720d9c08044518abe066c227c14d032e0b8413983dc889b0f84225c38d1f7a018221dc5030a0a184a20bc5a703310f7611182b901fd0eb60a6814b0a7a0eae170819a875331145bf837f8242047c0b3802a86c7048408d836183e201aa1afc35d015e18dc61d435d8242046c08f8909101a015c43e4327884217e411086308647157c1a7431f8a3e149c25743198a7a)) (q (ReplayFast.packedGroup 6 0x3d42ed86cf020a25e420d80bf0d661a6c2d181150f2618ec31e897512c612ec23b809d0f6630ac85c84a1087904562958317017e1acc07a869b0b4614ec29e8121023a01040628813020a25e420d811b0bb61b3c274878f0a6a09bc23e82d705b615944b781e3023a0104062810512f2046c07a85db0ca6045216dc1111a3e19b424b843285af198c090811d102625e420d81110a6a14ac2b185890cda1fa43dd81e3897a12ec4b8902712e902fe05f8121023a01040628813020a25e420d811b01ea176c36784e90f1e1d44088807b0d2e12fc6a58d510c2a350c0f1879304de11f437641e38242047440986cd1746007c00e896f0b0e252205fc121023a01040628813020a25e420d811b01ea176c36780bf09d21e3c3a88111062e14ac2f086bd100e0abc359807b097e1eec23e81e30f250abe2ce869a83c7200c23688070222047425f86a50f760abc23b89630c7e25d2082c11b023a03d42ed80bf02420104062881309d21e3c3a885350642047c31783ff0bc2158c07b86bd0d2e201438f81050f261d8c2c087c112910416137847d0cd903d6090811d008203144098751023614d419080f512f218bc1ff81e30bea2574038805504d2302207ac0410a62148c18e830f01ea058408287110f250416090811d018a204c4ae80550836086436a84e90f1e044423e81050a32177c00b8082820b0474090811b062e14ac25f849512fa1acc34381050c0201c45fb41618a460c3c36540f58082148c18780f50d950456020878f08fa09bc090811d018a204c20d86d509d219a207ac121023a031440984e90f1e17842fe86030c0e25cc02b810501ea1f7c3c940f588fa03d2082c11d097e12ec4be864112e903d6090811d1026106c10c86d50a62044429a87bb0eda14643ed879b0bbe188c1f480830ac6159419f8015070225ba05fc121023a010406288130f1e046c17d82df01f203d416d82d70bb625744b381e30fbe25e43c9841b08d600743e189488083046c08e804113aa02fc56e810505be0b6c2ed81e31511041608e804112ee046c4ea8535064202fc56e862f07fe03dc08282b5099a178408f88f102c22b7c23e826f0a26048441c8751022204542ed84f10d7a201c40487bb100210441068acf0bf22a2208ac535064218bc09088390236275408881e30bea2a24567820d09de10443b740fd8fc219b207bc3170a5609a435940bf823e0104478816115be11f41378513023a25dc09088390236275418e8111062e14ac1908219083603f408286b301ee02cc15682b101ae036c5518a510f52190c00a801d141a049c05f81830392156483e40f7823e23c409088390236275408e82df01f203d416d82d70bb611ac5448aa90b5a005400e8611141902ce07b841b04321dbc18380d901ba03043ae80a501e602ca07bc21901ed03f610c847d04de0ad408a80f781fa03ec07b830701821d743c04115856a133420d821908fa09bc3b7851901f203d42ef80a501aa04520b0c5130082047c478811d024220e408d89d50ea21f440b0826b04ce283455187630fbe2b742ed841b09e2047c478811d12ee046c4ea81110c7e18f456a8105098e11dc54545138082046c4ea8751023a14d419086d50d9e1b445ba8add0bb60414343862f07fe17bc453416180821f8c3e88161023e23c408e8977024220e408d89d50ea204441838e6f0eba11b43ad8a0d003a1bc42898ad48eb701043f187d102c2048441c87510ec61d6c20d8adc8fc7046c4ea811d05be06c23e8c11d008225dc08d89d5055a0ad4551863d02091d6e08f88f1023a25dc08d89d502220c1c737875d08da144c56a84c708ee026c3b780f7016519d63ae80c108f61952289c63b020a13343524161824220e410a8219141a1d8c56e40418ea2048408d81110ece010406182a7104a0584289850d08ee11ec23e89ef13be27d411d84ad0e82200410a8219135a19d44f947418236099c31f89c2895b046c3fe863b0fa108ee08d811d05a606c63ef85da82c3046c02080c30242209415387670ea204740d889ad003a0854135823b0bb61d6c4f9841b0fbe27d42b38161010a2474380416184d6085400e811b023a0c5c19080350072035402380b703a21c64091874102c1051e1358215003a0c1c0a380c109591d6e090811b104a044429a83210c5e17d40f189e700e226ec2088727059e2da43ad423b8ece09ac090811b0186209410a801d054e044429a83210d9e0b4c0a38801060e035440480c1010a142420d86bd13e6178431741b18236010406187670ea208ec0d8826f04ce27d44e1876313e61ade08d811d01861f7c2ed8121104a106c1538531063a044431e86710ee227dc34b85631aaa1a943fc87fb085e1eec35b86188fbf14c4291831d061e1c46388867083630104061811b023a06c416782cd05a626ec4e385db0f8705143e184ed0bfa148c18786990d8d13b62918321061e13b23e1c523062e14ac18786b30d0e16b43ef86ca89db1b2410285a50d31078e29a83210bee18ba0d8c041018608ec090811b104a1d44088811d062e14d4295832103c608441068219008e26ec4f981b10c5e19d42f085f90bee277c4f385db0d36106427686b30d7a1dc43e141e38082030c08d81e313861d9c0908825022208ec15387ff0e2e20043fe87e30c8a1f944f741e382220104061823b054e) (ReplayFast.packedGroup 6 0x10cc179801d004620ea219c11b023a253406189ac87d314c418e8671024220e408f88f10082189c2c18581141a0f46019801d05e72e8c5cf86b517350b762ca871a85b7094416d8ade81d7094408d811d01d50b6e08d811d0efd0abe02085970d321a6c291830f04ca157436542658b2e0992143c555117d094602086f90d01081e090811b13ce211402a8a9483c7165430e41b187fa1b720d2c53506420c3c2f986310ab208120c9c2190c4104be10c841b08e104561e0839a820b148c18786c681fb047409082d50a6214d408f869f004a00ac0bc837c81ef048408e804881eb05e4099404180820c5c640831d06420c3c31b894a817f091409b40a587c20774464405980b219fc33c89f880b320f44ea40418236047418b852b0ea2010405f80c9018e03dc05285e100b2176c15782d30d661af44a28803097e0aa443d4059814a178407b811d008202fc06481210236031c40780f51282106c36a8111062e14ac07e8059020a18643ed87bb097e12ec4a2893b0d661a1c3204105808202fc06480c7014a03dc08e811b01ea25042b18059023a046c08f88570a62148c18e830f0d8e19c42ce894304de15942b389351252041408a84bf09762514320893a822b03f408e81210236203c20d82190daa047c42b81110f6a1edc38b86ef016e002404241058a620c7429a832105b501c623686a680b30474090811b101e106c10c811f10ae14c418e85550ab6157430186010ce224b40388939128601646028bef17f62f8c2b2856703fa005c23540a58a460c3c36580a50a7a03dc08e8041017e0324090811b018e203c07a89410836086436a811f10ae1d4408883170a56176c34d82d30d66352c6a889450c2a12fc15486a51a861fec3fe85590aae1eec4008cc91a3211cc23d826b04c604ba07ec11d0236047c42b847d0fbe250a052c0f7023a010405f80c90242046c063880f01ea250420d82190daa047c42b8751022202944a284bf05521a943fd87bb08ee11f449d89430c7e1f7c49785db04ce0942052c0f7023a010405f80c90242046c063880f01ea250420d82190daa047c42b8111062e14ac35980a50c7a19143218943127614fc83e826f08fa12ec34387b50f76176c38f82d30cda0c1c2b182870ebd029629583170d6603dc08e8041017e0324090811b018e203c07a894104321b5408f88570ea2044429a8321061e24bc151826702c2176c34d82d30b46169418388010182202435e85e5125a081c02980a5006a0f440e68937007a011a07bc041023a046c291830f09ce176c365811d008202fc06380c90236139449c84e70bb614ac30080f705520a8c4a2892f0c86064a07bc0bf00820324063811b023a139c2ed84e51272181c49682cf0bc2047c42b84e3127a1f7c4a1826f0242203c07a89410836086408890830aca24d41a481b081eb010405f80c70192046c08e8535064218bc07a84e709ca176c2fa893881eb010405f80c9018e03f407a811b023a14d4190862f07fe03dc4a282a9097e1b443a88111151503f608d811f023a215c23d847d126a04144a140f5817e046c02080c9018e047429a83210c5e0ffc07b894505521b442f08121101e047c42b8751022214242088419127224d408a85f9020a176c496894305a6083413782f2817f01043a881210236044408e83170a6a14ac190878f017e24cc40e81e301ea1e4c13780fd0a12106c208841913ae273c4e5862f022a17e40d285e10bb626d403d82dd041a0ad417940fd823602fc020878f023a24cc07a879308fa078c260811101fa176c273815f8f761fa4329860c81fb148c18786cb03c601043c780f50f2611f408d811d017e24cc260811102be1eec3f4826f0a6a0c8407e83ff0ac619b207ec11b017e10cc4e785e103c601043c780f50f2611f408e8933098204440af85190792177c3b6879b0f761f6c1378121103a14c418e85350642275c3d380fd0c46195416b8567139600544d4818307060e042a9833f0ab60fa402c89b50bfa14fa219c5e103c601043c780f50f2611f408d811d017e24cc260811102be14641e485df0f761f6c1378121103a14c418e8535064204542fd860113ae1e9c07e86230caa159c4e589a905ae0b6e00a81830a220e0a16bc3c90bbe162a0afc04101ea1e4c08d80bf09c6127427289d3139e04544eb815f02c206c408d834907ea272c2b28d1e836314c4291846082bf148c18786cb01fb158c05f811b00821e3c07a879308fa09bc08e893309821d4407b807b056a03f208ac535064217d431740f583c6046c05f8041023a04540af80f509ce06c20f1c11b017e047429a83210daa1b3c4eb85db0b5a0ffa0afc11b017e0474020878f0ea214c418e847708e611ec4e889d313961f7c2ed81e30ce204143d3811b13ae1f7c08a8121103a148c29a8321061e047c2b185871352007413580850e02030439f87db02be188c09c85e10bca178c4da89cf040a0d2420385a70d3600ac5d141e38236048440e811d126614d42958035007621ac4e641058a6a0c8408241158236048440e85350642106c20c89d7139604162c083fe81eb010408d811d017e24cc26081110f7614643fd83c90082046c08e80bf126613043c787510236048440e811d126619744ed863b0c7a27444df82670fc902fe020878f0242046c088811d062e14ac06284e91026))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c27682af0d9102a6011811d0102262c07580b3098a263408d82510992018c283897705521b4402c893f05a2047c4328121102e04443ef82db04de1dac18386ef0e62020c0838015003e028c4c08991069202a2040c11d004603ac05984c5131a046c12884c900c6141c4bb82a90da2016449f82d1023e219409088170222015c3ef82db04de1dac377879d0106020400a801f006a260421280a9070a0cfc1f340b381d602cc065c6730a460c3c08d811d04a203ac01189770cf21b1c2ed40b3823a008c4bb82a90da2016408d893f05a2047c4328251008216ac08886a70ff61ff4400826f04ce0b6c4b287df0bb613c43dd84770fa9016608e802312ee046c49f82d1023e2194090881704a201042d581110642145c28784150836104403182f3131617342de85c901d602ec02c86a70ffa2004135826f129a0b6c2c184210e35016612885230236047418786730cf2176c2fa86c88047094402085ab023602cc3b3805901b2008c17c828b04760b6c23e80cb01d61dc430787f70e2e036c04b80b681b7094405980c302360484412876700b2036401182f9008216ac14580cb0ee203ac30787fb0cea277c3fc842f059e26ec16689c7002a00744d686110ac6161425382f28197094405987670186016406c802304760b6c23e811b023a0b4c2ed82cf13760b344e382890242209415380410b56148c088853501b60bcc20d80cb008e17544f1803b099603743ed80c10f2e1eec04083af07be014c1c289e70c0e102a06ec1210236209420d8523061e1f5c0c940cb883600e40d58755019603043e980850c4a005400e85630c2226b206dc523061e185a06cc1210236094405980c3104a010408e86d50da20bcc4fb85c90b96278c028803b16cd0166090811b04a202cc06188250082148c08e830f0422083410c804713760bcc2df85cb00b2035e2fb86990d910166090811b04a202cc061882504320bcc020811d0422011c2e689e30076172c07585c70b7e08344dd869700b22f5445781a50a7d008e08d82510166030c153876702220474011850d08ee11f44f782db0fbe1d042ed8801095a18ec3a740238236094405980c30ece047406b826f04ce0b6c4e187df0bb618f434b874f00461adc17940d78242046c12880b3018620941538767008216ac2988111023a14d43b588011cde0c1c3a98795085e1ff43ae867513be035c0a380db01ba1dbc3b884cb01b2131c03180b713de172400a833305e60e0c2b1843c81bb094405980c3023626b44ef8121104a0a9c02085ab0a6a0c8428380dd0c420bcc2c2863101c603ac35380590bea17dc39389e681c7048408d82510166030c41282a7008216ac08e85cb0b92011c4f18039076206b206ec50700a6046c12880b30186048441280410b56148c08e8535061e17841f289e7081610341c2859906920d2c4f884eb0bb61b2434c826513c600ec1d740db822202cc1538e6f01ae20043fe876b085e1bbc090811b04a2030c41280410b56148c08e830f01ba020428380390076011c03185d50b9a03ac17986a7032619cc02c85e10d91035e090811b04a202cc0618825054e01042d5811d082a106c03182f30b92173407580470072038a059c2510082048408d8111023a14d4190811f13aa23c441c80d701b6039416d86d308fa152437c81050bb60b7c0598add055a158c318859505622b3c210853e85630444128811b13aa048441c811f11e2039416d86d308fa036c06b811d00821be408285db05be02cc56e84f10b56104402b80dd042229442e580eb099a1eec4d540dd8ed61dbc37780dd01010ab636985ab027619b457087eb0b9620041088a5081cb09443f180db01ae048441c811f11e2046c4ea80410b56044408e86f9020a176c36780e515ba086405988010a1a11dc3fe8ad50d5218ec57040e58236047412880410df204141f485da81b7035c0908839023e23c408d89d504a201042d58111023a0c14137826705b62a8c3ef85db09e218f431f80eb15aa133423b809b0d5203943fd803900761eec52880630836173456e40d784a2010417e82ff0562036c15680d7056a29445518ae10b962b7423d81211072106c08f88f10f5211dc23e8ad50c7e0b6a23dca510082170c55181211072047c478831d0642005400e801f141a2b1c239c1270afa060a238c6a9082a28ba21ec2190836216a1e8c11d0242205c4bb82510082084410c89550b960bca1e4c5c90ced01fe08d811d04a2010437c8471013a031408285db09ce1b3c090881d09821e3c088863b0c7a27444df84770136099c03f409d84a211c43c780410df216ac090811b022204744098933020a13a42ed86cf07a218ec31e897512c612ec23b8267013a01fe62084a5094630ac21e8599022a1eac85c8ba907921ecc03f80b687a3046c08e893305be13a409088130f1e14c418e811f00f619dc25f86a10fe21fe45d5842f0d7a17843388563094e25e42c1858107a22522238c0410df209442d58531063a048408d811d023e031c064880f10ae04142ed868509ce0b4c238894505521a8c3f887f9175610bc35e85e10ce2158c25389410b0616041e8892888e3046c08f811d10ae18ec31e893b125e118604e8c4085e7046c08e8993018627ca011c11b023a0944291830f0d8e176c298831d0ce21d9c0208121023e189c2c185810066) (ReplayFast.packedGroup 6 0x105420d89370b9a2502040c11b023a020203cc01d04a2008c01c80c70236047c08e80c910ae09bc090880f0da60104088807b008e01e4040c4bf097a25142ea893680f3094408e811b004600e40648111003a1b4c0638121101e047c42b826f00f6011c03185db08fa01042d58523061e01e44a2807f8b9625043eb812e80f70a94108880080f3007412880230072031c08d811f023a032442b826f08fa048440786d3008216ac08882a90d4e20043fd821904221eec4a08047082a173449b4063803a09440118039018e046c08f811d0192215c137847d0242203c36980410b56044434284e705a6018c4a284bf05521a9c3fd87fd0f76200420a841b042224dc4a085cd008d018e01c82d30046139c342801d04a2031c08d811f023a032442b826f0242203c36980410b5614c4088853500c612f425d8937127617242ea8941008e0864152843d1002158c2b28809126a1af435d83330bc6195c1be8939069224f2031c04104a2008c01c80c70192016416984e70d0a007408d811f023a215c23e86d302221db45d58a9a80b30474090811b101e105420d89370b92250201cc01d0da6008c12880410b56048408d8111023a1e3c23e826f0df201e406284c1103a04142ed84e70072007c20c806300b21eec17f82110ff61aa402385cb00f500e6011811b023a094402086f900f2031408285db09ce048440e84c1003a1e3c23e86d3022200e420a815e8073008c1288079018a046c4e5811d0082152437c81050bb6139c260801d0f1e09bc23e86d30b5614c429a8321139a01fc01c832900b216f42e4807b0276158c1be8f550c61016608d8121103a04444eb87a70836016201cc11b023a094402086f9004601e406281050bb6048440e84c1003a1e3c137847d063a0c5c190830f010227441998d01094a19dc67885c10baa045402380390dcd020604d80b7088242e438a407f8236048400b881c80f30944011878f0242047440980170236047412880410df204142ed8023126613a40908813003a1e3c137847d0da616ac0888081010625e403c82ff042225442e685cb12e211c403d4079823a04443c781211026046c49984e9010625e416f8079082a01fc1e489708107086420d80788103094402086f90046126424a8d3880f301e428c85df010501fe090811d102616ac088850f082a25c42e685c9017601ec40087fd0d4d01f62b384a680c7007c20c805985ae146200ec01d0046094402c80c50236031c4ec84c1008216ac08e853506421be4082807f0bb601ec2738677056a1aa43f88bab00c60bec3d386bd0b061784318406380b2094401180c7018a046c4ec807f00f60ad426080410b561aa43fc842f003a048440e8531063a19c42b1858300c618944eb401d8046094402c80c50236031c4ec811f10e6048440e84c1008216ac4d4826b003a01fc03d82b50d521fdc38b90950de2274431f89bf013208e2031c41b0832275c2c089ca80b3008c128809d023604743c980c91285008e1288531063a048408e802312ee205c02c821504322534179806305b6160c33840638082008c02c8251023a25dc090881704320bcc0318215129a08344b08303023624fc08f8865063a0c3c23e807d016a0284371896a80fb008c02c83d101d60474090881704222554020825112ee086417985cd130e132417f85ab0e2a11b406586a680f303cc07d872b0169018e08e8121102e08544a6820d12c208444aa811f10ca0c7429a8321002a007c03e8079130216140c181810c62070c0ff8ba680b3046c08e8023127e047c4328121102e25dc1288041063a0c8403180a901e6020417e82a5054625544b285c30c7a0b6c23e8059016a005400e801f129a11cc4c040598082047401180630152014c08d893f0242205c02a896100ae262c06c897701020a8c4b2863d05b6094415289550b960bcc2ed80db01f6016416885ab0e261c645d5842f01ba18942b384328103046c08e82510082008c03180a900a624fc090881700aa258402b898b01b2176c36780f312ee0b4408f8865022202cc07182db01021ffc38b80b508ee18ec4c640e388fa09bc3b440d98a4614d418786070e861b2420582650b2e0e6a059c0db023a008c08d893f0242205c054805512c2094407d805300c625dc168811f10ca0104291831d02220c8400a801d003e25344c080b305b61b4c13787650ffe2eac38f80d90b2e03742ed87430afa27940c140dd823a0c8418786bb0d7a19642f0896b028a082206dc11d0046046c12880db12ed02a608e802312ee094408d80a901b719cc08286830bb502a608e8023023e21940908817002e02a206cc11f023a008c43280b305b611f408d8251020a183432985da8167047c08e802310ca010437c863d0c762594230898c8153018c02c811d004625dc08d893f05a2048440b80410222020c06080a905b6020431e86f912ca2dd41518306815304740908023102e016408d893f023e2194298852308d6028c23289908103047c08e802310ca099c31e896480c7016408e80230242205c03180a90102020a054c11f023a21940908017102d0206065811d004625dc07582a9008216ac04086fe80c7018c34b811b023a09440658023127e03cc62f408188da1a8a031c11d0236094407580b30992018c011893f0242205c291830f0102262c054805512c2)) (q (ReplayFast.packedGroup 6 0xbee1828e6700220bea066c305019a3a1c008854f1e9d0c162a783048693177c28c4305860a004c1a483af8c6e3c1a182c013055e004c1d7833f08ae0c1425083b1005e002c0078dd2860b18dc18243b791220a2a1d8c3db20590ebe06680131faa0d6631b8fd685370a6c0cd4335873e15aa17dc55105f50c0e1818dec85f7153c78942f581e60bd2066c33505f603341ac800d075b15442a78f50870715442a18f6a86cf154474443598aa237ba1a4c54f1e090cd6005801305f6033419a43378a06043219ac54f1c090bfe2a785511dd50bee17f82fb0aa2153c18143058a9e3cb2181c00b00123a0a17fc54f05f6033431b8e0685fb18dc73142fb801a033400880130aa2373217cc2f9001a002475c42f99c1200446ed42f7844e0ffa066c54f01990096243848b00490bd622e80ac85e7074c2858f7285df40540a040cd8aa2033417782af855e3d42177c551019a0b7e00982d6831f03cc0c742db80223a4216bc0111d1103362a780cc859b0b3475b40cd8c6e033475b8551059b003c7ac418383060e72131c22902a1094683188ea819b154406641038c6e39ea066c013019a004472b40cd8a860cfc017801300a600d422b890306ae08543bc877b04a21c8483084391cce187c00380ab015a098c21880cd01a20a9c081426582a600aa0c1c70303f20bd40394151829a05441398182847700140078d7e8357003c762402f8476099401782cd0a9e06ac48042d38c6e36b2168c005001e35f2166c2570a36147c28e82c505620cd41be854107990ac604382cc85430a740cc41ed9d1201a60018d8e805f152403482650a76150c2a7802f0357001400780131af501a6132853b0a86153c2a48901005f021c034802f00d6140c0868309061a0724026402f810e0ac420e83cd0a4a0a841be81ff03da009447d802e80d306ac281810d05ca01a40cd42cd804a01ee03d802e8563021c47e856a8357021c03581f9054206ac16242a18a36149c203426b801e3af205ec0bd0055099615082650a7609ac3de82a380260aba135c2a104ca004c29d8005001e35fc7598545077a0a8c135839a85470e6c1fd83ef05450abe0078eb2855b3f8c31a8fe0854712c415185250276021c1c0833685533fdc31a8ff485470e3c25884d500950a8613286370026153c0078eb68517115c1a3426584ca3a242a780111ea10996132826f8c6e3d7a135c4a9058909962a786370c723d642a485431dde14ec22b82650eea1de412887b90f9210e47458e8d1d260d5c135839d0956001c6ba8257810e095c81d426b8a720f541fe8e8f0e9a23bc0e981530a16053474081db1cfd099622b8215068e0d641ab83d51b223de41ce903b010e12ac12bc24f00d9094629d87750ef61dcc3d1843509260e6c1cf89050661093e177810c8477153c11d8013047108ee70f80111c6108e672282198c6e392210ac4570689084612b8150817b41fc05e848f005d082e23f84468407146c2928462809b012402684dd09c107ce08b810107d60e620d5c41d079906961f9811683270dc40184117876e045a0c4c2e105c630820bfc4a1071505860b7803082bf0fd41ce81f30731051e14e88ae8277133c26b839a825f0fb41db839882530dc41a84117877e040208ac117073900862cd802080ff154403f405184e60142083c5570b1901f62a6807c820b156c12740fb86ca0d9a075c4511841039600e812880c7107403140e387761b6a06ec1ef0759036e20d819281b3166438240d78aa219ea065c59502fd03262278504818f13cc15040bb8346062a05bc5a7073502d62ab8632816715343d740a98a96062204ec2830415026617385928107169c0cd4029891e00a2040c553067101fe122906d050a1fb203ec1b7026d01ee13f80bc80f30b1c26c86b280c7107c47c405987c60784445405185d2096a023c4b70a3612d2020c2b9061a0a5c0e3403d88ba0d1201cc21b0405008e29e853907660ce420f8398803b148c08d811d061e01042d58251004600e406380c900c6176c03c80590a0e14242728939003a251415486a70ff210bc01e86c90b2e1a6201ec11d0242046c40785e10bea064c4a0401d8236047412880630bb6008c01c80c9018e010403c805909ca24e403e849d0a12141c00e811f10ae09bc090880f0da616ac08881050b2e099429f89370ba2011c028803d178e0ebc20b8799177a0a2403d407d8a460c3c30086ca80f319cc08240598236047412880630bb600740118039018e047c064885708fa048440786d3008216ac2918111061e01e417b82cf125a020402c89450d4e1fec3dd8415083624dc4a085bd01ad0166020801d0da609440118039018e032408d811f023a215c23e807905ee018c2ed82cd12620b3c496808101061d5c14482fb0242203c2d5852302220c3c02c87b7085e01f449b809900fe011a04cc03d035501f602c85ab023604742e485c10baa01f44a040818236047425f84bd0976251449b893b0b820584301864080fb0474090811b101e0c84187807d0c4224a42f081450332081203cc11b023a094403185db003a008c01c80c7023e032442b847d0242203c36980410b56148c18780790fba020402382a50422020c28784bf097a251449b85c912821f5c31040838ffa16ac08d8111023a146435380591289020608e81210236203c08880810a32) (ReplayFast.packedGroup 6 0x66429d8136866f058c26241d180d60cdc037419b83a2166c0cd40ef89be03ba262c1af098a14ec09944c5835e07940cb448d8c9e191c246827d0ce11306267847f09e6040225fc33b067211fc27c44bd877a0ce225dcfb303c23e0a25bc1d903ba3e8a25ac6371ca512c62ab88a6841b152410644ad885a1c22235c5571eed06962ad81a486c716942354051829201420dbc54d036d0a862d282a081c71664071412f8b3e04ba094c557025103261b180c8894f021c3ac840300da40ec27f824e83d307a407f432784560c9a24ac5970a92429a247c223058e0732075c36301d511c6355869284e3151c13844398b46229a0a7c55902de053a21bc17902690fd61fb8352865f1aac85040bf817e18dc0088e62865b18dc780432b8b4a0aaa106c5a308e102fe05f8011020502fe24a80bf0b46004424784570c6e3b2c195832d065e061e10a902902fd02fe2478349030e10dc21c8637001a004c196832f042a1dd483b8e911bb2083405f8edc84db094c46941878026061c00880070c6e3a441fa8d80830f004c2478457092a0d2419486370022001c1958e911d423b2c61d8d81048a173c0c381370a42054c0bc8171058e03fc76c829906ae09b4836432b894210d43cf87a120361e2c1a2832b02fd123e247801104c5127609a813702a60674328813e893304d409b81650379125e2c7822b0c5d03362d380cc84e3156413844958c72004417c43b789420f641db448f8c6e01841a4848f001a004c0088dd9017e3a42247c0111db911f6250838c817f070c05f40938452024a23dc6ab0df21a5418c8477861a199a239c245016511c6355818687cf192429083e688db0764728446b8db2066a0c3c64f0c9204ec0c341a5834a189c08244178d56105c37c44518d56193a219c5230a6211942d743e7891219c215dc0f301a106de2cd81b70a650ae62508f9c830f1224223412b9df218dc77b4107857618e431b8fce80cf3ce431b841080c3004c00883e70022019c31b80610a7a0d24095800d020d04ae030855f00ce18dc750855b1dc20d240ed82b8820f3ab461d81871bb10186083806100ce0d2431b863901723e02083c061020e019c09583490c6e18e429f85a31f5905ee26d817a82570d24095853f0b46004431c80071b050186033810708660d24008845100c204ac23580071ae501861d1834900c239a2235c3a306920182230c6391d45114600883491d3204ac0038d7c888318e4766412b86fe04aa1f3c1f300cd0cc631b8f66820f041c21980670692004419841158d3e0fdc08a85ec866318e429f80ed0b3e168c75782b903b63b8a15cc5cf048a054c09b8441027d018625080610f0e1e343b990770f460cc421b820c820f10cc03382b908a200441d183490c7214fc73e907d0b3a39ac00385ab1cf235cc0ed85cf048a041c0a981371cea04fc0ce861507cd114631b8f30857310cc15c8066841b091406b820d026d0ae600882b9089f18e417cc6371dc90ae61a4853f0572167483e80111d923aac03085cf0f121e440a990150dd20504125807e857317842d583490c7214fc15c85a906920ca4122843d05f10ae600883490a7e1694227824b0c6e3b2c00380610f221ba42e7824520da01fc09b82b9053235e41118175183d113e1a4844f00c21e2480a814102a6173a227cea7048a076c09b81430883067446d443d836a04da219c0670c6e0b6a0c9c5a50335019e03381930aae004476741938022019c1a48e891d9e064c210c0071afd064e0bc83710842064a218c4a5071505a60b4814f045a04d2217c0031b3101e632680790c91109632686490d5a111a210c09d0b1d09c64898169026a09c409944178d260f2617386ca8557061c0da80f6820b100c0ff81050a0903ae0f880ea8307168c0c141e7836a145409b822f0482079c0ca415f8b3e057a033c011082e156c76984170abe14f400880670692185472f8e891d3639cc155839f0bda0e6471383d501e60f2220bc067069214fc2d180110415105680086351ffd104679a86351e6d10367b884018c6a3dca15dcfc70c6a3f22033c3490022397c76283a31d12019c2ad855f1da63a6c30a82ab9daa094c12285cf026e054c0ce82ba80cf0d2429f80671da61674105ced70c6a3b52033c0070ac60d24194861500ce3b546bf86351dae091429082ab0c9a1924356820a857716dc15d814080cf0e8c1a4835106a60d541ea83890f121e1c3df907700cd0fd60b385ce8257221c3f98a1d043604aa1f4c0f307c20f221f3c5b7057741dc39940e78576039a1b3d0790b6d0bee1f082fa86930d24009801106cd0f960d0818a87bf10041f8810087a318dc78c434980220d22198c331121a10d21e4c1e105f50d262a88348877f021c0254349802607ce31b8e908307060c25584a903e50d1e31b8eca860b18dc71542ff8c6e3ab217dc5b10e99098e31b8ec0841b067445041a5880607fc2dc81a504c601ba0d2c40303fe16e40378027069d060e1ce81a5073502c62f683f70d3e02c2066c3fd030502c62b4839c8157149429683cd058901862509030805f1544182802f1cae004417f402f860a00bc06683ac80bb03cc1ed834707621de43bd849d0dbe418402e80610156083404280b10691033618282d7005f0c1406682fb067e128422b83b1005e153c1df801106050efe6e6800d1d05))) (q (q (ReplayFast.packedGroup 6 0x34090811d0022012c5d440cb801a03160048c228187047409082d50aa604dc39c8016818332340078c22814b048408f837b0059028e2d284b080ef316c31b8c4e80e31684143405b87c211f202bcbdf001e2f6202ac555070d014e2a585dc80770eec28040399eca017a00bc5230a5612bc298801706e207241bf831d003a00e42af803b045e05a429f86710d1619aa01cc0390a06005a01cc1c9002e0dfc29885230a6a00e42af846520d2102c01d838706e100ee2a98547086500e600b81c9024600e41d48003181900e60e480170a62148c234853508120dfc01c803b173e18dc5ca403b8076000c5ec835f185d00ee22b845d1a6900e65c68bef1a2a309c68480af08b20d7200fc39f0f09005e00b8121023601ac03b806d0bfe18140e74017833a0c3c01c805b003e2fcc6398cb503b2048408d811f189a03cc436881b03161d1480a813f002e054c35c8b90803f016c02985230a6a102418780390392007c01d839f0dae2e9c0048bd88087148c29584ae80770724029830f0072148c29a840900b6007c29584af033a0074142818d0e9640cc5ee817f17ed007e0ce81210236047400f83db196222dc0ec874b206600ec40d881100860e2c0628c6e80870e7c36b803f178900ee0ec83db0236047408f80e100ae24b404b8c26803f0674038805500761bdc464838900860a9c16781d903aa1e24658901b006e046c08f80e106862db4090811b0222047c1aa801f08322e0c04280330182049c1838267138100ee02a811f023603840ce839f0dae00ec5dc8bc5116e07643a2901b202a0b0202ac11b023a257c02a893880e30674090811b023a20bc410881503b201c41cf86d7007e2ee2038c6f70186319202dc0530a4614d4204830f007201dc18e81210236047418b8321023e33544db8cd117ce0f6c05280711042202c0518cd107b6047409088150236075c0ef8317064207345de80cb007e016a065c0cb19b616ac08e8121102a2dbc2988523063a046c088830f0baa1734424825f056a1334363867119ce19cc33086a70cca242a038c0a507b61784291811b023a0c5c190830f023e038402a893901b607345de85ab007627842ea85cd13da097c03889e881b7048408e811f00960e7c3758355003e00b45c340a587b6048408d811d023e22f44dc80a50147012c1cf88b301463122052c121105e04744af85e10a460c5c190830f039a2ef42d5803b151a17542e68a9904be2a5c038c2b5099a036c36387d30ce601c203bc0530392148c18e8121023a0c5c29a8321061e047c20382050d7e12cc0e180a519aa338c4db8cd117ce2ef41e681e112be20bc03b803b170e1a3c37540a5839212cc0e185230a6a014c20386bf06420c3c102819d0242047413280a508de34446618c01179e0f6c0ec84ee88df0294190830f040a048408e83cd08de2f8c5d381db09df257c01d882e88df0c8418782050242047408f846f0316257c45e882f0e8a00ec80d901517722f14160c13f0582196a132c5230a6a101c1328d24814b13c45f780a51a2112ce18b8321039a048408e804b073e148c29a8053080e1afc1878205033a12cc27c8cd4896712cc6888d2509de3002259c5230a6a101c13280a509e22fba132c11d023e341465a8bf307c607844af88bd012e30aa029c1c9062e0c8413281cd06e2014c090811f124e154c3c186e5186e000c5cd42658392070c1b880531422156c61b8009179d014e0ce805306420c3c2f082050242046c0358be717c62f640ed818b0e8a4054090811f0006133c1328b78839f072418b832113ca14fc0e68553124d014e29a85e103920c8402986311246155c2df89e480a70c3c29185e10d9611bc29a805308160c84102819d063a048408d811d023e096c0e788bd105e257c4dc8a850142313427f839f00761b5c5d7446f863a0c5c190830f0965073e18e830f04b6048408d83e108de34a40e78a86896707740f089b6840f048408d8729040d0f361ec83e117dd0df6516818a8393072419083170dae071a1b8c5230a5612cc28341c98a120c8418b81c9038e0f2c646839f0b8a174c1b8800517110dc629881210a6a047c1b8802d005605bc853837c86e333c418e81210642047c016802b06aa05f41b88ced0dd61ddc5f583d50d7d06ee29a852b03760f32286c1d9027d142605f8011185d141e00e8317061e0a7a1c8c317061e0e442d1829f0039140e2918121023614d4035806d03fe101a27fcc57189202945ed44f989f234445f780a519a113e618e811b062e0c84187811f09e2338c4db8be718920f840f088b3117a028c4dc44f189de30045f181db07b22322277c3db014a23240ec8cc2886f151c21b44ed8446060223cca15026e058c23c44eb89f61192274c5370ce1139e12285510c99139650a83dd026d138e114809481eb151c07a42b389b60aca26ec225038d0d6e2a98132836b06d40ca415b82b60d6c0fe44cf83b604fa1b3c6ab0b2e1be434a84f7099e12ba0fbc367031507a60fb81e8893f127c26e84a109463f6226ecfe3094a3f5224fcf2f1e56127c79444d989963c6c78b849f1e29132e43084a509463d8a264c55f08cd131e2d382972155131612c814a85730ae47d38f21094a3e6215cc2b90946127c78f42b985723c921ffc5a7032d04c6122855102610906309825f0aaa0ffa0ccc1b30482) (ReplayFast.packedGroup 6 0x115c7d2409988b211747ca40338d560e242a4864704fa026415f8033044e030414c85970a921aac34a86c3052215d429f42e385e20b8c34a42918c6214b433840338a921aac32385970bae00cc337829107821a6415b80c3076a0c7a1e0c22f07110cbe27e83c8856f1a6427b86948523078c14840c5883a0cbc06282348523165c1f5428384460a42019c389045e1aac2cb85490bae02641c480d70c8e09f415b80190ce21474292848d05060afc34c84af07820074041909709ba00cc1af43cf8a4a14b41e74417844e18c21f5c51b09a2105a00cc2f100310b9e26884f30185026604c82b787121aac2cb822f0d2902660b485970a921aac2ec84270c8e0e2415b84d109ee030c33780990a7d0ade0b485970a921aac2ec842704fa1be417382b7018218ac31484170a3a0faa219c4770c6102662cb85490d56176404c85ef08f509ee11f82430181075e0f081d683bf0eec2a58735007505e641b828d03bd03d62c8890706f603d421b8179008a00cc13d8924885718e477d44238c6e3be2210c08703a1107e03b84e3085a0ce220cc21d05d20514102414d8abe0532208c4cf202e410a02cc45d04a601620e4c36903910286355854f067205a405085d6849f1aac39e406f80da093c037440983ba237c3e7874c880f18e47ad43eb8d8219c418d863085071244141867087bf1a3426943dd8b460e521e6c3f106ca0d321d4c3b301850e462d183178f7a12f4826841f062d0e262a48450846b165c23840a787d6029a071c0e302120fbc11a437f8a7219321bbc41f085a01b21a8c3ef073107262a28351069e07242a2818e86e70d44275834e86e318dc6c9436184a602b21a9c0bf06a50d7e1af8011001a001c6ac435f86be35ec0008dd286bf00240018d6086bb0d4c6d480031d650d4e008842086971df481987b083070d4c4718182865f13d420e80c2864306bc2bf80c0831f13ec0c741298a8a04a4483825d016a11fc26b84fb0392030a18ec33305890c5e2d18109066612ac1cd409b86f6026c48343158af21b82187c2730181079e2d181e6860f0a0406042cf8456161421542c186ee37a203bc42900ed0ad671e84b71f0d036611a854b01b2032c01d4183a09a060c37942a781960e6a13ac59f077a036a138c42309c5099e102807284cb18e46c1424d9dea3be422a8ef6840f3a340d18dcc83d3111419e41e789520e6a0efc74b0e4a033a0ebc8e902db03cc3d6402f805e14fa056c14320c602b20b5c16b02da03020eac4df059213820e4c41d037b0dcc19c406780ce18e420841bb9e9618dc7a441b78b4602c20c8c12f0952030a00bc01703d1063e00b84be8317005c23c4183802e13020b0c01709c9057e00b8498829f005c1384121802e06da08fc01703cd047600b83de8237005c0c14117802e045a085c01702bd042600b87068203005c38640ff802e06f207ec0170c3503ee00b83dc81ef005c29440e1802e15da06fc01701f5036e00b856c8043005c0104019802e0062065c0170215031600b81088187005c08040c1802e03fa053c3b30731029600b834d09820e72050c2270855026e0a7816104ea249203bc0450e11015e29c834b0671010e2a588e6806f0f6c1c4402b8b4a414200ec3bb0b32175a00bc02b002e0474090803705aa148c08d85350086007403b8361053a03dc02b81910136308420480a1040d026e0218231003901de03b8037002e1b5c1e586f4808700dc00b811d02420b54021402b8056026a050c077002e0474090803705aa0c7418b8321061e02840078c9318c2129465240a19856303c2528c40805701dc00b831d02420c8408f802b014a05f202bc07700ad026e03b809b1702003c5be409b80ee0c7418b8321061e0014001824c80ef005c01b8245018500de00b85310a46048408f80a101360304004800116fa1e0c234800900022df408f801702421e0c6138077014e0314004800116fa0dfc18e830f04b6048408e8969006e20d2053c0770242046c08e811f014e037c01b8314818303045e2811f002e04843c18b7700062ea2060cba90142000c5bb837f17720cfc03b85310a460c7408e830f023e096c5e9846908ba094c4b4809711c1026e04d80c1002e01dc090811f1752000c5bb878301c22f12060c00900020302062c457185d030600b80770242047c5be8c2f0f06115c613409b802e14c42918121023e03040048001013603145be40c18182005c29885230242047c5d4800316ee03163c184688183046c08e811f127a21f404b8ba881430284005800f1751028618e831706420c3c5da80091829026e090811b023a208c01b893c802f142406d85350a56026c00b83ce8137048408e809b0182031204dc0c5199a026c249801d050a036c03b83c107221bd41ce83d518d6308c0018b8906fe03f46568beb03b2063a04dccf50196036c5e0809b002f03dc0dd801681372f040c580a1023a046c49f811f10fe14c42958c23088e026c4f740a181422fac03b80f318d502860c5801d00ee14c4291811b023e1a7c676846308ae245c4f880a104622ae20c5c18b01ee067406d83c10392333437a81d51712000c61141d58242047c1bf802b195a073e0a990728393048408e80c18e7203020c5c67d17d505a62a4832e8223156409640e188ba2f4a062c0c51781036e06d80e10dae2f02070c0c501b7)) (q (ReplayFast.packedGroup 6 0x25601e8007062e02c404a81e70326037c12b89008327079c1b28f4c812b04e42d18095062e09ba058c3170b46158c10d83fa800f0c5c05881e7017e3d7412b800681630c5c09c85a304da02fc7ae8095821602c42f683f70932006c0c9809484db0c5c2d1821b1eba0c5c2d1826f0437155c058403d862e168c1f9803d1c6e02fc2898e30807b09b41f983170b4600f416b8f51043600ba16bc3170b4618dc2898f58807b09b416b8317017e3dac1ab8eed007a3dc216bc50904db0fcc18b826d1c6638dc08d80bf06ca38c2136c3f3062e09b47ae82d700ae3d42136c31708b202fc28a826d00ae1cec775870f0a2114562d185131e9909b62d182e50172086c775826d1eb111662d180bf08b2144e10d842c88b30c5c7a2850b1dd6074c22c8f588a2303cc4758f5887e70c5c1f9850f9bde002474443f3862e0fcc004831703e514262d183170ac6016602c802e8a0f18dc7be45018c6e3d2a22dcdeb00123a021fdcf4d00b222fa1b1c25308ba116a0f3c5a303ce0e641ce84ab022d079e1fd83ef022e079a18bc2e506c6140400985a3062e0aba281c00f05c114061b1821f09f913fe133905089fb003c31b80bf1d6d11be0078dd888d7152c1cb439589560e52207c00b000a358a1b1c36308bd0dbe31b8fcc86c7003c005840e86a318dc6b742e7817e0f0212bc3f70a3a095a08ac6371b89037e2d1801b09560fdc2f6811501be0d32153c6371b490a861de835108dd038e071803284cf082410dc5390c160ef415387bc841314e4305904d0f7a008c2354095895601bc21480950186022c1b7834d05ce00c40be830b021a099a0c9c55b0b460a74150850b0306086c2f6820906120d8c0c944f980260aba22fc00b001e375215bc4ab08bd060e14e82a10a16060c15b44698b4611a20a4c14903de09ec11943cb87960282205c39f06aa23e2193c8f912360db2171c32306e613ec296840a856f0b8c34a82b70d95066e0cd86371e32003c73d419b9e2e003c73940218b3607c44448a2b08a6066c01041058386041419385b889e306743f744ef86da110c15844eb8a9e063a272c1a103b6410c3a29015148900de1d1803689bf18dc05f8f2c89a70b9483e44d1895612a41b6837586f20dd203dc07b0059121e2458487005913367df81db1fe1116e829814085a73aa40078f48859302fc16940538b32014a077c2c901dd0d962a784432099029e1b2845b014d0e562cf8395083b0fb420e445b8a760ce21f7c3ef08b502de2438380816702dc059808289831c2c06580b684fb0b0c338831304fa14ba161c37f0c8e0b0c359419f8982384c0cf8f6c8983068c0d38dee897f088c3e544bb834241ca08ac5a3014e006c1fb80b1022a029427987bd0a72239404a43919ff63ffc30a8ff486eb0dd4061419383961cbc0c9421f8a9e0e4204ac06f012a087c186896c87530ee41d442bb851a04643a482ba896f13cc27d83948967175c2f8853e895b0f0c1ba8500893317b4268801a892f267481490128927115c1d844919c42000c6b5445988b20d8223fc009001600046ba400d801a00446ea43278b0a0c9a0d3c1a70342380a21cce7f0016373a207c6371bb10fce31b8df485c318dc75b40078026001c6c7419b85d20b841868309033606520b2c16302ca03021cbc3bb01c60cf21c9c3a30b750c1e35786488603088c18340ad81e6076405642f59c0a18e4704403d807a094c18082f486c303cc1b042e7890a0b9a1c4c5d5091d0c9601384ac83070b1c2ea872e82f7169c1c483ef08dd0126186840e803f0124025819d003d04061ec832480af0b941de904d097a04041cb825d00ae18241b283f707e605ec061410185ca040429e83930305016622a805906ce14f41728023087212f41de87bd08de0a9a23dc6371ddd11e631b8e3888ef18dc7a1443980b218dc6fa80091d21016677684550a7a10e47ae8f511ed6008c2aa85591d123dbc7b88f3f00b238dc2378471801237ba237c2e5209a12f43de846b8276121c22dc3fb0185115605f82d6887310e422a845b1ed511a6172853e88b7155c1728f5100c23db42cc853e88ab072421c8f6a88a318d47ac443985ca18dc2358439039202e431c8f78887318dc23580bf1ea610e4203442d8b46414213fc27f20fd0b962a782e4883b0fe4061440f84520742201c0d512ad09fe13f864a87d7002470243df86ce3d421e4c6371f250f0631b8fb486b718e431b8fe485cb0d6c00782e4876b0684204434987c21022172c3491d6e0d2431b8eb280d7021c21082e500d50d6e2a8834906b60d9e31b8f5886b70d247a84321892e1622148c321052238ea190c4bb03b207747c842cf8c92193c24489a6857b0bac08642938abe063e0fa836b0526063c1a7429380c6238a141c367006509e60d98320814b0fdc052418b8aa6062a0c8c4ab032105862a98160844f09e4141401d8a9600720ccc2930331070e201894e81670af41ef40818796070c04080b2812710b40138092844308840a6408186b6154c22d80810c8a103c2ee8595059d07262ab81c880db01cc036831f044e087a1c4c5a70f790dde31c8eb8863f0ddc4cf42f18c72392a160c6391c590afe31c8eda811f023c01642919c8e076c720408f81861214048808f045203f2126c1090581081e103819f0342375a113c4290671026612680991f2e) (ReplayFast.packedGroup 6 0x1032020c3ff010608dc02081d0845318e47b041a5877a413416284db077d043e31a8fa681d716940754105834a0412048cf9b0c6e3e6203dc36b088601ec2148091063608a4492810e811f0dac0fa834f09f60dcc296808e856318dc6ff408f890a149404740c389ae110c06286ab02120d3427980c2854b0b94149429b8ab613aa0f5c04d00b63daa045c08b006505366db80031d95031e0f580490299022e063808a843705c409942138436084a144c3531d6a000c6d5426d9b9e00046bb4263801e3602130c2cd00260b6a12acf5700223a3a128c3531b5e000c75c424f86a636840018ea4846b0f5410b421b800600246ad42139ae200046e442098f8a35940048d80840f364c0018e9083ef129415d41f3826a13b409b41e583420d220eec1dd089907862ca84b2829307940a441ad89820ce20cfc539058506160c2819e80930874024406d85ca01b20a3c5a5005d050e1a98490823f0b9408f41058abe0412029c3bb00a504fe172838681d3135407440a78766029a02dc12300b502862cb80a0817b18544ab404d809a001c02d8154815b0fc4471404d80b60254056813f05ca013405686e50336002400180bf00b6141c0a1863705ca158c02d8f591bea23941b581e703563dec1f48e38815b0134172805b1d121b9400180090022066c7b78d8f1bde3d44472836b015206ac7b683e91c6d013605e804d015a066c02d84a1028e050c31b8e91001237d42498e39017e3d6422b82e509de0d5410a87790ef61e2c3d1838b0353232c21a414780b6000c0ad8e908287016c1b840ad80b609ba026c05b1d12326464b8eed1eba0024008819b1bde3d440268f6f07b2064c39d874b0f9a02b4169850b028e074c3a68f6c815b076c821900f099e050c3a685eb054a084c0d6828904c206a2026c05b1d1200447a880091bde000c6c7819b1ee21174056804d1e9102b602d8f7103360a74285870303a60d8471b404d88ba094c0568e3709de0d540fe834502a61de43a3804c82ab0cc47b1413f80b607ca05ec05b012b11ec776404d810e02f4185831303a213c4026405b82aa025409f805b0016003c00284f91d9e37546bf81591daa13bc1aa836b03fa3af20aac17d012b066c0f0815503ee04fc02d800f0c6e081c0ac8637017e3adc00580050129061e19e8355073e061a04ac4a108ae02fc61c8c3d1b0237642778355042a1dd43bc877b0f721e2c3d185710ae60e2c1c68435082611d41eb809483c318dc002800f001602fc02d815703c23ada103c00f1db107866c081e11bb1080e17286e483ef001c007834683cf165c1e541e186d6269415841938efa40cc0c941ab804a0ac209fc05b027e06ac005800f000a37546bf8087120e0dec24382b0835704fc27c419387b22674205834282fb003c72f4157801e098a0aac00f05f904fe09f863702aa05b422b800f02ae09a4770416d801e398a0abd02f0942040a0aac63709fa07240078ec0827f001c0d5800705a204fc483844306f6016c003863700160ac4706413f817e001c1ac40fd80063b4a07cc3d903b6222a065c4d7088d030e349832f0d31016e02d819a8177165c35586f902d2093c34a84270865022e37c832f0469016e04580070196016c00780bb060a389a05dc00f07b6030c72f80f301763b52061c00f0942124c17e405b801e016c713805b001e0c1202dc00f000e022c06582e500b63b3c72f815901863b4c3728ebc81870f840f0816d1461016e00780070116032c02d80f902b203f407980c31d820b943728ee081fb0b9472d86e51cc103e6003808b0196016c31b808b05ca03e43728fe881f3022c80140cb801e38947638ec51cba05640798ecb01870944811408b800e030c04580cb001e389c00784a105ca18dc07c80551c5103e681784571cc5037e1ec847c8197022c0188e4c81170b9402a8013001e001404583db01963acc6bf8ed31cbe16440f0839f207228d2065c00f0942016c2498e6081173b247628e5d07c6022a061c0c30026003c0028d671c4604a471040c3800e030c00982e500aa003c06581c9055e016c75a40cb801e3af402d8ebe81870014061800f1afa3aec0948eb0818702fc7f380610aae04b47f640bb88ba094c18840b1873e0854814838a812b130c165408b83c228d47d8828a810b005c14d80c080bf18dc6db405b89420014005805b03c20f84225878901e603e481090150f8e017c51890410bd6106c0ab8155010a18dc12a86fc80df1674143403d8c6e3efa018c6371c9d001e18b8031000e3c5a018c031043e00f202cc0cb097900f600384de806300c400383d08063001c005800f1b95001e01e83170b4602540038f51006208242344031862e143c003c03d012a001c0f38365062e0d9a003c095000e00f418b81390b46142405882e5005e01641818397004603f406f81930b660ff40d883b909561344061837500de122c045803102a605f4185810d00e6074c09f87370c6e1d1c6fa80bb1ef5064e6f980091d1d037e07e85e10c5a037a07ec47f1aba000c6e640df83b6168c06f8ddd1be2115c30a88c107aa0e74255810909a1037e0ed818503960cfc0048e57040e3a3422b84110c2a054c0fb8a73073e080c25b8463090a03f2058c03d000e142419f83170272168c017845b019a158204ac31708a9001e01e8317000e02547ae80df1ea1)))) (q (q (q (ReplayFast.packedGroup 6 0x6408281c9014e0b94149802101d6008c2af81b7214e09fc0cd80c702a2074c0fd80250942012401786371f9a3ab47e58da51e021854057815d04f6227c48f81450d2208ca024c637000a370a017c4a103420f941be874b07aa40cc3d2906902fe11240d440258c6e0532011c019020a01a42834019804200640f8850a80330084036802f046e008c00c802105ca165c29f8111050600cc3558295045e1924244867106360c640e381e70545006601080230222012401281110b2e00cc355820d0276111c117823f0a3a02ec34a82270d96006426240258b2e00cc106813b088e121c1178243004a137405d4023804201b401782d3005e08dc011826a8173000c6d84023805e08dc151802f046e0b64011823b05ca05f422e800b001e3b147698dd5068202de07181aa810723fc119402385ca008405c855909920a8c2d182a1004606140e5862d016e020c76a8f350722100c70b40838b460a8431680bd08ba254c0418ed11e660354709408385ca0a3c1b6833d06aa12341cf83450d3a1dd483b8082817b397c7738f0f1e223c346f080d5017902de07780e701d21a62017c02f016e055a071c445063902de01082e5093600bc05b80c9833618dc0b6800f0c6e3b841db8eca816f18dc01082610b4618dc150800b08dd02360028262810706842dd402f84de0084020855d0b3a00ba036c55d027d014e1ec85e8809f1574479404981c6008200ec053082e0072010c04f0042157c02440218442013c064828b00da0084151404983e20b94444872d042208c411682590092065406082c7037204340b782ce804307c417280210a7a15641e9819708a60a5c11881d1029605ac03b841f11f20cf404480b6804307c401088890e5a08441188259009206540e880c103720434192808d064d01b602781f105ca020a027c1ff009e088408282a30515013e083822103fe01b408281c905ca0a4c2af80c7033605440e981fb05160b1414681190e961c9481982f3094a085c21880cf01a20f541cf80d301e20c8c18f804f04f6429c2d485c3038a0b3c14f823285e700146d9428b80d23dba0ffc28b05e607fc282823104b2041c233822103360bf414683030016003c0028dd5084235fa181c0471eba3bb426c8f7108ba2b5a17ec221058a3dca179c22105e50a2e110828b05e708dc16dc2c50c6a0b660078ed4858b003c76b422580d23dfa036c55f07ee0fd4036832309022452110c639058a0aea059c3350715020e2d384c701060ffc0e88453046208bc11280c1029612e4110810d00ee28ac0598648858b18dc0078ee4857b002c0078dda851707fc2ae850507fa167c039843b057909c631b8fea821b07c40e8827109c6043416c42778c6e386a11bc0411eb9088614082770295075e31c8ff2835b36fc31a8dbc825b18dc31c9008815b18d476b40698bc2063c1668069015a3d440d68f3f03d6155c09681bd80c23db20d6c0ad00d23d442f082cd031e0b9403090a70b2e3db2056c19300d31784166818f00d206f4094832f0bc2063c05681bd00d204a41668477035a11e41f0804d03363ddc0eb847a835b06b419840ad80d21784166818f015a3cfc0e481ea815b17841668069015a063c2ab82208457147c2968465079902b62f0818f059a01a450b80ad044318dc7a18207809a3dda0dec1bd03d9077607981dc80d3081c74485e1031e0a9403442078bc2063c15281bd8c6e081a056c545015a0da4467832109060dca0d6c2cd000e08dc2f0818f059a168c17290a6832702fc1b3406d87ee029402b806c831f01041378f5c821b147c08641838b4a157c82840a78abe088411585e6814b0b941b5818f11ca029c29e80a482f70b6c6ca40df878a06f2020c4550596037c0208f511dd6115c78983111e9e05ec71883e305161de436f8a350c72074c2858f5a82f7037c2d384511eb60a7400383d31e79010617280df012a01040cd817b062a060c7b18e3705fa28d40e9850b09960b141d84183862a115c14583110ef238d436f8a350c72074c2858f6882f701040cd809501be05ec7b181930e76060c79f8f710c6a0bcc47441839ec607c42858f7109961174817417b808202540cd845706220cc2020c2e501be0104744817b035a0ef4238417b9d1205ec238404180820b9406f81ad077a169c0c182ba8083037c16b817b060607c4020432f9ed6013479f431780123a4a18ac3d907c638d206fc0df08aa0f7a188c4a1205d0c0e31b82bb000e3d0a162c45d1ee10b0e23c8e3681f301347ba40df81be03e47b741138942124a07cc50701bf0b0c06f8f471dd23d241db819a81bf0c0c188819b01be3bb408980f91e7d044e74482e5001237bc7b8809b033611740808113092e0d043bc8f73073e11140f382c51eda23d471b40df87b2037c31b878920360a2c7774311833607b41ec80df0f12406c1458e570006361207ccf7108ba094c07c430385863d8c161833085fb1b7c81087790f121ec216dc0031d250a3e221844502120fbc255828e85a3153c19d831506fd0b2e2838f6e85870b0c165863705a10b5e23580d885a30b947b98e890b4602e41338470859718d4161c2c31f023a442d1802f04ce0b2a166c2cd0c6a18dc7b942cd9f020b0e31c8f7082ab0554161823788ee08da161c2c3046d0b2e0048df48587001c15dc6370c723e0211bcf3f000e) (ReplayFast.packedGroup 6 0x2854488909b0aa2003409c88f30b3a01c403ec09f00a60b4407f844505321b0c34d906d095e0ba427a825e80e3091450a81530aa204e40f9827300fe1d1480a8003028236f41298d8680b310447fc4047850a011a029c97f097e0c245144047831a1d1480a84cf01fa36ea01fc08d11a100a606d80471afd003609c800d0aa2091401480ed00fa09142a8803f0b9e04dc2bd8078807f025c12285510b9e014c09b4029801a048412280a7086e00342a8843d00b2003405382450aa210dc21e835f048a029c21b800d025a154421e81c900e2426c50a81770366054c060829720da092c0a0873b206600fc06d8028814f003404b8551048a10f409c807d014d025e122807d0aa2027c09b81b300f2025c33840a786be02762a8909b142a014e0f9828100f100a66d98d631b76014c6dc400d820e00a42a88245014e11cc09b80790b9e003405c80a708e61544122813700f2173c14081bf012e027205cc2810aa204dc11181390302161c25e863904a1029e00680b9014e0be205cc0b9001a02fc00482f48173091401481392136285411182d7039a04c4184831304b6083a053c6390019016631b8208801b00a40068473048a154409b8079037e025c02c85cf0502091404ec4370ce1025e29284890d66035a013d04d097a0acc01382d480b3173c1228551026e11cc03c8281027207cc2c384bd06b90036073800d048a154401480971d66426c50a819d02a60b5c208848f1da6036c06b805907ce35fa04bc2450aa200a42e7813702a606740048e051bce032c098883720da1d1412582ee808f036c0048d628053041c0148097013a011c05f8ec4813b3f5431c8fd8812f00a4023810d017e043476b809d08e6025c1d18ed0813b37541d28097848a154409b8e73033a029a023c01100520d6c122855100523f8c05c8473026e01e40238f2b093e067404e809702f102e601483ea813f08f42904097812e027c46a403f81723af2014c107007e113c014803f0c7218dc07a80031b8d00fe01480810aa6173c122909b00f20a0406f8ec5000600fc6d940df8b9e09142a980290102426c03c828101be3b5c01f80031b7d037e2e782450aa600a4040909b00f20a040df8301033a013c09c80f503e6037c2c185870af60cec19c88a702120e7c2d480f9014e38ba07ac5cf048a154c040909b00f20a0401fc0f509d100a60838029007e1104014803f001218e4707403f9c1600247624029808e00a42278029001218e413b4029848a426c0ce80291baa3b5c73984a5014e00fc0bc4029848a426c0ce85cf0aa6002470c8de7094a029c0bc839f012e027c19c802911a904c684d84bf142904b60d78173026104467e98fd11e0607dc793410591a2076c14440f984021014362825e81d7030407f821a81cf38640048ed681c70cf419d83790751023e0478efc81b7000c0008dd481b30f1c0f440cb8b320eec06d40c9879e032a05dc1af026608740ca405d80ba3eda053c28d094a1e12020c135008204da051cfd502163f7a04dc7b920ee16d42b7869d0cc619aa047c0bf1dfd02360ed846c802f005c309408583a606d2037c3f9002e097a02ec10b1f8901662cf8286809f154c09b8a15008306740e7401d9e7e006600c801c806f000c02e402f8a7209f2003c2c3003a001c0178f3f1eba0a2c2ad8037070e01341c14037881a00be00e8477000e09bc01782bb006e01a412a403780d2072407c402f84060aea015c4d30ab601a405180f8800f0074020802f1e7e10340038f6303d601bc2aa8f511ee200dc7b6802b07461e2445990150cbe234c0a38f48806f07ac0f18040805f007423b82bb020a18dc020806f040d00ae7a88f63006e3db2011c5a501090076015801d005e008c036840c805f00740c9402b804600740158f7108020ca42ae83ad070d00ae00e82bb009e008e00e82cb00d20076009801c804318e47dc401d803a0a8c082801d811e003c00e80211c4e023c00e8021001e008c027820a80470084007820b0042023404d800f00163b146ea83db03ce02ec071802a8043003c06486370c72013c772401d811e0234007800b0046389c04d802f0416007407385a3004201647098e031c22029c70a4023801e002c0118637025a03aa011c02f01b2008a017c2e5005d008e047800b001e023404d86370c7204b40118110825b168c0108dd8811b08ec31b808c82333fec31a8ffc822304b4083863907c640141da9006811f023c08841178c723b0a088c00f02ae3af2086c3771d65023e04782a3020b18dc130408f800a0a9404783511ad9023e1528005011e013c0d680ef800a0432047c0ef011e08ea077c55f000a03bc0478105021b18dc31c8dc6820b285c00281c9085a0a9c31b8dc51b6e37040f28dc281df0014007818304ca023e2af808f06d607d402b82e281d718dc31c8e5481d30d6c15640e788d2038e14e81490a15031e18b8df6817b0e541ba40bb9d523b4476983b51d9d02be2d1819107360e741fc8116814f0f8c2044059834e06147e140239fca008c70d402f8aba10fa012c53d04cd008e2d38020803b12b4355801c80430b943de83bd00b20e6a00cc021003212540128023005e029c0098fdc814f008c012801900c20aba017c02f004702fc01180250a0501260348f7c804b00940248019054a08ea024c025005f0064082828a804b)) (q (ReplayFast.packedGroup 6 0x7e00f80d3019e05e4391819d0f1a02ca02ac00d031e01547ae8637009a08a202ac00d031e017431b8061009b0b94006804d00aa3dda030c63905ca13647b48ef102f6010402fc0b709de0cf41aa80b080bb00340c782e500ba003402a81ea80bb0034206405980b60d6c02d82ac80a7016c227404f8c720102025c385001a04e40aa4041857a031a01cc01b0aa203fc84f80ea804703dc0d981af01c20ee41d985510046091c48782810c9a110c084841d056d005e07b81b301c20ee41d985a7007205dc13c8016807303dc07083b305ee00e40d983b90b4e154429f809d048e13a413c806f0212067a00bc5a70aaa005c1fc824d083900e607b81b301c20ecc2d38551003609e403780318212038a00dc175121d0036006801b005b091401682d7041900b612286ab0cd600cc239828305320a5401680c902d20c042e7402d942a0a040b0401b801a00b42d1801b053a00c417280bb20da173c1d5830e80370034016801b0072011402082e71f8601847d74041801a00b401c80450036091409c85a320f6158421b824e8073006c006802d02721784134803f011e173c0a982e71f8e01747e08faf06ae07f200dc00d005a09142a8813900721f6402285cf026e012c05f80410036027c029811b04ae086200dc5cf001a1f642d184b1048a154409c81f304e60a04836866b050a1a3424e801b0521012e1228551001a00b401c87d9008a04dc0ce85cf02a60e1402c806101463f840388f04807300b401c800d008a09142d1907b0272158421b85510b9e04dc0bb819d00a603fc14c823304960412022c2450b46087c84d8a150262123c0414039801a00b41228551027209a401f85cf026e054c1118045009e027c02980af025e06fc07f852505ee0a6436184e104660394174825f07aa0ff41c7804b00ea00e405f8218809f04e4006802d007e154413485cf048a07cc139828120da19ac34681b1048a15440208142808b09142a8800d005a09a409c803f026e173c1118153008a027c02980af025e06fc07f852505ee0a6436184e104660394174825f07aa0ff41c7804b00ea013c01cc1d90071013e71380111c890116016800d02720d7401fc269048a087c84d8a15007e05d4029403f8aa6426c50a81f3062625fa016c00d005a169414e80310aa241b428582e901760c3c2e7403183661bea016c02d0062091421b824f0272003401682690062091421b81c9213628540bb815300a603fc14c906d0496050439d877d009e3eec7e28fc71f6e040477f4031801a00b413482450062151c09c85cf02ee04dc0a9817300a606fc060829920da092c20c82eb0a8e04dc0ce843700820504468873b03b640cc01f804508fa18dc1ea80731ca501166da80031d9100fe73c80031b1100c60168547001a04e4122843704d2173c0bb8137033a014c07f829920da092c468803103b636ea018c8d103b603f2016c00d027215441228031007e017c04f85cf026e014c07f829920da0b3c0ea82e709d2139c49280b700c60114199802c80c7012c049833880bf00c401f804f854e000c17f403f8aa200c41228fbb1f863f0401f8fc50c2a173c09b8eff02a606747e3902301361cca01fcea9001a09142a881390dca04fc7db8fc70006368c04f85cf026e3bfc0a9805303fa0d8c1ab83db1f5e018c7214031806202fc018800d048a154409c803f013e173c09b815302e2067402980ff053241b412582cf05d20bb434e86ad008e01640a087330e6e41dc3a3839320863fba023c59d01ca12bc28f84f5048100fe1a98031807e00c4023804f05c1011e01882450aa2003409c809f0b9e04dc0208053008e08e2027c5cf02a609142a8813903e609cc1d7807f0e8a405400190231b5900c601f8031068e0914018804f142a426c01f855102720c1402f8077013e13a402980b709cd01de122909b142a088c2a881f306160c4c1408273040a07440e684e720da01fc03b8089088a110c142874b06721c941c0811d00e603c408184a101a1017e006803f006209140278305142a426c2a8813911e6017c04f805300c702dc168405f801a1544122804f142a244409c81f3050209cc273866b20da01fc14286890e96127481981d304be0f54031847d0212101470e4031848a285484d803f0aa204e4046805f009e01f404f84e900a6139c05b803080fb091450a81530aa204e40f9827320da01fc1428745093a40540ed84cd20463c2a02fc245142a244484d8551001a04e4479859d00fa000c02f408d848a28540a9909b033a00fc00685510272013c0468097013e13a402984e701fe02dc14c906d049612d40ed813d2085025e1228a1502a6154409c81f304e601fc3a29015099e000c08a408d848a2854488909b007e1544006813911e6167403e800d0aa209140278a15122204e40f9828104e6139c335906d00fe0a14344874b093a40cc0e9800304be0f54031847d021210146b4407183b6094c468403f807e3acc03880031b5101c61228551001a04e404f85cf026e01040298e45008f02ac3388424807f09142a8800d0272426c50a804f02a600fc37280711d7a3b3c76a8e5f1c4e056c0fe8d7f06aa027c2778052807f091484d819d142a15440068139008e027c274805309ce03fc14c906d049602dc01f4047848a28540a9909b033a154409c81f304e6011c8364071848a) (ReplayFast.packedGroup 6 0x35470040378002004402380d50c72010c0058efb00463802000c043005a0044005803705ae024431c8efb08ae0c440008faa806f010c008800b006e011c31c8efb0046002402d40478016024401a8042806f004c0168011001613fc02d80091d4600dc74e4043800a002c032801080270014008800b0026019201bc1a302f1004e008800b002600d404885a308c100d60058e590022115c17283111d3e00e423040138022002c2118013001200d2009c0110016008c2d180128047004400580910226000c020801108ae002c0488311005a0b9431c802309de02dc0c3402380160b940118d9a806b004400580330122168c02d40338022115c00582e50c720c4470080391bf9001600880bf001600141e440298c72004200ac01f1e45001600281c90022002c17286370c7200047d680d9008e022c01980a106d60d3422180c4800b0014172802900c6001400580148053001400582e5002a097403d88e4800b004400584230022002c1728029005a015c1b588e509d602440d580050c6e3e2c7918fa909420162016c011017e002c1e440298016007c01480031b39008e01c80228053002c750801f8c6e004600580291d3610bc014800b1d36007c0088f8e803f019c014800b1f4a007c04884ff0b46043a00fc067006a00a4005802d1f42010c7908e9b1dee007c02080f3006e07242758f9f000a3e8c15a82fa806f3bdc65c8cbb1f2a026445983a1074e00da00fcf2105ca007c7d380391f4613bc05b836b1f2a02641a04067801600a46fd802900160182031c0a504ba08ac48d88e4805b00a40058e9b005a0156007801c805b3e9431a802c8053006401482450e3a0d7201dc0190b9e058c1728245026e221c0a7815f0076030407d848f059e083a014c0290031010e0058f87003200a47d780111d51002e021800b001a06ea021c00b00a900060008042802b09b400a80091abd00b60168fa680c3002474d405b8c723802023c0330b2e0284832804680b30774020405580b6041a012c14f0aa2221c27480250c9242a40c540538312013e12c906c808f0f0c0614041808e38f201fc167026900ee2a68135026e07040b24039800a0e1a00ac015000609b2018c2e5000a14fa017c0691e8100a64438553048a173c0a780292152059427483068053091438e814f110e13a40128081005100962a980408047367c0058da6800b0004006802500aa0ca42ad8023005e0014280402f8002003401180070e060a741664023801e009431b8025000200340298e9080030004011855d08ee0092011c0250aba005e31b800f1d41000601c804f0002015401185550a72005c19d833d06f20ee41dd802e802f015429e85390062110c00b83a90731005e02a8017048a426a00dc6391f19005e28f80550aaa006c27485390062157413a80230a7a0b5c00b807905ee09244d1825f09ee0e72011c0550002016429c803b0aba008c01f403187da0fe401840598072013e0318024800300e4012855d00c2009402a80010aba09d41584001804a157431b80011b39011e31b8e3e80770eec01d81df017a12a435881e107b900e602a80250ab6157401c404180f2426a01cc5390c6e3e5c1228ea11e4604ac0898003001238fc6ce8dff016e027c168402580aa15542ae853900823e94027800f0006002400e8d991bf60094040809f09d218d47d3803909ce0c3414c86c3088a41b41748046809f01042ae8e9a80830154027802508be0102027c00d009e0b647b8404f80aa0034194855b00b2013c1694059801a01640038e8903da07e4381800900d637ba02cc05b001e02b202ac055001a019c03780591ea101be0338055001a18dc02c8f5880cf015405f8066808300342aa804080cf003416f405580aa15741e480bf00a9019631b8f96802718e400940638aba018631b8f9a80ab15747c780111d350126091800f0871004e31b8fac80170124009800a803f021c252828d003d002e024800b0097016c007844e8017002c024805b00aa012c07481290551012e22f804b00b603a41b580a900b60464272841480ab08ec024404b8476012c2ad810b00b6003409c819b094e01542758fe31faa3f6c47b82350169015602584a7001a066c2ad805b02b213ac7f18e45051a1d82025c40f00b60a6c07440498096015431b800d00910176006822480ab012c05f800b0096003431b82cd0ab623cc7ac404b801a0a2c005800d0ab6012c7a882dd0379012e006800703860da4020c1eb0599002e0028013000a003422a4005801600140068059000d001602a800b00960034003805b05ae0014020800f00c1010602d800d001e0174031804100ca360a031c00f0c6a18e476a40619dbe18e4768405d80b612ec0ac800f057e3b3a02ac00d0016001c02d804f093e0a8c17881d90222016c31c8fd909263c22027c00d0016001c027826b001a0154003404f801a001c02d804f001e1104762404f85ca0034003804b06961cec3a5850d024a22da025c00d000e016c00782c11c4d002e025805900ba013c02d80050016003c17286391bb606946c1405f80b6019a02ec04f05ca08ec0d2845e809f013c135805580b6003c08b404f809a013c31b805b03ad013e02d80670942016c006800f01de013c172863900be3992026c05b05b5012e006818f009600347a88637009a101a025c04b00a9))) (q (q (ReplayFast.packedGroup 4 0xa2a008c00900063c84006805f1e2d00260048003000a004400b802e802318e400082e50006002c122843d001200a4751400b8b9e0004269850b053a01448364009800a000400686390096063c015805c800b00042d080308007000400c8337110e0664060829704b207bc06e8233024e0652000c01f000a000400c8e7b048a0b9401f80031b150016002801300020064122800b0e3a11cc1094005800200640a78887002613a4002801105ca00ec12285cf0012002c32482592152020409b838900fe18e419c874506aa406c10a82708027000400c8011017e091438e82c900060b82002c011017e0f04008800500260b5c01e401380020064005c2450049002600080090031001600280010032004401d8245009e42a40c480208013014c01d40058022001419684a108ae40bc1b74005800201b408340018022002c172800500023bcc78e8f8508ae002404883111f1200e400d40098002002c0168e9505ca003c00480031e7637e46cb82450b9e009c09b400180160054008800b0086000404880350026008c21140138086002c0008091006a004c0048dde80270024019400185ca004c0008039005a002c16b84ff009201140174001802600b4008800b0002128c15c8ea309fe00a60048e008003004c016800b000200dc27f80291d46) (ReplayFast.packedGroup 2 0x13fc22f400f8012000c74d8055000200142d3800900060b941558010800b00240018001001e0034002811f002301846fd400580060024007800d000a3e8c000809100220b9402080f3002637ec195843d057208bc042844c80270034030400f8006004c004801d001e3a6a00ac0090099004e0048005009a)) (q (ReplayFast.packedGroup 1 0x1c006800100060014005842a800f000404a40058002000c77b800d1dd900060008009000a003c0068011051603340034011800200142d380090546) (ReplayFast.packedGroup 0 0x5002a0004001812a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28907 : (runProg 6 (evenMask 217) (s28907,get4 s28907 0) p28907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h57 h73 h89 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s28907 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3881,(R Z7829 u105 105),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1194,Z5321,Z1194,Z1194⟩,⟨Z2021,Z6154,Z2021,Z2021⟩,⟨Z2830,Z6970,Z2830,Z2830⟩⟩,⟨⟨Z377,Z4933,Z377,Z377⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R (R Z6342 u77 77) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3117 57),(R Z7203 u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z742,Z5020,Z742,Z742⟩,⟨(R u32 Z1635 32),Z5783,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2435 112),Z6566,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R (R Z7341 u75 75) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z1040,Z5152,Z1040,Z1040⟩,⟨Z1869,Z5974,Z1869,Z1869⟩,⟨Z2671,(R (R Z6762 u74 74) u123 123),Z2671,Z2671⟩,⟨Z3656,(R Z7566 u123 123),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z160,Z4776,Z160,Z160⟩,⟨(R u96 Z1236 96),Z5387,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6188 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2864,(R Z7043 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z518,Z4949,Z518,Z518⟩,⟨Z1519,Z5584,Z1519,Z1519⟩,⟨Z2313,Z6388,Z2313,Z2313⟩,⟨(R Z3179 u58 58),(R (R Z7225 u74 74) u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5050,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5814,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z6608,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,(R (R Z7416 u77 77) u105 105),Z3445,Z3445⟩⟩,⟨⟨Z1102,Z5193,Z1102,Z1102⟩,⟨Z1927,(R Z6024 u123 123),Z1927,Z1927⟩,⟨(R u113 Z2720 113),Z6819,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3701,(R Z7613 u105 105),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z287,Z4874,Z287,Z287⟩,⟨(R u89 Z1338 89),Z5422,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2162 u58 58),(R Z6230 u74 74),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2989 122),Z7108,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R Z617 u74 74),Z4973,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6432,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3251,(R (R Z7263 u74 74) u123 123),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5069,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5837,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2549 113),(R Z6668 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3512,Z7497,Z3512,Z3512⟩⟩,⟨⟨Z1139,Z5239,Z1139,Z1139⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨Z2768,(R Z6872 u123 123),Z2768,Z2768⟩,⟨Z3793,(R Z7667 u105 105),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4913,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1418 32),Z5476,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6294 u77 77),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3018,(R (R Z7184 u74 74) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z693,Z4996,Z693,Z693⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6476,Z2401,Z2401⟩,⟨Z3320,(R (R Z7288 u74 74) u123 123),Z3320,Z3320⟩⟩,⟨⟨Z1015,Z5110,Z1015,Z1015⟩,⟨Z1843,Z5870,Z1843,Z1843⟩,⟨(R Z2626 u123 123),Z6721,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3589,Z7538,Z3589,Z3589⟩⟩,⟨⟨Z1167,Z5277,Z1167,Z1167⟩,⟨Z1993,Z6116,Z1993,Z1993⟩,⟨Z2787,(R (R Z6925 u75 75) u105 105),Z2787,Z2787⟩,⟨Z3859,(R (R Z7752 u105 105) u123 123),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3886,(R Z7851 u123 123),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1199,Z5353,Z1199,Z1199⟩,⟨Z2025,Z6166,Z2025,Z2025⟩,⟨Z2834,Z7000,Z2834,Z2834⟩⟩,⟨⟨Z383,Z4937,Z383,Z383⟩,⟨Z1480,Z5537,Z1480,Z1480⟩,⟨(R u112 Z2280 112),Z6352,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3135,(R (R Z7208 u74 74) u105 105),Z3135,Z3135⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5030,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1643 96),Z5787,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z6574 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3424,(R Z7361 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5164,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5990,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R Z6789 u77 77),Z2675,Z2675⟩,⟨Z3663,Z7574,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z187,Z4804,Z187,Z187⟩,⟨(R u96 Z1244 96),Z5393,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z6200 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2870,(R Z7049 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4956,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨(R Z3184 u58 58),(R (R Z7231 u74 74) u105 105),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z922,Z5057,Z922,Z922⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u112 Z2479 112),(R Z6622 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,(R Z7445 u77 77),Z3452,Z3452⟩⟩,⟨⟨Z1116,Z5197,Z1116,Z1116⟩,⟨Z1934,(R Z6034 u74 74),Z1934,Z1934⟩,⟨Z2731,(R Z6841 u105 105),Z2731,Z2731⟩,⟨Z3710,(R Z7628 u123 123),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u122 Z1351 122),Z5430,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2189,(R Z6246 u75 75),Z2189,Z2189⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7135 u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z634,Z4977,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5720,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6446,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,(R Z7268 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z980,Z5077,Z980,Z980⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6684 u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3522,(R Z7505 u105 105),Z3522,Z3522⟩⟩,⟨⟨Z1143,Z5257,Z1143,Z1143⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨Z2774,(R (R Z6901 u74 74) u75 75),Z2774,Z2774⟩,⟨Z3821,(R Z7672 u105 105),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z346,Z4921,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6304 u77 77),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R Z3075 u58 58),(R (R Z7189 u74 74) u77 77),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5001,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1603 96),Z5751,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z6488 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R Z7308 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z1019,Z5132,Z1019,Z1019⟩,⟨Z1847,Z5883,Z1847,Z1847⟩,⟨Z2647,(R Z6733 u77 77),Z2647,Z2647⟩,⟨Z3616,Z7545,Z3616,Z3616⟩⟩,⟨⟨Z1178,Z5288,Z1178,Z1178⟩,⟨Z2002,Z6124,Z2002,Z2002⟩,⟨Z2807,Z6946,Z2807,Z2807⟩,⟨Z3863,(R Z7785 u123 123),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4754,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1215 32),Z5372,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R (R Z6175 u74 74) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2838,(R Z7016 u105 105),Z2838,Z2838⟩⟩,⟨⟨Z403,Z4941,Z403,Z403⟩,⟨(R Z1489 u25 25),Z5557,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2287 112),Z6368,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,(R (R Z7213 u74 74) u123 123),Z3151,Z3151⟩⟩,⟨⟨Z777,Z5034,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5805,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2463 48),Z6586,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3430,(R (R Z7379 u75 75) u105 105),Z3430,Z3430⟩⟩,⟨⟨Z1070,Z5178,Z1070,Z1070⟩,⟨Z1905,Z5998,Z1905,Z1905⟩,⟨Z2679,Z6800,Z2679,Z2679⟩,⟨Z3670,Z7593,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4821,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5407,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u57 Z2089 57),(R (R Z6208 u74 74) u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2891,Z7085,Z2891,Z2891⟩⟩,⟨⟨Z569,Z4965,Z569,Z569⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6414,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3192,(R Z7249 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R Z931 u81 81),Z5061,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5828,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6636 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,(R (R Z7466 u77 77) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z1125,Z5217,Z1125,Z1125⟩,⟨Z1950,(R Z6040 u75 75),Z1950,Z1950⟩,⟨Z2750,(R Z6849 u105 105),Z2750,Z2750⟩,⟨Z3756,Z7647,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4901,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1379,Z5459,Z1379,Z1379⟩,⟨Z2200,(R (R Z6268 u75 75) u105 105),Z2200,Z2200⟩,⟨(R u122 Z2998 122),(R Z7154 u105 105),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4983,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5730,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z6458,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7273 u74 74) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5091,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5859,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6698,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3530,(R Z7524 u105 105),Z3530,Z3530⟩⟩,⟨⟨Z1147,Z5261,Z1147,Z1147⟩,⟨Z1974,Z6088,Z1974,Z1974⟩,⟨Z2778,(R Z6905 u74 74),Z2778,Z2778⟩,⟨Z3826,Z7733,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4925,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1440 96),Z5494,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z6316 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3103 u123 123),(R (R Z7194 u74 74) u77 77),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨(R u96 Z1607 96),Z5760,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6538,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,(R Z7319 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1027,Z5139,Z1027,Z1027⟩,⟨Z1854,Z5934,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6748 u74 74) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3620,(R (R Z7550 u105 105) u123 123),Z3620,Z3620⟩⟩,⟨⟨Z1186,Z5298,Z1186,Z1186⟩,⟨Z2010,Z6136,Z2010,Z2010⟩,⟨Z2819,Z6954,Z2819,Z2819⟩,⟨Z3873,(R Z7813 u123 123),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4767,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1221 32),Z5379,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z6180 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2852,(R Z7021 u105 105),Z2852,Z2852⟩⟩,⟨⟨Z471,Z4945,Z471,Z471⟩,⟨(R u89 Z1505 89),Z5564,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2305,(R Z6375 u105 105),Z2305,Z2305⟩,⟨(R Z3156 u121 121),(R Z7219 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5044,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5810,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6598,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R (R Z7409 u77 77) u123 123),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5186,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6012,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R Z6811 u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3679,(R Z7605 u105 105),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z261,Z4854,Z261,Z261⟩,⟨(R (R Z1330 u25 25) u58 58),Z5414,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2145,(R (R Z6225 u74 74) u123 123),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7093 u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4969,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),Z5693,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R Z6421 u105 105),Z2348,Z2348⟩,⟨Z3232,(R Z7256 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z936,Z5065,Z936,Z936⟩,⟨(R (R Z1761 u66 66) u97 97),Z5832,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),(R Z6650 u105 105),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,(R (R Z7488 u77 77) u123 123),Z3503,Z3503⟩⟩,⟨⟨Z1129,Z5227,Z1129,Z1129⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨(R Z2758 u53 53),(R Z6864 u105 105),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3761,Z7659,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z310,Z4905,Z310,Z310⟩,⟨(R u89 Z1397 89),Z5471,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,(R Z6280 u75 75),Z2205,Z2205⟩,⟨Z3006,(R (R Z7175 u74 74) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z678,Z4992,Z678,Z678⟩,⟨(R u32 Z1579 32),Z5741,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R Z6468 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7281 u74 74) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z993,Z5100,Z993,Z993⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R Z6714 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R Z7529 u123 123),Z3536,Z3536⟩⟩,⟨⟨Z1160,Z5265,Z1160,Z1160⟩,⟨Z1989,(R Z6102 u74 74),Z1989,Z1989⟩,⟨Z2782,(R (R Z6915 u74 74) u123 123),Z2782,Z2782⟩,⟨Z3830,Z7747,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z359,Z4929,Z359,Z359⟩,⟨(R u96 Z1450 96),Z5498,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R (R Z6324 u77 77) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R (R Z7198 u74 74) u77 77),Z3109,Z3109⟩⟩,⟨⟨Z738,Z5016,Z738,Z738⟩,⟨(R u32 Z1628 32),Z5775,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z6548,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R (R Z7330 u75 75) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z1031,Z5144,Z1031,Z1031⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨Z2662,(R Z6752 u74 74),Z2662,Z2662⟩,⟨Z3645,Z7556,Z3645,Z3645⟩⟩,⟨⟨Z1190,Z5306,Z1190,Z1190⟩,⟨Z2017,(R Z6144 u105 105),Z2017,Z2017⟩,⟨Z2823,Z6959,Z2823,Z2823⟩,⟨Z3877,(R Z7823 u105 105),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3882,(R Z7838 u123 123),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1195,Z5323,Z1195,Z1195⟩,⟨Z2022,Z6156,Z2022,Z2022⟩,⟨Z2831,(R Z6975 u105 105),Z2831,Z2831⟩⟩,⟨⟨Z378,Z4934,Z378,Z378⟩,⟨(R u96 Z1458 96),Z5508,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R (R Z6344 u77 77) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3118 57),(R Z7205 u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z743,Z5021,Z743,Z743⟩,⟨(R u32 Z1636 32),Z5784,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z6568,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R Z7353 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1041,Z5154,Z1041,Z1041⟩,⟨Z1870,Z5978,Z1870,Z1870⟩,⟨Z2672,(R Z6763 u74 74),Z2672,Z2672⟩,⟨Z3658,Z7568,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z161,Z4778,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5388,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6194 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2865,(R Z7044 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z519,Z4950,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5603,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R Z6396 u123 123),Z2314,Z2314⟩,⟨(R Z3180 u58 58),(R Z7226 u74 74),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z883,Z5053,Z883,Z883⟩,⟨(R u96 Z1656 96),Z5815,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z6612,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,(R (R Z7421 u77 77) u123 123),Z3446,Z3446⟩⟩,⟨⟨Z1105,Z5194,Z1105,Z1105⟩,⟨Z1930,Z6026,Z1930,Z1930⟩,⟨(R u113 Z2724 113),(R Z6822 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3703,(R Z7614 u105 105),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5423,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2176 122),(R (R Z6236 u75 75) u77 77),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2990 122),(R Z7111 u105 105),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z621,Z4974,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z6434,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3252,(R Z7264 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5070,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6670,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3517,(R Z7499 u123 123),Z3517,Z3517⟩⟩,⟨⟨Z1140,Z5242,Z1140,Z1140⟩,⟨Z1962,Z6064,Z1962,Z1962⟩,⟨Z2769,(R Z6876 u123 123),Z2769,Z2769⟩,⟨Z3794,(R Z7668 u105 105),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z334,Z4915,Z334,Z334⟩,⟨(R u32 Z1419 32),Z5477,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6296 u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3052,(R (R (R Z7186 u74 74) u75 75) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z695,Z4997,Z695,Z695⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6478,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R Z7289 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1016,Z5116,Z1016,Z1016⟩,⟨Z1844,Z5871,Z1844,Z1844⟩,⟨Z2628,(R Z6724 u105 105),Z2628,Z2628⟩,⟨Z3613,(R Z7539 u105 105),Z3613,Z3613⟩⟩,⟨⟨Z1173,Z5280,Z1173,Z1173⟩,⟨Z1996,Z6118,Z1996,Z1996⟩,⟨Z2795,(R Z6932 u77 77),Z2795,Z2795⟩,⟨Z3860,(R Z7753 u105 105),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4743,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1203 32),Z5362,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6168,Z2027,Z2027⟩,⟨Z2835,(R Z7009 u105 105),Z2835,Z2835⟩⟩,⟨⟨Z385,Z4938,Z385,Z385⟩,⟨Z1482,Z5540,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z6356,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3140,(R Z7209 u74 74),Z3140,Z3140⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5031,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1644 96),Z5788,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2459 48),(R Z6576 u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3425,(R Z7373 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5167,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5992,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2676,(R (R Z6791 u77 77) u123 123),Z2676,Z2676⟩,⟨Z3665,(R Z7576 u123 123),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4812,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5394,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6202 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2879,(R (R Z7051 u74 74) u123 123),Z2879,Z2879⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4957,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5670,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,Z6404,Z2335,Z2335⟩,⟨(R u122 Z3189 122),(R Z7234 u74 74),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z924,Z5058,Z924,Z924⟩,⟨(R u2 Z1725 2),Z5825,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2480 112),(R Z6624 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,(R (R Z7446 u77 77) u105 105),Z3454,Z3454⟩⟩,⟨⟨Z1119,Z5198,Z1119,Z1119⟩,⟨Z1943,(R Z6035 u74 74),Z1943,Z1943⟩,⟨Z2734,Z6844,Z2734,Z2734⟩,⟨Z3715,Z7629,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4893,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨Z2191,(R Z6260 u75 75),Z2191,Z2191⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7136,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4978,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,Z5723,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z6448,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u123 123),(R (R Z7270 u74 74) u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5078,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1797,Z5856,Z1797,Z1797⟩,⟨(R u113 Z2554 113),Z6686,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,(R Z7510 u123 123),Z3524,Z3524⟩⟩,⟨⟨Z1144,Z5258,Z1144,Z1144⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨Z2775,(R (R Z6902 u74 74) u77 77),Z2775,Z2775⟩,⟨Z3823,(R Z7676 u123 123),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4922,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5484,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z6310 u77 77),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨Z3077,(R (R Z7190 u74 74) u77 77),Z3077,Z3077⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5002,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1604 96),Z5753,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6492,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R Z7310 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1021,Z5133,Z1021,Z1021⟩,⟨Z1848,(R Z5887 u74 74),Z1848,Z1848⟩,⟨Z2648,Z6738,Z2648,Z2648⟩,⟨Z3617,(R Z7546 u105 105),Z3617,Z3617⟩⟩,⟨⟨Z1180,Z5289,Z1180,Z1180⟩,⟨Z2004,Z6130,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),Z6947,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3864,(R Z7796 u123 123),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4757,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1216 32),Z5374,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R Z6176 u74 74) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2839,(R Z7017 u105 105),Z2839,Z2839⟩⟩,⟨⟨Z404,Z4942,Z404,Z404⟩,⟨(R u89 Z1497 89),Z5560,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨(R Z3152 u121 121),(R Z7214 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5035,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5806,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),Z6588,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,(R Z7401 u77 77),Z3432,Z3432⟩⟩,⟨⟨Z1077,Z5183,Z1077,Z1077⟩,⟨Z1911,Z6000,Z1911,Z1911⟩,⟨Z2680,(R Z6804 u123 123),Z2680,Z2680⟩,⟨Z3672,(R Z7595 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4822,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5410,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),(R Z6212 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7086,Z2892,Z2892⟩⟩,⟨⟨Z588,Z4966,Z588,Z588⟩,⟨(R u32 Z1534 32),Z5684,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u77 77),Z6416,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3208,(R (R Z7250 u74 74) u105 105),Z3208,Z3208⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5062,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1749,Z5829,Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R Z6640 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3498,(R (R Z7469 u77 77) u105 105),Z3498,Z3498⟩⟩,⟨⟨Z1126,Z5221,Z1126,Z1126⟩,⟨Z1951,(R Z6044 u77 77),Z1951,Z1951⟩,⟨Z2754,(R Z6856 u105 105),Z2754,Z2754⟩,⟨Z3758,Z7648,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z300,Z4902,Z300,Z300⟩,⟨Z1380,Z5463,Z1380,Z1380⟩,⟨Z2202,(R Z6272 u75 75),Z2202,Z2202⟩,⟨(R u57 Z3000 57),(R Z7168 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z671,Z4985,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5731,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z6460,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7274 u74 74) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z5096,Z989,Z989⟩,⟨(R (R Z1817 u67 67) u97 97),Z5860,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2558 113),Z6700,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩,⟨⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1976,(R Z6094 u123 123),Z1976,Z1976⟩,⟨Z2779,(R Z6907 u74 74),Z2779,Z2779⟩,⟨Z3827,Z7740,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4926,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),Z5495,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6318 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z735,Z5012,Z735,Z735⟩,⟨(R u96 Z1608 96),Z5764,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z6540,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,(R Z7320 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1028,Z5140,Z1028,Z1028⟩,⟨Z1856,(R Z5946 u123 123),Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6749 u74 74) u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3632,(R Z7551 u105 105),Z3632,Z3632⟩⟩,⟨⟨Z1187,Z5303,Z1187,Z1187⟩,⟨Z2014,Z6138,Z2014,Z2014⟩,⟨Z2820,Z6955,Z2820,Z2820⟩,⟨Z3874,(R Z7817 u123 123),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4770,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1229 96),Z5380,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6182 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2853,(R Z7036 u123 123),Z2853,Z2853⟩⟩,⟨⟨Z472,Z4946,Z472,Z472⟩,⟨Z1507,Z5565,Z1507,Z1507⟩,⟨Z2308,(R Z6376 u105 105),Z2308,Z2308⟩,⟨(R Z3157 u121 121),(R (R Z7220 u74 74) u105 105),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5045,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),Z6600,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R Z7410 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5189,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6014,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),Z6814,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7610 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z262,Z4863,Z262,Z262⟩,⟨(R Z1333 u58 58),Z5415,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2158,(R (R Z6226 u74 74) u123 123),Z2158,Z2158⟩,⟨(R u122 Z2984 122),Z7097,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4970,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z6423 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,(R Z7257 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5066,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5833,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R Z6652 u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7489,Z3505,Z3505⟩⟩,⟨⟨Z1131,Z5230,Z1131,Z1131⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6865 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3762,(R Z7660 u105 105),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z320,Z4907,Z320,Z320⟩,⟨(R (R Z1411 u75 75) u123 123),Z5472,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨Z2208,(R (R Z6286 u75 75) u123 123),Z2208,Z2208⟩,⟨Z3009,(R (R Z7179 u74 74) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z679,Z4993,Z679,Z679⟩,⟨(R u32 Z1580 32),Z5742,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),Z6470,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7282 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z999,Z5101,Z999,Z999⟩,⟨Z1828,Z5866,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6715 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,Z7530,Z3564,Z3564⟩⟩,⟨⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z1990,(R Z6106 u75 75),Z1990,Z1990⟩,⟨Z2784,(R Z6916 u74 74),Z2784,Z2784⟩,⟨Z3831,(R Z7748 u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z360,Z4930,Z360,Z360⟩,⟨(R u96 Z1451 96),Z5502,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R Z6328 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3111 57),(R (R (R Z7200 u74 74) u77 77) u123 123),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,Z5017,Z739,Z739⟩,⟨(R u32 Z1629 32),Z5776,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6552,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,(R Z7331 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z1036,Z5145,Z1036,Z1036⟩,⟨Z1860,Z5960,Z1860,Z1860⟩,⟨Z2663,(R Z6754 u74 74),Z2663,Z2663⟩,⟨Z3647,(R Z7559 u123 123),Z3647,Z3647⟩⟩,⟨⟨Z1191,Z5307,Z1191,Z1191⟩,⟨Z2018,Z6146,Z2018,Z2018⟩,⟨Z2827,(R Z6964 u105 105),Z2827,Z2827⟩,⟨Z3878,(R (R Z7825 u105 105) u123 123),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3883,(R Z7842 u123 123),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1196,Z5336,Z1196,Z1196⟩,⟨Z2023,(R Z6162 u123 123),Z2023,Z2023⟩,⟨Z2832,(R Z6994 u105 105),Z2832,Z2832⟩⟩,⟨⟨Z379,Z4935,Z379,Z379⟩,⟨Z1466,Z5524,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z6346 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,(R Z7206 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z747,Z5028,Z747,Z747⟩,⟨(R u32 Z1638 32),Z5785,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),Z6570,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R (R Z7355 u75 75) u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1042,Z5156,Z1042,Z1042⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2673,(R Z6765 u75 75),Z2673,Z2673⟩,⟨Z3660,Z7569,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z4779,Z185,Z185⟩,⟨(R u96 Z1241 96),Z5389,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z6196 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2866,(R Z7045 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z522,Z4951,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5649,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z6398,Z2315,Z2315⟩,⟨(R Z3181 u58 58),(R Z7228 u74 74),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u2 Z895 2),Z5055,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1657 96),Z5816,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z6614,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,(R Z7422 u77 77),Z3447,Z3447⟩⟩,⟨⟨Z1112,Z5195,Z1112,Z1112⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u113 Z2725 113),(R Z6827 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3704,(R (R Z7616 u105 105) u123 123),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z289,Z4878,Z289,Z289⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5427,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u122 Z2179 122),(R Z6238 u75 75),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2991 122),(R Z7130 u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z622,Z4975,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5707,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3257,(R (R Z7265 u74 74) u105 105),Z3257,Z3257⟩⟩,⟨⟨Z967,Z5071,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5852,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z6672,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,Z7502,Z3519,Z3519⟩⟩,⟨⟨Z1141,Z5252,Z1141,Z1141⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨Z2770,(R Z6879 u123 123),Z2770,Z2770⟩,⟨Z3810,(R Z7669 u105 105),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z335,Z4916,Z335,Z335⟩,⟨(R u32 Z1420 32),Z5478,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z6298 u77 77),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨Z3061,(R (R Z7187 u74 74) u75 75),Z3061,Z3061⟩⟩,⟨⟨Z697,Z4999,Z697,Z697⟩,⟨(R u96 Z1601 96),Z5748,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6480,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3324,(R (R Z7292 u74 74) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z1017,Z5122,Z1017,Z1017⟩,⟨Z1845,Z5872,Z1845,Z1845⟩,⟨Z2645,(R Z6729 u123 123),Z2645,Z2645⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩,⟨⟨Z1175,Z5284,Z1175,Z1175⟩,⟨Z1997,Z6120,Z1997,Z1997⟩,⟨Z2796,(R Z6936 u77 77),Z2796,Z2796⟩,⟨Z3861,(R Z7768 u123 123),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4745,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,(R (R Z6170 u74 74) u75 75),Z2028,Z2028⟩,⟨Z2836,(R Z7014 u123 123),Z2836,Z2836⟩⟩,⟨⟨Z386,Z4939,Z386,Z386⟩,⟨Z1486,Z5551,Z1486,Z1486⟩,⟨(R u112 Z2285 112),Z6362,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3141,(R Z7210 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5032,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1645 96),Z5792,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6580,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,(R (R Z7377 u75 75) u105 105),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5173,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5994,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2677,Z6796,Z2677,Z2677⟩,⟨Z3666,Z7577,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4817,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5404,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u112 Z2074 112),(R Z6203 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2887,(R Z7052 u74 74),Z2887,Z2887⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4958,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5671,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u105 105),Z6410,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u122 Z3190 122),(R (R Z7236 u74 74) u123 123),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z927,Z5059,Z927,Z927⟩,⟨(R u2 Z1727 2),Z5826,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2481 112),Z6628,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R (R Z7451 u77 77) u123 123),Z3455,Z3455⟩⟩,⟨⟨Z1121,Z5203,Z1121,Z1121⟩,⟨Z1946,(R Z6036 u74 74),Z1946,Z1946⟩,⟨Z2748,(R Z6846 u123 123),Z2748,Z2748⟩,⟨Z3716,(R Z7632 u123 123),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4898,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1368,Z5453,Z1368,Z1368⟩,⟨Z2193,(R Z6262 u75 75),Z2193,Z2193⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7145 u105 105),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4979,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5724,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z6454,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7271 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5083,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5857,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2555 113),Z6688,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,Z7522,Z3525,Z3525⟩⟩,⟨⟨Z1145,Z5259,Z1145,Z1145⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨Z2776,(R Z6903 u74 74),Z2776,Z2776⟩,⟨Z3824,(R Z7683 u123 123),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4923,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5486,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,(R Z6312 u77 77),Z2242,Z2242⟩,⟨(R Z3078 u58 58),(R (R Z7192 u74 74) u77 77),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z721 u77 77),Z5004,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1605 96),Z5758,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),Z6534,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,(R (R Z7313 u75 75) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1023,Z5137,Z1023,Z1023⟩,⟨Z1852,Z5903,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6741 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3618,(R Z7547 u105 105),Z3618,Z3618⟩⟩,⟨⟨Z1184,Z5290,Z1184,Z1184⟩,⟨Z2006,Z6132,Z2006,Z2006⟩,⟨Z2817,Z6949,Z2817,Z2817⟩,⟨Z3866,(R Z7798 u105 105),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4760,Z141,Z141⟩,⟨(R u32 Z1218 32),Z5375,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6178 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,(R Z7018 u105 105),Z2841,Z2841⟩⟩,⟨⟨Z405,Z4943,Z405,Z405⟩,⟨(R u89 Z1499 89),Z5561,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2302,Z6372,Z2302,Z2302⟩,⟨(R Z3153 u121 121),(R Z7215 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5036,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5807,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),(R Z6594 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,(R Z7403 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5184,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),(R Z6002 u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2708 113),Z6805,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,(R Z7598 u105 105),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z4843,Z247,Z247⟩,⟨Z1307,Z5411,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6216 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7087,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z590,Z4967,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6418,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3222,(R Z7253 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5063,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1750,Z5830,Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R (R Z6646 u105 105) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,(R (R (R Z7472 u77 77) u105 105) u123 123),Z3500,Z3500⟩⟩,⟨⟨Z1127,Z5224,Z1127,Z1127⟩,⟨Z1953,Z6046,Z1953,Z1953⟩,⟨(R (R Z2756 u50 50) u53 53),Z6859,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3759,(R Z7650 u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z308,Z4903,Z308,Z308⟩,⟨(R Z1383 u25 25),Z5469,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2203,(R Z6276 u75 75),Z2203,Z2203⟩,⟨(R u57 Z3003 57),(R Z7172 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z676,Z4986,Z676,Z676⟩,⟨(R u32 Z1577 32),Z5733,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),Z6462,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z990,Z5097,Z990,Z990⟩,⟨Z1818,Z5861,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z6710 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,Z7526,Z3533,Z3533⟩⟩,⟨⟨Z1151,Z5263,Z1151,Z1151⟩,⟨Z1977,Z6098,Z1977,Z1977⟩,⟨Z2780,(R (R Z6910 u74 74) u105 105),Z2780,Z2780⟩,⟨Z3828,(R Z7741 u105 105),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z353,Z4927,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5496,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z6320 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3106 57),(R (R Z7196 u74 74) u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z736,Z5013,Z736,Z736⟩,⟨Z1624,Z5765,Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R Z6542 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R Z7323 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1029,Z5141,Z1029,Z1029⟩,⟨Z1857,Z5951,Z1857,Z1857⟩,⟨Z2659,(R Z6750 u74 74),Z2659,Z2659⟩,⟨Z3642,Z7553,Z3642,Z3642⟩⟩,⟨⟨Z1188,Z5304,Z1188,Z1188⟩,⟨Z2015,Z6140,Z2015,Z2015⟩,⟨Z2821,(R Z6957 u123 123),Z2821,Z2821⟩,⟨Z3875,(R (R Z7821 u105 105) u123 123),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4773,Z158,Z158⟩,⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z6184 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2856,(R (R Z7038 u74 74) u77 77),Z2856,Z2856⟩⟩,⟨⟨Z475,Z4947,Z475,Z475⟩,⟨(R u89 Z1510 89),Z5579,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3158,(R Z7222 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5046,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5812,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z6604 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7411 u77 77),Z3439,Z3439⟩⟩,⟨⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R (R Z1923 u69 69) u97 97),Z6016,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2718 113),(R Z6816 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3684,Z7611,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z263,Z4865,Z263,Z263⟩,⟨(R u89 Z1335 89),Z5416,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2159 u58 58),(R (R Z6227 u74 74) u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2985 122),(R Z7100 u105 105),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4971,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),Z5701,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z6424 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,(R (R Z7258 u74 74) u105 105),Z3235,Z3235⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5067,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5835,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩,⟨⟨Z1133,Z5231,Z1133,Z1133⟩,⟨Z1957,Z6054,Z1957,Z1957⟩,⟨Z2763,(R (R Z6867 u105 105) u123 123),Z2763,Z2763⟩,⟨Z3763,Z7662,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4910,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1413,Z5473,Z1413,Z1413⟩,⟨Z2209,(R (R Z6288 u75 75) u123 123),Z2209,Z2209⟩,⟨(R u57 Z3011 57),(R (R Z7180 u74 74) u75 75),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z680,Z4994,Z680,Z680⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6472,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7285 u74 74) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1005,Z5104,Z1005,Z1005⟩,⟨Z1834,Z5867,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6717,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,(R Z7532 u105 105),Z3566,Z3566⟩⟩,⟨⟨Z1164,Z5267,Z1164,Z1164⟩,⟨Z1991,(R Z6110 u77 77),Z1991,Z1991⟩,⟨Z2785,(R Z6918 u75 75),Z2785,Z2785⟩,⟨Z3832,(R Z7749 u105 105),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z365,Z4931,Z365,Z365⟩,⟨(R u96 Z1452 96),Z5503,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R Z6332 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3112 57),(R (R Z7201 u74 74) u77 77),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z740,Z5018,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5777,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),Z6556,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R Z7333 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z1037,Z5146,Z1037,Z1037⟩,⟨Z1865,(R Z5962 u74 74),Z1865,Z1865⟩,⟨Z2664,(R Z6756 u74 74),Z2664,Z2664⟩,⟨Z3649,(R Z7562 u123 123),Z3649,Z3649⟩⟩,⟨⟨Z1192,Z5309,Z1192,Z1192⟩,⟨Z2019,Z6148,Z2019,Z2019⟩,⟨Z2828,Z6967,Z2828,Z2828⟩,⟨Z3879,(R Z7826 u105 105),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3885,(R Z7848 u123 123),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1198,Z5342,Z1198,Z1198⟩,⟨Z2024,(R Z6164 u123 123),Z2024,Z2024⟩,⟨Z2833,(R Z6999 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z380,Z4936,Z380,Z380⟩,⟨Z1474,Z5531,Z1474,Z1474⟩,⟨(R u112 Z2279 112),(R Z6348 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,(R Z7207 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z749,Z5029,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5786,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6572,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R (R Z7360 u75 75) u123 123),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5160,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1873,Z5982,Z1873,Z1873⟩,⟨Z2674,(R (R Z6772 u75 75) u105 105),Z2674,Z2674⟩,⟨Z3661,(R Z7571 u105 105),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z186,Z4783,Z186,Z186⟩,⟨(R u96 Z1242 96),Z5391,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6198 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2867,(R (R Z7046 u74 74) u105 105),Z2867,Z2867⟩⟩,⟨⟨Z531,Z4952,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5652,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2316,Z6400,Z2316,Z2316⟩,⟨Z3182,(R Z7230 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5823,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z6616,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,(R Z7444 u77 77),Z3451,Z3451⟩⟩,⟨⟨Z1114,Z5196,Z1114,Z1114⟩,⟨Z1932,Z6030,Z1932,Z1932⟩,⟨(R u113 Z2726 113),Z6828,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3708,(R Z7617 u105 105),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z293,Z4880,Z293,Z293⟩,⟨(R u122 Z1348 122),Z5429,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6240 u75 75),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7133,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z628,Z4976,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6444 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3260 u123 123),(R Z7266 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z969,Z5072,Z969,Z969⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5853,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,Z7504,Z3521,Z3521⟩⟩,⟨⟨Z1142,Z5253,Z1142,Z1142⟩,⟨Z1967,Z6070,Z1967,Z1967⟩,⟨Z2773,(R Z6883 u123 123),Z2773,Z2773⟩,⟨Z3820,(R (R Z7671 u105 105) u123 123),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z336,Z4920,Z336,Z336⟩,⟨(R u32 Z1425 32),Z5479,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z6300 u77 77),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨(R Z3074 u58 58),(R (R Z7188 u74 74) u77 77),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5000,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5750,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6486 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3326,Z3326⟩⟩,⟨⟨Z1018,Z5127,Z1018,Z1018⟩,⟨Z1846,Z5879,Z1846,Z1846⟩,⟨Z2646,(R Z6731 u74 74),Z2646,Z2646⟩,⟨Z3615,(R Z7544 u123 123),Z3615,Z3615⟩⟩,⟨⟨Z1177,Z5287,Z1177,Z1177⟩,⟨Z1999,Z6122,Z1999,Z1999⟩,⟨Z2797,(R (R Z6939 u77 77) u105 105),Z2797,Z2797⟩,⟨Z3862,(R Z7769 u105 105),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4751,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1210 32),Z5371,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2837,Z7015,Z2837,Z2837⟩⟩,⟨⟨Z401,Z4940,Z401,Z401⟩,⟨(R Z1488 u25 25),Z5555,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2286 112),Z6364,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,(R Z7211 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z774 u77 77),Z5033,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1646 96),Z5794,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),Z6584,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,(R (R Z7378 u75 75) u105 105),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5177,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨Z2678,(R Z6799 u105 105),Z2678,Z2678⟩,⟨Z3668,(R Z7590 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4818,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5405,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨Z2084,(R (R Z6206 u74 74) u105 105),Z2084,Z2084⟩,⟨Z2890,(R (R Z7075 u77 77) u105 105),Z2890,Z2890⟩⟩,⟨⟨Z567,Z4960,Z567,Z567⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6412,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R u122 Z3191 122),(R Z7237 u74 74),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5060,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u2 Z1730 2),Z5827,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2482 112),(R Z6632 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R Z7452 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z1122,Z5211,Z1122,Z1122⟩,⟨Z1948,(R Z6038 u75 75),Z1948,Z1948⟩,⟨Z2749,Z6847,Z2749,Z2749⟩,⟨Z3733,(R Z7645 u105 105),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4900,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1377,Z5455,Z1377,Z1377⟩,⟨Z2198,(R (R Z6266 u75 75) u105 105),Z2198,Z2198⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7150 u123 123),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4981,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5727,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z6456,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7272 u74 74) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5087,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5858,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6696 u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3528,Z7523,Z3528,Z3528⟩⟩,⟨⟨Z1146,Z5260,Z1146,Z1146⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨Z2777,(R Z6904 u74 74),Z2777,Z2777⟩,⟨Z3825,(R Z7687 u123 123),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4924,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5487,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R Z6314 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3092 122),(R (R Z7193 u74 74) u77 77),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z723 u74 74),Z5006,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z5759,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6536,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,(R (R Z7318 u75 75) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z1025,Z5138,Z1025,Z1025⟩,⟨Z1853,Z5907,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6746 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3619,(R Z7548 u105 105),Z3619,Z3619⟩⟩,⟨⟨Z1185,Z5293,Z1185,Z1185⟩,⟨Z2007,Z6134,Z2007,Z2007⟩,⟨Z2818,(R Z6952 u105 105),Z2818,Z2818⟩,⟨Z3868,(R Z7799 u105 105),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4763,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1219 32),Z5376,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6179 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2843,(R (R Z7020 u105 105) u123 123),Z2843,Z2843⟩⟩,⟨⟨(R u2 Z470 2),Z4944,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u89 Z1503 89),Z5562,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2304,(R Z6373 u105 105),Z2304,Z2304⟩,⟨(R Z3154 u121 121),(R Z7217 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5042,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5809,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2468 48),(R Z6596 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3434,(R (R Z7404 u77 77) u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5185,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6008,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),Z6806,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3677,(R Z7603 u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4848,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R Z1328 u25 25),Z5413,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2136,(R Z6218 u74 74),Z2136,Z2136⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7088 u105 105),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z591,Z4968,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5692,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6420,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3228,(R (R Z7255 u74 74) u123 123),Z3228,Z3228⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5064,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5831,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z6648 u105 105) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3501,(R (R Z7473 u77 77) u105 105),Z3501,Z3501⟩⟩,⟨⟨Z1128,Z5225,Z1128,Z1128⟩,⟨Z1954,Z6048,Z1954,Z1954⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6861 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3760,(R Z7653 u105 105),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z309,Z4904,Z309,Z309⟩,⟨(R u89 Z1388 89),Z5470,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2204,(R Z6278 u75 75),Z2204,Z2204⟩,⟨Z3005,(R (R Z7174 u74 74) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z677,Z4991,Z677,Z677⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z6464,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7277 u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z991,Z5098,Z991,Z991⟩,⟨Z1821,Z5862,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z6712 u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3534,Z7527,Z3534,Z3534⟩⟩,⟨⟨Z1154,Z5264,Z1154,Z1154⟩,⟨Z1988,Z6100,Z1988,Z1988⟩,⟨Z2781,(R Z6912 u74 74),Z2781,Z2781⟩,⟨Z3829,(R Z7746 u123 123),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z354,Z4928,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5497,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R (R Z6322 u77 77) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R (R Z7197 u74 74) u77 77),Z3108,Z3108⟩⟩,⟨⟨Z737,Z5014,Z737,Z737⟩,⟨(R u32 Z1627 32),Z5774,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R Z6544 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R (R Z7325 u75 75) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z1030,Z5143,Z1030,Z1030⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨Z2660,(R Z6751 u74 74),Z2660,Z2660⟩,⟨Z3644,(R Z7555 u123 123),Z3644,Z3644⟩⟩,⟨⟨Z1189,Z5305,Z1189,Z1189⟩,⟨Z2016,(R Z6142 u105 105),Z2016,Z2016⟩,⟨Z2822,Z6958,Z2822,Z2822⟩,⟨Z3876,(R Z7822 u105 105),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z6186 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2862,(R Z7039 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R u2 Z476 2),Z4948,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R Z1516 u77 77),Z5582,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2312,Z6384,Z2312,Z2312⟩,⟨Z3166,(R Z7223 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5047,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z6606,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3443,(R Z7415 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z1101,Z5192,Z1101,Z1101⟩,⟨Z1924,(R Z6022 u123 123),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6817,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3699,(R Z7612 u105 105),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4868,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5417,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R Z2161 u58 58),(R (R Z6228 u74 74) u123 123),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z2988 122),(R Z7105 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z616 u75 75),Z4972,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1556 96),Z5703,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6428,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,(R Z7261 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5068,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6660,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3510,(R Z7494 u105 105),Z3510,Z3510⟩⟩,⟨⟨Z1138,Z5236,Z1138,Z1138⟩,⟨Z1959,Z6056,Z1959,Z1959⟩,⟨Z2764,(R Z6868 u105 105),Z2764,Z2764⟩,⟨Z3764,(R Z7665 u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4911,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z5475,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2210,(R Z6290 u75 75),Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z692,Z4995,Z692,Z692⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6474,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,(R Z7286 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z1014,Z5107,Z1014,Z1014⟩,⟨Z1839,Z5869,Z1839,Z1839⟩,⟨(R u113 Z2617 113),Z6718,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z7537 u123 123),Z3572,Z3572⟩⟩,⟨⟨Z1165,Z5272,Z1165,Z1165⟩,⟨Z1992,Z6114,Z1992,Z1992⟩,⟨Z2786,(R Z6919 u75 75),Z2786,Z2786⟩,⟨Z3854,(R Z7750 u105 105),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z366,Z4932,Z366,Z366⟩,⟨(R u96 Z1456 96),Z5504,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z6336 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R Z7202 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z741,Z5019,Z741,Z741⟩,⟨(R u32 Z1633 32),Z5778,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z6564 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R (R Z7336 u75 75) u105 105),Z3393,Z3393⟩⟩,⟨⟨Z1039,Z5147,Z1039,Z1039⟩,⟨Z1866,(R Z5966 u75 75),Z1866,Z1866⟩,⟨Z2670,(R (R Z6757 u74 74) u105 105),Z2670,Z2670⟩,⟨Z3651,Z7563,Z3651,Z3651⟩⟩,⟨⟨Z1193,Z5318,Z1193,Z1193⟩,⟨Z2020,Z6152,Z2020,Z2020⟩,⟨Z2829,(R Z6969 u123 123),Z2829,Z2829⟩,⟨Z3880,(R (R Z7828 u105 105) u123 123),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28907 ok28907)
