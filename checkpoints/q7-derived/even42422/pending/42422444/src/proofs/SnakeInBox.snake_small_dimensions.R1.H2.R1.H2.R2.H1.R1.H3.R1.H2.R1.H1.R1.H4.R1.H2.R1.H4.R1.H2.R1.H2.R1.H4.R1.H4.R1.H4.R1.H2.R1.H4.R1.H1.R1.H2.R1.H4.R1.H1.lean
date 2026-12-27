import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s32240 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 9298086850338686091310) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393151111) (lf 1157555957258895398) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549610152) (lf 97861501337620) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 42333143965709) (lf 5756068777307456864272) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 9371909873022863589454) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1157562559697469558) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 90164919828506) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1243039678521868309) (lf 6715425574329711493144) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 105015642841255) (lf 1157533965281181708) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 7748308127873434304524) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243729007) (lf 9076599815166644076580) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120958896832669) (lf 7379454321087469649950) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341815) (lf 1157533965952270358) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 1071934784021938190) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 1098976173398507570) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1157559256599134258) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648379043718479918) (lf 801723200399687702) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 2080514063) (lf 6862900443329807499280) (lf 2080514063) (lf 2080514063)) (node (lf 100617462112403) (lf 9372026973210245202010) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211795902611) (lf 801715503818293256) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672183) (lf 891810587452260378) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782161559) (lf 6198817663272125448220) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 738678859104550926) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 738667309669056524) (lf 14564384969) (lf 14564384969)) (node (lf 1056893) (lf 1098968476817113124) (lf 1056893) (lf 1056893))) (node (node (lf 999887088878010510) (lf 7822257243650597011486) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 17114325175) (lf 141299189956634) (lf 17114325175) (lf 17114325175)) (node (lf 729169) (lf 7748380186566983991310) (lf 729169) (lf 729169)) (node (lf 3309875) (lf 9003083072441500418116) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188989886728896521) (lf 3359103) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 8855401025763917086774) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 1157540566243360838) (lf 14832738445) (lf 14832738445)) (node (lf 16175194289) (lf 9002749780780306956310) (lf 16175194289) (lf 16175194289))) (node (node (lf 113811198828687) (lf 8043600150440423374864) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 747686057956655112) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 747672309900558344) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130745) (lf 1071965570347876378) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107210772) (lf 9371702679952213475356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 1107974028549603342) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9224173754562449391628) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 3557138469) (lf 9371927861033094037534) (lf 3557138469) (lf 3557138469)) (node (lf 1515681) (lf 141304022384666) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 1107963581578166286) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 1099009158747635786) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379382255801213173892) (lf 1135014320561684532) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452239) (lf 8043735281518988918842) (lf 16040452239) (lf 16040452239)) (node (lf 122609439662223) (lf 141304022384714) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 9002893895968383074326) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 7895909108658213191704) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1107974028146950152) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 6051171644292049518604) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513274) (lf 1108019656671526938) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3959676955) (lf 7822257242551085383708) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 141301337702420) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1125976880844455948) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 9224317884044176670758) (lf 3293463) (lf 3293463))) (node (node (lf 100617059377319) (lf 7822230229749414133804) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 1157559255659610148) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 747687700647411732) (lf 16577781927) (lf 16577781927)) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 9371909855430677545006) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 1157560355305472038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980222125) (lf 1071964470836232212) (lf 16980222125) (lf 16980222125))) (node (node (lf 112710479126669) (lf 7822104113566684741648) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 9371927887421373104206) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7748263089678137262088) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 1107975676205760538) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 7600878297068635340824) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 1071945231396356108) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 801717702841548812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 8781532974780047196196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 17044242358287) (lf 8043555122140730982430) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 1157540563022135318) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 6125057700878335901710) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 9224480020227832070194) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672459788) (lf 9297996782744185028662) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399365) (lf 891820489163980868) (lf 14027399365) (lf 14027399365)) (node (lf 140203773452463) (lf 945838390623027222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154370575) (lf 9371657637358869921808) (lf 3154370575) (lf 3154370575)) (node (lf 102816619585683) (lf 9372081028500401651824) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 945830694041632776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957968363702) (lf 1098976173398310938) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782210711) (lf 7379409283991684235292) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 801729253887852558) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9076536751577721241612) (lf 16711885013) (lf 16711885013)) (node (lf 2105597) (lf 9002956954059747770404) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 9297996769550045495326) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 141300532297754) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 9002812826777043746830) (lf 1827025) (lf 1827025)) (node (lf 3522871) (lf 945864778902487110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325703) (lf 878288799225069596) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060967) (lf 9150566945342316298294) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 1157559257941311558) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 7231871356900223533078) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354318991) (lf 7822320286348798918672) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025331) (lf 882794046778015752) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 882780298721918984) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 115454224449562) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 7379481341585722294300) (lf 119307280507017) (lf 119307280507017)) (node (lf 67624193450035) (lf 141297310679060) (lf 67624193450035) (lf 67624193450035)) (node (lf 1126021967399051474) (lf 8781532961585907662860) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 9076680881059448520742) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 7600842277067709333544) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 882795697723179044) (lf 2105505) (lf 2105505)) (node (lf 16242229442) (lf 738672804676943892) (lf 16242229442) (lf 16242229442)) (node (lf 3342663) (lf 9076897078030818508882) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7379454317793767399556) (lf 1144021519950659638) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 9150566947541339553850) (lf 131404458745999) (lf 131404458745999)) (node (lf 999913480378695822) (lf 1108000967859552338) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8389566549) (lf 945838390623420438) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674566190327676371080) (lf 6715326495137909162008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 141296639574028) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9002650696090946486284) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 7305658340891777351716) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 9297996768450533867548) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 135250735710228) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 747675606019375118) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 7748515314347014651954) (lf 3473689) (lf 3473689))) (node (node (lf 819750800968704134) (lf 9372080991117006307372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954873085387358340) (lf 1157562554194542628) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175128745) (lf 945846087204503572) (lf 16175128745) (lf 16175128745)) (lf 3424597)))) (node (node (node (node (lf 11074084997) (lf 3211639) (lf 11074084997) (lf 11074084997)) (node (lf 11879653513) (lf 9372080992216517935150) (lf 11879653513) (lf 11879653513)) (node (lf 40136939708425) (lf 891810593559330866) (lf 40136939708425) (lf 40136939708425)) (node (lf 16913105068) (lf 115454224449556) (lf 16913105068) (lf 16913105068))) (node (node (lf 112711552966797) (lf 5829873768000938803216) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 8043744303011894837332) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 7231763262812585050120) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 891803990382395418) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 8043618169236979400728) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135801968320663) (lf 1157560353560641548) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 945832893064888332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 891802891139465252) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 1107974029086474262) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 738668409180684302) (lf 14967038111) (lf 14967038111)) (node (lf 3506473) (lf 945863679390859332) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7305658333200028598407) (lf 3309947) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 8043708257722201391158) (lf 12684992677) (lf 12684992677)) (node (lf 7969930299079227113608) (lf 1157555959272161348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144046262788341934) (lf 1125982378402201622) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 87420906365063) (lf 9150341744470226436112) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177462849682) (lf 1157502079175065608) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1744981) (lf 1125974681820807176) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 107757106135066) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551489900690) (lf 8043492070646436053020) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639145) (lf 891801246435426318) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 9002758782482003574796) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 9076897052742051069988) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 8855364983772758523934) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 141301337702426) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 8781532962685419290638) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 1126008766681661510) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001325701) (lf 878304192522305566) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702671) (lf 9372062982216054931510) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556239) (lf 115459526115402) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880275) (lf 7231925400095752077334) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 9372026932528314974224) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 88519813447688) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 1071931485487448072) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243499579) (lf 137447141359642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7969822190145161576584) (lf 7822230220953321111580) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 91270269943828) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 891789696999931916) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 9076689888258703278118) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140804) (lf 9371765736944066543656) (lf 98967322140804) (lf 98967322140804)) (node (lf 1728707) (lf 90164919828513) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 107756703137812) (lf 1958119) (lf 1958119)) (lf 3490121))) (node (node (node (lf 221199) (lf 1144027568137027662) (lf 221199) (lf 221199)) (node (lf 3288719401) (lf 9372080998813587701818) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770998018190) (lf 1099009161767583854) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 1125982378402594838) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 7895918115857467949080) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 141296639623180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 76970780164108) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227422780) (lf 9002758795676143108132) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237069837) (lf 8043735265026314502172) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 738678859641421846) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 7231799294908138962958) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 9224254840246463135794) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531652230) (lf 7896026214343152943150) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179225630408775) (lf 1157532867514368038) (lf 179225630408775) (lf 179225630408775)) (node (lf 16712081609) (lf 1125990074983677972) (lf 16712081609) (lf 16712081609)) (lf 3408225)))) (node (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 12483674284) (lf 8043618184630142189620) (lf 12483674284) (lf 12483674284)) (node (lf 12101460473106039078920) (lf 1157540564901183538) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574767) (lf 1098993765584617492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453732493) (lf 6862891436130552741904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168228903354419) (lf 9371927891819419615318) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237144659) (lf 1125974681820758024) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537855774774) (lf 1098969576328445978) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 7896134288639582126104) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 141296773791758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 1125976880844062732) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099197104318) (lf 9076689887159191650340) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572614550765582) (lf 9371756724247253647390) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 141298250317850) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 9076536752677232869390) (lf 778329) (lf 778329)) (node (lf 3162419) (lf 1126007667170033732) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548461) (lf 9371873831031705026614) (lf 1548461) (lf 1548461)) (node (lf 14027432133) (lf 1126007669787672644) (lf 14027432133) (lf 14027432133)) (node (lf 1974385) (lf 7305649325995941199894) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 7379508356586416799760) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834773) (lf 725162012505718792) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 9002749773083725561864) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259286072) (lf 1107993268392067098) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 945844441963970574) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 7748434228663000907788) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 7305712385186817523750) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 9371909846634584522782) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 141303619682330) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 891790796511559694) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 1071972167417741386) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110511187435657) (lf 981891932693938220) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419407) (lf 9298077849736501100602) (lf 11745419407) (lf 11745419407)) (node (lf 131405666967751) (lf 134151224066122) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 9224173760060007530518) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 6641530511643681980440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925874) (lf 1071945231127920648) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269854716100) (lf 9076897037348888281096) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1702429936633724986) (lf 1126015363751493658) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 50029859676187) (lf 7896026204447548293148) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 108862456250388) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 945832893065281548) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 1098969576328740902) (lf 3195157) (lf 3195157))) (node (node (lf 1324087980348211239) (lf 7896134297435675148328) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5704884293) (lf 945846092506480676) (lf 5704884293) (lf 5704884293)) (node (lf 16577847527) (lf 130849265893396) (lf 16577847527) (lf 16577847527)) (lf 3391821))) (node (node (node (lf 1155085) (lf 1080983770423492698) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 8043744299713359953998) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1108019659557224564) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 747687700647411738) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 7379454317788934766616) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 801729253753634828) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1107962482066096140) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549853) (lf 7305712384087305895972) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 801729254424723478) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 882783596853805070) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 9076689894855773044786) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174537) (lf 7822347324439237607470) (lf 31338833174537) (lf 31338833174537)) (node (lf 127007486189767) (lf 141298384846886) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355549855944) (lf 1098969576328445972) (lf 136355549855944) (lf 136355549855944)) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 9371873826633658515502) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093634) (lf 1098969579348983846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980517069) (lf 1098976173398310932) (lf 16980517069) (lf 16980517069))) (node (node (lf 42334217707533) (lf 5829855753602429288464) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 8855419053356566134862) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 6567671468958578475016) (lf 14027448525) (lf 14027448525)) (node (lf 1117027414004367540) (lf 945846087204503578) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1243039680132481045) (lf 7379508360984463310872) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 105015642841239) (lf 88520081883148) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 9002686724887965515788) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243728991) (lf 9224173767756588924964) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 990895282853224588) (lf 8043537107742221467678) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 88520752971798) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 1098956382188814350) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 1107983372787466290) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 11068316686594672459788) (lf 9372026952319524274228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399367) (lf 1107983375673507890) (lf 14027399367) (lf 14027399367)) (node (lf 1648386740299874350) (lf 882787994900316182) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 25840603766799) (lf 7379409277394614468624) (lf 25840603766799) (lf 25840603766799)) (node (lf 133602945179827) (lf 9372063002007264231514) (lf 133602945179827) (lf 133602945179827)) (node (lf 133604958691475) (lf 882780298318921736) (lf 133604958691475) (lf 133604958691475)) (node (lf 135805995245751) (lf 97861501337626) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 6346391615862070296604) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639543) (lf 1157515273717448718) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 7748371178268217606156) (lf 16711885015) (lf 16711885015)) (node (lf 1056889) (lf 1107975676206071844) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609750) (lf 8043618172535514284062) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819226783) (lf 107762944606234) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 9002758783581515202574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326259) (lf 9076897070334237114436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188989886728962057) (lf 3383707) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 9150548930943806783542) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 1071965573770756166) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974481) (lf 9076536757075279380502) (lf 1974481) (lf 1974481))) (node (node (lf 783713206245908614) (lf 9371765723749927010320) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 1157516372826439688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 7231925392399170682888) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114393) (lf 1098987168514752538) (lf 16712114393) (lf 16712114393))) (node (node (lf 84628054252200188107210760) (lf 6862963500321660567580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9150418326558640242840) (lf 1157560353694859278) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003676356819) (lf 7305793435686459179020) (lf 138003676356819) (lf 138003676356819)) (node (lf 3547567) (lf 882796791396335654) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447624741) (lf 9372026940224896368670) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 747687708901818404) (lf 2105529) (lf 2105529)) (node (lf 1990887) (lf 1125977980356083726) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 1108019656671526986) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7379454313395251101828) (lf 1144021519816441908) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1157555960211685458) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 9076680872263355498518) (lf 8121131093) (lf 8121131093))) (node (node (lf 114908697059465) (lf 8043483061248158040088) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 1125988426656464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 639588117866725388) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 1126034055449444378) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6107160603) (lf 8043618171436002656284) (lf 6107160603) (lf 6107160603)) (node (lf 4094124061) (lf 130852689133588) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 9224317869750525509644) (lf 8389369885) (lf 8389369885)) (node (lf 3326231) (lf 9076897053841562697766) (lf 3326231) (lf 3326231))) (node (node (lf 96218610196615) (lf 8043618180232095678508) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 1107975679092113444) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 801730896981164052) (lf 15503777959) (lf 15503777959)) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 9371927869829187059758) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1125991177113255974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16913400012) (lf 108856617779220) (lf 16913400012) (lf 16913400012))) (node (node (lf 112711552868493) (lf 7895891089861657165840) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9372026966613175435342) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9002641686692668473352) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 1125990074983677978) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 7896026202248525037592) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 1098966829160628236) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 882782497342177292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578889967) (lf 9002893903664964468772) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 34636696870935) (lf 9371720695450234617886) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 1157555956185153558) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 6567779558648170446862) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 891820483325509700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3195259) (lf 11208417415) (lf 11208417415)) (node (lf 11879686309) (lf 8043681236124437119030) (lf 11879686309) (lf 11879686309)) (node (lf 14564270277) (lf 107762944655428) (lf 14564270277) (lf 14564270277)) (node (lf 131407143362735) (lf 1071939182068449302) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5301854223) (lf 6641584550441164013584) (lf 5301854223) (lf 5301854223)) (node (lf 133603213631667) (lf 9372081032898448162936) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 1071931485487054856) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968232630) (lf 1107983372787269658) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145159) (lf 7526983236581629083676) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639529) (lf 1157522970298957838) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 9224110704167666089996) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 9076743930354720194596) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 9371783745845017919518) (lf 270367) (lf 270367)) (node (lf 466993) (lf 10805133338) (lf 466993) (lf 466993)) (node (lf 2105567) (lf 7305793436785970806798) (lf 2105567) (lf 2105567)) (node (lf 3506491) (lf 1071965570347909190) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110512261111943) (lf 878304192388087836) (lf 110512261111943) (lf 110512261111943)) (node (lf 61027123585063) (lf 9298140897932261146678) (lf 61027123585063) (lf 61027123585063)) (node (lf 52232104534087) (lf 1107994370789785670) (lf 52232104534087) (lf 52232104534087)) (node (lf 16443662547) (lf 747680006481952790) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354310790) (lf 7896107262643771342864) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103915996995749) (lf 891801246032773128) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771141) (lf 891787497976676360) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979483) (lf 130849266286618) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119309428007049) (lf 6715425576528734748700) (lf 119309428007049) (lf 119309428007049)) (node (lf 67623924949019) (lf 10804740116) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853442267) (lf 9002893890470824935436) (lf 137453853442267) (lf 137453853442267)) (node (lf 3391755) (lf 9224254833649393369126) (lf 3391755) (lf 3391755))) (node (node (lf 99517413499013) (lf 7379508369780556333096) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 1157532867380150308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 958533) (lf 90162369609748) (lf 958533) (lf 958533)) (lf 3408201))) (node (node (node (lf 122893) (lf 981891933633462330) (lf 122893) (lf 122893)) (node (lf 8781505959783715618958) (lf 9298140900131284402234) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416623758) (lf 1157560358258262098) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566517) (lf 1071939182068842518) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 6862900447727854010392) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 725162012774154252) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 747674506507747340) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619420) (lf 747687703063347236) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 33537051025429) (lf 9371783744745506291740) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 141303753916436) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 882783596853755918) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 8781532982476628590642) (lf 3490073) (lf 3490073))) (node (node (lf 1035927981531660455) (lf 7379508373079091216430) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 954875284410613892) (lf 801732003941990438) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16711999689) (lf 1071946878649925652) (lf 16711999689) (lf 16711999689)) (lf 3391835)))) (node (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 7822239241346715402292) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453641) (lf 1157533967831318578) (lf 44535120453641) (lf 44535120453641)) (node (lf 138554572898476) (lf 134148203823124) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 774704907479523460) (lf 6198808649475800924176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8855234388183685070992) (lf 9372026969911710318676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 639585918843469832) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 91264431472666) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 7822320290746845429784) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 1125988426924900364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 1071933684510310412) (lf 8120901719) (lf 8120901719)) (node (lf 140204310388927) (lf 7748524313849688014884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 52231030431771) (lf 7379508364282998194206) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 1157560354231730198) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 7748371179367729233934) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 1071964470836281412) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3342715) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 8855364996966898057270) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360290627659) (lf 1098986072023400516) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1080995317645164718) (lf 6125057705276382412822) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 96216999387271) (lf 9297915697060171284496) (lf 96216999387271) (lf 96216999387271)) (node (lf 1089973376486105234) (lf 725157614459142152) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158341) (lf 6567779555349635563528) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 945863679390810138) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 8855148809891132719132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1157533965415399438) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 7231925394598193938444) (lf 67626206978075) (lf 67626206978075)) (node (lf 3252619) (lf 9224471005331995918372) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 9371873817837565493278) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 130852689133594) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 9002893891570336563214) (lf 2105565) (lf 2105565)) (node (lf 3440961) (lf 9224317901636362715206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187370117) (lf 927848736225869854) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468655) (lf 9372080996614564446262) (lf 16040468655) (lf 16040468655)) (node (lf 61029271330887) (lf 141301337702474) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880243) (lf 801723202010497046) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 9372080975723843518480) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460773) (lf 74775448338440) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 1098953083654324232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104186) (lf 1071972167417741338) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 972878685320454280) (lf 8043591149838238384156) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 141298384551956) (lf 16845873339) (lf 16845873339)) (node (lf 6241869909) (lf 7748524300655548481548) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 9224263840848648126502) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576260) (lf 7379535391378320605224) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 90170758610980) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 108856348983316) (lf 2023655) (lf 2023655)) (lf 3539273))) (node (node (node (lf 614415) (lf 981901280086278228) (lf 614415) (lf 614415)) (node (lf 3288719377) (lf 9372026963314640552008) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1157559260625666158) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 9002956946363166375958) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 8043492068447412797464) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 738678858970333196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 945832893064839180) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025498824769596) (lf 9076545771971115532324) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569883) (lf 8043744272225569259548) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107373) (lf 1157515274254319638) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 675618014397382670) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 891810587720859698) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 9150404811357684154414) (lf 1384489) (lf 1384489)) (node (lf 179226167279687) (lf 891803996489564198) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712081577) (lf 882796790993436692) (lf 16712081577) (lf 16712081577)) (lf 3440993)))) (node (node (node (node (lf 882795696314450053) (lf 3375481) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1425580) (lf 7822320306140008218676) (lf 1425580) (lf 1425580)) (node (lf 114912455614661) (lf 1071954578654478386) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856700463) (lf 1108000964973576212) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828892453707908) (lf 7379400270195359711248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 168229171789875) (lf 9372026971011221946454) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505580115) (lf 675614712641273864) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672243) (lf 1107976775717404698) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879251) (lf 8043744270026546003992) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1157507577135939598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 6567779557548658819084) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 9224263839749136498724) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014031999119) (lf 7600878300367170224158) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325179) (lf 91270269943834) (lf 17114325179) (lf 17114325179)) (node (lf 778321) (lf 9224110705267177717774) (lf 778321) (lf 778321)) (node (lf 3195187) (lf 9002956971651933814852) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417357) (lf 9150539923744552026166) (lf 1417357) (lf 1417357)) (node (lf 14832738501) (lf 108862456283206) (lf 14832738501) (lf 14832738501)) (node (lf 13577380161132323012656) (lf 738672807227195414) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 96217938911367) (lf 7822230214356251344912) (lf 96217938911367) (lf 96217938911367)) (node (lf 29140480991253) (lf 1157507576733286408) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9076536749378697986056) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125068344) (lf 1126007667169984538) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13745439023113) (lf 6862945485923151052828) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 1157540562485264398) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 8781451896792614846476) (lf 67626072694811) (lf 67626072694811)) (node (lf 3416479) (lf 801731998103519270) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 135250735710234) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 945833992576909326) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 1098993765584617546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261177481) (lf 954870335466537012) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040452263) (lf 8043708259921224646714) (lf 16040452263) (lf 16040452263)) (node (lf 114912858267791) (lf 141303619682378) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 7305793441184017317910) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 6715317487938654404632) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098979476296319140) (lf 1157555955245629448) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 9224479997138087886856) (lf 1761367) (lf 1761367)) (node (lf 139105067229371) (lf 1099009158747635738) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3959660571) (lf 8855256896282189807644) (lf 3959660571) (lf 3959660571)) (node (lf 16845856947) (lf 141300532297748) (lf 16845856947) (lf 16845856947)) (node (lf 6241820749) (lf 1071933684510703628) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 1107976775717699622) (lf 3293461) (lf 3293461))) (node (node (lf 161631296618535) (lf 9371927866530652176424) (lf 161631296618535) (lf 161631296618535)) (node (lf 1459212463857270853) (lf 1157540563961659428) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16040911047) (lf 134148203429908) (lf 16040911047) (lf 16040911047)) (lf 3539279))) (node (node (node (lf 1946296333) (lf 1144034165206794330) (lf 1946296333) (lf 1946296333)) (node (lf 3288670225) (lf 8855401038958056620110) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1157560360539963508) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 801730896981164058) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 7895963151853741735960) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 882794047046451212) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 7231799293808627335180) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549821) (lf 801730898591891492) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 1157522970835828758) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 891790796242763790) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 9224263847445717893170) (lf 3522847) (lf 3522847))) (node (node (lf 10920724719606218145800) (lf 7896134300734210031662) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113812943986823) (lf 945847192018108454) (lf 113812943986823) (lf 113812943986823)) (node (lf 136355549855912) (lf 1107976775717404692) (lf 136355549855912) (lf 136355549855912)) (lf 3539297))))) (node (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 8043744282121173909550) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 1157559255793827878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980517037) (lf 107757106135060) (lf 16980517037) (lf 16980517037))) (node (node (lf 95117487743109) (lf 6862873421732043227152) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 9150566958536455831630) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7231754255613330292744) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513849524) (lf 1071946878649925658) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1243039680132513813) (lf 8043591147639215128600) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 100617327796375) (lf 945844441829752844) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 738667307118837772) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975227999) (lf 882795691884707876) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990895282853224588) (lf 9371702681051725103134) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 141297311105046) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 1107963581577773070) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 1125997771565383730) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 1351112876781576204) (lf 9372080995515052818484) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564270279) (lf 1157560356110778418) (lf 14564270279) (lf 14564270279)) (node (lf 140203907735727) (lf 891795194289274902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789811215) (lf 7895918111459421437968) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 9372081016405773746266) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361377491) (lf 891787497707880456) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310192311) (lf 945853783786012698) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 6641539521041959993372) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 747686058359308302) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 8781388846397831544844) (lf 14564384921) (lf 14564384921)) (node (lf 1056881) (lf 1125990074983989284) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609742) (lf 8855274911780210950174) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325167) (lf 141300398063642) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 7231925395697705566222) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 9224471022924181962820) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 9298122883533751631926) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1157555959406379078) (lf 1695823) (lf 1695823)) (node (lf 1974449) (lf 9224110709665224228886) (lf 1974449) (lf 1974449))) (node (node (lf 927828394321764486) (lf 7379535378184181071888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93091568025198314593222676) (lf 801729253485199368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 801715505429102600) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114361) (lf 1107994367903711258) (lf 16712114361) (lf 16712114361))) (node (node (lf 84628054252200188107194376) (lf 8043555121041219354652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 1125988427059118094) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 882782497745174540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3383707) (lf 7748515307749944885286) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 9372062969021915398174) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 1157516374705487908) (lf 1450145) (lf 1450145)) (node (lf 1892547) (lf 9076743918260092289038) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 1126034055449444426) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7379454317793297612932) (lf 963877534855512118) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 9371909862027747311674) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491791) (lf 1098993768604794962) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121131061) (lf 891795194558070806) (lf 8121131061) (lf 8121131061))) (node (node (lf 97316510998665) (lf 6198817661073102192664) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 725157614727577612) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 7748272099076415275020) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048782010) (lf 1126035154961088538) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 134151224066068) (lf 8389107771) (lf 8389107771)) (node (lf 105181121517887267174711324) (lf 9224479999337111142412) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3408153) (lf 7305793456577180106802) (lf 3408153) (lf 3408153))) (node (node (lf 127005875314855) (lf 9298140892434703007788) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284611965122) (lf 1157560355171254308) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16712081639) (lf 891802890870751252) (lf 16712081639) (lf 16712081639)) (lf 3293523)))) (node (node (node (node (lf 106662426886276) (lf 3506545) (lf 106662426886276) (lf 106662426886276)) (node (lf 12416524453) (lf 9372026949020989390894) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1157562554328760358) (lf 1646665) (lf 1646665)) (node (lf 16913399980) (lf 1098987168514752532) (lf 16913399980) (lf 16913399980))) (node (node (lf 95118293049477) (lf 8043465042451602014224) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 9372062995410194464846) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 9224002615577585745928) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 801731996492808218) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 8043600154838469885976) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 1157559254048997388) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 891789696731136012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578889919) (lf 9076680879959936892964) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52228882915351) (lf 7600842271570151194654) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 1098966829831716886) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 7231862345302922264590) (lf 14967038159) (lf 14967038159)) (node (lf 3424553) (lf 7748524331441874059332) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 9371846809433940754486) (lf 11879686285) (lf 11879686285)) (node (lf 13490495625) (lf 945863684692525124) (lf 13490495625) (lf 13490495625)) (node (lf 140203773255855) (lf 1098960780235325462) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5301985295) (lf 7822176171160722800656) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 134151224172660) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 1098953083653931016) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 1125997771565187098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6715326495144419672198) (lf 7822131141761518780444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639513) (lf 882794047180668942) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 747674508923813900) (lf 16711885001) (lf 16711885001)) (node (lf 2105585) (lf 9224317882944665042980) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 8043699237328807100446) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 17247584282) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 882783597256802318) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 1098987168514785350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 927848736091652124) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 9150666024534118629430) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 1157560357452955718) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 7748380190965030502422) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 8043681215233716191248) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 1157533965012746248) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206597) (lf 9224263824355973709832) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979451) (lf 134148203823130) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972865490711134344) (lf 6862999529118679597084) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 90170758299668) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453719216338) (lf 9076680866765797359628) (lf 137453719216338) (lf 137453719216338)) (node (lf 3408145) (lf 891803990651093030) (lf 3408145) (lf 3408145))) (node (node (lf 98967590600869) (lf 7379517376979811090472) (lf 98967590600869) (lf 98967590600869)) (node (lf 1614019) (lf 891802896977936420) (lf 1614019) (lf 1614019)) (node (lf 958501) (lf 91262015455252) (lf 958501) (lf 958501)) (lf 3424585))) (node (node (node (lf 221197) (lf 981897981551394894) (lf 221197) (lf 221197)) (node (lf 1450033) (lf 9371927876426256826426) (lf 1450033) (lf 1450033)) (node (lf 1071978771065200782) (lf 1126015366369067090) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68727329169461) (lf 1098960780235718678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 7379409281792660979736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 1157507577001721868) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 801717702841499660) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619388) (lf 7748380198661611896868) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129237069845) (lf 7822320292945868685340) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 137449758998548) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 78070291791886) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 9002893911361545863218) (lf 3522841) (lf 3522841))) (node (node (lf 1035923583082487942) (lf 7600869301964008489006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 1157522971909570598) (lf 1630279) (lf 1630279)) (node (lf 16711999657) (lf 1098968476816801812) (lf 16711999657) (lf 16711999657)) (lf 3178845)))) (node (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9371765743541136310324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 97867340005426) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 135247849668628) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 6641530507245635469328) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 7748272096877392019464) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923153974) (lf 945847186716147738) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 7896107267041817853976) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 1157562552583929868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 1098955282677186572) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099734106334) (lf 8781541981979301953572) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52228882882575) (lf 7822230222052832739358) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325111) (lf 1157562553255018518) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 8781388847497343172622) (lf 14966972575) (lf 14966972575)) (node (lf 3391789) (lf 1098986069003157572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417381) (lf 9150512902146787754038) (lf 1417381) (lf 1417381)) (node (lf 1679437) (lf 1157559257807093828) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 6567779563046216957974) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113809185431687) (lf 9371702673355143708688) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089973376620322962) (lf 1157503178686709768) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 46734814781461) (lf 738665110645800968) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 1071964470836232218) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7896026205551489900678) (lf 9150296715071022415900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 88520216100878) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 7305712370893166362636) (lf 67626341195803) (lf 67626341195803)) (node (lf 3285391) (lf 9224480012531250675748) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 9371900839435329765406) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 141303216979994) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 9076680867865308987406) (lf 1810593) (lf 1810593)) (node (lf 3473729) (lf 9224471024023693590598) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261111941) (lf 981891931754414110) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221927) (lf 8043681238323460374586) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 130852689133642) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315731) (lf 7748434234160559046678) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 5829873772398985314328) (lf 44531361882121) (lf 44531361882121)) (node (lf 846777897163571364) (lf 945844441561317384) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098997070630109380) (lf 1107960283043282952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13946306041455445753914) (lf 1098993765584617498) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 2080612379) (lf 9371756723147742019612) (lf 2080612379) (lf 2080612379)) (node (lf 12819325107) (lf 107762944606228) (lf 12819325107) (lf 12819325107)) (node (lf 6241869901) (lf 9076689873965052117004) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 945847186716442662) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 8043618178033072422952) (lf 1368103) (lf 1368103)) (node (lf 5167980613) (lf 90168611127332) (lf 5167980613) (lf 5167980613)) (node (lf 1892551) (lf 4966268948) (lf 1892551) (lf 1892551)) (lf 3195211))) (node (node (node (lf 614427) (lf 1117009268907638868) (lf 614427) (lf 614427)) (node (lf 7583703087) (lf 9372081006510169096264) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157560360137310318) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576181) (lf 9076743922658138800150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 6715371531134182948888) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1157515273583230988) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1071933684510261260) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599029) (lf 9224119724561060380708) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537050976269) (lf 8855419025868775440412) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 747686058896179222) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 738668406630465550) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 8781541989675883348018) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 9371765740242601426990) (lf 22542605918217) (lf 22542605918217)) (node (lf 179226167328839) (lf 1157533967026012198) (lf 179226167328839) (lf 179226167328839)) (node (lf 16174882985) (lf 91264431472660) (lf 16174882985) (lf 16174882985)) (lf 3473761)))) (node (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 1523884) (lf 8043708256622689763380) (lf 1523884) (lf 1523884)) (node (lf 119310502125765) (lf 1157555958064201778) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438094895) (lf 738672804676976662) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7527046286980976582788) (lf 8043483056850111528976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 168229171806259) (lf 9372081014206750490710) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505596499) (lf 675614715862499336) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538391) (lf 1125991174495322138) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 88520215707662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 945846087204814884) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 7896026205547059920926) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 141298384551962) (lf 12819292335) (lf 12819292335)) (node (lf 761937) (lf 7231871352502177021966) (lf 761937) (lf 761937)) (node (lf 3227955) (lf 9076743947946906239044) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188972293469110281) (lf 3473789) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686309) (lf 9371900852629469298742) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 141300532330566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200477232) (lf 7748371183765775745046) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113810124955783) (lf 7379517363785671557136) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 88519813054472) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 9224110701968642834440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130805) (lf 108856617779226) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759301653) (lf 7379454319987958022172) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416524441) (lf 1157555955648282638) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 9002812825677532119052) (lf 67626072629275) (lf 67626072629275)) (node (lf 3449251) (lf 7748434242956652068902) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 9150566932148176764958) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 141303753916442) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 1071934784022331406) (lf 2105553) (lf 2105553)) (node (lf 3293509) (lf 1108000964973576266) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261243017) (lf 981891933230809140) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 9298086856935755857978) (lf 12819226767) (lf 12819226767)) (node (lf 131405666967695) (lf 135250735710282) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 882787995303313430) (lf 8389599349) (lf 8389599349))) (node (node (lf 82209907429036952849072136) (lf 6862891440528599253016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675319574692) (lf 1098966828892192776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426915254355) (lf 639588114242846732) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204578857147) (lf 1108016358136594458) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 6107144219) (lf 9371765730346996776988) (lf 6107144219) (lf 6107144219)) (node (lf 1126004373065261234) (lf 10805133332) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241820701) (lf 1098955282677579788) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 1125991174495617062) (lf 3211543) (lf 3211543))) (node (node (lf 161631833489447) (lf 9372026945722454507560) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111747322053) (lf 1157555957124677668) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 135247849275412) (lf 16040911015) (lf 16040911015)) (lf 3162451))) (node (node (node (lf 5167521805) (lf 1144046259834699888) (lf 5167521805) (lf 5167521805)) (node (lf 7583703081) (lf 9150548944137946316878) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1126034058066739316) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 882795691481792538) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 8043537104443686584344) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 1157532865769537548) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 7305586270103599759372) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 7748434241857140441124) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 882794047717539862) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 78070291841038) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 945853783786209330) (lf 3178789) (lf 3178789))) (node (node (lf 10920724719606218129416) (lf 8043708253324154880046) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 118210990497927) (lf 1157540564095877158) (lf 118210990497927) (lf 118210990497927)) (node (lf 131956832010408) (lf 882803388063301652) (lf 131956832010408) (lf 131956832010408)) (lf 3211631))))) (node (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 9150548926545760272430) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 1107976778603741222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16174915757) (lf 945863679390810132) (lf 16174915757) (lf 16174915757))) (node (node (lf 95118293082253) (lf 7379382255796850196496) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 9298140911126400680014) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 630578719588712456) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 1098968476816801818) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1157540562351046668) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 747674506507796492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 7748515306650433257508) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 945844442500841494) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1125977980355690510) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 9076897060438632464434) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876580175884) (lf 8043618185729653817398) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13490512009) (lf 1157562555134066738) (lf 13490512009) (lf 13490512009)) (node (lf 132507191861423) (lf 82468338352150) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863553039) (lf 8043492064049366286352) (lf 43433863553039) (lf 43433863553039)) (node (lf 133602810945683) (lf 9372063014101892137072) (lf 133602810945683) (lf 133602810945683)) (node (lf 8929206034056162730178) (lf 74771756957704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372063017957968363734) (lf 1071954575231434778) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782145171) (lf 6862900449926877265948) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 1157516373229092878) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 9002749775282748817420) (lf 14564368585) (lf 14564368585)) (node (lf 2105599) (lf 8781596025174830497828) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 9150422816960100646942) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 108862456250394) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 801718803963985934) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 9224480030123436720196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 9371909859828724056118) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1098987171535028294) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 6567788570245471715350) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837190414786694) (lf 8043618164838932889616) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716973740197) (lf 1157522969896304648) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206611) (lf 9076599799773481287688) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 1126008766681628698) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462601) (lf 9297933718055750565916) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232283) (lf 1157562552718147598) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060556427474) (lf 7748515293456293724172) (lf 122060556427474) (lf 122060556427474)) (node (lf 3178761) (lf 8781532975879558823974) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 9372080983420424912926) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 801730904430362660) (lf 2105521) (lf 2105521)) (node (lf 1990851) (lf 82465117093908) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 1126035154961088586) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7379454317793767399558) (lf 981891933365026870) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 8855419042361449857082) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065200838) (lf 1157559258746617938) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528305913909) (lf 9002902903167637831702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697043081) (lf 6641539518842936737816) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 88520081440780) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907479) (lf 8781289767206029213708) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052310303523002) (lf 7231871364596804927524) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 6107389979) (lf 9150422815860589019164) (lf 6107389979) (lf 6107389979)) (node (lf 4094074909) (lf 141303619682324) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 78067070566414) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 882803388466102322) (lf 3424537) (lf 3424537))) (node (node (lf 100617059360903) (lf 9372026947921477763116) (lf 100617059360903) (lf 100617059360903)) (node (lf 918844288368394372) (lf 1125990077601628196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175128777) (lf 90164919828500) (lf 16175128777) (lf 16175128777)) (lf 3342675)))) (node (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 9372062977818008420398) (lf 11342749833) (lf 11342749833)) (node (lf 48933166964805) (lf 882803394304573490) (lf 48933166964805) (lf 48933166964805)) (node (lf 16107798700) (lf 1126008766681628692) (lf 16107798700) (lf 16107798700))) (node (node (lf 112710479093893) (lf 9371630615761105649680) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653521) (lf 9372081009808703979598) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 6567680476157833232392) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 882796790993436698) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 9371765728147973521432) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 1107974028415385612) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 76970780213260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578693311) (lf 9224254832549881741348) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 34636696870927) (lf 9371729702649489375262) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 1157559254720086038) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 7305649321597894688782) (lf 17114587351) (lf 17114587351)) (node (lf 3457321) (lf 9076689904751377694788) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3244411) (lf 13356032135) (lf 13356032135)) (node (lf 1450157) (lf 7896134305132256542774) (lf 1450157) (lf 1450157)) (node (lf 14564270217) (lf 1071964474259128388) (lf 14564270217) (lf 14564270217)) (node (lf 1144046262788341966) (lf 1107967979624284182) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 43433863667727) (lf 8043537100045640073232) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089973376620331187) (lf 725156514947497992) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8929206034056095482002) (lf 1107960283042889736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957162926262) (lf 891820483057057818) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7895918115861830975622) (lf 7895918118056491204636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 1157532865903755278) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 7748380185467472363532) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 9224443983734231646244) (lf 3187075) (lf 3187075))) (node (node (lf 270361) (lf 7896134291938117009438) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 115459526115354) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 7748515294555805351950) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 1107994367903744070) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110510650499205) (lf 981891931620196380) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 9372026953419035902006) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 1157562556476244038) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 9002758787979561713686) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 9371873810140984098832) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 74771757015048) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 945830694042025992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 135247849668634) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454294) (lf 7379508363183486566428) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107379) (lf 141298250317844) (lf 12685107379) (lf 12685107379)) (node (lf 137453853434066) (lf 9224254819355742208012) (lf 137453853434066) (lf 137453853434066)) (node (lf 3440913) (lf 9002902911963730853926) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629700) (lf 7896026211044618059816) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630403) (lf 1157533966891794468) (lf 1630403) (lf 1630403)) (node (lf 565285) (lf 97859890528276) (lf 565285) (lf 565285)) (lf 3457353))) (node (node (node (lf 614413) (lf 1135020368882270286) (lf 614413) (lf 614413)) (node (lf 3288719405) (lf 9372026955618059157562) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 1157562557281550418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 1107967979624677398) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252833928) (lf 7600770210677578252312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 88520081489932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 891789696731086860) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 8781397866791225835556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 8043699236229295472668) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 88520752578582) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 6051207674188580175886) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 9076680887656518287410) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981128999046) (lf 7600878309163263246382) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762757857351) (lf 882796797234806822) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503794345) (lf 1107975676205760532) (lf 15503794345) (lf 15503794345)) (lf 3318163)))) (node (node (node (node (lf 13221601413) (lf 3309943) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 7822257255745224917044) (lf 12550791341) (lf 12550791341)) (node (lf 12101460473106039095304) (lf 141299190153266) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 137447141359636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891648401540) (lf 6715317483540607893520) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 32439284441139) (lf 9298140915524447191126) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 74768535683080) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 1071947978161569818) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421443301523) (lf 8043681219631762702360) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 88520215658510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 1107962482066145292) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 9002902910864219226148) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572614550798350) (lf 8043591150937750011934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 90170758299674) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 9002749776382260445198) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 1107993268392116292) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 9298086854736732602422) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493458444) (lf 1107993271278157892) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1144045712428351662) (lf 7231862349700968775702) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113810124972175) (lf 7600842263873569800208) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 141296371138568) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 7748371176069194350600) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 1098986069003108378) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026205551422750854) (lf 9297870667660967264284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622761) (lf 141296774234126) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 801717704452358156) (lf 67626072694859) (lf 67626072694859)) (node (lf 3318163) (lf 7231925408891845099558) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 8043744273325080887326) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 134151224066074) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 9224254820455253835790) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 9224480031222948347974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92919001391241) (lf 981891932425502760) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 8043699252721969889338) (lf 12819226791) (lf 12819226791)) (node (lf 100949364644900102929465358) (lf 141303216980042) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 9002812831175090257942) (lf 16846315699) (lf 16846315699))) (node (node (lf 82208726765350394861289480) (lf 6198808653873847435288) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9002857885867424759972) (lf 1157540562082611208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 1125974681821200392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1702428837122097210) (lf 1108000964973576218) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 32437673631771) (lf 7379517370382741323804) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 141300398063636) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369947) (lf 9224263826554996965388) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 1071947978161864742) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 7822320299542938452008) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704851525) (lf 141298250629156) (lf 5704851525) (lf 5704851525)) (node (lf 1892519) (lf 115454224056340) (lf 1892519) (lf 1892519)) (lf 3293515))) (node (node (node (lf 1197998184555724812) (lf 981902379597906006) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1157562559160598638) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 9076897045045469675542) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 115460667523219) (lf 6862945483724127797272) (lf 115460667523219) (lf 115460667523219)) (node (lf 101717107957911) (lf 747686058225090572) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 1098955282677137420) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067049149) (lf 7231925407792333471780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 9150566931048665137180) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 1157516373765963798) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 747675606019424270) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 9002902918560800620594) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663433) (lf 7600896323561772761134) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211393167559) (lf 91270270238758) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711753897) (lf 1071947978161569812) (lf 16711753897) (lf 16711753897)) (lf 3490145)))) (node (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 1523886) (lf 8043735278220454035508) (lf 1523886) (lf 1523886)) (node (lf 13490512069) (lf 1098976176418750514) (lf 13490512069) (lf 13490512069)) (node (lf 1648386740367253550) (lf 747680004065935382) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1171471) (lf 6715326490739862650896) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 9298239996915272777818) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 738665108095582216) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672231) (lf 882803388063301658) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118207768879239) (lf 9372080980121890029592) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 141296773840910) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 7305649320498383061004) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 1071946878650236964) (lf 1056895) (lf 1056895))) (node (node (lf 855771900802154638) (lf 7527109338470707314718) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292319) (lf 97867339808794) (lf 12819292319) (lf 12819292319)) (node (lf 1056861) (lf 747675608435441678) (lf 1056861) (lf 1056861)) (node (lf 3277107) (lf 9224317900536851087428) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188989885655154697) (lf 3506557) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686285) (lf 8043744286519220420662) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 945864784204152902) (lf 13758931085) (lf 13758931085)) (node (lf 1974511) (lf 8781388851895389683734) (lf 1974511) (lf 1974511))) (node (node (lf 113811198697607) (lf 7896026197850478526480) (lf 113811198697607) (lf 113811198697607)) (node (lf 64324987412501) (lf 738678858701897736) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 7231871349203642138632) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130777) (lf 945864778902454298) (lf 16712130777) (lf 16712130777))) (node (node (lf 31337759285257) (lf 8043537106642709839900) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622825) (lf 1157559254183215118) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 9076599801972504543244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 9002812839971183280166) (lf 3482023) (lf 3482023))) (node (node (lf 3557105701) (lf 9298140884738121613342) (lf 3557105701) (lf 3557105701)) (node (lf 1515697) (lf 137449758998554) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 1098956382189207566) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 1126015363751493706) (lf 3162439) (lf 3162439)))) (node (node (node (lf 6198790635083801870468) (lf 1116999922052169780) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583343) (lf 9371873833230728282170) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491847) (lf 141303753916490) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867093) (lf 7748515298953851863062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 7379400274593406222360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 1157559253780561928) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 639588114645499916) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144052860663513306) (lf 1126030756914511898) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 115459526115348) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1107962482066538508) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 9076743931454231822374) (lf 3277079) (lf 3277079))) (node (node (lf 161631833538599) (lf 9372080988917983051816) (lf 161631833538599) (lf 161631833538599)) (node (lf 112713432342661) (lf 1098968479837356068) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 137447140966420) (lf 16577781959) (lf 16577781959)) (lf 3195219))) (node (node (node (lf 24740957921293) (lf 1144052856904466556) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 9298122896727891165262) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 891802890870751258) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46732801187861) (lf 7600842268271616311320) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 891801246301208588) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 675616914885754892) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 9002812838871671652388) (lf 2089087) (lf 2089087))) (node (node (lf 103364831715468) (lf 9372080982320913285148) (lf 103364831715468) (lf 103364831715468)) (node (lf 12684992669) (lf 891801246972297238) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 945833992576516110) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1071954575231631410) (lf 3326245) (lf 3326245))) (node (node (lf 101716168335525) (lf 9150512897748741242926) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023109831) (lf 1071947981584711718) (lf 127008023109831) (lf 127008023109831)) (node (lf 136354878521512) (lf 891810587452260372) (lf 136354878521512) (lf 136354878521512)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p32240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183452988690786024450a906d0cb203d42e482b5068a19742eb85d3180a31ec3318c7f0e6307743c187870e621cd441588150db21a6429884db095d0246393872b14a228b428c872d0e52182c3068a530e3a19841b483270d76207439d88370de6158c4ae8091161942ee39687290c1a1c9c3958a5114a621a41e190bb0bde172432c906d142a198439687290c1a08ec58650bb8c9617bc2e4405580aa003285cc72d0e52183285bc5b907920f0c0a7801f02a52ee60c2895c961b2ee458687270b660ef41e4818312ba05a45b350b5877a0ed4331835c9fcb313c2268c768f1719347f2404180821d1e3c088290e8d1b8e3c586e307e542ce27d90aca16300b485650af8a6e126a4a3c289038a08524a1c94306ca0d844a3494392860db44b450ad879e102a84ec48b213942ae242800d0d5e0f3421850a9876a16ac0d250a7836a0602852c3d10a11428e40f86b8a14306d41ba83950795427e8498546a13b0f74218509b8f820fca84bc52709a5421e1e68587212e421a57ecafb15fa0f2a84cc3dd0ade110a84bc5670ad20faa5a7cb4f169a0f2a84ac7b10759421e24290870b81424e25484ab0caa152a848c215211f175c0f8508d879a0fa2018c6ab00621aa42e38651001a0ff4284508b879a0faa844c6470d51421e20e84688d5f0f3c1fd800c8d571aac2e186aea10b193c35350838e861fea840c1e1062541fe39e881ea0fb0eb411187b110721e5283dc09103051fde3a087f70b4541e62d384689083210c420475d905a1d7283bcf2d0a723c925f4c8390f492f2e5e58bc907952bd61448379038a2bce57a8af307952f9e5f38be9079541d60db90650b720f2a839c64f0b9141c611d8092a0df19242e4506d838a0de416b506b879a419a834c5e30b91067e0d9819ea0cf175c2e44a4994921d72832c1b702a1418e0d98399033d41861e685c8806317142f085df0062003282fca490f0541762718af107e5416e2ec85c8a0b30d6c10f50578ba21c2c3584403879e100a82ac8390edd414e1d6880910161ed2828c8391009413e3f0882f902620ba826c2330125412e32985c8a0931e1c3afc8010ebd411e2d985ab01ea1522822c53b1861402e328900a8cc71ca439386632087195c820c35b0dc140e681c83f0a07f1fbc3e3503d803a031239cc7390f1540ce3c583f50dc71ce43e446638cc6075439487270b6616ac371864f0bb21b7c8058546a00f401c0ef4a3b89f600b409b46e39476198c39687290e4e40cc37186df068a170c318824704c240dc7ffc2e71ffe27d281dc72d0e5617e42fd840d03e60fc40ed90398f8e1fbc3c45037977a01c45a150358ba217e2819c6630b6616ac80c8546a06329341fa4a3b8cc628ec60c901987a219547f8c5d10b9128ee51d84972031316e2e8862e986313845b5c3f515e31274526c7c1149320b43ef4a3b8cc61cb439487270dc61b7c2e1901d0c61198e394872715e21b8c36f85c30b8e192432786550cae198c8168a3b186a173c5f04a3b8b9a172c5e546638cc6319c81685cd17b5198e1a286630fca1cdc3d08a3b149227d45d08075182d29266128ff1205a2f9251dcc2118f627d6173829c8cc7198c4fa8c2105ce31ea4fac9f505ce2ef462f8539093612dc5b549f58e561c9c6128a4d093a1a3c3488aa28cc70d1451d83b503aa0f0c18a8a4913ea127424c8a4d0cc6316c29c8bb8949b305c29c8ba08cc70a743cd87311022198c34b4a498e561ca46128c7b177a317c29c8a492046292a51cc4d3147927d639687290e4e30c4526868b149e28e430d901d13e930c626d85bd0b56119c2368029206128ee0ea83b507860c5460e8c6318e631d4173829d0f361e84398873710221f9451d8c3109b613842728c45171600b4818c41f081130c66318c750e5a1cac39485b90b561a5c24c865f148a17e420f85069477318c639872b0e4e16e42d984cf186212cc24c8a3b0d1628f23bfc7390efd40be32b85c8a05b1cb4394901a8eaf20a43ab4a338c3a1864519502b8b861cac394902b093a126c258867f0ba631ec27085d5189140ae2e1872b0e521f9439b87a1053a0a6c17382b70d02174c63d5029856e4082813c2e7204b138480950238cc2197c810c29b2022126a80fc7ef0fc9407610b860c8fc720043f1501b846a1832578caf1203316cc2d58546949b1cb4395872714a2293430b8a34a02f107c2fc501583e60772809c49d053a40463f287ef0f41403e12681dea01b005c006500b8e561c9c1e183b50d4e1aa427e831295e3195439487270dc20d6c578500983ba401e3c187310f360a72802c0fd16cd400e396872b0b7a16e42ea84310c0140060b481049fff077c7fecfcd0f353fee14c879b0e621e0c0ee4bd785ca2e4a578c72d0e522bc4306823517ae3fdc2e68c5a9ff320a43be4ff78e561ca41e183bd05aa1a02578c72d0e5201d40378af11feb08ec3064ff3856e0a6a7f8c2bd05353fbe39687290c151e7e400879e9fdb011c0764feb81c200740634fe98ba631d2507c691141d3f9e3478a8c9fcb1cac39482cf0d011f5e3f787d69fc700a40064fe180a6054a7efc0f1004a00327eec01d00193f6e41687c09fb32ed462b853918c53f5e395872913da27fc3308a009fab2a2430c8a829fa71a9c18485089fa313ec2574fcf87e610342fc4fcd905a1e0a7e5c44d07e9) (ReplayFast.packedGroup 6 0x270c2ea83fd0bf22a6c357810b1516029458d478d8e4e1cb44688007000243bc48e81af00f2277401a827b21ea43043c6873d0e9e037c06b8477013e2a2c35790f08f1b09ec01a87270e561cb4553832d0a3a06bc38e87670f1a207c0a1810721f207ec35c81d50d1243ca87cc00700021cb439385ab07920ed4357802915162ad40d380a5138543d6393872d11a2277413d90ef123a00d43958aa7065a14740d780790e3a007400f8023004243e406f874f0e7a1d9c40f90f5028543e6393872d0e5616f42d58477151611bc3d2c5d10bf5088e393872d11a2001c000872b154e43bc48e832d0a3a06bc38e87a5044611dc23f8a8b14e61abc87d89dd006a051455b876b003e008487c50fb80021cb439380070d5e16f42d5804b21e217bc05f863108cd1e96393872b0e5a2a9c877891d065a14740d7871d04e609ec13b8a0d13ba279c0f187a5028a2adc3b5801f004643e63a08b49104a43d687986890d71088e393872d11a200043958aa721de2474196851d00f21ca455485b90b660f1c1e190f5006600dc01a8a7313ba43ec10a87a513ce025c111865b0cbe230c54942238e521c9c3968aa906da06ec3958aa721de2474196851d00f21c7435d881d0e761e5411147a580660f0c1e387270e5a00d44ee90fb042a06ec3958aa7065a14743948aa90e3a43e44a38a230cc21e9416250fb8e5a1c9c2d583c9076a009c01581e31632069c50680a3138543e639487270e5a2aa42d983c9077a0dbc87bc18112f943d60d7814501be1d9c410874ea1e71cb439385b90b560f0c1da850f0636100654d810d01210ff639687270b7a0f241e3840100460ff454580ed14e6234401b80a5156943c6393872d0b7a0f1c1e480ed11a216ac23b8469151543be85b90e921de041c39687270e522aa43958aa70e3a045c875811b023203c407989c312fa2a6c04886ab0a261a3c191838b177a31ac612815902ae408c53786b7216a209c17987430f5143be876872d0e4e21f400650ed8b720f241e1800f02a543ae2d983c9077a0602874c3c9078616e40a750e7904a43963fc876aa1c709d431e4c3595be104461a50e186de05f21b4c66106d141b66108c0507860ed45c7831320d9437e3b388210fe5437639f87509087210c3b950db8ba218c286cc145137205f286bc69921ab1e6c869c82d1021434624c90110531433e39587270bbe1aa2866c72b0e4e0f0c1da8313062a191c2ef85050d4d432e3478a9aa1931cac394872715561a3c54e50c78b461aec83f87f2a18b284430d8a8ea1870f1c1e183bd076a0084015907497af30945eb8c08a1831cb43958600a17f1cb439585bd0b720f1c1e182150862175c2fc50bd86ba087a802c66120091e9635d87a51072207285dc42d07cd41ee396872b0bae08242fd506d85ca0242828c04d009e18025f8c7430ea92f1639587290b7216cc34086870c961342114c27906da08a431e90510f292ee61d687b30e7a207c35d4b0d8e3a294640e86ba949f16f41e483c700b603ba523c72d0e56175c10185fa938b0b9c04849b98ede20e43b2498f8e7e20224c5c65b05bd22a6396872b0bf601742fc47cd8e5a1cac5f0820f0c010c860838091021202dc190872d0e561ca4393871d0b660f241de87cd0cb6263c4e389c3138a1df435d8939103e061439e88070c7a09e413f898b010e22a24dac6bb0832208c4ccc80b0f9d1f360838091021202dc08687cd131e1034396872b0e521c9c1e183bd138e27144da865f01fa2b7c4cc8601041e0b7a4c7c107148d255607e80fb12a926162e986a8816f1cb439385ab07920ed423e847f08e6270c4688a8b016e069a3e6c5b90b6613641e684d30e5a1c9c2de85ab07920f1c1da87cd131e069c4dc89c3094209f413f8985115203b4075800f008a00324c7c5b90b6613641e684d30e5a1c9c2de83c9078e291c4dc89c3094209d413f898f115202cc006900d002603ba3e6c3d3148e1cb4393871d1386106431e87cd1042201a523c5ab07920ed40d14a3d8b720f241e1814f216e28e6078800c945b1cb439587290cfe170c2fc43eb8e561ca41e183bd0d0e19fc1f5864d00320b524e8c1c505bd257627d813291870f7426c48698d76196c26c43ab84fe120406f40918e4e1cac528872d0e5216e42d9860b01220eac28b8519147a28b41ee84d08f7b14f4629478184fe120431e436986d21bca1d5c0910e5a1ca4305860d0e4e16cc1e483bd0f020eac83d895c87571c9c3958a510e5a293c3948a530e3a16e41e483c30ac60dbc379877d106e0eac195832d0e762744487880502a618f402e847d14591e06393872b14a21ca452985b90b66196c32f8a388efb0dbc2b186bb0de62074398c839106d024639687290c161834393872b14a2293c529871d0b660f241de809113a20cac13e87310efa1aec40e881f0e761cf441b88070c7a167424086f311860dbc0458bb88efb1c9c3958a5110d216e41e483c30a26145c28c851d148e28f4516890f0942054c85b805300191cc639487270e56294432e8a528e5f400c2fd40918e5a1ca430682210e4e21a439583c3077a07cc048864b0cfe1a042e484c9056e071416a80f5056a0d142eb85d30e5e0f1c1e183bd076a2f145f286630e622f9a397c1c30efa1cbc3c085cf03ba2fc239ac7ef0f790246393872b14a242ec39681f30e52)) (q (ReplayFast.packedGroup 6 0xe0c1d6827304de234404289e68713005c007872d0e561cba113c0bf0c9a1cac3948680817f011c39687270e522aa443e872b154e0f0c1de83b5017e089c18b8123001a005400b82d5144619845e28be116ce0aec6104381986a3122113c3b50b560f2405f804b0622068a05fc091008e1c9c395872d154e43bc48e832d0a3a06bc03c8729155221f42d983c907860ef405f800d002a003c00b82d514461984113810703020db64be856301f243844dc814085e71ecc1d64227978a2e3c56f813b16cd02fe393872b0e5a2a9c2d583c9076a02fc3478a9b024a068a05fc5ab07920ed40d1810700960754393872b0e5a2a9c877891d065a14743948aa90e3a16cc1e483bd076a089c0c0865b12fa1adc2b1836f103620743a2873b0f4e20dc17986ef07021b241ae8a6e8097011c396872710fa1cac55380bf00960034078836d1386048c092809115361aac3478bbd1812309433190b519020d2c537436d8e4e1cb402580bf008e21f400690ef123a089c32d872b154e0cb428e871d06da1cec528436d8e521c9c3968aa9077a012c05f804710fa00342d983c9030225f41b7856321de2474113865b01e606bc03c871d0b561dbc41b817b0dde056436485491541089e39487270e5a2aa43958aa70b7216cc1e483c3077a03c407982d909a606045118a9312aa19845b3404b817e011c393872d21de247443e85ab07920f0c1de83b5009600341c7838906da089c16c436d8e5a1cac39487270b7216ac1e183b50f160db4189867f0122043454d84a10a12433c28543898e5a1cac394872714460e2439487270e5a2aa43958aa70cc216cc1e483bd07f90e3e393872d21de2474025804710fa02fc006872915521cac55385b307920ef41258a230cc20e3c1fec73f16cd0e3e877804b0e4e1cb448e804710fa02fc006824b0e561ca41c4c68106db1cb439385b90b560f0c1da86470c960c6c285840084971cb439385ab07920f0c1de83b505aa089e1508091034604244e140d787860ef416f40bf8e5a1cac2de85b9078e0f0c00a800f002e08548608431017717542fd40b189b20b7c54990051445012e02387270e5a43bc48e887d0e562a9c1e383b5016202ec06b826b0bb6092c02580150466089c0068795107202fa125c0bb078e0ed406b826b01621cb42ed872b084e17e2113c0790e5a1c9c3948aa9037608cc4f3836d044d035e02380b121de035c00780e101b3109c03040d7a05a012a05fc81d065a147438e83c3077a1aec2e481d30cb60a9c16c40bb81622ddc393872b0e5a2a9c877891d065a06bc03c872915521c7450680bf171609341258249163602ec02581bb0466279c1b6907c817f1cb439385db0c6102c602387270e561cb455390ef123a0cb428e81af0e522aa443e871d0b7216cc1e183bd016200cc0078143001a1dac3a088250d76196c32f86611526288c26980bd81ea0b62058c7270e5a16ac1da83c9017a069c4e18b1b17022ddc2de83c701da02c4468824704d602942e8903a817b2ddc5c080bd048e02fc0258015046609840e78b8b03e6076c3c287330ffe187a05fc09f008e1c9c395872d154e43bc48e832d0a3a06bc03c8033001e03840a188d100be01843b381f3081a1cf40ed874f0f12036439b84770f8e0fc205ec7270e5a283405880bb813e1c9c395872d154e43bc48e832d0a3a06bc03c803301c2050c468876704e61cf43a780d68163012c119821a80972aec5bb872d0e4e0f1c1e1821516e607d44ee40478e4e1cb402580450052009405980b5151618d40238b81171611345c240478e4e1cb402590ef123a011405889c3016a2a2c2c080b3141a0e3c0148027004a027c3958aa7065a14740d780790e522aa438e85b307920f0c1de83b521e6042434480910d720c4c40d881d0e8a1cec3b9876f032e06044be856302ae438453780f9053e288a022c72b0e5a16f41e483c701da011c022860080971c9c396872b078e0ed4468878d017600cc00e801f004600840258a7308fe02f4506903504d502f6393872d0b560ed41e481a713861cac55390ef123a0cb428e81af00f21c7413980a301be2c6c3a790f30e7a1a2485140bb8e4e1cb446890ef123a0ff405d8a73006e02f405f82238e5a1cac81a40bf956a2b3439687270b7a16ac2378adb08aa2a2a05ec72d0e5600940138abb21e6174c2fc40bb8f1a088c393872d11a243bc48e85b307920f0c1de90f5013e009401380bd151611dc1c48a0d0176270c05f827713ce251c511873f81f243da05fc7270e561cb455390ef123a0cb428e81af00f21c741e183b501b61d3c39f873d071602fa1c4c7270e561cb455390ef123a0cb428e81af00f21c741e183b504e6036c3a7873f0e7a0e2405fc81f01221ae4344831a817b43d4013809f0f1a1c9c39690ef123a23441fe82230e562a9c196851d035e01e43948aa90e3a16e405e80bf138628341c782730e7e036c06b859b02763fbc0cc909d0ee62a4c3a2865f10361aea39fc7270e561cb4553832d0a3a06bc3948aa90e3a0f0c3a787510e7a1cfc40f87b50d760eb4330836d1446251c4f350f58e4e1cb4877891d11a21e341fe85bd0bde16ac234878d0e4e1cb44688a8b0d5e283431a80a7167a2ccc878c44d166d1abe3968727078e0ed40f1862f04d50ff600380010e5a1c9c39585ab07920ed40168029034e) (ReplayFast.packedGroup 6 0x5e42dc85b309a603e451183c3077a0b6407a84d900260b7c0d680b702f6011c43e85bd07920f1c1ee80d311a23f7407540b78e4e1cb401981991526092c48e87291552158c1b780d10e562a9c28e832d02f203e4511804b020e1c742dc85b307860ef43b787710e761d043e5883f017e196c26984d905b20f4c7f783dd14e60c84378829f14de1b3c550849f1536042c05b8418817f1dbc39d881d0e4e1cb4125891d0e562a9c28e832d017d05e60d6817881a3012c083872d0e4e16e42d583c907860ed40d189c302b2034455041998096041c39487270e5a2aa41b785630e562a9c38e85b90b6616ac1e483c3076a197c28b83a90346270c0ac8aa10a96151c36484970dde20ec39e87e9097a03ec0cc43a98e4e1cac3968aa70e522aa4025810706de158c2dc83c90786066428b81ad065a03ec0bcc145137205e21b6d09d1fdd0da62dc85b307c21342191c3c3076a0c4c2f083168497012c08390e881a303440ccc14f12390346393872d076a16ac02581070792068c4e1887d0b72042c0848a9b0122127c068850a823f127c26841178e5a1ca430940d18ba61a8c2e4404b8e521c9c3968aa906de158c3958aa70e3a0f0c1de804b0e7620dc06883690de6262c51140d19fde1cb4393872915521cac553836f00961cec41b85630e3a1bcc32f8a930cb603442dc85b311850346068820f2181034e3968727019a01fc4f38011038a018c85b806881a3012c39d876f0e521c9c3968aa90ac606b4023872b154e16f41e483c701de234408f865b0cc2288c06990e100fe279c0e290c10e4e1cb4025873b022e034454940d38e5a1c9c08b8a930b7216cc06980b109b1047e396872700961cec41b872915520dbc2b1871d0de5034e393872d07920f0c2dc8153123a03e451185bd078e011c07788d114e6430406981c500fe279a08bc7270e5a20dc3948aa906de158c3958aa70e3a197c37940d38e4e1cb42de83c70792011c07788d10b720f0c558803702a62472068c0b1148e1c9c39685bd078e0f2402380ef11a2012c39d88370e522aa42b1872b154e1c742dc84310baa17ec068807f13ce07141b48a2281a316e42d983c907862bb4016815309a2136407984fb0f164334099404b8e4e1cb40d680470e562a9c38e85bd0b7216cc1e483c70eca2074025891d0a3a0cb40a18141006603ec0778a9311a200dc539886901630f747f7404b8b720f241e1814f008e1c9c395872d0b7a0f241e3804b11a203bc02b80590c01012e393872b0e5a2a9c0688a9b00960cac06989dc80971c9c396804b1446034454d87270e5a1c7440e872b154e144c2dc83c907860ef40a980b100220b7c32d86ba816342dc1e187270e561cb4553851310fa1c741de800d147a02c416c865b0d6d034e1e483c30b72054c85b87270e561cb455385130fe21ca45548563035a21f438e805d00a229cc23f85a30afe270c08b800c81a31c9c39687b10e522aa41b781ad0e562a9c38e811d0236048408f89c301220c8c1c583ad0e4e1cb439585b907920f0c0a980d101a6234402b860081a71cb4393887d04f62774028800c81a31cb4393805900ba234413d89dc80971ec43ba87650e521c9c3968aa906de06b4023872b154e1c742de83c9078e0c9c025891d049616642898519153629cc874811d0242270c048838b075a066404f80eb11a2034c39687270b720f0c1d4827b01a227740cc805d1386047483240d38e4e1cb43958aa7049614645398513153616643b2804b123a0c9c3d887750e522aa41b781ad008e1c74576811d0242270c048838b075a066413d80d313ba0174558424b8e4e1cb43958aa7064e1ca45548661161902fe38e86ba81631c9c395872d154e046c08c8a9b0d1e0242025c327035a147407c8140808f1ca4393872d15521cac553807921de24740d7851d065a092c511804721d60db2023c7290e4e1cb4554872b154e092c5118661017e270c877891d065a147403c871d07860ed408381090122011c18b86890d6e207439d876f009643ac4be404b835e158c07c90e0808f1cb439390ef123a02fc4e1810b1536041c058804b008e21f42dc85ab05de1ccc28542ef8e561c9c2f083070ca61aa2125c04b07860ef452382df0096175c52383fd0e4e1cac39690ef123a1ca4326867f0e7e09bc3a280f10542092c048838905dd1d16393872d008e21f4806473f8162011c393872d10fa16e42d9873789a21cce07a800c8e5f202c3c74401835e43621fec04b07860ef452382d487131cac393908885df1c9c395872d154e16e42d58b930a16432a137c72b0e521324325867e844f20843b340b18e4e1cb4877891d07860ef400a801701622f1416a87270e561cb455390ef123a005400b80b10cb60cb428e871d07121aec40f873d0f66206c3a287a7178a02fc4e1804b03aa0a54137809102120e2c17740b18e521c9c3968aa90e562a9c2dc85b307860ef405840bf808e1c9c396887d017e0e3c0068017002a43bc48e872915521cac55385b90b660f0c1de822701610e3e2d583c9076a03c40d14227844e02fc326878b0cb6011c393872b0e5a2a9c877891d065a1474394871d0b7216cc2d583c9076a000c007801707121aec33f90bf103e134439e87b304de25740d1426f80961c9c395872d154e43bc48e832d035e1ca4554871d053e07845378a0d06ca))) (q (q (ReplayFast.packedGroup 6 0x234c13f8481015e02c404f8029004e036c06e807f010200dc01a89e914ee29d44ef8947213a1a1a058c0470e4e1ca4029808f11a609fc38e872b1556196c85b891f065a147435d881f1042201c240863b0c2a16f42d583c7076a02c40c1802d005611bc13590c484f3186c50841838306033c58c813b1635060e574813b15d902c6393872900a6023c46980af008e12041de85b3079206144bf872b1556196c85b891f065a1c7428e86bb104a1fe43b5881f10421fcc0d785ab076a2ad45588ab7028605dc08385a3034e06544e340af808e09fc38e87290e4e1cac555865b00a642dc48f832d0a3a1aec40f8821100e120431d86150e9e06bc1e485bd0b560f1c1da80330046008400f801d01ba069c237826b138e2a3c0578a10811f0f242de83c701de007407540538cb61ca4393872b15561cb438e83c90b7216cc2d583c3077a0ed4047803320f602c42138183030a25fc0d68053123e0cb428e86bb103e209441087f9100e1dac0a1810704f2293c2fd85d30a1e0c6c39f4279808e1ca4393871d0f02234a029c7290e4e16cc1e4808f016210b4029872b10fe16e41e182788307023c058842d00a61ca4393872b10fe0f242dc85b30786060c48f8279829e22a42e182790cfd060e03c808f0066196c39487270e562aac023871d035e0cb428e86bb103e20843a781830756234a0c1c7290e4e1cac555851d065a023c01981af0cb61c7435d88250ff21dac0a181070162109c39683c90b7216ac1da80e100b6069c2fd89c70ba6042c0c0c50f153902c61de83c3011e1cb43958601041e1ca42fc85c30d020b54029872710fe02c451e891e81630ef41e1808f0e5a1cac300820f0e5217e42e1868105aa28b43938a7500a600cc32d8aab10fe011c38e85b90b660cb43a883d30e6d014e047865b0e521c9c3958aab008e1cb438e805314ea180428c8051009a247c469832d0161014e39487270cb61cac55580470e3a014c027891f11a60cb428e80b18d76207c41088070f01023e32d87290e4e1cac555871d079216f42dc85b3078e0f0c1de8153123e1dbc04781070d4602c45e28431030602ec0c08003002a0b5410a864d060a19fc09984fb09a106063938729123e21fc1e485b90b660ef40c0897f01f62a5413cc4d101e60032058c76f01621ca4393871d0cb60f241e185b902a6247c3958aab011e041c35185b3077a2a5407d826f830225fa047c76f0e521c9c43f85bd0b7209bc047843107be0f841f5408f84de1dbc39487270e562aac32d83c9078616e40a9891f065a1c7428e86bb103e20843d987f3035e011c1e383bd0306107c05d8015178a0b5410a864d05de19fc1b4808f09ce294c14f81e114e2284413a8383075a0d8c1b0897f011a27a2047c0470e521c9c38e83f7093e2a3c55284750af2168c2ac855512fe023c53b426f8ede1ca4393872b1556196c1e483c30b72054c48f832d0e3a147435d881f1042201c43f85b304de107c05d832307ee2a3c13c864d0cfe1344250800c84f3011c23a8bc50e521c9c38e83c3077a0b540e289e904f218f2191c26f0baa1dbc20f87270e520f241e185b902a6247c43f872b0b661dc432687370cfd09be3b787290e4e1cac555865b07920f0c2dc8153123e0cb438e851d0d76207c4108807008e1cb42de85ab076a10c413785090646193433f83dd14ee11e43b984e714a60c6c2eb85fb03c2438c50847738e561c9c2e986a6864716e42d585090e561c9c19187718e8a191c35347458e521c9c1e183b50e891dbe394872b07861cb430085f90b86175c340894721711d9e28784e68ecb0cac19689df00ba247a3a8c47d0a3226d23a2c3170e7d1d0e3258ff686471cac39487270b7216ac284832314a61d0635584e68e7f139c529473d8c8e1cee2e985c88ddf13ec09746b7879e004c21083e689cf1ca439390c909ce2a72351c1af065a14740a090e70d7515fe3fc87708a27191c2e4440b879e175420540bb8e5a1cac05d44e7821a2e4a0c1c3cf077a0ed40c184bd06ba0c863268320897b0f3c125c6490641060e2d983bd0792060c39384e7097a0ea42e1821d043e3fbc28980bf046a092a05fc0bf12f625ac0b289388a270f3c2de85b30b560f241da81a3215203042058407088604941ef800c84971cb43958b990bf2107c12540bf817e26ac0ac8a6c89cf1ca439386490dc112f62d985ab0a920ff632583a9879e0c862ea85c88497173c5d241998b9e2bca0bcc3cf01e6192c7e840d58e861dea069c32b01a3414c31e40bf82be055c4e040b78a7a2a22025c3cf083e0fa2023c72d0e4e16cc1e483bd008e012c0c2897c80973fbc393872b0e5a2a9c1e383b5077a0f0c0258107016e41d448e85bd0792011c07788d10e522aa405f80d10cbe19845498a23213229cc8608037156201fc4e889e681a31c9c395872d154e0f1c1da83bd0786012c08380b720ea2474196851d0e522aa438e877c817f16f402385b308861c9c395872d154e0f1c1da83bd0786012c08380b720ea2474196851d079203bc468872915520dbc2b181ad0e3a16e42d5865b04de1bcc41b873b0fe2207435b86890a162a6c27284e7160e2b5c06a85a2816f1ca4393872d15521cac553871d0496247428e832d016e196c3be40b79fde1ca4393872d1552158c1b7803303322a4c068824b123a1cac553851d065a) (ReplayFast.packedGroup 6 0x107c02cc0530e521c9c1e485b90b660f0c1de82df02a6037426c8a25123e2d9c07e8a948093107c0244057808a0126396872b009100c602287290e4e1cac39683c90b7a0f1c01888d301da109c024c5d50bf100c60228049084e012400880cd0062083c0314049808a00c402987290e4e1cac555887f0b7216cc1e183bd009201e400a805714ea01645b3841f09b22d5c54a84b30cce2d84512873305b10166394872700f2015c53a83c9078616e40a9891f008a014c2d990eb12fe03ec54a841f09b1015e393872907920f0c2dc8153123e014c3958aab008e00dc04e8adf00ae2ada024c7270e520f241e185b902a6247c0dd804500a616cc1de818500ba25fc07d80f9152a289426c804900fe27a40e280ba80930f4c39487270e562aac02383c3076a2ac404e803514ea277c1ee8af5022d01163948727079216f42dc85b3078e0f0c1de804501da234c02c8153030a247c4bf805d01f6012454a836d0e4e1ca42de83c70792011407688d30e5a1cac523814280bb2ba455b80cf163101663948727079216ac1da8059034a271a02cc7290e4e43ac4bf80790b7a0f1c1e4804501da234c3958aab008e16e42d583c302a6247c02e808907a6027453a80a7006a277c02c8b19014a11a454740a7808a1c9c39485bd078e0f2407688d321d625fc04485b9008e1cac55580790786054c48f83d3013a29d402e872d156a2b3455b80a3014a060402c8a11151e2b6c31585fa813b1474240827f036200dc06f84190eaa1eec3e940898e4e1ca41e483c30b72054c48f80530b7a16cc21884d914ea2a5401b80fb156d017602987290e4e16f42dc8017002a10c406e838114e9016602987290e4e0f0c1de897f01f603e454a8a2507ba0b7c0e2809c8093014c3948727079216cc1e183bd030a0b7c4bf80f91449011639487270e562aac02487650092060c21681950e4e1ca402288d30066022440787bb0f26202440588230e562aac38e805913be0174107891f0a3a037435d4089808e1c7431e405983e61cb439581fb03aa1e940534045809210b40c1803300a61ca4393872b15560f242de83c701d6016c02c807913be247c19581af0a3a01140448a9503ce27a4043897f01f6078c0a283670ed628943fc80d70f2206ec0fe41e78e521cb411086128113014c2dc85b309b1011639487270e562aac28e807900a616e42d9808b011227a44bf836b008a078e07d855d0801065601980530e521c9c3958aab008e0f242de85b90b660f1c2d0859d090211e44698a7701d6016c02c808b011201e44ef891f13d225fc195836b080203ec0224183808e1ca4393827d04fe277c02d88d283031ca439385bd0b56185422a846f151d015e02987290e4e16e42d983d309760112024c7270e52012448f872b0e5a1804104805711a6050e81a80a78b7a16ac1e383b5014d012602481070e521c9c3958aab14ea1464023847d00661cb438e81af065a050c3b5876d0ff21eec41287d30d7610641e98601041e037602987290e4e1cac55585b90b660f0c1de82df09b228943338a9480931c9c39490e9123e29d4019872d0e56180410780490e521c9c3958aab065a014c023871d0b7216cc1e183bd05be289406e875116ce0f4c07e804480931c9c39490e9123e16ac1da83c9034e271c53a803300a61f345b980491645037639487270b560ed41e481a7138e0b045a48b19009306540d587290e4e1cac5558519008e11f4029871d0b7216cc2d5832d02162a7428786890d72207c41188251042202c3fc87f30f9e1dac2d18419028a12e41e9804589b22a52018c7290e4e16ac1da83c901ba007c0d389c7035600840118033008e1cac0188a7508fa1cb438e85bd078e011430088d3009209fc48f81810c761854053c46f04d6029a0c0c7290e4e1cac555832d0a32011c23e871d0b7216ac404880d10161fe441187690fa21ae40a184170d1213a40c040dd8e521c9c0188a75079216f42dc85ab078e0f0c1da80ed11a60374017802d02a2069c48f89c7006e2ad4051822304d6284206ec7270e5216f41e383c901da234c018872d0e5616ac1da8601044611bc05381e304d5029e3948727151e011c508861b014d00c62de85ab00620fec23440af959a033c58040318e4e1ca405788d30e5a0f1c1da8a8f0062037401580a718b609aa053c7290e4e2a3c3968a110c6a029c59e40dd8e521c9c54780dd006202bc469872d079216e42d583c3076a05440d3891f138e029455a8b3d006a18d44ef85ef0d5d0376018804708ea1c9c39480af11a609fc0d8871d079216ac1da8033003e069c4e380a50c76037405ac80d01671fe43a940af879216f41e38fec8063001c00087290e4e011c39585b90b560f1c1da86150c36284413590c303ce00ac010802f123e294c018876680a71ca4393872b1556011c38e865b00a642dc48f81af065a147435d881f10421d3c40380af00f202cc02288d304fe120431d80df0c2a00dc01a8a7513be17bc05a8a8f0d5e09e205ac5bd0b560fec23740b3815e01e439487270e562aac32d8053216e247c196871d0a3a1aec40f8821100e1d3c0d78047013e02c446980b3016a2844547827508ea186c31d40b184fe120406d40af8e521c9c3958aab0cb6014c85b891f065a1c7428e86bb103e20843a781af008e0f242dc85b307860ef40c2897f011e)) (q (ReplayFast.packedGroup 6 0x14e461843dd879216e41e183dc8c2717142e180f50c26056c257461b8e021b62309c5ab0b72143c07a80250ac2171407a800d0b861cb439485bd0b66182c0ad84ad07c6110a2b0c5c5001a0f1c1e1900d001e005410a90028723174c1c844759faa27f21c8cb33168e1c9c2de85ab078e0ed45a1839108ea2cec27085d104d62cf423787010702079c50443238e521c9c1918a6288eb02dc5a383910b8a170c2d985ab01ea152c257439196862ccc39385bd0b7216ac1e383b50a0e17441358b3d08de087c380834507222cdc2268a890a7a2c7a1c8c03109b6170c39587290a62127c36c867f10562cfc41688110cba1a4a05bc5d30ac2174405b839087f71b2c1fd4401876a0f0c18a872918ee300463a8c1d18c60b9c2708091148a1b343659012872316e42d5850707561c9c2d983bd076a0d742a4821f048e11d41c884010c260b9c60684b997fa12e45ce46138b5616cc2a48727184e2e8460c84b98e02138429d8a98880316ac2d98549077a0ed41ae872b0e5232046048c2518d62ef429d834b14d60fec5344391877a0ed41ae821f048e0f0c18a84b907210f761ee805102a50f76396872b079216e41e18fe10c0102de13a824707560ed41e183150b8a170c1e485b90b6611d405b840109720f7401280f30266003425581530022004c3a184d88973170c3958729078e0f0c1de83b501221c046068c2703be1e0c416879b05320adc3408c7f057a40b45f34401876a0f0c18a85c5177a0e441ee802501e604cc25c800c87570ed41e18315188a313c6268bf50802304a05bc5c50b5616e428780f3004a003426d83bd076a0d7410e8275048e16f423a808d0756119c05b45a18f861c042cec8130ffe188a05bc3bd076a0d7439380b7181a2fb45ce87010696297c2268bf8816f1c9c1738c2717421c040ad8c17089a02da1d5c5c501e6009400683bd076a0d741e18315190230945de834b0756030409684b980da43b458843ab9902056c137844d18bd056e2d985ab0a9502361da83c3062a1cb404883910e0230345e081df07561e243f787c707ea185c036815b162a02344ad4391990230246128391177911d663b8c0118ea30745da82e707230d2c8034275876a0ef485e40d381221cb439587290e3a291451789f1148629044ce8959139e11d41c8827503560dbc06944a3894212e462644a1894612822b0c5d30ac10e063968727070227ea2b0cb470ba2105a2aec247200d139e517868d14f912e662084e51701128e27084e917110f761ee8b7717ae0ba45f644a198d6138c5c9447d8db2413c24e44798cfe0b7a20bc3b507860c5459e8b2716862cac200c70113890fee811902a87d7414407743e1905a426a1eecbd705ce0bb45bd43ab99023ffc61343838e02188a0c1c72b0e4e060a1c0ca810c3229ea0c1c18307021a3434589f087031c9c395818301221a3c504436d905a1ff21b4d03303bd0c8e54b86cd15310bbe3948091144e1b2c514427d8da21b3c018427984de2a243668a8684df1ca43938a5b14be1b2c52e42238d961b4452c41fb93c61b344f241e78c3a186c02341e3808e186c50541958e5a1c9c4d989b10c322632034c72b0e4e00c432e8a8c80cf01a40008066830b162438d418393e6283c503418186060ad41cc812c82fb122c2b485c082a31c9431d414386de1bc208bc64f0e75037600990ba81af009406140bd836202042b0817c817706b41b5807f02f9027615e82c11bfd0176196851d0b46437c0a040598a4a053a029c01f147100c6018805d0b7a16cc2218fee8063016401887290e4e21fc1e485b3077a014c00e800d013a09ba029c7290e4e014c2dc805d0b66136454a8059006221fc1e485bd0786054c48f90eb12fe027407d800d16ae2adc014843116b6104453a405980ba003c00a8058813b017402987290e4e21fc2dc85b307860ef426c8a95013a03fc07d8a25123e28f416c409d8e521c9c02985b900ba16cc26c8a950e562aac1e183bd16ce2d5c33384b3144a02f45b040898e561cb42fd405d80ba014c39487270e562aac1e485bd0b7216cc1e383c3077a004c00b8019030a03bc16f815312fe234c512891f01f22d9c55b8667006e2a541f08a7480bb00c402987290e4e21fc1e485b907860ef402e800d003a009c0128151123e027416c906d0112289415f8b7b02762b1a04ec7270e520f241e18031004a16e400e8151123e009c024872d0e560ed404e82e10636174c32985fb0bf21dcc0f9840d09b602ec06b80a716ee04ec56140d7970204ec56640bb96a62d6c053c6e303b90276393872907920f0c01880250b7200740a8891f00921cac52987410e561c9c2dc85ab0a12143c32c898481131c9c39483c9078600c401285b9003a054448f802700921cac55585ab076a0c4c5298089021a2a74284850f0ba6402a044c51d065a06bc38e814116f62ddc3b582e70ff2209435c405d813a014c39487270e562aac1e485b907860ef402e8b67085a054c48f8089152a199c51282d9054203c41c78a53169204244e3409d8e521c9c1e485b9078601742168153123e022454a80fb21d625fa044c0530b7216cc26984a301ea128407987730e89017602987290e4e21fc396872b079216e42d983c307d217e426985d301ea12840798745029e247a02bc259043d01162ea9016806300c40228057084e) (ReplayFast.packedGroup 6 0x16ac36485450e4e105c5d680470696185c536426f84de09f413c46678e521c9c436886f0d9621c213cc7290e4e09e231acc1d05ce31d202ac01f00a90f7e1ef84308c331cf430c46319fb61e6a30ccc490c2740b42e68bce89cf16f439380310e5a18bc2d5863104c211a225cc0312075127e29d849a87bb19642e441c789d20fd20cac6531fa61aa2044c031011104ae39487272085014629d849c8063175c1da80510062027c1e385d104d6199c10f40518bae17542e8803108ea00c402885d30655014602886130062027c2e883b5078e09ac0ca40518062174402885d301a730241268c7480a3184c2d585b30d12152c2e88031013e0ed41e3826b043e086c02880f501a617142e1872b0e5216e42d985ab078612bc256850f07ba0a7c0958681001a071c10a801309b10f761e48031013e17441da83c704d642a410d805101ea034c2e285c307860ac44a3801f00a60f74096438d8e561c9c1c68fe701210e363458691146906562d585bd0062027c237872b13fe01442e187290e3a0f0c1da86890d1a1a1c273831b032a27ec083829f02421a0425c8fd713da23fc24f86a301fa27e20cac7290e4e280c50089f709ce1b346068369189d034e2eb8031013e0f1c1da80d303290bc630c8368832b17540ca8693043e0bc485a432b80e6317a178c0310d1e065404f872d0e561ca4393871d079216f42d582952152174423785d30c0218d46268bbd081a115450189ff140227244c681cb071a0cac0c482f10f521eec32e88270d691a3e0ca868f0d27174c604468f832a00c412686358ba23fa20cac5d5032a1a24018809f0e4e16f42d583c3076a1a3c2e8846f180218d4501868d0e020c543098c0c8d1f087c85a8663032a087c2e1872b0e5216cc2d585d10d1e0a7c340854b09711a3e2d585bd0062027c23784750d1b27bc343c72b0e4e280c34689fe832b087c0ca8667a16a00c40388b9c8c331a2c51a41958baa16ac2de8031013e1744237821b0b8a1c9c1e483c70c2642a43338c010c6a30345ce81950e02028c0c488cf16ee03b430c80528ccf00c42e8824d00e22ed231dc801102918661e485bd078e021407540518baa0142273c72b0e4e280c34589fe80a3175c028440198ea30741748b8a87f7139c54041838b5616cc2a485b90a0e1cb43958727048e060c0478417150a2a0c544868b0c3231d20c1c3810cce31da028c5d30062027c1da83c70ba209ac2d585bd08de01441e183150b72141c39587290e4e087c1a2863b07561a1c200863d011e11541268183140627fc5008c2507f631aa31dc031013e0ed41e385d104d6087c028863b216a18d2343c09f076a0f1c13585ab0b7a11bc2dc85070756100422a8380811f313c0478c808c7b18f4604463b80a2170c39487270dbe14c485a8bf50c763022028c5d300a118d65fa8455180112e62d585bd0062027c23787290e4e11d45018a0113fa3f5c3658c7e88eb18d425c8c4480a301446268031013e16f42d985ab078e0ed43098c810ba211bc135854908e9199e2d985ab0a920faa31ecbf509c22ff231dcc3117f9014681680508c6b114422a8c3c8c27170c394872720810146018809f078e0ed402880d38ba209aa047c4e118dd01462dc85ab0a0e00c404f85c50e5a1cac1e485b3078e0f0c1da821f20b21524854808f05c20c6c154829f0ba21684069840d0c02085400f805300a204ba2d0c5ab0b7a027c2378c77188a315c2b0859d889e0faa069c5ab0b7a00c404f846f0b861ca4395868101a62fd461e8c49049a11447eb40d38b5616cc2a485b90a0e00c422a862b01a609340e54561988a1384631408f8b5616cc82c85490b72141c0188183011e18541268bf501a63032047d0590062174463b8c45011e12e62278c568063175c01844a198ea311460e902518c500c62ea8030882f105c3de8bb0882f14ec29b8bac8723105c5a342ef85de09f4394809105de1b3452540b7877a31dc6008c75183a0b9c1ae8bb506960bba023c72d0e52011c54f86cd14cd00c60188663173a01d45fc4031816e0e442e9803088f32ed403a8c5687d71ca43938a7f15021b2c53c41cba072077a043cc6309c62e2a018c7270b7216ac30985070062411c07885d103963114627808718990e3e2d083f4864716743e141e790261ffa0e5c03101e2184c25085d1208e16e42d585070b7a119c0e58c7518be2ef4635844d03af14e453c41cb806217442d580f10c26128431590470b72141c39381cb06463f6413e870114c9072e0e5872d0e5240720e5c5d100620e3c00385ab0b7a119c065408798822ea45c087010a76139454c403180621cb4394901d0b8a170c396872b0e5216f42d983c3077a0ed410e82b505660c6c012800d0ac2072c305844307c611e2018c5b90b56184c28385c30e561ca439385b3043e15242e88087188a313c6268c4117521c0429d803115322a8c3478091053e1a0432e8c48810f184c2e885ab0b66152410d80870c55034e39384b91801023e63190451769021e2dc85ab0a0e170c1e485bd07860ed4233847507d6009400e831b0346128415881830192251c047808701a6075c60081e70701075e0eb82ed13b2079c5c543eb8b8a1cb439583c90b7a0f1c006856107d6031a23ac72d0e4e31d462f8c6b089a14dc23a462b8c563f94630462b990231bc5e08c610c47)))) (q (q (q (ReplayFast.packedGroup 6 0x54a0a6c1b70299053e0db814e83af1c9c38d41a58e561b1a0d0c1b3034106560d981a482b71c9c38c40dd8e4e1c5a069c7270e2902de39486fc815f0f3406e4091875a168c84187b8811b1ebc1d64085875a1eec3dc40698bb6118c01490ac809b138429b8b6a808f11c42d4846a8063011c026803100ab19441e885c8809b011c1e8803107f6139c39687290e4e0f242de85ab078e01a4042846f009a2ccc6228c4f189a1c0483d805501da182c21f8475015e233a02aca4700621cb439585fb20f642fa026c069009a0f0c1da808d062e011c1e8802b01e60034018872d0e5617e402a85fa811b01a40188091005607bc02383d1011a0034396872b0bf2015602a8fee812316ac2de84e7010a11bc2dc850f01221a2c1c69036812316ac2de846f18ea2cf423a838c811b01342d585bd09ce021423780470b720ef41da80f302b6143c1ae808d0d160e340eb408d98ee1004177408580d2011c1e8808480d3011c1e884e7006201a41ee83aa810f091c10f40698b7a139c2d58467008e0f4401883c7076a021c135804d072211d40468069094a139c2de85ab08ce0ed41e18087009a0c541c8847501a501a61da83c3062a024405b832b07a200c43468701049a01a4602812b8c961722069c031071a3024069903a816f18d460040918e52024451b86cb146102361da83c3062a09f2043c5ab0b66152c2de84e70b56119c0268087016e0ed41e18315008e0f442dc83bd06ba087c10e824703ae04ac26d850f01e60094006808d05ce30340ca8bf883af320462f8195889a09ba095c38d089a31845fc82e705dd02de1da83bd184e305c22682f0810f0ed41e1831509ce02da026c691008f1ca439385b30b56011c026864f0a8e1b7a026c047010e013452380310e5a1cac30985fb20f642fc624808f879a41ba026c5ab0b66151c2738087008e1b24095804d011e1a2c2de85ab08ce291c2dc850700621cb439587290e4e0f241da86df0c9206940eb85fb20f600ac0ca81e10702105c2708c7b0b9a2f920cac3c90b720f0c0a98134811f021c2508046810f011c043866317e9022620683f2810f011c36484e708f21a8a023c087008e313c62084e70b7a16cc2d58467187a151429b84e7188a313c30c872d0e4e199c43d861710f1021601883c90b7a0f1c0424087810e011c62784e7188a31343808c410e4e16f42d985ab08ce30f42a286b50a6e2ccc544825903c5021e02384e70756313c6228c4d0e0216e42d58507188200c4396872b0e521c9c2de85b308ce30f42a286b50a6e2a64599887b09460094078800d011217e402a860a808f023c154827507be00c4396808f0552021c1888a47005607c41c485b30b5615142de84e704ea11bc0ca872907d64074023441797b6173463343eb877a0f0c16b8c1d18c6315c59e8c7317ba14dc22782bd1439021e2d985ab0a8a16f4273808f055209d4237819500621cb439587270b720f0c1da85090d5617e42fd840d2102021c63b8c6f172a1a2c2718380810f1cac39385b90b56142435585bd08de0654043868b070209bc1f883450f8220b43cd83eb1832138c5bd408798ae2cf4043859c84eb065413a43eb85c20a72154c4e7011e06541de83b5055230346308fe50972091c85e42a9811e065427383bd076a0aa41ae8046855300c4396872b180230746318c570a6e0aa426d849d0fbe20b43e08fce855300c4396872b0e4e1a9c355864705c217ec63981f303ba1e243c187ef105a1f943cd849b0cde0a62047c3eb011e0aa41efcc6100e62d1a154c4e705521a2c2d985ab0a8a16f423783bd076a0bc61ae826e830712042d187f5101620243c0408f83060fac27382a90c56023a154c5b30b5615142dc850718ea168459e408584b2009c343805704ea086c0f682a905e2082400680c3010a03ba02ac5bd0b7201541ef43eb89ce00c42de85ab077a0ed423381830d0e015c2b0835d05e30f242d583b50d5d09f66068c2719020b9c178418389ce09f404785ab0b7a139c23385b90a0e0fac20b86b9089a060a35ccc5f09c2314a0c1c5bd09ce16ac2338031030640ea35acc4f18821c9c2d985ab187a151423a853715111abe18281a28ac3096401380ca832b00c439587270b7216ac0ca427584b209d20ebc5ab0b66151c2dc850707860ed418b84a3071a29e46358c5f0a722ef2026c5bd09ce16ac23380310e521c9c1e485b3078e0f0c1da8259004e1a1c06580c703da0c5c0918547011e1b7c10d85c70099023e2de85ab08ce31847f285ab0b66151c2dc850718c231bc04781d7178112862738c750256158463184a1167a11d47ec8b6a8943139c01882590d0e087c1708fd9068a1282351c5bd09ce16ac23380310b720f0c1da8c0118122fe4606844d02560c541c685070d270f441fdc6550b910e361c6872b0e4e0fea348c3d100620f72347c23b04391a2e23a90f0894b12942e4404d801a021402680ee8c7b11545b543eb8b6616ac36485450b72141c31e8bf9089a0faa343c259004e07c2315c5b90b56141c2738031079216f42338417094600ac18280f103e204dc12c90a8882f16cc2d586c90a8a1c9c1f5844d18be105c3808a9885e3024463b872d0e5616f42d5846718c228cc7f282f088f3198c315427d89ce11e213cc3452025011e2d985ab0d9215142de84e708ce09bc2268c170b66) (ReplayFast.packedGroup 6 0x74c19b81ce93df08cc00a87d9066e074a4f6c007004a1cfc137851f0a1d27a62c8819493cf004410089d893cb009c2ee826703e1277e2b783ca93b3073c1bc81d093a3141409949cf8406175c0e7800103dd272601790ac846308c410e49c78a6e12724e2c48308d9270e2c9815a8f6f178c3db49c18276010a4c3c259004e17744c380569373175c83749b5843e0dcc10d47c184121f024d9c5dd0c6d0a4624a82910e5a03aa4d8c52102f926ae11c899986a608724c6c23b0d1e02644c5c375214d26262f1802f043e261e0f6821b072a2616198828892ff087c144821a834f0e7c0948591034d011e023802f073e1654023846d034e178c242812905510a26144837305b925f610185d70bfd25ee0f4896b872a087a4b4c027128d256e0dc81b70042256a4aecaf70fe22baa4adc01112b51fc60d981b70fe1256e100805e92ab06e40d9894784b2030a49cc4e316d524be5cf806d04762be248cc1b3036e3f6c7e683f503ba043408788e4814b06e40d981b71232222c05288f0924719641c0491f8c1a183c1be891d8aea02da470c25b043d234e2c881a091a304541fa88cf88ea1f22461c5d90e161a9a454c0ef050a086a43fc5d120dd21f607984fd0ca20e0243dc58f07421a9406e452f8a5e0d040a94879852203ba09ac52f029d04c60988007026921c62e285fa90df193c82d4743887e1d0a434c21b072e087241dc5d10c7e17e433c860c8c67174431f8632907315a42b7826e8883110441bc63f0c1d1e5610382fd03dd00c601887948ec300c43b045438062150a0bec03102f920b601890868b8300c485043cb8062170216ec03107950b6e16e83b705b5016608d80589057003c01281490ff920a627083ee904308bc10d481f8062086c0f681f1045e0cc41e5481ba03e126a3fac7f5137d20560ac89689027115c0cb80d50fb5204623c829a901724bc08488e090130b8426d85b8900f25bc4d6815714ad200616c81d28fff248c4c4815f130d1ff607080608ff713a417680a68e3b0d1438e47f98a0a0c523faca6b02ae25e23f9c4fb03c51fc6182812c8fdf00bc0f747ed830e091c065447d8e0211f23f5c02100191fa626d83f28fcb00bc15447d9846600540e745b3802216ca3e9c0d507d516ce10081ce806300c42d947d18476110a3e7c44506d11e2e0f9878a8f9b008c154472d8476086a394c0f503c516f6011800c816b1cc41f24049877a02d40584031809200c22d9c7290e5a182c2de85b31fea110a3e5c44508651f1e10087c1804207b23dec5af0b4e14ac292909e8f77159c2a547b980320e223dbc02f03e10e8e1d181948f6b2cb459785c08f670a1407747b18d661a5a3d7c0f105651eb609c80648f57080c3b781ef03a20cbc1ce83168f53164c23347a78c3a1a623d1c2e103dd1e5e174829c8f2b0de414083ca8f272c1c58283ca8f232ec45d783ca8f1f0b9c14c478d8a56053a3c5c2b703a11e0e31d87868f030b3c0e8476f8bae1dba3becda50822323a3bdd07f095d1de627282ed02291dce27083f28ee3121c13a476f840607b23b6c2cf05610b4610682d103a11dae18a812c8ed303d415a4767805e00a46d04765801e00323b1c44d038d1bf621686fc8ec313ec1da82a9090a0aa439f84250a851d6e37286e1074206123aac33503491d4e22c842304e91d4607a82b28e9f09bc178800309b60c76044908c86330c741d783188e97107c1c447498992422a3a2c33f0349106610981a487d310644cc83e88a8715042a185c08e87005c1c4474189920e04001908a8e7f19540f14737840e07b2395c5d7040e0bec0f74727856e0a6238ec79f05391c6e37f869884ab175c12a820503d91c6625b84988e2f00bc35c4715883609d2384c5d5083e09d2383c7e309311bf6009908c8de7120c1c446b98baa1ae2378c2ed03bd1bb63ae8114894312841d646eb8c761512363c65720c11aee25087aa8d73107c15446b58a460692357c73110091a8e15e82988d231264346c40d09624232345c0e100c5199e1c4908b081a12c4331c3f30c6b293424c462b86620c5a30cc29901fa126230bc48f01d910f621e908a8c27099c0f645b9896e0afc86845ab868a15122d1c0192115168600c81d28b3b108401180608acb14e424e45458d32127437f85310dcd01760d7805c89cf1c843be44b987a2424a114c72104510606078818082871c840a144af8e461aea0bdc1ad02f512b638f870689571c7c38444a98e421bb206fc1b101bd036e0d880da828b06bc0a24141835e0502253c7210de5129639086ea89471c8437844a18ff21de223cc7ad0f4511d63d6876288e31fbc3b0446b8fde1d6a20bc80b0f2d102641087e880ef20e403b440790721faa202c8390fb11006416874887bf20a41ef43eb8ff6168a1f4c7f50b450f9e3f985a287cb1fc42d143df8fda15921d6c7b707590f263da83ac80ef1d2c03b43c7879a40320cbc1ab032d0616393818480b306dc02c43c380320fa2058c1b101610ef63928780876b00b485943ab8a4e42721c8c48b21310e3600a904c81df06e407740e9837203a2076c1b901d90e261e683e681d706e4075417f836a05fa0d3c1b3034d068e0d981a287030f44255432b87a212a2178c3d1094d0bbe1e683e485530f3c204427d879e101213ac3cf080d09be1e884ac83c70f442574153836e)) (q (ReplayFast.packedGroup 6 0x6e40d988a3036e221c09788cb02162dc42e78b7c844f089c17947478b060e4c0cb44bb81fe00544ae8b5507760f041e283b30975028e07f801512ba0f041dd83c50766028c5aa84bb8b9e2d3a051c0ff001e257400085bb0b5a06e40d985bf0b6a06dc05188ed014212ec51e89470f6912ee0db81b3014623b40da88df01fe055400a81e18b9e2e5a0ecc5cf157d028e0008003036e06cc0ec895d01fe003c564813b16fa04b401a8015014616ec2d683c103720eec2df85b5147a1fc460782d50576264c4e580a103c2030c3da41d98002000c07f8015001e173c05141c981862aca0ccc64d0561028e1e081b9036606d41e281b7157e04ec01a8b71025a0664494893d042a078406180a3129106660db81b3157e04ec5b8812d006a0f040dc83c501f206644e58993042a078406189eb0147028c5904199836e06cc09683c107760f1416a87f1053e08544e9898102ae2e5a07fc95d078206e40d981b507760f141d98afb120603fc45189291226260457380f90b9e264c0e48af281ff257457d83c107760f141d980ff03b21d1a07fcae7120625742dd83c1037206d41dd85b50976226c46280ff033203ec07c88bd119222e426c867b053e25f416a44bb92ba2bec1e083bb078a0ecc25d80ff0e8f255c3a34913837206dc0f9803500ce2aba481c1b9036606d40db888711be23b425d80fe91f3111406241d982ae2bba0ccc0ff000600042dd85ad037206cc0db82e1025a2bac0cc81f300ce07bc55785e10bc62c3c2878aff09d2222c01a89148333000400181b703660b840968aeb03b203fc101895d15f60f041dd83c50766066225dc0a115ca00044aa41d9836606dc4c0810911f103fe57381b9036e07640338aaf15ee257457d85bb078216d41d9801b1436241c4eb80ff0636174c2ff86bd12d903fe4eb891703b206e40db8067155e2bdc4ae801b1436241c57d800300020f040d983b3025e047c48984bb096a03fc5858b05120621f44e6411f8b7616d408f4917836e06cc476891702b22bba4ebc1d9037206dc0338aaf15ee257400d8a1b120e000c00085bb036616d407d80f902762bac09784db148a00d44eb80a709a213ec57f4a458b760f040dc85b50766232445c84d109b213f44e6c2cf0629241e0dc81b7139a241c01a88bc9437257457d8003000216ec0d985b5036e0b840968aeb05ca0bb409d8af9161e194c15882cf12db136458584bb1225076657b8005000600041e081b3077606dc57381d905c204b457582e505da2be458786530562072439e82de83b307cc00081b9036606dc4b6888711da076412380a301862b920ecc95d15f60f041dd83c5076607643a3caaf002206620ecc0430e8e07624b6c1f312ba2bec00180010b760f040d983bb0b6a0f141d981b701f603e42e78af3002207245578a1b02761344575812f09b613ec0538afe92af00cc4ae8003000216ec1e081b9036606d42da83c5036e226c46f8035127a2914123895705c2078410a8af703920764573894f0f1204ec07e903f15d625b409784d109b613ec1f98afe92af06dc0da88df036624a40018001025a255c0848aea948b06d40d989290372226c00080c3148925760018001078206e40d981b5078a06dc00c8013002e2b9c557895d113624a446f813b006a2bac49e812d042a078406b8a45949e25224aec013002e2abc1d983c507820eec00c8af3148a07cc0fa895d15ed29160098017155e2b9c00c800300020f040dc81b307760f140db8a45027603e4575812d148e0b5445c8993139608540f080d713d6293e0518ae4948f0004001801715d6004c1e987f1147929160098017003200041e081b903660f140db888711f223b410a80a1128e2b924aec017003207540028003000216ec52285d70bfe07bc4ae8a47060e1d54525c64d0b91291e57383b3078a0f041dd8af3036e0b5457c82bb12052576573800300020f040dc83bb027603e401a895d05aa22e2522cae707820eec0db88f9027603e44ae82d5139528f61e081b3036a0eec1e283b3147a006400b8af3042a2abc57b81f5127a2604521c15515dd290614f82d4947b0f040d981b507760f141d98afd17de2b2400a8bc9042a07d449e898102aa2e8a05cc489017128e619b832f03dd28de00a824303a52296213802304e9222e452810911151446032805f0a42124c1e5450d8a22169c286485387a20f3c29085068ab70f3c242846887cf11ec2ad83e6909b214c4368159109928d600f8136834f03d432c81a7056a418c1cc819509ee28d20d3c65901ea0e7c0d38195146b162c0f14a338a4e147c15442a7854e074a120c5a50b6211b211ec241047a0b72309c0270bba184a518c6f50dc128b62f09072861700ac18581f09453138c24c40ed892603b2512c5d703dd288e10080110042175c3b781d10b6628460f7839d065e00c2507c233043928361d38597032927f6127821713f9282e12b82dc93fb080c10d821d139e073412b832f13f903ae11980ea941308d43074a07846a073a4f9c33505b903ae10d821d10d227ca05cc285017203aa4b5c39d12d5280e2c9839b01b928062c283cb0a42147c1e149b18b0a26c24ffc591074527ce00a82330fb227bc4f981d293fb0dc416e49fb800227de10e821b039e074c4f8837113ed27ce1b889f293f3087410d89f7872e27ce14182dc93e3) (ReplayFast.packedGroup 6 0x110a02ec2d718fa0eec2da80b71436017460f834b0176185431f80bd0a7a316205ec1b9036a258c4638a6b14ce0dbc2b184a704fe12043578150817731f450d805d183e0d2c1dd85b5016e16b40dc81b3036a0ecc0db815b18e202fc38089a918f221ac4b18911118e29ac2e985c906de158c2538651107a20fc4c7857f077a299c4e580bb017a278c3038222939716ec1e083bb0b6a03ec07c82d909a6285a02ecc7d077616d405b8a1b0b5a06cc0da83b300ba056c63880bf14be1c044d48c7910d61ea62e9904a80bb31f455683bb0b6a02dc50d85bb0b5a0f040dc81b3035206d41d981b70c7e183430587a90ca6196406e81a518ca02fc29d8a5f14ce29a44d189631222231c02e8a6a8f5317441e083bb0b7e16d47f890610016110c159824305bd0b5e16b8a1b0ccb01d462c42d7878216ec3d481a5077617342e5866505ae0b642d683b30cae1b9c0eb85bb0b7e3fc42e8863f079e0f342fd85f9041e10c216bc5ad07820eec1e283b317960f3416b86570dce3fc40eb4665943606cc0da89cb14de057c0b289250cca24d2537c1b3036a25dc332899702ae254a4bbc1b3036a25da4e5ca1b139629a43328a18939706cc0da88eb0cca26440ac894c909b0f3c2ef85c88f53272c385864f143606cc0da85bf14de31c42e985c9079e1ea462c884d188d29be2e589cb0e16193c50d81b3036a16fc31485d30b9230bc1e78c2b0f5230a4426c44d109929b60d981b70002000c0974a6589c2199a531c5e10b91289e2e89060855f0f041dd82af043a08d416f4a1b8d1e2bbc0378baa937b03743aac63f21b517662ec85128c6b17345cb43eb8ca63fc21d6c7010d31064e16784d2832310c4051418f841e073a0c6c6bd0bf1062e35e85fa828318d41fa40b18316120413f8091075a05b40b880b321ca02c40c48140831709fc0c5405d84fe1474196836f00ba062e0c98191031a0eb405990e5137901761b78563090209fc28e832d01220fac0c7818b17e202c40b4805c844f21ac0d989a3036a0e4c1c580bf0eaa289a0a2c32904f600d41d681450166089a3aac5bb0b5a0ecc3508a1b0ea9269e32d84ae844f05a406f4145806a09ec113814492cf16b41d9873d14351b3e0d981b502ca057c367893691d706cc0da89a702b2259a40ac1b3036a205246ec1b3036a06dc46e815911d526f60588169028125de4bb8157137926fe0ab8563137d23ce0d981b5036e23cc0ab88e294bf06cc0da86d10d9a1fd24d4c1b3036a1b2c40ac8151351088e0d981b50446201a52ec00b0b91296e197831a94b3138438c4a538412175c528c1ef00ca17fc1998134949f0d3c10e4a47835e06ac2718110948b0ce42958152947b09640f64a1b81ba21fc0eb4a01825227ae2c881a285170a2c07749d7899613341e549d384c2087a4e6c2a9090a42b24e5c64f0dcd264e32486f50dc926361e8812a8f9b10843e649858ad20f0c2458a009303097412882dc887b005c21e496d85660cbc15a495d872a074c4c281d092af13048464949896a126a1e1c3cd0785251e0078fdc927b14dc497c49b209e1b5a314c5d320c1061632486f50dca1b842e483a50c52061235dc02901890d361c2834d0d76065a06cc5b50b5a036424b85469253175420f85fc9233080c0f74917846a087248ac2470705244e0dc81b312d10aae15585c892072bfc0368ba68ff30f040d983b3036e00b409687f9025d23d6272901291df136c09748ed825a04c40168506821b06cc0db88ef021a26ba3dac8ed00d61ed2476cae500da2c7246fc0250189231627084e3172122f627182e50b71228e27182e52025221e20681f30bfd1ed60388aee897706e40d9903c88672e9c2088abc81b303640dc81b50b6a12ec59a806b16060e345e985cf086630aa25dc0d900de01cc57281b9036a0e3459085bb0b5a16fc2da85cf0f6a10ce21f898c81b306e40d981b50866036413080c30002025445e81b90366030c00084ba81b310cc2d681b9036606d42df80d908ce03140008095117a228a06cc4330052255406c806f00ea1f5657781b9036a0e3404a8017117110d620880a2886706e40d98887018a030c2d685bf12aa098423380d900ea22f45d786ef037201d40d98955018a111421a853108661f547e688c5173523262e78bee918b06e40d980c3048e06d40ef81db118a000c07a8093125e0b945b748c5837206d41c681b3018a16b42df80c304c2119c1e785b5001a003c34788c905ca2314465c35b0a95232655c81f516e1231656281f5178d22f603a806f15dd036662880d911472c0c44dc06d1755036637781b9036e226c00780d8913716b42da889b0a951bbe0d981b701e61bba44dcb83037206d41c68bd317ee0f041e283b3036e2b4410a81f50d1e0d6c1898c1505ca2d7409d88f4910f10d42988001004e00740148025110e087410f826111362eac036823b1605226e1e081b9036a0f14037807516de2bbc5cd8abd174e2ecc1c6844d042a2e5c21981f512321f52443c3c1037206cc0da83c5097601bc03a8b6f15de2e6c55e8ba701260e3410b8215172e03240fa844512321f5421944bb837206d45d5806d20e22c0a179c6bd0d01047e2ec86510b9103fe2e78bd8814706e40d981b5036e0004001895d01fe0054051889b110e228c25d80fb11920bcc08f88cd02b222e60f08ba285e7))) (q (q (ReplayFast.packedGroup 6 0x6e40d98157114e06d402e899310aa02cc05f8387017a054439186030c0a26b43ff808104ee0f2420b8224817b1c8c13f848101a102ee042808302861c8c02e89930cb6286c0dc81b3035206d40db884f12c6227447189310a3a0cb405980bf0b0602ec1b0836506be25144bc89530c1219f44b789710ef60f9a05dc0bd036606d40418931143601744c9884f016602fc2c18963070a02140a181b711c60cb428e81b9113a1c8c32d81a901be09dc13f80bb128a05440a28607095225bc398847b0abe0f9206fc72303522ee205ec1b3036a286c02e89930106213c05980bf12c624c41c28085028606dc471832d0a3a1c8c32d81a9068e297c5dc80bb836a06e444e8963143609dc13f89450c0a0542059c5ad076602ea041c05d1326286c2d681b3036a0ecc041815f02ca212405986d1017e02ee0ad85d901b902ce50d808302be06cc0db81b502ca23540428935065a147439181b9112201744c9865b0b5a06a41d980b3125611ec2aa84af104620944c787f7077a15ec49980bf0c7e056a059c1b3036e06d446a8935065a147432d84af036a06e40d98891103a208c398898f017a24dc30183bd1265020e042805d0cb6286c0dc81b511ba23ac28e832d0106226405980bb12be12bc40e88230e62263c1de89650c06205405ec557094902ee0d981b5124e15f40dc889911ba0cb428e8723035211ec2aa90c6816706cc0da8083124e15f40dc88991436237404288eb065a1474391805d0cb606a429980b312be11ec86340b3943614cc0d981b50106249c2be81b91132237404288eb0a3a1c8c02e865b035202cc40e88250e621fdc24089650c06181c40a8943094d02ce50d88dd010a23ac196851d134e0172041ca1b11ba0214475832d0a3a1c8c0dc81b3035205642ac88a101662054041853d0a6a02ec4cf86030306269205dc47b01020f942028436810706cc0dc88a100ba264c32d8a1b036a12bc411898f077a269430186050132267c3ff8083162502ce50d88dd010a23ac196851d00ba196c273408580ba264c50d81b3036a021405988dd0176056442880bd017e037c4d480fd134203ec5b640fd836619ec4c880f916d9037e0d98a1b132602cc05d815911ba19dc4d080fb01bd02ee50d80b311ba264c32d81b3036a212c05e80bf017619dc33c8961129a03f406fcb6d0a7a2d7205dc1b3036a249c1c9857d0372226446e81b7102a26a42ab84a5106a20f4420898f095a12ac3448615077a25942f985f1038a24ea059c9930cb6286c0dc81b3036a06dc0af81651122212446a80bd017e1b442bd8387016624dc1b284a9106a20f4420898f095a12ac3448615077a24cc2f985f1038a2482059c1b3036e06d446a86770cf224b449280fd16d9021602e8993143616b40dc81b3036a0ecc05988f301be054439280bb01ba02fc1c38085113a09fc1de816f101e201439881fb06ca0d7c0b88978810b1c9450d88f30cb606e40d981a902ae0d8c453827f077a203c40280850e620c944cb8679028a26fc25341fb8cb606a40da84a9010a25e419281718cf2254a0b7c1b3036a286c4c9884f017a02fc498838511e6196c0d4834714be0d2c33b867912e2254c19280fd212a2fa416140df816601744c986bd01bd05460d981b512ea055c4dd40df836606d450d85ad0766037405f88f3037206dc31f85f30be2019c06f8151006a00ec46640df836606d449f8157130502ce02e8993143606cc0da886b017a02fc0598a670d7a07ea059c1b3134606d450d805d132621ac05e80bf0b061c7c11381b9118e06dc4888963035209fc24083bd101a203c059816f13aa17dc52a80370a36037c0b887f682df00d419480df02de02120fdc1b9118e06dc488863f0be617c44ea81c580ce00d40a8cae315c21c0456c40bd8b5a0ecc06e869f0a2502ee35e805d87820eec2da83c507660b5c05b805d0b9a02ec0a2865d0cd6050c05e8be702a20b7c50c4151878216ec0d28a1b036606d452f834b017e2f1c350869b055d050e50d897714d102f602e83bb0b6a0b5c05b80bb028a19a433587210b9a286c0dc81b3035206d40db8143017e02f44b18911118e089c50c836f038a27542fb820f02a2295401b8ae2838b09ec01a832907921cbc0fe41518372231c0da8963028a17dc2f981c514aa299c0fd847f00fe08a205ec1b3036a286c16b80bb00ba0eec2da80b7028a19a40a180bf14be02f20a1c3c10b7606942e985b50d36172483083d1099e21ca05ec3c10b76069434483bb0b6a0b5c05b80bb028a1c8402e85cb143616b40d981b5076630e405e801902b6050c05f4145943606cc0da87f482870e1c50d88f3037206cc0d4836502a2055c4df8143114e20d441e8841131e12b41de85990b3626ec0a285f31305054650d81b9036606d444e89310b0612b442288470e62263c25183bd0abe25d440385f30c0e073a05dc05d0b9a0eec2da82d7016e286c2dd85ad078206cc0da83c5076602ec367815f02ca2f9c49b83650aae19742518935106a06944208689017a056c05f857b070e12b205dc05d0b9617341dd85b505ae02dc50d85bb07820f141d988150cba23ac0d280bb17ce30e400c81510be617c40e786070f7105461dd85b5016e406a05ec63f203502ee2e98a1b0b5a06cc0da83b30a7a26a405f815b0d3618fc306860b17a616fc2da824320c2) (ReplayFast.packedGroup 6 0x25bc77549879d9a26160398d829307001c0018dcb192e08046e649778b9e25da4bdc2bb096a11ea4bbc5df001625dc2e486470b9631944b78f2892ef177c00585c90c9e191c4bb897b130612d423d82b7057e01b403a8d5d146e3c824c1c07516ba25bc6f3497b80ea25e62e58fc492ef25dc7408bab12dd25de03785cb1a2a2edc0758e8692eb172c766496f800608d44fb4965852a03da48bc345122d258e2e58e4e88ff0ecc2da83bb06ba11fa4b0c23503a5257e0398d6e92b714e47ae4957857e11ea4a9c6e90c1925360059072928b163c0ad48a985d222a24a1c6f101521de249fc2e505d23d7a49dc6bd11d61a042b884d0926f109436185f890832104353493598ba03ac6af493397ee03ac6964931a03e1fc2496ce2f01e23aaa495cea701e238aa493c06f1a0d249627286050f2d248e1ae805c8403256c100492184b60f22488c64711d523ce71880f11d5923ae35e868291c73a8c0788e268f1707743c582988faf002c39e47cb800e0a7480987a109b61f5c3e590ac91bb1af43534135841e109c09a86948543001c001820303de0a840e847c7801641ba2d9c20914a104d609a85fe8403279c3e382010b6607bc0e88281073a28e416e48d58ede080c0e88a11039d233617681dc918f1b7c461c39b03ad211607582330cf10b2e00382a592aa09641e4406980d2211210cc003046627bc0e982a50596260410c48a99c5e0b9474d48a781e23892452c2bf1e2d22866e780f11b8d227673d80f11c3918b672980f51cd104961d2862d138501a6003846304c201a409280ca91330dc416c48918466213c507455d8e5a15743474879857e0a62230c46108b60f2a439c06d19c52146070809480b7118c1338613018e016c13a484f843615761a2855c9097407c40b484985ca1fc2423c2e5201d2116003846313a601a413080cb073227aa420c6ad0742270a41ac2e907591e8e41a80f50f4520fe6fe80f51c0d20f670080f51c2120d672880f31ed1209e74f80f11c45209672e80f11ecd1fde3fb80f301ea3882345c007000634dc662868b1b4d205676480f51d45203e74180f31c39203675980f31c45201e376829c900b138c2b247ff9cda03cc7dd47fd84c21cb2251c73908f2128a3fbce2901e23a923fac59503451fce20680648dcf1c2c37347998db62934514437f8eae1e620bfc17f06ea0dfc10e47f18f121e8425147e5896e28a23d6c4e905d223423d1c0f11cbd1e560f987ac8ddb1bb43cd477b81c2024a3b4c2fd03e10cb6279832c8ec304e408140b384b202ca3a9c41107e105863ef90130eba058408a475185d2435a398c2090f451cae23c883282e30384003800302e11ca61ad821c82e30ef40b880628e4b16942d884668e470c1c343472189c60fd2377c4e3206228a236dc4e307e51b3e12d81f08d5f147c26846a18b4a16bc284469f8126025c2bb90a68d37161c3dd46178126185c04d4695800e000c21380648cf306d40dc80928cef1d5c0814669840a0b7232ec2db05be0d6c19781fa8c0b404424c4603873a00c22f8c3a50d51166e1ca82dc8b3310441f9457f8b4a169c26c457d8b6216dc26c457b8e161b7a2b1c02103dd157e199814e8ab30e040f1856709b1155e2758425045115561d2815a8a9f1d1c06a8826848b096c4da423f848a08fc16e454d8dfe1aa2299c0f50a6514d61a2868e8a670c1c15844f18412019226bc0f5056113563808694899f00b421284f10551010e09c8042897f0d6c0b944ad867a12544f9832c8957008c21382a889531414253c02d0551129626b85af09a9128e14e81df010f0d140434495846e2662240c34b0a76404a23fc54900b911ee1a5853b204110de11682530435060e3928182885700a44f644178baa1d82204c3cd1309057e2e8815e8287120c0a140fd8c9603f2202c25712f50f9e14588a8879326243db43bd801e1ff20c6c5d30319062e2e9818a870f009c51e436f8cb21ca21b5c42b12ad0a9e00182a686d308d44fd436581e61fca1b1c98713c90d862e98794868f03c43f8433d8c9e415a196c64f11850c9612d89b285af176c3a940b3805602ca058c0f101610b0e1cf8a00855f00b4377427f8bc6272213bc5d5114908a62f187e4844f256c5114225892a21e2111c0f5124504d61a0813483f719643b441c580561caa0b9c6590ea105c619e814e82df0f3c834415f8c7e17ea0a8c2d3039905161b882de828712141c440fd89920e0406fc0032119034622a824d06d103261a78980817f03c415840bd8a9e16942a640bb89d20fca05ac1e70f0902ce2f0831103e102c63298309056102161bb86db016d020e1df83b91481020613080c880bb286c0dc81b3035206d40db805d0cb6264c042808302861c8c05d808110d6268c48888c70166147405f858301620dac1b3817302d60dbc4f18a1914d619f43048a6114ae0f641f38409097d02c604181b30102268c0da8a1b00ba264c43580b3017e0e4c0428143036e2444196851d0372231c391865b035202c44f18277177102c604180810352286c0d989a30372231c05d81b7122202140a18723065a06d402e899310d602cc05f83930a3a02c453385830cb61814303814514ae158c253847b0169020605d80850106050c02e865b143623cc28e832d0102139c0a240819436020c0d48085028602ec1b188f3065a)) (q (ReplayFast.packedGroup 6 0x2c39e8007000629842f085b294c3300c4b78ef0827b172c2e78943096a0a9c4d3813d020e002c5418a610e7a139424c87df21a620d453387ab14e23c5209ec5cb0b9e250c25a87d7054e269c09e8a6180162984541c8011e2d26665298cba8b6716cc10089988b6716cc65c48d59e9e3c5c62388d494e729cc6fd49438fae0a9c2e78942950314dc22689388f170b943c54a738f5637ba537d03f203e1b6c1eb8a28928726b46e5447588ea1ce44a147d7854e1f5c2e78a87096a2a0c2e58a6f151224c45408071135a29cc6cd4a89935a002c799873d1e6924c627082e712621262543c9ad1be12a0e4d68f0295031f5c15389ad1de91f5e2e787d7054e26b4528c0751df51f5e5408a83069614ec4a487e1105e1b641538a6f00e21f7c7ed8a8914e21f5c27087010b3201d452847d78b9e1f5a541ca810b9e2a2453782a7069614ec5388a83150e2a36270847c951720bc36b86e914f52a262e78a89131301d44c44a898b9e29bc29d834b204e2a043ebc2a700ea1f5a179c64705e51f5e3eb89ad1e452a1e005873d135a37ba542c49713f52a0e4d68dea9503173c15385cb00ea200479040eb81d633da53fc497054e27ea53ec5d711a929ee32386bd0cfd29e669a80eb1df129c6003824504b6177410f8a7103e11eae2eb87aa94e7175c5394a638c8e298a539c259136a29ca53bc687070e25ac3154a75934e173c25248f585d223d2539c0570d0e29c61ca835c94df0a9c4d389ad0b9e29ae03a8f1094c31cf452a49ad92de08d44d642a7854e173c53084b5142328446e54a618b9e0a9c53089a714d2138c00380030f3228a43ef90d314d625bc20681b7037201842194a6b8b9e29842e5800b1d163a1c326873d0b923fc474485d71d0a0eb41768e7894d32e9c4b78e7e94c303c414a8b6f12de2272153c2a70b9e01d4038806d1ada33c45ae82191bcd12965ac896f1bc90a9e25284b50b96173c0058a6109c61bbc51480750fbe01c4036875d1f9a434c1538a690b92174c49a8f2294d311140058007054e17247f885d713120bb43bc86f10d32061c123861d0e5a032c67342a78b8619341538f2094c303c403a8b8312de38ea252c9a70b9e129452a86530ba62972252c9a707a6173c25a8a6114ae25243ef90d3092e02f4078868909ca143454884a50c9a29742e885d714ce0bb403a86991f621c047d54a6797e625bc7744a5598962952530c0f116fe25bc71c4a5f841e1f6252bc53b0a723ec252ac96f1e3129466688dbd149b175c1048386948314ec7d84a3d89c20142511c0751f5d269e24b85d51446002c4d385c90c9a173c2e58f2100ea3a1a511c9a7054f002c11a82a70b9128465a5896e934f27ec4d349f780e6362a4d3c069134e279c4f5c0750b9e3bea4d3c0690b9e279c44e497782aa0402427c78307591a562c780d28ceb292424c44a18dfe1d52034c29513f601a208dc84f043901a62ea85cf12ee046c34a8295001612840348675101e3c9c78e85cb1e5241bc796834b0e0214f44fa872b0db101a608d829500d219d4407874780e2364a34ac11b0e8e178c2e786948e8f173c14a8747020e046c4bb86950f56269c0398f1c8e8f173c08d86950e8e203c03889a68e8f046c34a85e313d51a565fd896f1dd912867958c6912dd048e15b81f31ff5046e2e785d50235041614a80f7096a0f4c32d82bf10f2129416d87a1142611ac80f8123020a25240ac899487b30d144fa411b87b212d408d89f712ee0ae42e584a10d2a01d450844a18b96002c743906f1d163a041738537126225221c2cd7500e63a0215cce89035701d4791413d85ca139424c87df0fce1d747e690d308f21de408986f103ba1a643c7879703560e1409e80a904e21c7c3a382b909410f662e783d88f9713943e5481b874e075a3e5c471203e1de40b1849c87b3175408d89f712ee37bc6f382e71b96002c29c85cb1bda41bc6f8834b13ea1f2c3d083d91035046e2e7811b13ee283c73c4a0b8016061410f49fb820e03da165c2e909ca120208dc5e313ee25dc00389fb096a173c505811b05960d2c29d849f0fc21f9c4178479053a0b8436786871446186c0388d949447173c0388d988597173c16583c980e2366a08dc5e30b9e27dc00182cb1aea25945cb83c9049e095c0e2811b05ba08e410e83750c2e01ac6824a0b8bc6173c4fb82950016172432480f71356172c5ef83c9038a093c5054a1b8b9e28662e58e8693f7173c4fb89fb00ea379a50bc2e909ca4342508cf250f8e3c8208dc209023612aa507c0751dd528062e78e7893f7173c6e549f78baa27aa463c6f5118e264a4f9c6f50d0927b64b7823507660f14135821a93d70a544f3c00b12de08d440083b307760874837835c93c72da44b749d585ce403a4e4c34b1391272e80a81d0939314ec23e49c398ba25ba4dfc537075a212c24e49bb8276044a33ac3d30016000c4b782350cea200234ac34b093e40444fa46758b9216d42df81d30cf2110c33a8610826b04d4255820f0237046c34a47ab800e000c3d549b38406073a4d6c3b307760d7410e493b8c8e24ea4d4c5cb0a263ca24d3c2cb1b2520060018800934b000c1018a0693471cf479049a18b963c82220c23b0881267e2e58d96900325bc11a83bb078220024cccadd11a9265e03a80711b7526462e78f1c931f173c776498997ee) (q (ReplayFast.packedGroup 6 0x142a152c02f0549158e2eb82090ac507f601385d703f915361e7806d00ea01c46af8f231b8200547f143d589620f5209ec2e90f961e243d081df010e1e5a082c13d09620d2c0824517841e00440e8449f800a002453e42718ba641cc002806d04e10c9e1c3825904c625fa09ec6bd0c8e0d2c29d85d3093e11ec3f087e7056e20bc23c82f3053a1ba4170854d0da9041632388eb14f60adc374829b0e561b5a075c00b134e04f40758105064e22844718517096a172c2d9892d09c212643ef8fdb1f9624ac43f85d1205e3aa2345c6f50c21145e4538ea0864f04f419382950a2d0c9e09e810500160c9c2e785d720de2862259c63f0bf10c9e193810514010c9e2598327027a12d4082800b0b9e045c4988e88896704144d385cf1cfd0c9e09e8105134e002c6e985cf064e373451685d71bba260c83784e10b32376c3e284b30e0d1a167b980f11cc917a603a8e64820b04f42f4851d020a17a403a8c1512dd17a62f480f101d6173c302c0751c75153e37a854e8bd304144f5454f8476184228bc003046a145c4f385e9039d147611a8728858b17347334271908a3542082c271020a0a5424b80f7027a002c00380030a3909c6005813d022e0b1408281bb04e212d4001854f094226222a7c0751385147653e82030bae07141dd81d120de0b6228bc801097708d4257c6f50c190b1609e8105037609c425a89a70006211416284af08d6258415b900115fe25ba257c1bb14ce128e17387f0858b002c08b8a54820b09c425a813d00160b142e785cb020a28b425184e109321f7c7ed80710b3201d41ef41058b9e041450744a393723cc21efcd91149a32d2162c105027a269c00580070006173c2e586851dd1041609e8271096a002c082893100ea173c08b8f22820b04f413889a70016173c08b81050f42407c4a485391e21041609e8271134e125c78c82e713ea04141a28a0b1e2d09c61938a7504e20b1425183df094b113431143df852a04f41ef8800894737d4003800316ba29f2162c3270589103e2eb87c687bf002c837887f0bae37da193c27105ce29d449884a30f920f5c3b942c58b9e04f40058de10b9626e46f642978f8a1f243cf87390f1e0a5c4fa42718b9e04f4005811713c637ba0fec95504b2015c1c3821b06b2081c14441858c9227ca075c1fd01d612d451487df1f9a09c4083813d0016125c2e785cb01ee1ca408b84bb046a0612075c0eb0b9e2842138c29503fa138c07585cb04e212d437787991452103420784110fbe1f9c80f85cf0eba434c23c83df05d21a6434b8299022a0c9c055854f095d09c60fe84e30b96147414a810704e2173c5378a730f42205c17487970d2e0a64193835f058a2fa440e84af0a32145c3cc427183fa0b9453787f084673d447a784e505d2249432486f509320d143ef86e121a61c6a0fec5cf134e29a4075c1fd00da01c409e85cf0b9629bc3c4851d046601d408384a5150a181407584b50f321034208893304e224d2075c00b027a195c2e485cb000603ac16787810bda1bd43404605827a0616005835b20b2091c0c28a610de23cc228ec5b302790d0e10983428977002c2eb85c920de195c3d58efe81d72d9407544a5801628b42eb85c920de195c0388a771b510ca627182e902c2059c0b186ed0f2d05862718161093909c617686f103ba091c0f990590d1507f64d385cf03fa12d42524233820e125c4b241fd934e04f42e785cb0016001c0018685134e04f42e785cb0b66181425d84e509321f7c3ae8fcd21a6299c17686f103ba01b40898697065209c428e84af10461cbc0fe813b046512ee09e85cf0b6612ea302c00b000e000c302868583aa175c83788d48c0b29542728499203e212453345b38016045a25dc9a714a90f56342867f056e1acc14c90d50d2d08ce6f283d50e5208cc67743d5982229e209ec7d7027a2efc00380030b9e3a2c1ea8a7d1d390f5609e8a7f0fae173c74589a71d8e377c25a88f30006172c1ea84a189c211d424c87df0fce3f3423c82970f1d0f560058ee30e7a3b92153c697081a1acc2ff413d8fae0a9c09e83d50b9e26b444e41af840628920d6c1ad035d0a5e15b8297139506be0d7810088eb138430289f487ab0f542e585cf128612d43eb82a7001626b474384a10e7a11d47448a71126239e2250c5cb0b9e002c0038e870e7a3a242708931093239e43ef85d71fb6434c2cc83ad0e62327a23ac9ad1d090f563eb89a70b9e29a21a4c51f0d59098e186826303e104f61a48943096a173c09e81070fae0a9c00584750b961bbc3cc83d5088a1034208873d09761eac25044bb800e000c6598a531cf111d61a48943096a28a43ef8fdb1f9a1d743f384e30b9e04f4153800b07e61bbc2068411088a172c1ea873d08ea0754250c003046a128441d81d2894325bc4f684bb158911d60038f0108ea1de437887ed1b150f564008efe8693173c09e8107128612d415389a71df20d247bc84e509321f7c3d58fcd21a63ce417686f1075a1a6412384a11ee90d264d3800b0b961cf47bb413d928612d43eb82a70b9e172c09e84e3145229bc37787990fbe1f743d0881708e610341ea840f08221d74523834907bf041c42485b313322a0a1a4c2e9124a1a6414c8113022a0d2438f87030da21b3407c80ab032e0f7c3e94999800e000c3d5899895073bcc603896e8b67) (ReplayFast.packedGroup 6 0x22560da80d912e1185e2da85bb09a612d46198127883e0f0a07fc29507760f0416c85b50b76134c0dc81b5036e03fc25a84b71866311c2ce8add024e236444a8037083e253a093c5ad036616d40db80fb11ce05642a3890481ff06cc0da8951132a05640ab9020819f0a541e081b9036606d41dd83c5036e30fc48380ff05c224d40018069175e11fc5af8c2d02de167463282d915aa0afc4b48b39019e2c145008616819f06e40da80cf02d2225207fc02d024e30b448381b90366266407f8969167103fe07f83c107760f141d9801513d9266661680691331049e5af81b9120e00b41e081b307760f141d98127078e1e4c4b4806b1671252e2e68bd8824f241c2f18295024e2406047847f8b5a11fa093c02d052a16ec1e083bb0b6a319426982d9057e240409386b8920306d40db8900920f0a542dd83c1036a0eec2da83b3036e1fe45fd800300d22ebc5af8c2d14ce31a418a82e7083e241c63284d305b20afc480ca13120203ec4a5490797f60b9c0db81b90b3a2b541e7908d0962241c0f981dd0baa1e1c3cf829d069641bc6364907920e296c14c879b0f423f3423581dd0076040a533c2950ff201a46168a61883e12a252dc2b7057607445ec4061837206dc02f806103e610340534a57803e04ba52acae109fa2b52526c5ad0b6a28be2a3805c935f06cc0db8a4c88d3138c2748c68814b16b42df8469036611440528a2f021226ba48cc02f123107ae10185d703d524662f1891894a70b941768c22949b0c240964451949a30ec2288c42949b113c22a8c54914316b42da83b311420172523c2e518451f3e12387ce914322842a3499b803e018235dc1b90366118c35d410d836604344cd4a41885a1d0a228c44d08a22cc251cc1a50965288e01585bb0b5a06cc0db83cf00160f4449a812f0622141a500c1b9036625a411d87b491bf06e40d988de93e70f4c3e8c5bf0b6a1f422bdc64f0af527b6035879284cf16b40dc81b30b7e009c06180c504ce119a4f1c531068a01724e8c02d13a11db6326876c93bf14ac0a641ff83fe0b1c4ef81d083cb170c0f282b0931715cc4c5414f93c6053a05cc0b900cd27ae2c4836e93cf0ce426b49e38a4a14ac1c049df8002000c0f785c30561272e14780ee8ae3147c2b883ca83430e7c09981a09387007c09649b9890615d622185750c1914fe2038ebd14823ea2203c4071f6614f475f44078a7214dc76343e587ca101c29f49b18ba617fa4d6c63f0ba217f24d3c48d0885207632682cf103926661e7800c9313139424c49838bc600824b2c4c71001166e197859a8c070cbc394860320b1258637a89930dc216242b3854692af12dc4ab469d862200ac0f74201879e12ac100869d0b91256e32682b2864f097c1934949929225564aa85390a763e624aacf9f0a7a3e424a4cebb1d6614dc7584943926e3a2c74185371d0124de83b853d0a763c7212bc35504ae087a49ac02b025924ce00c81d0925724ac7b08e950a7a3d52495c92b0a7614dc749492b92b63a72489c65901ea09ba47ac5690a9523ce16781cc91d703d443e84fd061202c451a88d5948a04c2450c1fb14b605ca3fac0c30fea031a26bc65909ad211632982b4860b00ac18281e890770d541ad80dc849f08ac127821a9047001c000864d059e0ac440ec95d0565201e32580070702000439548018c9609ba3ebc2990f363f6c05d47d3873a0a1c16e47ab8276040a3b8c64b09920e02395c72b21191da6099839f06291d0619783350d011cc61b882d48e5f19ec2ff472ba11626c413747238b0e0f2a38dc58d08d91c0e84683890a3e277a211c4230ee217e2376c2e5054308d408d41b185421eaa0c1c1b1030510ae32a842a882f00b420b42018baa1c6a010c021040104d62ea81348543175c15045a38baa24da02dc5db00b513c601084f0881310242d146d58bc21c8a367c5dd0d9d14ce3288532877b00741de459d80261672368c64b0e81133e2ea84ce8957175425544a98bbe12a21b1c91306c50d1e01583468cd30984319462b804e00342e284048a9b0f3c7f1412383a6048c0e744058d0e0e1c02b8167072a18aa194c2e50ab90c9e12982dc82df19240b742cb8dea1b7a0b3c5e1004e09644aa8769064d04162e785cb020a058453780750f4201b419482cb02ce3c8c3818d5e82cf01b40388075080a191c35e86690a9a1b544be840d0f32417425881670da11b566c889ab04c515366b087031e49101636a8f20859734b47758233802a2112082c233020a0b2c03a85cf005e175c0838295054a10141eac0711b210b2e11986ed0b9e0b2c082807514ae3ebc7d8834b11e90b2e03a85d720de3c4461d849e84671bb40828233079e1754837807507aa3d6c1658f5c87ab173c075813d0a9908ce08286ed0b96288c27282e9027a12047a986f50c920f5411941058dda09c4082471b841e109c2ff4271879e1cf2082c6ed0b9e0414535807504e1041603a8a57020a3ec2376c6ed0b96173c38d80750da91c6e03a8f208ddb172c2e780751e423d64376870780da3572202c20303de0c5e2028317147208d40e6470384061f62376c2e5112119a629d810484c7175c1c3802712aa098c10386688dab175c101838700e236fa368cff311d5058e24885210861058627182e502c2059c0b188068d9b175c13b84ab084e08242c685ff0a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed40d981b700fe03c4016812d025e0abc1e788df07fe0aac52640618fa201c40d981b700fe03c403082e1025a009429c85bb0b5a23b400089c315660d1c592813109b60fcc3df8ff909ae0adc0dc81b510120e3433c86a51641018603f834700c21f442b28071164915961f687c680c31cfc03f80f1036606dc03084db025e00943f48b3901b20dba030c061014e07d42b281b9036a1fa43c88b208ff301fc32c8a2716c501863f483ed0a721cfc3fc807f01e20d1c0d981b700c22acc56086dd804a23bc2b2406187a201fc0788347036606dc00f812f09b60184008800f00261b74404c5650f6901860db81b300fe03c400f812f09b60d1c7ee806116491fe603f80f10b7616b40d981b70a0e295c56a47e980e21f4603f873f175e19641e880f1036606dc3e884db026204bc1708025163a1fa43c4903f07e2113c5d547e980fe0d1c5cd900f1fe22eca2b2c07f01e206cc0db85648fa301fc1a38b9b01e206cc0db87d1163a1596012856505c204b23e8c07317551cfe29c83ed00fe03c41a385bb0b5a06e40d981b5036e125c28388ed025e0b84012801f0e7e2e6c55e8bbb09c2029c0fa8b970f230e343da473f836e06cc03f80f10b760fb42d68539092e141c09780250f2201c439f4791836e06cc03f80f10b760fb42d68539092e141c097802511da0b841a383f30f8a1f243f1863b0e721fe432b835b20b2151412381df180d14e603f80f1036606dc34483090ca604c44e182b509b60d6c3e887c50fc614e455e8a5500a22b8a29cc1b300fe23ac07889af004a0f041dd83c507661fa429c87908fd306cc03f88eb036e0c2409884db01e2194c15a835b0fa21f143f187e90f7e3fe44d78025000202c415b87f90f6a06e40da838d0cf22e5c352c2210d491fe6028807116891fa603f834717362fec0288c0a8fa301fc0d98309036e1fa409846e38dc6077a3e7c1b9036a003c04a4217847619e203fc07f182a085c0398b28842f01fc3e78af90b5a06e40d985b512d2035c3e382af0ff2000c33c8547042d1f3e03f806f18291f1e2d681b9036616fc46f80d708cf0984233479396b205a457f476b8022004c36e473f9682138459846dd91922f0a352c1f50385159601281b90366035c3e780c4886b16ec2df83ed086210d21f7c075187509be0368afe83b306e40db899a81ff0764564407f81b203fc03f80f307a20a540dc81b507760f141d9805d06ba195439f84fd0aca1a9413785c90ba209ac10d87d107dd1a9603f86658caa17b61e890668acb01fc0798295078206e40d983b3036e00944b4876a87df02543da40ff80fe03cc0d981b701fe04b401283e387c601cc0388baa87c72c7403a8b3481ff03fc03f829507820ecc18a82798ca218a2137c07f01e60a541e081b3076606dc0008a6d025a13f418a40ff80fe0abc07983d10056003400b80fe84cf0f8c13740ff84ce1ed203fc07f078206e40da83bb078a0ecc07f8baf071a01b43c940ff80fe09e44a58c6480ff03fc03f8009052a0fba07fc07f052a03fc00583ef8ba641cc23f40ff87de03fc5a5807516b90fbe13c83258cca2eda067c64f0c5101fe13c807f07da0a542dd85ad036616d40db8507019e29b4098802b05c223642698325088a159407586a518f230cc270908d081a0fbc3e2879f0fc60a744f185ec8d4b15942da85ad0d4a0a741a28a2e8d4b0fb42d681b9036616fc3d0901f12d211bc12d876f0d4915960dc81b3175e25a429c4325852a01fc1f681b3019e00ac0dc80c5064a2ebc29cc07116710c9614a807f07da06dc0d985bb0b5a141c09888d901d6033c2eb802b037203142da827909a611fc1708a2314da151c2e4805d0dba0d14192829d0f361e847ed901f0bda2024846840d0aca1f1c5dd853918b91f1e1f6882914b2114458b456598f22edc62c84e10ac91a962e68b4d14b22f8a2f6c49d0936138463c84b716d1103e0fa81da84f30a5423f807f07da16ec2d681b3036e09e420788d911d9085e10b805c881f06cc0db829508fe09e4207812d025e1a9432485ad0b6a151c165440f8ba611fc004906e84f301fc1f68295081e033c2e987c6819f16ec2d683c103660ecc0db8507062a04c203fc29500fe09e4005847f11ce033c2ef85050d7a259c84240cf91ce033c13c807f052a0f040d983b3036e22ec18a813109b60a542f685d5120117b607588bb052a11fc32480030b7616d42688c3717462fbc48282b7112a1a0c0e885ed0f8d24163c787a1203e159461548bb852a002c2f188ba91cf0a5413c80cf01d601fc1e081b3076606dc614890111ce04c42e985d70629239e2dd85ad0ba6141a46cc5bb0b5a0f040d983b3036e141c18a802b025d09e646c8c3b11ce0b8413c48e7836606dc473812c84f3236461d80cf036606dc13c84db025e239e0128073166109e661d85ad0b6a2e9c2a3853904f2017246cc07f052a1fe42f183cf052a22ee837847e912b2d5415d8bc890132e8c29c8c2a80ff16ec2da84d300fe2d645b28809024e172c5aa480996ca17345a64635868a185e06c805c81ff06cc0db812d101204ba03fc29507760f0416c85b50b76134c06780ff176e0afc25b8635037222ec0da8951071a2bbc03f823513c103fe06781b9036a03fc15d82bf17be311c30b8169071a2c2a30bc2bf05762f7c2da85bb09a6185c44a853918b1) (ReplayFast.packedGroup 6 0x64c2da85bf027e110a0c9cba300ea30aa04ac1b9036a02520c7c011031d02660dc81b5032606a404c81c883b32cd429e8b44839301d458141a98faa064e037889a813308ec04c416d84b6086a0b5c6910ee5055e0308157170504fe007813f0f9d0566002867882af018403a8b6e827f27cc33c40d9881a0f0a03fc64f0d59019e1e785d5205d00e62ea8039055200041e7906f0b7616d4025869309a500e61e785d500c216ec2d680d8806b00d400e807f079e045c1e785d50b7600d425580610b5a0fec2854035837206cc4b48061006a0f3c01486bb018a030c12385d520de04fc01c8b7d0b962e3201cc13f079e175401c906f088a019c08b82e503be1e1c3cf81570c6a1e5a0abcc370b9631e209fc5d5079e01842dd85ad0d72036608b86930a15019e1e785d520de018408b806706b62282033c3c10b7606942ea8c1b183e294c0ef878503ce18842e58639202e303a01ccbf7037206d401c8bc3071a01bc57b4039879e1754837813e806b00e408b80348073002403f403582da03ec0dc81b312d201842dd85ad0a1e00e43c487a1102e036401a806714a62fac1748c06806b03643648067037206cc4b483c10766018418d809f036a00d41a2821f13a6091c0ef8beb180e2ffc2748699053226744ac870506be055c1a6403587820ecc030831b006a0a746114035837206dc2748797117e242c5f5803503b903660dc81b312d201845c88b7501b2077c1239059043e0f645bc40d980c206e40d9896907820ecc18d816b02b2195c1ad80ff00ba0ad45c38531000e23e45b54039837206cc4b483c10766018418d816d207e03640b583f507e611140628007007205640c8c65706b60ad201cc3c1037206cc0da83c5036e222c4058037007223c447d8215071a01ec521416b87820ecc030831b02d603fc0ac84e9148e301a0acc06117222dd41738b7881ff0d6c0fd40d9a07e06e40d9896907820ecc030831b01b206e40db88bf121600dc1f940d9a07e06e40d9896907820ecc030831b0b5a05ac0ac80ff07e2111406280d9085505ae03088c508d22e1a0acc06116de13a45dd40ff836606d40db80ff11b6055447440ff837206cc0da8037112e055444f40fb87de2e9a03fc5ad037206cc2df80c508ce030a030c0fb00fe03c40d981b700c20c2447589af0ca6274409889c3056a2b540128acb09b62af41ad8ab315c614ec5b5844f15a10186030807f00cf0d6c30b406181f60184206807f01e206cc0db806714da04bc0ec8025156603ec030840d03b201c455e406781f6019c012801f157a01c4559406789b603ec030840d00ce2eec57081d9001e01b4587406780ce056407f816b01f605b655e807515a105ae030840d00fe0f041dd83c507660764002800f002217445258af30b9a2c2a07fc07f00ce0564030840d0b760f0407f81d9000a17445258a3881ff03ec0368abc80cf06cc0db807f01e204b417080fb00c2103403387870c760eb457181d9001e05ac5894067836606dc03f80f1025a0b8407f80fb00c210340dc81dd201e077c0f9824700ce07220b5c7870c760eb40368bbe82b303ec030840d17662b640ec800f00da2c2207fc07f068e03ec5608061081a1dac0ec40fb80c201fc1a385ad037206cc0da85b5036e03fc5cd80fb007200ec440888302b2055c44688cb110904fe2e68c0281f701841e2807f068e0f04019816b042a064407f81b907762d440b680370a3603e409f80fb115622b416f867b0cfa196c45884e7116505b6030819100fe0d1c5cd85ad036616d40db88e502b2055c47e88cb11ed05ae03f834701fe2e6c0dc81b5071a01b457b40ff80c216ec0dc85b5036e05ac07f8baf02da07cc01c803b03ea2e5c5a581931746134425a8888832701fc030840d0b7616d44998193078503fe019806100fe0d1c2d681b90b7e0f141d981b70cb20abc5d3843301fe2e8c58e8a27176611bc1358455049a23fc01b88b682db05ac019806100fe03c42dd85ad036606dc0fc8ba708662e8c1e681a902da1ea4476416d80fe2ebc170830903ba2eec3c484e1203e05b20d4c07f03522eba0fcc07f175e03c40d981b7005a04bc09684db05c207743c4901f02da06a6298805d06b62efc29b8baa82db12745d7416b82da05aa0c8c1b9036a06dc449803711ad05b60d981b700fe03c4016812d055e0f3c2d685b50baa40bc2a482ab00b905ae030807f0b5a06e40d981b50b6a06dc10b8191007207e401d81f71102220c0ac8157111a22141ad854911d620ec4478583072605ac5e6838d0f2505ae38f80610352104420a841302d606cc03f88eb16aa2db43fc870116d105ae0b6816b012109be25883c2832301fc1e28347078200cc0c88215037206d41c6826f032201fc0dc81b5078a0d1c1e08033042a0e3407f87b48323064403081b3036a06dc01b88d702aa239210bc03300c201fc1a383c1036a0f140db81bb03ea085406c8191006e235c0ae88fc832303640dc81b51126057445740ff80fe03c40d981b70db9028e0fa804180820772030c06101fe00cc051821700f216ec2df80170321028e03f80f1079e00b40068017037206d41c688b9036e06cc03f80f1005a04bc03c83cf001a028c1fb88df002e06e40da838d07fe01c459643ff8b9e01c459040ff837206d4030838d042e003c00b80fe80c30ffc030890287ff)) (q (ReplayFast.packedGroup 6 0x7d464844678a42119a381c5a90b6e1422165c64905951bbe22a86ee8de7132440044f18ba213c2373c6ad0d520e6c4a244f589ea1b76262815c8107020c1a346bb8b861a0a08cc4e502311ade15483f987f209d2355c48d07750436264864b05de043484646a580321a6e01583128d230064189445f804a0f1a22cc45f08b119d627286750ef119f60fa84688cf3138424c466d89b612aa330c011079e16f232fc0f5006918f617380d08c6b0f447f841ff85ea07fa317c5b720f1188632b82a289f3000c00085df09f2078c30cc381215a27342c38567146605720f8c1f114190d1e1b883468c2f161c241815c8abf0efc1d881c88287004c25586fd0d6e09dc28f856f0b1a050c0ae4403883e175427c86510552100c00080070096064c0f14325864a419a1a4c529069114ae2e988dc86ff0a641bf87aa81f70f3421680130dfa03ec3f5414f829e14ac2af89e685470d6c15982a30569180e00c85a1039e0adc0f987ab1382036625880d88bbb071c318879685470cbc10f821d12d600c214fc29f05461d6a0e9c235140e087410d81d313e20a0c28543a7838e13a43e2863b106903b614280ec83470e9c0d145bf8002026a2ddc58708d916d61ae8397043503761d280dc8b5b0aec15f8e868b3b01d40368cf08b3707d42c1c2e708d115c602590171252000419f86b50d7115962ed8549879e17222a3c52102b906de1ca81b68a87002400585950b1a04ba01ac0350ed914f62e285fd0bf20a0c19f81568a7314e442d866110e914e6336865f10bd146e1ae83970e59144600183888a1f1b0c0ae431b862a1ebc18d450182a60574199858d026d102e0ae82af0a02102a0d1c5970345022e247808a8a170dc41cb81568a0b096c10f85dd0d9e0e540da44f18c7e18ba273c45f081512b617684e902250e36264838c8953138431e40c18336030410f89b506b9127e3a8879688ff1644283446f88a2390a234c2bb1ff5119e29184b288b311640ae4461887e422a228c5cf1cc506860d08194886b109c25444338b9e2552215c5cf1291064e2c3856709820abc0ae81930de5025609781370a5602521fbc5d503670ed427d81b307ed105e2c5859106dd09fe172822983be412408a407f8622141403f41f18b2e0e9c0b3836303ad0496259855b0c6501fe2ef827f045200bc0f887ef0bee01fc09286aa88131e6c3ef861882d71384001879b0f423f6c80f816a87ff193c37343fb88520e221fcc58d0712120c1dd43f787021a6c0f143ef8c9613241e04063884e008c03143e388221e621e0c3c107010f6681981da879700142e443c586e2055a01ac03510390f0e01a8822878300d43954327806a0c9a1ddc0350e050ece01a8570872700d43e9438d806a201a1b4c0350c050d1e01a859a864b00d424f4313806a29f216fc03512410b7601a896e843300d410c42af806a1182155c035095908fe01a823e851300d44eb40c9806a032211ec0350479099e01a8368842f00d42884215806a26020fcc0350811078601a895c83b300d44fe41c9806a25fa0dcc03513f106de01a8288836b00d440f4031806a00c20d9c035082d06a601a854282fb00d40be4193806a20b20aec0350795055e01a82dc82331bc482f849882131de43f686f081f7158c278811906661e3207cc3091089022e045828a814b00640e789330f72423430385fd0c02174c294867b0676069204cc12f012b0ccc0a94061806a03cc009842109f609f415485c300c242341b28839090613043914081888a1c8203cc3cd14c501861fc838880bb00a435c403980263f7201ac03901f6055c2d685b5006a152c05285bb00c200e428783b3077601741ae836f068a06e40d9846900f22efc5dd8bab175e14dc026847d088a2ecc04083e280f316b42da80350a9602942dd80610072143c1d983bb00ba0d741b7815708d201c403c80390b5a16d401a854b014a16ec030850f07660eec02e835d06de01c40ab8469078206e40d981b5036e07644b4831b02ba202c4ac407987660eec01a85ad0b6a152c02e835d014a16ec03080390a1e055c1e081b9036606d40db891b136e25cc0848a3f06360a7c4b48a2101f22c5a01ac079006a005c04a4039813201e41dd83b3032601741ae841f0071064e2d685b50a96151c32a815900f1026603c83cd0baa172404c8079003216ec2da864d0cb2134c0254099814a064c0d485ad00c216ec28581b700f206e42ce83c1078a0ecc18d82150baa107c35c80990bfe0004003864d009619ec15841a98b5a01842dd80a50326142c38b8078832701e432c81598baa418209fc6530c5100d601a87b4821f0f3443740a58ba6029403c810b879a412a052c06107820ecc085831300f20f340ab85bb0b5a043c23f803520e6193c82d85df0a1202945928b1d16622ce40b08b28821f09e403c410d8006099a085c079079a16b41dd85b5076628b42a58922814b11442d685bf08da055c0db810d014a043c0858908812b10fc04a40998baa01842dd85ad07820f140d2850b0bfe12ac114821480f3064c2e581a90b6a16fc04c8443037206d41c6819313e605642e481c90132064c4f985b50b7e110c33c813f00f22b4421a85d5187507260c9807503c106a62df85b50132110c347819307760ecc0d4835d0c9a0c920d4c15706b619543248c1f18ca04145db413f8132) (ReplayFast.packedGroup 6 0x4c3e6842107f109ce014840a824b1714092426d92c20612040c08109ad0926124878c829f19640a74249820e22a2122c4370555090e1228504843303cc1fb42018ba2119a0fbc6470a5506de008898280c3008c03041ad8ba608020d3c5d10965065e2c388f482f70d3c11840218022008202dc02700b505de19881b682eb194427c416d8ad2185a07cc0f101f105562eb87c08223165c40d41018c92231a06dc6bd0c8e19fc1be891081ab1ab42c786a8819b0b4c37d82f281431d0c21f82430fb217d430740918bae081c36285fa811b1724338860a8113099c16e800c8103007c0128223034e235203dc007000601de2ea86b6807f3f6c06a83f2807b1f7c7ed84e30eba03ac24b803d030e0454088813b007e01ec03b808919d6020417685d319f10226036806f1ba90206170810707da000c67583f305ca0bb42068ced19f2194c0d186b10e0616441dd407b8fbe1d74271803d030e0454170807b0bae1a1a03dc5d70fbe3f6c07584e3007a1d740c38111027600fc36d840d00f602346b5403f81d61f7c271875d007a061c08a8111010200fc03bc13b1fb637cc17282ed1bfa01dc70240818fbe1d74271803d030e044409d811505c23f6c0758081011a35ac4f28e091f963812040c7df007f138c7ed83f3081a1d0a01ec4e30fbe3f6c044803f0bae024401f8081007a02843a180908143000c1c48033000e01ec06580c5091e1eca03dc003211a12c406d807b00d61bbc67a407b99ba01bc6b6403d8fbe138c3ee87570eba100400380030276044c08882e107c210348468743096204040aa85d703de07cc01e80cd014201ec0628cde81031f7c7ed808081b7001c367825b02da07b439b81b7043d02463ef8fdb010200fc3ef8fdb09c61d7420080910276044c08880db02ea02ac3904175820e03ac24b800b000e000c18985d71b1a17346d98a4b01ed036e1708007018a033401e81f314490246075808d0ac235aa046c0eb00e6381201fc4e30fbe3f6c044803f0fbe3f6c2718fcd006603ac003808d07e6035417282ed07ea05dc22280910efa3dbc2e980cb018a091c0ed81f303ea17f477b87d90449024627187df1fb60fcc06a82ed01d6024403b80eb01b6381203bc0751f9601da06dc0eb00163ac43ea85d314963e52048ceb900ea3e5a046c0eb1e8603ac03a8e8e80ef002c75c83eb1d6900fe3ef8fdb0e42138c3ef875d0802001c2228077012201bc03a8073088e112c0ba81f70276044c088838b032e1dd43bb884320aa4374046840d138200fc13d80da811b04ec3ee8757000e000c8468389096204043d581ad063e0d9c0bd859f011a08640628d76843309b401987e883ef37dc0fb8d6882eb1f7c7ed800700060fcc20680d5211a0b8c17584b102ea37646b381f784c2032a0bac7dd0eae1f7c7e6875d080204ec08087ab035a04441b381970eea210c82a817b0b3e02340fb81db04e600f2048c077088a138c3ee87570fbe1d747ed800301220fcc2068413211a12c406a82eb02ee05d409d8101022216040aa881282ef3f343ae80ab015a044401d81da82eb1f7c7e6800702ea07d40ed8247019635b206acfcd0eba044c01d81dc8123138c6fa87df0eba100409d811302221604055809108ae104c23b803e81230e2c3ee87570fbe3f6c00187db01aa065c0aa810109620c7203bc4450fbe3f6c27187dd0eae1d740018fcb08aa114c22486db081a4234258809100ee37d409d81010222055474940778fbe3f3400381f503b6091c12480cb1ada1f743ab87df0eba100409d8101022200f40aa807b01b601dc3a6409180061f7c7ed86db081a423425884e31f961f743ab875d0c0602440ba813b0202044c08882eb02aa065c03b877482eb379c08384971baa03dc2ce82191ad9024600187df1fb61b6c206908d09621054271806d1baa1f7c3ee87570eba100409d81010f5606b4089807b02ea05dc15b831f05d600f40f981f712662f5404846038fda000c1c487dd0eae1f7c2008033000e03140458df50c063baa3f6c0071b221a446cf47e9891e1d0c07747d58fba1d5c3ef875d027612dc4bb81108fa70a14434826a8fa3121c23647cf80e63c7a3e3c5cd1f591efe2e68f5888bb0314232845c89df13bc0ae47798c86057210bc213042d02763bc8f77013a3be23dacf010b9e3dba3d7cf130b9e3e323c9c5f31e551e4673a82e71ca91e3670f82e71c5d1de63bc82bb057a38323bcc8a51bc91cc6728870f8b9e38d2361c5cd1f8517ce2e78f9c88bb11740ae43a5874a0e5c37045e58b1e230a117c22f02ad123637285890dc10a7e14f875b072a0c52221c39700610f166d680eb1b75073e2d785b70885061632486f5030a19fc19d81cf06f208bc0ab83590dc2087c1d2803086af15a42c2815c839f1a2c37a860d091a192433f81cf14f618fc36188c70ad205720e7c6f50c1a192433f8185067619141e28589039e1b841ab86be839f179400286f50c1a192433f8185067617cc32281cf078a162439886e0878b0b2c4c9870f07891dae2e78e5a8ea338f42e78e5e8bcb1bd430686490cfe1794837473f81fe0da425f472b805a273217ec30d05fa055a35fc2c9059a055a2fcc35902ad0296107842d0149168e17381dc8ae3175420f85f90b461afc29485708d6f107c35b411f87a2047a391ce411c6a0afc6e4471f9b1a))) (q (q (ReplayFast.packedGroup 6 0x25420b84bf0f75058e7408ec902c60164145800303023ac41b5871105e203f436881f70b1205f2145cec91d0201642e78eb10ee21c420b1ce8102c63b3c0c08eb10e2201640b68ebd1d921dc407e8dd501e6103415d8e27040f0ba43eb416382c63a02053c0650156029a0fcc659026e15620f7c01f07a201943de855882c73a8c02c8ec90446173c75884c90e21020602c8ec905c20bb41738e271d462054040822309ae291409940599d92058c02c8651064a081a0b1c20702c63ac400c828b1d9e07bc02c816d1d7a175c10189b30d3624cc4ec8e27056e0cec2fd897d051a10340fc87d71d4507e602c81f90602102a145c20700b23b240b18eb1071a1a420b1c20700b2089c1e9820702da3af476781ef00b2136c65385990f8a18ec34b86b30bae080c2fd816312f9081e740871100b2175c30c41ef83de0b840fc80591d460b8476481af0056389c1748ecf0ca20c920f7ce810e220b840fc8ea303023ac476484c9071a016407d85d7211e07bc103828b1c4e0ba476780db05aa2442145c38d01e613dc2768153025a1a1c1d141f980b23b2426b81fb03f207fc0f5c1eb0886273a0fccec900b20604758865920d506062e78e80815b02b46be405982da3af474984db00b23b340fc8eb103020a2c751851f1d9e10e42e88ecb1baa21e43cd8fdb1f9a434c3a3451f84f23b2221cc0591d9a1734740858102da3af402c8ecd0302136c19d80d10f3621e46ea428b9d2607e475880591d92196407a8dd5051600640f083c1056e12c40c084db02da3af476480a5194e112c71384f70871112e3d5803f0eb1060676481811d4619643148ec903023a8c32c881500b23b3c1768e2709ee0a2c00c83c10873147c21484390f710a2e76685cd1d0107e6749805912e9060617382e51d9e13f471340d19fb63f341f9888703b9029e00e8d7c80b305b475e8ec90c9618642e885d31d963b3c02c8eb109921bf46ea8ca7014e3a0400c81f90e6e0f02053cca71baa07d436f8ca703ea3b241c684db07a21ccc00b8d0f00d635f405381dd0f0e18ec1d6855b1da1029e1c680f50c960b8417684d70a0a07ec71382c909da054c0c0821508ad016630c85d31d9e1744765816d1d7a136c76483d10b9e3a040538ea305ce03446be828b194e004428b820f003a0b4415b82990f3600347ed80590fe60fca145c4110b32112c37140a78c3217442e78e811d96136c0b68ebd1d9203d41e182cf0cbe1db428b801505c20b0c65380d1082235f405386e303e6091c47980c30196122414547478d320fd430e81de8e6f1d3c07987c51c4e1d7c09d84ac8dbf160c7514619931a3b221abc43906ad05e632580f3005a18640bc42758dbe09d20d9c0f50cb206ca388c5cd1d9905b6764816d1d460dfe32c83a882db3b240b68e810e223ac409380190806050c25884c900ee329c6ea8ecd005e00b415f824906fe389a388cec90baa172c4c68ecc82db3b2438884eb02d91c764dd8dd482db17342e78ecd1d6201ec264838d0de6107c384816d05dd1c462e68ec91d9a173c758807b0ee11c362e78eb083c3135c0f0817286473f2c2268322868f174c349864f0dea1af40c6826d05e617fc322834706e20cdc354870d02ad15062a089648e070b9c1728e6e8ddf173c7b645478b0a151a372c5cf1b551b7e27582ae8dbb164c06946cf9d721ade2e78e888d6b173c7b3441b8b9a380a0d0c1a1025d09ee4a4827b0a7d0d9616585930201042627280071fb61d747e683f5088a042213ec02d01e613ec1da827d06ca170c20d858b0dba0e02338c4fb01e600b404c452782a6053419985268cbb0ee41354641802e026a31bc34b0535149e0798a3a826f149c29082228133026409b45238032074a25cc15d0a4614a425c42f18992192c178432b83c60cac325857e8c2f004c3f5460f85ca0dfa2d0c5a113e2226228fc51f0db9095e12b8156898b15ac33f443d898a10f2301c8170b6f11c44dd44d38b6216dc26984828bcb1b942f286de8907106c84682ef0002120a19dc33b0d69120e241871489df13fc277459f883e04322cbcf710e023daa2c8c5d50d250f962a983e48b0f00b438484cf055d160611a85a08ab713240c243fb86d6156c21c83fa8ab719540ae81a909ee078a14fc2db0caa197407f83b706fa0a7a1b2c36509f6170c858452b9376292438c44258baa273421282a88a4b29244dd4505856a0dc415844f985da1bc43c18698884b10940ae4125824a0c9c360821302bd04963aa87110e26156c0928157067e26b2259c35502ad123e77d8e811e3a041471d425184a20974018850b043911de03a807319bd119e17084d688af0d3c41081568897091c3e2871d043d111e227804c88430094065441d879e429220ac237043903be19c8152809f013c24980ee87630cc419b84d681d3123c074428f8a421422114c3b1051d02ae0558229015a2342055c4150f9202ac1fa44158e7202a40ef44138e8e3a0a205c2f502ad10260368d1c810f0b9c0ef808713e90fe60758e7c87ef20d440b90d308e2044e204811287c3107427582a8851f0a3c3fa43bb9aee01d46cf438b8a4a0ef21c4c4b720410d9e15d88108347032c0d18636863f16d410e431d8c821e92175c0cd041a082c0ab428585020a1434f42e3822641240ef42d3843e125410a42ab84061fba13dc02f0bc6) (ReplayFast.packedGroup 6 0x1e6c3598ecb21a61352048c1ff014d014e74080530e2101e63ee87570f55014e029816d00f200d2046c6bd0c8e178401787170232108c1b084ff040a02ac14480da80a73a04388808d1d7a05b401a8ecf002a13840e88ea303c2343c0298ecb0c7e02440f7820503f2055c1328755073623820fcc6fb047218320f7c0350c2601ac6be4053802a05b42708035079a175c8378ed11d02014c17082e91c4e00ac8478247071e115412c8d7c83c3005c21f866680a700542708053002a434414c84b10f36061486983ad1da1074601a85d7024d05be30183ac811b05b47408035005e3754384841f0e2e178c76783cd02de3b440e88ea305760784765863f034e0804046843b08b1078601a802f0e12111438b858d09b600542f1861503c212c424182a508d9078624c90d10fbe0b841b689150f6d07462f18127879a292a08cc02f0e121c5c2c6841f0bc624a42ff84870a1e036614480ad88760bba055c5e105fa055c2f887b6812b082421389ac806b02542918e810e22025401a80a98ba600ee1e68512806b00ec01a80a50129014e15d8dd480773b3c749803b1d460b9c00a8e81006a025437e814309623af42708dd500830aec868403b806a00547678e93012a10b437e814309623af4270867902821f7c7e690d30076389c17688cd02321a5c34c81f30c3a1acc02085fe8077025400983cd00a500d600a8ecf1d26025405580351d4600ec0548ebc8077006414b80d8806b329c01a8ecd1d26005404a80a91d7a138401d80ad1c4e0bb401f87fb0fbe10341378498815b00ec0548ebd012a00646ea801509c23a4c04a83cd096e29640a087df1f9a3f7c05681da807702a475e801509c202540f989331baa0adc25b8a590cc61f7401d86768153025400c8e93002a049c03b8159096200a471381190cea02a46be4035806a3a8c04a80191d2600540e881f30b461e2481f901f01b23af409381590962262471341d1812a3a4c00a8933056e1e3c3cd8fdb01b23af420f81270baa1cba06cc019094203643b94159805a01da01ac0950032329c7498015052a00d43c08dd511c607cc0ac40ab9d26329c76780151d0207d46ea81590b9a3b3436f80ab1c4d056627282ed1376412446640ab8c9a3a4c0fa801501563af427080f10c9a02541e68e931fe23b2c0ac8d7d03a20acc05f82f70301074632682c9012a0f347498ff11d9605646be8181035b094410f418181920d5422b415988aa09341ec40ab82b202567588095015605b46ea8975035a3af400a84b50c8e004400a818f0a2e083c2e986bd05a20de40c585ff051a10340ab87990cc6389c26d830f0d5902ae76780151d263ac404a818102da074475e80111d4602ac25041d1879e004400a80eb0b7906067588975012a005475880eb0e1a3a040088034812b3ac44ba816d012a3ac46538647002a174c35e817d04e23af420883e30cc6389c26d81f70d5a0e8417f80cd819a0bac0ab8645031505f6055801482db060475840959d62329c76780951d463a4c2e78e8102c70b9c150414f89c2104433180ab896a375204aceb112ea173c740801501d61db41708dd5096a025417b8e2709ca14944c44095802a03ac167895b0eda0e5404a80a7847a23ca04ac20b02f6055a040c35b04d90056764801500fb19440be4015802a058c03e82271d2501f6767816d1d7a01f471384e901020ba40b18015015635f400e82e90022145c10782b7040e0a64206879b00ca1d7409c84ac80fb3b241e88163002a00440798059803e003200ac0811d9e058c0b68ebd194e005402c8e9300fa389c17484e91baa26ec3ae82030f361c9c499407d8d4a058a02cc163002a006465380811d9e05b475e82e700b2389c274803f0f361e2c3c484710e3901660408ecf05ce058c00a8019052a016476483d101e61dc47668dd510f21e6c7e6800d0b4600940f98d7d1266276403582d913de343a00aceb1002a3b2403e864b12e901f62f68ec8802b02047678e9305ce329c0b68ebd1d62104400a8e2709d202ec3e2875f0e390056758801512e901062e88eca802b3b2407980811d9e3a4c1738ca702da3af4758841102c601643258381096200540f985a300821e243c387350f3e0f6c14c807d056e28dc68740158102016476480f30c960e0426181e302c63b3c74982e702da0a5405381d10862124424284930b521e943dd8ecb029e000400a80951a1e04440358d7d018e091c803834514610746764805901e6192c1c084c70986078c04082e70bfe18042e88ecb029e000404a858b0ef1053e0408ec901e6058c1e881d1056e0a643cd8fcd001a403c0128d7c814f1b1433d852f03a200043b480948103058c7648ea30102004432f805904460dbc2b3881502da3af4113820f1d260784713814f014a15fc2be84d9014e12e421789b11d9d029e17684e909b210bc05341e1841e004432f80a506de19640fc81ee81033a8c0408ec90cb205f61e8873a81033b24751865907a2419c76481631d4637540b68ebd1d9e329c02c822309623a4c040817d1d9a172c758801903c23b2402c8ea30446058c0be8ecd0b963ac400c836f0ace20541fd87bb0b16099c04a41e183c2389c15b84e9089505f60408ca7102a01640b68ebd1d921dc46ea8eb1082205f471384e90176233c4dd417d82c63b247518815059e0f0c02c836f0446)) (q (ReplayFast.packedGroup 6 0x418202ac64f20c1014e0668053092e02f401b801500aa39f44a4812502a2191c35e8513032206bc0c14191879e3abc0c88eb4824b39f40a88ebb024a388c28983cf00123abc0398939150235e42228eb504c2068a0cbc68f1a19015602980cd006e173c02a41258d7a194c05880f901a20b341648355064e055c2af831c80ab125c05e80151286015473f85cb1d0e1af432381250a26065c0e8c1af039301cc6ba41af93a609844da87550e260d720cbce85032311345b5886d09b62102092c0551cfe172c74386bd024a069c0af840d20ba387405880f9059a0b241aa8327039104963298e8b1d0a03445408e1c80ab15243238a1880a700dc02980551d65014e01b805500a5034607c83090dcd033601b80cd0322034432780150b920ea44a683cb1d5e028c0928e9f1d6a11340a884970c9e1bd41a3826d05e610341a282b707e218c414d4191806e03342e780d0824b26ac004864f07521c2c31f84f10eaa098412f82530c5e14f409290aa824f084c02f40d19cfa00540688e7f024e39ec32789ab00e601bc6ba8d050e5a15741238261042a0b8474286c10d5a1aa426d86ff0645049e07580a281a3193c2a440a3835e0642026c2e101a100de01b8e9b014600540938e95032e3a740e88e91009a111c14b84451aee19a474b41d1883e1d0c49341979cf20f342e6906f1d31049e01b8e7901460f342e6812b1d3104362e68e98806f028c0e880371d12049c00a8197021a092665782fd015d04367558ed71dca14dc1788ec504e6010e0fa82fd1bba11a4170824904de103421480731b0a0434845866709620a2426d849b033a1f7c098840100850bf621f808485e3107c137c7430109065e1468272824f00dc74480a3024e09ca086c017010b01bc68b403783a2028c042810d032e09bc24b80bd002a00dc020804b03e603a40df82f1085a1bf42ff82fb8ce64182178cca105e240443c742d58ce61722074c1f5009703a427081e10096271a074cea10b06374a020cead1d8e0b9c27082d519621bf425880411bbd00de0a1841f05f600dc6508c9705761e3c3d0901f138e136c27284a7193500de29b841f03ea1d0c01b80010d72136c24e804b8fbe01bc7e685a31a1100de20f8143009601dc0ac874b13be00a40bc831901d22304486803714550bee16a8cb085e3329427089c6832f043404281d10146065c137c0150b9a3b8c1378ec3009a111c14b84451b0619a476d426f883e1d0c1374197824e028a086c0850146065c086801505a30b44175c5cd195a2904137410d802a0a3475282e700de157468840fd8992043407e82ef0b0a23d216ac1f51d5a160c6ef42d18b9a0aae0fa8ddb0b063aa212ac59b1bad065e09381f90cb24182055c41f071a13242cf8709032e0bba042c1d10146021474580150a6e09540938e7b015639fc2239027052e35d41a289d31d0909567458255052e02ac73f42559d0a3a2c31f82a91cfe01342238254855324a480b85710e890a5e226804c840b2a0473f4085802a028c74183cd051a1724102843f087a08ec34780850c210a361e6812a84cb1e2437841d183a2028c13283cd20de09ce2e68ee084cb028c0e8801504ca0f34837827304e90a2e4d68419034d09d62e68ec309c207841374273883e1d0c2e6826f80de3452132c693079a41bc0fcc5cd1da9074605181d11d1107be86981ee83a30f3400a86931d061b1c73d82e720de3a1c0558e7f09c216e46e540ab883e1d0c10240a3802a02ac0e88e7d1d1e099424b80bd1d7614dc75c81f91d3e028c757804d088e409c2268d79068a274c75a40a3814608040c1c0731af1028e75c81f91d3e0b9c75d85371d6a1c044df84db09be137427284ab1c46328c26790b10e56129c0fa80730dba10344ed8d79014617d41398aa10aa2060a0fcc5cd1d6e3aec29b8eb90c9a07e4757804d09c211142268eb51fe218cc27888770b1e03720fcc5cd03f23ada132c1d11d6639f41e885cd02563ada0e8c6b70b9e0742100c4630cd1074605581d1002a39e474582011cfe0134223844d04ab35d474284450cd10806100823d9cf60b9c107c55d040b01bc68242018b963a1c0fcc3cf149507462e78e8307a2172c0958e8682f30b9c1768e2082ef13ec0bc40ab8156074473e817702a107462e781d083df1ec406841d182ee28620d7c65714ba0d6c1b482b282ef1a4c32481850dea09b41ca8741062a0d440ab8645095e182c0bb823f072217f208cc02904ea0aa2055c6cf015604640bece7902db173c7474119819a04642e78eaf02da3a7c0a7815082db195c52e819082a3173475b41199cfa39fc08c8e7b1432053e24b8649030a09b4258834508e904660758190819b03343498eb2819b173c3498e82815702ac06680ab1435033675b85cd1cf902ae1e7906e8123173c75c40538b9e3a0a01ac12d13fe04ca00ac053006a080c02980150032281a00aceb112ea014c04880ab1d7a00d42f08021194e104400a820302fa1a743cc8e26815700d40488053005e17841558361061a0332048c9751d9e014c0488ebd006a0054113814f194d0246767803500a606dc653802f0bc60f3c00a8203035e0b846ea906f1da2024419a82fb02be389c76580a789ca05ba048c035040600bc0d7876f073a024475183cf0bc641bc76882e1047a07340a882b70726055c14c85fb04aa) (q (ReplayFast.packedGroup 6 0x37341b387e68097005474a82971d3a170c1ad80438b9a09b474c4041802a00dc2e185d70ba617442ea8091011e044405f804b00823b9476b8eab0b9e3ae429b85cd1dc2010c1244041809617442ea814109c2173c0b9804101d20a5c6558dd91d4e1bf415d82e70321050602585d11d4a173c0d681728097174c2ea8ec51d8e3afc2e78eaf1d4203a4652804b0dfa06fc258878f202242ba05fc0370ba6024400a85c30bae17442ea808f022205040c180370ba600542eb85c30ba2024476b82951dba3b94540892d1c5e113429b8b6b02fa136c05f41838b86175c2e985d10baa023c0a085cf02e6060c76f8ed309c214dc0378d1315e21d0c2068772830717442e185d70ba6175404781410b9e05cc0c184e1052e3f2c3e287e30cf201bc2588d19032f005c23041838b86023c76c80731afe1c0414a85cd1daa060c26d84e91c521fdc05fc0bf12d60bdc0c0831b00630874018821e817f009415a8133017e0ce40c041838b863f2c19187c5048e18ec34c82e105da208410f8e2906aa1afc05f41739d763acc14b8eb4828317542e98ebf1d8a3b1c2e78eaf0ba23b04203814109ca389445380731af6117c0378d0c828311f41a2806f032d04462ea85d10ba600540c1811102823b74755844d0b8600542e685cf1dc23ae413683451bba0aec14d879b1fb60fc4037840d0e86345a0a0c5d30ba217540c181110ba200542e6817302823b4c753814f1db505062ea844d039209d42708185096205020e4cea5035b09546548a4100de34420b9c5cf0b9a3a7c75b814f1d6504467508ebf1d8a0b9c76085c30b9a05cc761834506a6061437a89f509621e6c3d082cd1ba63f34235901f0576403c24c849b020635ec26d8531027200941b282cb0222032c09887410429060e2ea85d10ba6060c1ad85c30b9a07240d6826d1dc107261368eda835b0d6c2e18015035a03c482c826f048e1f2439c86f104da38b20d6c5c30545060e1ad85c302e717341368ec2811f39e47448e831cfe3a1404784e11f961f143cf87e30c7605cc73d82e70b5627d20b9c29506b60a8c44e82ed0a89024601b8091030605cc2eb85c50b9a173c74c8e8f071a07240fc80030e6505e6126838282e7060c04880370ba600542e6817902e606b40fc82d11dc107e62e184c9039703f40e485eb00061aec33f874906fa182418f41ad8b9a005407a81c900e6360c0d183b700de345421e823b087e0f1c85385be82e7173c2e685d31d723aec75b825f0ba63ae42e88eb50e02170c0398d7903460b2436284d702e61a0417b83450dd2388c3698763207e20c20d1c181035a05ca0bcc5cf0b9a17542e98ec51d863abc26481c90dfa03d40798dd3194a3a840bc867c830700dc00a85d71cf2174c744823d006e170c0c18e7d002a03d40378d05078e005c347823b087e0f044c585be830700dc00a85d71cf2174c744823d006e175473f85d11d0a175c73c80f5002a113401b85c50b963a1c039806f1aea34144a3868f0e5a327c0c0824708220b2423381ca812300dc2eb801503f202440d1816c81ff007c3b24091802a00dc0fc85d301fe02442e6855b1dc102462e9809081ff005401b81f901fe1cfc0c140ff802a00dc2e985d103f2170c2e685cf1d6e1bd407f825f9d3e0b9c2ae820580de342a0fcc5d30ba2175c73c8e8903f20a7c25f823c83f3170c2e985d10bae39e42ea8e7f03f239f46e58e89092e0e34264873f0dfa39ec64f82e700de34141e3880f0fe213a42db41f99d12172c74386f5047a03fe1ad875b01fd07262e184c901fa1bcc3b884290bd613142a341a38b9a156c74c41838b9a156c15582ea811f3a2c7448e831cfe0a5c742408d8f923f2a01bc25f03060f3401b8015011a0d8c39e82730391023604781a3006e060c12f808d05120f3400a8125051a3a2c74182051c39023607d802f011a1c5c03b870909a6005c27782df03f20902102c2051d090a260c1803704be0f34188868705120a3600a85cd00e6144c6c14289806e097c18886870709097e0478037002a0b0c12f81a302fa0a2414642cd9c4a249475f428d851a01cc6c38d81052e35fa146c0731af5068e12f81a30306173414689868587060c01b80fb005e1c5c03b8709002e163416f81f908da083c24182fb08450a2612d86330eaa280c470426f889a09bc7e542738b9a261a137c1c709c238a212fc125006d07e61c3868708b6272c1618968811f07e40c18037002a023c0fe85cd1309075e1d286e1091a075a129c183006e094c1e68a2c84a7060c0478037054a083e01782a90e2e1c24243858d05be11b20fcc015006e07f40e441d1804e0f1a0dac63f0c1906be2e68e88830700dc00a81af024a060a0d7c5cf034700dc00a81250391064625890d082fb00540398d84824b009c12c8687136a25ac0da410d869e02da051c40500a700ac12c830b136a06d201dc65714ba028a01bc03700a6049473c803b02190496029817c80ab0f342ec405380a600dc02a803b002a17340378d15019b005c21f823b0d1e026c4c5908a80ab03340928015006e014c02a8e7b0152064400a8497128602f40e88e7f1d0e39ec00a84971d0a113416d8dcb0b5a12dc50e8a1f00de1c9484b87431a0906465308e1d05ca083a092c0370216014a066c053006e0494066803b03f1054632986e70569049674180cd8ca2) (ReplayFast.packedGroup 6 0x6542e782cc832b39042e58e36822304440e44153805a03cc27d806107c20684293819502a5064e2d785a709d610920bac193098209f404c4047826a17541e78203005e24641898175008e0f741144047805e17540f68557008d0716328884c834b26342e58f3e808f07141da81770ce2069402386270bf508a601789190baa080c18b421384ce075e00c8076826b04d433040d18ca603420e3c283045106fe1dc82848227169408941a987f2203a0c3c5d50551053e26084f4827301bc23b40438376010a098c5010299045608a80010fa21c2208ac41f0d561d2a089c56b0766244a081c4fb0baa1cac1da802d0d7203cc2dd832b08d904060c482c28103020451440df88b61c5205fc7c51fb61d7c08940af89621d82047c23b0d3d022e26486fc80870c340214083889a30c2040c40d0611010e047800b04ea020408b80430d86020c003800305ce0b4403d87c70fe2046c81f8471015e13a40e380bb095a0454222840d0272061c28880cb018a022c12e8065042606fa057c5cd0ffd020e00581170d86000c17382d100f61f1c0be87f08087023c04080430b9a3e0407a8fba8087002c08b86c3015e01ec04184e10b9a002c7c080f1205e0d6c82c80431cd9020e0058f7301061a12057c0eb00163d9c4128083a05e0d6c82c84e500850206047800b0102020c08b80bf1f7a03cc3818e1508d207d466a80af04e502fe05f808f0016045c0418081052a1924003800305ce1fc481f846b0202040c19184c906d6037c3a784290351040e37e842d0962132470882bb08d21e54081410181020b9c020806d0b9e03be2ae8d44817f023c005824b0102196c17e82e70082382c234806d0b9e07d414681d6815f1bf4264873d1f79020e0408295011e002c43f864904ea125c0578117017e053c37a81851416132c07b831104da020c07785310bca04040ce8130829f023c005808104ea02bc08b80bf0dfa12c44988a411abe049e0368040817f03ac0a78f96815f002c12580af199607d415540af81d6002c1258f8b022e3ebc00186fd0962382c15d878f142e1e847328ebd08d6049c8008d508103023c0058081022e092c19d80af069202fc1938f7c817f20f407a80f120b2333c7de862d048e13a4176813b05c502be0478081001621fc08b8649069202bc37e84c9017e3df21a4c6b501ea0a2219dcfa901ea3dca040c33b0082125c324806d010234dc21f854e8087091c021433b811e03ac00588251ece010482c8117048e09947cb431f863e1734669859b1f850c7e2e68e1286170b9423442ab9c16160c17e413d8ade1342047c041061604f403a83cd022e09d419d806d055607d4047846905ca0b9c18f408f9c2a156c0478e12855709d401c855b05550cee31083278b9a156c7c0413d84ea0c2c01c8621027a01041e6811700ea0c8e7be8fbd199e0b9c0fa84691c210c3603a80408617010413a830b0b9e01d4310865507a23d9c1868cc903ea0f44702846905c20b941738e5d1f2e174c39e84fd10fa0d242ac430d928e0c6a185c13d008201d4144413d808201d4186830b008209d409e832302c201b42e68e6d08be3572191c64902c201b4314814f063f39bc22f8d5e80730f3401c413d827a09d403687c700520f1c2e681d6863b0b9c2dc413d8cb60f3413a806d03ae005c22f854d05fa04f4732430d808201d4186426d8c92125c0c2826d062212c41a29028863701b46a2430d861a0c2c020831b0b9e01b46a2823d07da053c0c2854f1f2e0eac1a3431b86160104186816104ea173c72e806d1a8a003c09343118c921bd4136868106b21b140df430d8b9e3e2c1e7824b0479075e0eb8d508617010403a830b008209d43108e530b9e3d9c1e681171f061f2c3c488cd03ea00e4662430b808201d413a8041004a18842e78f67078e0b4e0368d36824f125401280e10d3e08b41698147024d0b4e24a85f905a50c06039806b1aa10bc60358d4485d717343774059879a016213ac04100ea09d417880f301ea01c46d38d731ada0b9423481f505d50bc613a82f100ea0c02184c4b101bd0c0603883c51b76002c1808da71ada0aec0b581171b8105ae0b5878e860303c46b9830104ca16cc6e042658f960992180c24720b10bc613a8075000e000c17880711b5a01dc6dc42fd822e3eba178c00b01d63ea403485d5205e3df2175cc9303f2173c5208dac811f0b9c04785a285a317342e78f9484333eac10c8e6a859b173473042cb8e7211e404342c389d20bb446842ab8b9a334a151c5cd1cd90a7e173855c851b332c5208f8a8513173c7c8427580e201d413a8dc10ba6193c830826e84eb18846d382e70aba07e2139c5cf1f2d018e00782770956018c2c680e708d909be2e78dac84bf17346df42558b9a3e02124c64904d908f62e68f9483f301d4038887283af0f3c1258d5c8393267c6c641bf9356055c10a882080b3004c02c4195875e06520c1c5cf030506b669f873d1a790646251817da07e407c0be41838b9a3e6a0bec6790d1a1dca0b9c7d3043505062e68d4a8223173c2e68db281d3139402140bf86b61ca482c860903ad02462e78f8e811f3ff4351404b84c2086a021c2ed0de21e1c2e187e30dd5010601b85c3002a175c2e985d10baa024404780411d363a5c7488e95052e138474e804b1d1a3a542e680431d320d140c284b10932))))) (q (q (q (ReplayFast.packedGroup 6 0x2c62e980d1016203e436086bd0289029e22a824d071d022622a817880f70be4097405b85d2029a014c7e7138d0006023800100b601ec0398d9300520f1c09a405b808e000478385d500b6011c1e789a880b7054c00080471e560b9c2ae81348003064c0b7804700e606540fa800114c202a42e68e7305ca11a470c400182de064c039819503ea011c20f81d50baa0a540008dc50052017406f87091c36163423480890b9a161c06c8fc8800305bc0c98073032a07d4023807b05ce11a40378155000200a43a5843f00b5065603d82950046011c64a8029078e01bc64441938b9e05bc0ca80470baa0f3c2e68192832b011c2e78f9d05ce01bc2ae8d468327144c7cd416f808e05bc10082df00e636820b7c153008e01cc3b3816f008e01dc00b806f1a5d05be2ea829501461ae4384858d083e1754023816e82ef17541e781fd145a12f410741758c7e15d441b416f879e271408a846d05de011416a84d282ab0f1c6794153852a011c0a9898f008e178c2e780730146364a0a9c0471e8a178c03980a31b5d04d60378d22817312f4088407f85761e3a011c023026a010202dc07300de3392011c14300ea008c7b385cf026a3bea011c05b0046173c0bb402380b6008c03a80b90b9e01fc255813502ea136c79282e7090101fe03a805b026a018e25e814080b7008c05c807500c60f3c2ef90731f32016c21a8e5c80b70b9402d406380ea02e40118f9702de0b9c0218f9900b719b42404023817201d40118047079e016c03481050eca054c0c9806300fe05360368d2c80c7016c0a985cb00ea02e40aa8047079e178c0db8f231e4241bc4a18f25069606540a6809f00c5054e2e7805b817201d40a9805b00ea0b4202dcf430bc6011c1e783ed20de09ec7cc834b04e23e647a18f97032a3e4c02d8062832b19b423e41939c9606dc71d4177826a01d40238435091d05d609a8f2282df04d47824155826a3baa0a9cf43036e3c120a6cf1f0402364205cc14300ea011c7c88075008e173c09a8f1c812b15a42b68850811324fc3c88e4c80c7011c255842704ee025436685630412055409080630171011e04481b3008d05062e585cf1e41011e02380890b2205042ea84cf076a0304338414182ea02260e2837f011104ee2e78f22826301d4102412f85920ac2091c2ed02dd04662e78eea8113011c01480890232048c09781d71edd04be1e785cb1f0e175409541238232011c01481d7008e04641528319005202241008233026204d42ea81930d26053409781231efe394c6628e011f0a0bb40bb4123826a0f3c0238029032605342ea86930276394409581228277011c10083cf05da04ec09585cb00de34f209dcdfd1986165c09d41319e6e17540d24119811204c408c81408263046409841419dee172c1fe8efe826302241fe82ea81130f3c098815302821bb404480191cc6172c1fe8e76810b01d4042414182320ff40ca813107fa05043618f228283054c1fe811905ca15740378140830f0b9408d41538262011c1e78153054a022400c8f490b9609b20a9c047054a04c40a7c30d1eb504c60988163029d04c60988047023217541e782a51c9204ac4b1414f82620464120413182320ba409882a105d217541e7812b0aba0504037824b13423c120a0c14f0282061a0a7c5cb0b9e349a098c2e9008e080408c8029032617541e78131026a0a94349814d063204bc0a785cb04be08cc095806f1a61053e0a78df3027632fa098c0470402175401483cf0d2604bc152812b06320ba409882db061a054c50a41879a3a01bc78240dd8c66037427841778e0204ee09d890e8233011c01485d5023104c609882bb030d046606f841f02321ae20a9cf570e023d720a7cf470e023d2a097c6950dba42b208cc119029e02b2091c5cb1cad037e01480de82071c0424f40ab843608741cb865d0b690186506819f073e1ac2023c37f020604bc0238dc10806040c09780471b82177c1e781771b59011e081812f1b4e080c344821300c235cc1748103025e080c00c80470156367c0a98122842704bc0818dad079e17540bbc5cb025636fa081c1030426080a081c103040608cc31f8267046a282416b8574820717541e783dd04fa04bc1f6810302ee086432585cb1f8105de081827d04ea01f42ea812f1cde05dc2e58fc284eb09d4126828502061754101812f079e0a3417389d50f0a1e1c0f3863b07060eb422284db04ce42b2142c10304fa16442ea812f1ce205dc4bc410384fa04bc0818e5c84fb17541e783dd04ea080c2ea812f079e09f4142828d8b9604ac7c04285825e080c13a827d0baa0f3c17288910b9601ac0958d5c84fb3d9c172889105e109d60978203008e3d0c12fc5cb07fa3d62008c0110cbd080e1378203025e3644055825e84e701ac69040ab8b2202aa0d9c5d50365034e34a89eb01a509be038804084db0ff47b1416d80e205b212ec5cf1e85092e09582d084830ff40ca422980e239f2101c041025e0f54097807104dd078e77d8eeb108e3c7a0c3c2bf1de104c66f082bd1bf10186098806082eb13ec25541538e96181c0c341318bb613ec01684e702a504be18682330271018601680f309f60064030812f0b86078c0ba83c0825f018401680f309f61cac1da815307c209042ca8131025d07b611a8233137228220e4c63f030d06860378ce0832b) (ReplayFast.packedGroup 6 0x66c1ae400d801a027c0158f251dd638ec06c810380fa3c8a06cc2e5041d027e04f803f07a6075412c862b0e5a006c01980d881a313a441a400d807e00344d040258bae0492006c02b07a20094006803f0256175c068894702a5034677583d30036015e2ae82e701a23c8a01fc2050056015c32a8629061a010477d83d50056010479181031c7613a4174803f0006379c0368d2103fa3bac3f8836b207e11c405d89bb081a05c465a403f8082040c71d82e909d200e465a806d1a42005c0e883ef1dd63c8401f879b10f2379a081c0f308be066202bc30d00ad037e03981a080af00ac02b82791e09015e7828f2500ae02d61378d9080af3c8c77d80b11c7602d42748345106a015c40c82cb1dd502c601580f3011b117c0a9404d87923a2a015c0c7005601340758106809b01340834083877e0bdc0bc404d811a1884058808d0056020c02089430b96013449c8604809b11341208e3b1e421b542718eeb093a174c35e804d0fbd020e0ca82191286049c0418a8d0a6a037a058c08d005618840588621020601044a18083208a06aa081c621089a3c9479184e10b963c8432680411286014423e87df068a434c0aa82b4811b023405140f980d6346a051c26f014503a66c580731df503460a08eeb019f191c35e85d30aba1a3c17086e681470c346c840998b4e16342ca8098811b041c040802b011a0414020408d811a028c104830d02ce3bac015864f02821af40c289ab068e174c25880cf081a05bc35640a3811a059c18680a2819f0b8417f830f045e046a051c02b1dd63c940a086470d7a174c39e8041017a250c1a5886b0dce0e54170835d0472046a046c02b011a07f41868f231dd60b2c3e487e70ee60f5c33c408d8146023415c82971dd60b9c165881901a102367928ef51e6a1384165808c805700ac063c1451e3d029e3e78d94809f01bc692402b809e00ac0538204816701d478240a78082029c03a83d4814f01040db8081014e04fc020807501e202cc00580c706b6416481782471dd603a479140c789c624dc10c8c31093a11343ef81091dd502ce271804107da096436a90590432143449b80bd140a30c430e8445153207c42b040a7810203c4302889c80570814027802b0c42013c040c30d1df500ae083802b016604fc040802b0432029c01c80f9018e113409740c79e4a02fe77581231bcd020601580b301021b5412080c681673c0c5408efa810300ac04080a78432250c0e2408183a2020409380de8057082401580b11c6a3bec4fb845f00de346a015c02b032a016405980ed040604d405380808167117c0208943010601b406f40a789c20a5c0534081817e3c92015c3cd005617848258e351df602cc4fb402b879a06540158081001a005c081805380ae09640298181060a0cdc0f240819e063c0414b8efa809f08140278081019e3c742d98165022f01d440740cf81020c340058e81022e3c8c27081e10331020608380cf09c607840408a81017f01bc695408189c63c946f38103034a08640b38eeb109202fc80f8080834b0ba41fb40cf819e06dc40740cf819e01040c980750016379c4ab89a2832701d479240d987be3baa067c0411286020c1a58a8d0355020e79a80831e49013e02780cf04523632067c04f08260f3402781a501b20a5412087210f8a1f243f18739019e28b4020880503c63642067c2410e421f2439c80cf1b22078c1e686170425033e5408192809f069406c8205019e013c083c30d1e39013e02780c7928624e2027c445089a00e465a84e3020e0a542e9824b1dd609640e880270c56098c34380c707720b846f38225009e14ac0c68f208497138c172803f0f361f7c14c8a29056e19bc25889111e4106960d28205861a3c120d2c1a5040a0164109c10301db005c21f874304761cb40768096834b0694104c30d1c75069622f81a50081054e0938d2081b3054c109816501b23c34782844d049505963648f2b1e3a0ba4274844d0ec623442ee87c50f3e18ec14c869906be1c1403a80730699036615c84e30d920ba4125844d08a611241208bd517a200e41048cb51dd60b2c01f87c90fce20643cd86db01b228a424e86970f2e146413f816507c9092e49c87ad0bba05940204241889a11546c8420983a20822109c2131e5a3cac78e844d074d084e1f681070a1a0a54271821905d2084c18c8943017a28fa10ccf3515023c8a109c213026a015c1a280b50bba1134792421388aa0e9c0398f24841f13a41d682cb1031028e2eb80a282a7054c7838f0d1e0a11343118e7c82a7054c02081b7042606ac270820f094a364431e8eea841f117c0d2415382a6083c02042139c86129471d420f879a082400b800d00561812104c1fd020508164af8e3a84073c8c0d9c06f1a51040e08181a11b21054e0d98f0702a63c3478789c91cf906ce0208937032a06dc0d98025035607162548134836f01d478e41b3879a003400b81a580ea06660368d20814f029c77541959c7a390c72282971c7504d609a8d90820701cc13940b589d2040a044c9d5016a0222026c04d02a1064e0398d9a82f31afc0cc416f89b6198a07cccb701f232f20aac2e101a1054e78384e11e19051603a8e84824713a40914135852e366a097c623008103e665a82971975037e69082971a51036627087a707e9034627083ac817f0b9436d84e3017d)) (q (ReplayFast.packedGroup 6 0x5d40b18e14810b08cc042818d0031021600281a102610016002816303420214119818e800b02140028019046609c40e74085800a0f3c00c85d520de08cc13381d701ba00640ba80c702c608cc042413d80de3532063c3cf0032175483781a1008e099c0eb8233018e06e425a813d00de350209ec2330032196c0d08537215e1f84417806f035a34ec48b861a818f0684119806f1a71021e40188330c3e1b4c31c8952800b08cc063800503423dcc00c823502ea086c10e81c91f5d00162918019027a01bc0ea81a1018e07440e680191aae354c25a90af0fbe1f9c7e6847903a6021c002873d1aa90756063852300de350a0e8c0c703a201bc03e81631aa9074606381a1039b01bc69a40c7839a031c00c82a105ce074c002873d039f07146af41cd8342031c0c7c1c51a6d031e00c80c7031b0a8417381d3000a1cf4042417583a6001439e40c78a4600640e78175027a01bc0d082350032196c69d8d41089a063c64187530f86079c0e9821b000a091c06381ac82eb148c00c813d01bb08d431f883702ea07b42d4848b031a037209ec235030a073409e41cf8342148c0dc41cd85ba08d425d8541134e1a2a0e4c247068a3ffa098c06f19d900661198131003207146ae4019826200642e581c79a8a07160368014826301bc09880751a2904c600c85cb026106e60378d3283070afc30740198032068411a8581030627c411882d8834b3d9c0758f7c834314740d082cf034a08d416e88f3149e256c10684b2834308d410d821d02f606840e6820d0371068616381a1123d06ae29d801480f312dc03c87e4834b08ac10588f283430a1c285413d827a1a2a0cdc2e71f2d04f60e7813c83330b94804413983f204e400a41958842035c24483e6832702dc30641878c66164c3aa418380321682000c0470001020600e808082ef06ec186407b8c8e01ea04ac00f0129044e2d88112824b049401741719dda0096012802e80531384165802882df19342b2406191a601820b3c3cd07d6072201dc5d10075059600b843f0d1e08ec84586410c2215cc1ba80b682bf192c5134155828a00aa0a9ce3d008e38e20a2c6590c6905060398e5c81bf265c02040a79496060a017c26f014e3644017802b04b61cb406f40a78b9e029c13780fb815635e2053c0fb014d04d670a85d91c2504be076812b80d6357208dc0751ecd04562e680751f0104166b981051b59042e03a8e12821301042e780ab80ea36b2053c045008201d40fc85cf01da36b2022c07300e20052017c045015601140178243004e029a022c04502120c346dc4109808a042c08480450b9e01cc0768f8a8217173c03980fb1f150426022830081d301cc7b3404584de011418682df1b7901162e7861501d2185401785e3061a36b438b87090b1a0454236804505f6120a074c0e90221040e00b83ee81f31acc0af40e9805e178c02387170e12134c38d40d9804e37aa063c44d070500360068f10817f009c78f40bb804e3c9a05cc0271e1102d62cb8f6e8163009c797408f80ea00da046c075063500060008efc81030384007805e80d30aec31b403f89d20a9c05d4027807e011c30a80271cfe011c30a802714d5018e42781de807f00fc083405d8b96018c794403f8c2a00fc0418067008201d430a804107aa020c01f804100ba01d41e78f050baa01a202ec08f007e020c020807500823c940468e3b0102014617684e500ba0142046c0f10119023e0418041054a283a040cf230bbe042a034ca4b0281018e32683a880bb212c1d6403f807e011c041403f80ba008c02e803f00563c44031802b1356014c00780e1011d018e0398d8e80bb0174074805d010600fc031806900e602e2034c06300ba03b406f4063810600fc031805d010600fc0bb83cf0baa12f46c88de71e423bac83982bf1e4627547fe878e80bb020c02e803f00d23bea02ec03f01060174034c5d500ea094a02ec05d00c7018c782405d8002379c1528eeb079e175425e805d20e63c8426d831d1e45015e00983ee807f00ac01f804700ad00fe0418023014602040418041000202c403482a500ea00fc782400180023c72058c0830082250c058834b00ea02d44ab8de680d3006c2a68069081102d602e807509b63c8423e80a91e4502c60c98e8a8157363c0398f10810700ac02bca6b1cfd014e0378d1e807f015c775402b818e009e015800d01ea188418680b5007e009c0158f051e4a014c03e8e3b1dd63c8c38084e909f2091c396815280a700ac00680f50282068c026c3af010500fe015800d0cb217b2013c02b001a03d431080a3061a00ac00680270cb202c471d803f0c523c8a01fc02b001a03d401c8f25017e32d2013c02b001a03d401c8053004e0bd40d14027804e09640f483b1038e4242006c0c7061a003477d802b0cca3bac0a9807d0aba0b9c791400d861a3bec015800d01e600fc0268241023603640a9403f801a00940a9802b01e638ec1948eea801b003405589f70156003401f802b01be03e40398d890aba0b9c03e8d9881f301cc08440ab801a03e411d811b015503e6006810301f2362a081c00d0056046c0818f24823700fc01583d10235040e6c88eeb0112040a08dc5d702560502084c3d307a2175c095811081b31a3c1a2872d048e08ec06c807d1c86061c77940d9874e3ffc719400d861a003477d409f936a) (ReplayFast.packedGroup 6 0xa4070802f003e0f4401083cf00be051c0a48049001211fc0308091008605ec7888f2309c20b9c432409181220f444c880910b8a00dc0498e151f8e25ec791409387a202f41e782e710ca219c270853e81230f441e683cf1e0a3e2c7c88f970086138405e894910ed01862e2808e80130f44004800b079e031451a858d0a0d017e07080210012002c04083bd006a214c099805f0093012418a4035801206742a180c48053007c01a80a3079a173c0148f97053e3d9a014c0a30b9e0f441e681d1079e00a46d28f651ee23da42238f6e8053028c2e781d1079a0f3c03080731b6a36ac0148db680c30f441e680731b5d017e004800b028e0cc40994035806a08ec4344035805e00d402f809100c226d40ab409180be074400f83d1079a003c049815706f20dec1be809b05b6024406d409383a200bc004800b0b8e171417f81470d820cdc09986a910e218fc4a2406185fe051c03040918ade1abc26881f70b4e06d40ad40618d820d0a02fc211006a039402f83bf047d017e3228292806b07440078035077203941408283050e025c04985770316064a01ac03503a2028c1e88157046e105405e837100be21740e0885880bf07441e883cd085500d6017800b028e00d2017c0210b8e1714007802f075e0efc03080910d82030c198805f0d4e1cb4438862504d5017e004802f001e007c030809101860ccc1988065081a017c07386c1065e0b840e883b70b8a136c290809d016e17ea061c3cf0d820f4400485c70b8a1ab406a86a1083a052c10b40b78dc6091c148409d879e0f4443d86a10a8e0f441e683cf0d5e24ec05b809d10c2217443185390d963ed2048c3d10b8e0f3c2e2809102121ab406a8509051e0e2a048c33f06820202030c01f07a200841e7850d06320184048806107a2008400f8319079a1d441e883cf0a1a0f340614061879a11bc1e88021003e0c641e7850d01ba03247bc8f1905ca018443240dd87a20f343c940c9879a138c43282e50f69030e061876b1c71030e1e684e110ca0b9c398409187a20f341e782ed10ca13a427287ae80c30f441e680610be60f341e784e3012101861e68450805f1cb400f802f0063003c10a823701ba0872017c5c5006e0f441e6807100ea265c0828da6803f0024017801f0062030c03080e100921fd400585c704a2032415940618b8a00dc051806112d60f3c1e881d10a7e02f41e6819f10aa04040c486e482030f3c2f440618146173c2e28037079a01840a08d7080c30f441e681d1129202f42e385c5021a36bc7c8844f0312040442a80611f3904361e883cd03a2252405e84e310ee234c42a81890155030e01885c700160ad4282800f06aa04da018c02f00420024007803101860b2419c833700be043411d8172821b07440864031877e00bc2e2803707a2002c1e685c705620acc19880fb0146074405e823b0866217442b81bd10b1007e00585c70062007c17b80c3056100c600585c703aa0ad41598303006107560078355069e04de0ab80e5045a1a7a098c5cf02e103ee07d810986660cc404040fb872a003c2e0815706e61dea061c339066e0202024c009009100be2e2803700ea00840178eea80930e741cf80c2805f00841e6825c80431714010401187a200442e9802f1496077a017c01101f6075c0174011809200440ef81d901f704c41dd405782ae1d040bc40118092004407a80570212028a024c1d503c60eec00280a30b9e17340ef804901fa03ea024c1e30776001405185cd03be0f4402481130bd6292a024c13703aa0f440f183bb0cb2001405185cd03be3fc406985cf008e36d438f8db1086236dc380898d0c86124c2f789dd116a010403680488227196407a84c90ee21bcc214867f0226151a0f1c659064a00ba0efc1df1b7e00bc6d180a300860784037816519d1078608881df800a07146d141d9844e00ba0eac66503a9075e0ff83070a6607ac0fd41d58776074600280430145073e7a082011b3905ee7aa800500863c72063c0c706b904b6127817b03fe095a00fc3af003e03c417b8147026627a409641cd8ba200da0e4cd57008e358a0e2c2350436076410e4125873604920c0c181043e094415941b98016274c2e882ad0b9106b60138eee83570d4c2fc4035803e0bfc01a41a783de1e6a010c0210049068637e842d034e14a4145418f800a0c320c3c043000a020a0c2c1b5123a20da092c1871379016e02d81630bc206ec092416382ee016c2e78f43079a1cf43df415d9a6201b474c405b8376009402d81771e75053e0c785c880b706ec012814f008e008c0bb8f5519823d6c7ab81630b9a3d6425e841f1eba1d0c6fa805b1c9606140ae8586830b34b40358d9e82c706ec0128162829f06ec01281850376053a0c2c1bb004a06147a680751d21063e32584c901e60e0437984ed06ae0bbc21485e70a8e1be430541858b9a06ec012816302ee37d47ac82bb030a392c103840d0e8606320c2cdf50576063c0c287a105360d1400a824900d23d720c2cf5509c2407c33c849d09620614495418f81e6040c0c6c1c51a5905d60368d2e82c7173c0dd830d1e85043611d868f088204340da415d899a02b2058c005016104c600285cd0145038e002804081bb0dd43bd40c784d20e6406b40859abe01d468b401d8a6e06aa00cc01d02ba038c22e4005800a02140d08e010032))) (q (q (ReplayFast.packedGroup 6 0x17e0518201017d00f602d803d01d6007c00280410236007c01180eb000a017c02180751c0a33247cc859b12ae3e5c1388f9480bf028c10080b8807b03ac0408003007a007c040801901e6017c02d80eb00fe003a02dc05b00c70204033800e80b7018c00f800500ee2944002807701d6016c0c78f0480b7001403b805b0056018c0058003032201d46f38f230e7a21bc79089571e4901de031807500ee016c03180eb003203cc04880431c0a3e644a4823d05760d2c034902708f61e747cb84b115150246066859d057605ac021800b01223f1c049c5cd0e7a3f12048c53b069601a44ab806d0f421e746ae8d5f203e20bc24e86d909b61bfc0fb407780c6019c03b80cd003e0b4a03bc067003203cc00f81a480cf01d4031c0e30102000c03381d31cf1016e02d808101c63a4202dc0eb006a00ee03a8f8a806b01d403680cd1aa1006601a8005000e000c01d8035000e000c1898035000a006201ac05b006a002c012806300ee3974724807500de33ec2e68eb70aba0b9c39e8e6280ef173c031c0350c0a06a202dc035003e3944387801f000e000c0028062806b00d400380030126033401a806f000e000c03b8cfc806b00d404882dd0056007c02d809b012e05942e6806f1a05026e00f800b0006394c2e68e6d009a1cf473481911cdd00d616e8097012200ac0128034812f007c02680f6812701dc73240918006074c0488093003e03da049c497008e01341628152812303340488cff00ea0732048c025012201bc7254091801602442ec809300de38ea049c06f0545024600f809100de394a048c09100de39ba048c091012617340378e6d009a39a2049c1171c750246173800309c205f43c4881703ba1a5c0f980f880c70c4c723403b8626387a00fc29501e2007c03180eb0076209c03a8e5c807700ec00f80f100ea01b40668cfe807700ec033c1bb0081018e01d80f101ea007c14a85cf0f460334734806f1a0100ee16e801f01e2009c05181b91c7d00a617684e90759007e16e80290102008400f80f5001600ec05d806701223ea47dc809301ea007c01480431f7e0bb4274806300da091c3968d5881271ea47de409180ea00a2033c0f5003e00ec05d8007000601dc2ea801f01ea002c053403b8052007c07a81b9132d00a600f808101ea038c74a401f85ba0104049801f0c9a0244002803b0052020c03380b08053010c01d80e30052021403a8095819a3582042c06d01c500ee00f800b0e7a038c014801f0c9a0244066806d00ea356c028808480530014020803b01d600a400f864d012201d47cb80511f2502460058ff0807700140758091017200ec7874091805203ac0218fa704ca091c396808c8053002c39e801f81d6002c00f809100521ea47d140298052001400f809101d63c2c0218fa51d6e01440388fa103720782048c029000a007c07585cd012202e2014c01f01d6020400180290b9a00f60e98ee6803f007c01e809381020082048c1b9014500f600f8075007a001400f80bf027e010c36185cd1f8a01447e0403d803e002c1f585d103721724156821f00ea091c13280711b81007e048801f000e000c03b813f1bba3b143f2803d195e02940d74091803e002c3d48ee0803f1a24048804101e200140d8801e8123024405280408123024c00180910b9a074c64f40938b9a2842048c4e5096e14ac38c82ed0fba00f43ab87ab0582001c00180771d2204b473f408b80423a3a040c9a5004901fe14a83ed02c601cc0e7405f9e7a03ac79b404d80be0134364864b0992072c4c6405f809a1b2407e81130bd62632026c04d071a1a44012404d809a003c026855b00ea3a72026c047000a01340219019010501360238497009a3ec402f8f7b01ea040c03781c880bf011c002804d1e36383c26486fd199a02a42cd8fb6809b1324026818f0dfa335a026c05f000a02a4026804100ea018670b8fc70b363e12026c64b099203d4111810309b601343e483f3081a0bbc41c84c90446244c2c2854a809b192c23c808b01520134030807f144e02c203fc73903ea168c6b2806f1f8d01860028c9919b601fc65e404d8116017c0268c8d00de335a02fc15f0161013605487390efe07d40ed81dd048e0b8402684d7056e070c110821a809b192c1e68f8905da053c72c4049814205d200cc075003100de078804c806b010c018c5cd005100be03a89268013002407f40299d32008603a800e803f08cc0ae400f80323bac3df8015003e3d0c007814c803f046400cc2330319003e3a1800f083e3d32007c017079a10fc3a48f5514ca1cf47ad400d928e002652f8009003e0084006800900421ff41dd80a3079a05b2006c1630359002600f83cf005e00a4004800d00863be401589d3086e06ac07d814700c2017a006c01904c200c401a814700bd0026014802f003e0024006800f006b03842e385c5003200c417f81470d8200d42aa86a8803303847f580c101ad003e006802901c200bc00f804b13a608dc063400d8086007c1e785c5006e003c03a800c801f0024014802f001e20ac296832c801f00bc004800f061e00a412280e10a060484094808101ae0064141809501f60ffa007c043001200a4070802f079e003c024818709e601842818147023a035c00c8269037e02540ab86f70af5018604083bd0b8e171438585f70d51012619e80828013) (ReplayFast.packedGroup 6 0x4e200ac00d02de059a006c011001e001400680190c9a006c1e68ff101be011402b80151b7a003c01e8dc3027e37040288d7303f20124076401b801a000401f80450155006600c800f000a003403380a28033003400c801b001e001405185cd008e334c520812a8037003400d4019801a006400dc00f000a00ba00cc00f000a028c01985cd025e011a006c029001a0064007800500ae005400d802b04c201b4016401b80ae00542e680cd0e0d006601e801b00ae0254008801b00b6007400c400d801a006e036803e801b0044000800d1f22004400080751d6500360068029007a0004010804d0ca6018c02585cd1a9608ec00d404d8042003c01e8001009a0174396803f048e103c3c48075203e3e6451e8f9680bb353c6a28d4d052e3522010c001001e001401587fd1a390036010800d0072014e000808d007f038c0074021852a008401f800100a633240378c8480a70a5409f8020807f03340078001000a33242e9808e8077017c013804e8037012c1db8185007d00062e7800f007600a400280a3040200041e9801a8003173c008800f007a000400280e31286172c03a800f000a028c01e8f2500323c82000c5cf002200ec014800f000a0174000403b801e173c042800f000a00ac0518261031e00b600780050e5a3482001c587099a1bf4016841f0baa133c38480ad0906000c157846c806b033401b402f80e6011a014c00f0052001401a8040805300a401d800f000a173c01780a2805300ec00780050052173c0294029801e001403d4021801e00840c78028809b274c13086330eaa119441d4029802200146678f1d00720a22010c06500d6063c03e8021199200340e34021879a00e46658ad3159e01fc668804d007a335c0028cb5102e00a42e68c9d0042334a03fc005196a17442e68a4b19a501f666280391ecd01ae035800d031e00142e78cb480d70014186806a80f7173c788406b800a173c0428d2080cb0194006803900d604f47cb406b80d600142e781b280d7001409d4065800a331c66a803d19b614dc65d85cd00323362026c4e1207e407c3b983f50cf2127428a84730af2154c1f4404780f6028a01bc26113a6027c0ca401180ae0042017c7fd01050046017864b009a00441e88ff100c900be008802f04aa003c0178043008e0b4401b80590b9a3f147e0807d1f8602242cd81df0072334a01bc00f005e047c0d0831e805f011c00780050056028c4e98261005d0046023800f000a05542e68037002201340404011801e0014020806b00e20042035c00f000a01042e78037001a023201bc5cf001e010c023800500d60b447cc8cc9028a01f402c8f931f2e01040918e5d00e200dc03f406b8b9a003c0218005009a384c7e28cd3028a059403e81f51f8235747e180d3008201ac38081690022068c0bf83b1128102060078005008201c40368011001a357203fc1a30021011e0078005008e3c442e685cf1f5a01347c54065801e01fc02185cf000a019402b82d10102049c6a24081801e02040cd855c8103033c007401b8036016403f8023001e02042e7817705a23324138859b1f2d02062e780e91b49006e00780050046002c00d805900fe1cb4347823b048e0d142e78081000f0aec14d879b1f9a003c20780068103003c0218cc31ed63dc40fa81db0e720bac0438271016901fe0078005031e02fa03dc5cd03bd019e00780050b9a173c08880711d6d0166007800501b2173c02b8e05001e0014066812719e100fe2e982f90d8200fa010c64d0041015e0c7800e806300c46e84025803a1b5a007c00f038a009400740198c9a018c1d783bf076e0064164805900ae0d1419a86e90d0612c4497402f8ba21a4c03e81250ea9008601b8062801f00840078233005d008601080408007000c04c40578006015a031c0030301016600181788097000c03d4039800600e2024c00300b100fe0018150807b000c310400d8006003200fc0031fb9002600180088033000c4b6400b80061532003c1771991000e00184970079000e0038063000a007c0208a51007a001c00f85cf000620fc026841a800f018c002803d0082002c05180470106006400f800713a6012c130834506e6047c01f86c906ba0e64065844500ea3c442ee8f22807f002c0318005007a011c041811f0146274c1a2801905ca212414e8199207e1e6c0f990d30016018c002803d008e020c00c82e52032174478d803f1e69002e005803d0b9e17340018049009a042a024c5cf0006002c018c0751c09002e01e85cd0b9e000c6ed804d1ba1000e01e8049001600c402681bb00820064172846903ea07cc15d82990b9a01b43d0846b019a000c6454031809a06ec01280308017002c0dd80250115002e15d80470076010c00c82e500160a642e6879b21a6019c75d8eb700fa192c75c8ff101a23ad2033c06d00ea006417280ee807700ec7574049807a012400f806582363a7a024c1bb003e013408a8040807b007c4fd80188007001c001842d0dfa02bc0324019807a0124033880d003203cc03bc0751f21019e03385cf00ed019e024803d010200640798f4505ba04c2024c03d003203cc0338049000a041a03bc019000a0104079803d036d0126033803d010200640798e95009205c2033c1bb008201d401e801901e606ec020806d00b703346ac403d8032000c02d81590079)) (q (ReplayFast.packedGroup 4 0xd141b88377000e00a481380751f2e0bcc16840078012006439682470d1e0d14001800d0002008c00380308013014c001c03f00ea00fc03680130052175400c800f0b9a002402180cd20c2321c2ce81f91aba191c0fa859b0616000c7374013807e01d40098009001e0f34021800d19ae024c030401380ae005c01f853b0032003c1a590270b9a004c15d806d00d211ec3ce84b1105e009406686e91abe29ec6ae4013879a04d402c400980260f3400f8019002e00fc006800f004600a4036816100e201d467180091ae5006601f800d0002046c01f800d00ea01b40668d36802f00fc03a8011002e00fc0368d58802f0334008803f000201da005c2010016017c00b804e802b00440078005014600e4006802b021e005402a80191bd23bf465b8f1d1c7a3ca40c1806f0962065c6914019801a003c002801b00323c0c6f88e45117a3cca00dc00f000a003477d8de71c7622f47904019801e0014051802b13a60d1400685370032378c6598e351dfe12dc03c866b127900660078005014600ac4e98345001a228c6e48e410e460e2200ac039001a00d2001c00d004600dc001400d802a00340078001000a015c78283cf06420b4200ac00d002a006400780050016005c00d85d5079e292c02080750b9a1c1a00dc00f000a00ea00cc14301da) (q (ReplayFast.packedGroup 1 0x20c00a85d113a60d1402b8f2305ce13840d389f4800f003c0028003004e002c05140038022000c00780430032005c01f800d00022554004868f0a36) (ReplayFast.packedGroup 0 0xf000a000401f80030166003c00280030146005c00c80070052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32240 : (runProg 6 (evenMask 217) (s32240,get4 s32240 0) p32240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h101 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32240 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5564,Z1018,Z1018⟩,⟨Z1809,Z6436,Z1809,Z1809⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7240 u74 74) u101 101),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z262,Z4733,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5827,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6712,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u114 114),(R (R Z7403 u77 77) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4979,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1397,Z6068,Z1397,Z1397⟩,⟨Z2233,Z6925,Z2233,Z2233⟩,⟨Z3222,Z7520,Z3222,Z3222⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5198,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1573 32),Z6260,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R Z7078 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,(R Z7709 u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5638,Z1095,Z1095⟩,⟨Z1848,Z6524,Z1848,Z1848⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7296 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u5 Z302 5),Z4773,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1283,Z5865,Z1283,Z1283⟩,⟨Z2113,(R Z6782 u77 77),Z2113,Z2113⟩,⟨Z3032,(R Z7435 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z548,Z5057,Z548,Z548⟩,⟨(R u32 Z1419 32),Z6114,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R Z6951 u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7543 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z5261,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1605 96),(R Z6308 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2465 48),Z7100,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3560,Z7763,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3880,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 Z1139 118),Z5694,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),Z6576,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 Z2873 116),Z7317,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z346,Z4844,Z346,Z346⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨Z2164,(R Z6810 u101 101),Z2164,Z2164⟩,⟨(R u116 Z3087 116),(R Z7457 u77 77),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z588,Z5087,Z588,Z588⟩,⟨(R u96 Z1458 96),Z6162,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,Z6991,Z2327,Z2327⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩,⟨⟨(R u50 Z901 50),Z5306,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1653 96),(R Z6348 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R Z7150 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,(R Z7812 u101 101),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z189,Z4464,Z189,Z189⟩,⟨(R u85 Z1190 85),Z5733,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2021,(R Z6628 u101 101),Z2021,Z2021⟩,⟨Z2959,Z7359,Z2959,Z2959⟩⟩,⟨⟨Z380,Z4915,Z380,Z380⟩,⟨Z1360,Z6022,Z1360,Z1360⟩,⟨Z2203,Z6887,Z2203,Z2203⟩,⟨(R Z3153 u117 117),(R Z7486 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u5 Z632 5),Z5141,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1521 32),(R Z6208 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7015 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3428,Z7617,Z3428,Z3428⟩⟩,⟨⟨Z967,Z5436,Z967,Z967⟩,⟨Z1753,Z6392,Z1753,Z1753⟩,⟨(R u113 Z2616 113),(R Z7202 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1025 116),Z5576,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1815,Z6444,Z1815,Z1815⟩,⟨(R u118 Z2780 118),(R Z7253 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z288,Z4744,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5831,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6724,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z7409 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z518,Z4994,Z518,Z518⟩,⟨Z1402,Z6086,Z1402,Z1402⟩,⟨Z2237,(R Z6935 u77 77),Z2237,Z2237⟩,⟨Z3235,Z7527,Z3235,Z3235⟩⟩,⟨⟨Z735,Z5217,Z735,Z735⟩,⟨(R u32 Z1577 32),Z6268,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2430 112),Z7082,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3505,Z7732,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u54 54),Z5661,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u116 Z1856 116),Z6534,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2831,(R Z7300 u77 77),Z2831,Z2831⟩⟩,⟨⟨(R u5 Z314 5),Z4783,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1292,Z5871,Z1292,Z1292⟩,⟨Z2131,(R Z6786 u77 77),Z2131,Z2131⟩,⟨Z3047,(R Z7441 u77 77),Z3047,Z3047⟩⟩,⟨⟨Z557,Z5063,Z557,Z557⟩,⟨(R u32 Z1430 32),Z6126,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z6957,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7549,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z5266,Z777,Z777⟩,⟨(R u32 Z1629 32),(R Z6316 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),Z7125,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3579,(R Z7769 u101 101),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z4124,Z175,Z175⟩,⟨Z1155,Z5699,Z1155,Z1155⟩,⟨Z1983,Z6592,Z1983,Z1983⟩,⟨(R u113 Z2924 113),Z7322,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4861,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1337,Z5990,Z1337,Z1337⟩,⟨Z2170,(R Z6840 u101 101),Z2170,Z2170⟩,⟨Z3105,(R (R Z7461 u77 77) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z600,Z5105,Z600,Z600⟩,⟨Z1479,(R Z6172 u74 74),Z1479,Z1479⟩,⟨(R Z2344 u77 77),Z6997,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,Z7595,Z3352,Z3352⟩⟩,⟨⟨Z923,Z5332,Z923,Z923⟩,⟨(R u96 Z1657 96),Z6362,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z7174 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z193,Z4512,Z193,Z193⟩,⟨Z1194,Z5744,Z1194,Z1194⟩,⟨(R Z2025 u101 101),Z6646,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u50 Z2963 50),(R Z7370 u101 101),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z401,Z4925,Z401,Z401⟩,⟨Z1376,(R Z6036 u74 74),Z1376,Z1376⟩,⟨Z2209,Z6898,Z2209,Z2209⟩,⟨Z3158,Z7492,Z3158,Z3158⟩⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨(R u32 Z1532 32),(R Z6226 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7040 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7690,Z3436,Z3436⟩⟩,⟨⟨(R Z983 u81 81),Z5508,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1762 u114 114),Z6400,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2661 116),(R Z7208 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1034 116),Z5586,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1822,Z6498,Z1822,Z1822⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7265 u74 74) u101 101),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z293,Z4751,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5838,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z6738,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7414 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5007,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1406,Z6096,Z1406,Z1406⟩,⟨Z2241,(R Z6939 u77 77),Z2241,Z2241⟩,⟨Z3254,(R Z7531 u101 101),Z3254,Z3254⟩⟩,⟨⟨Z739,Z5236,Z739,Z739⟩,⟨(R u32 Z1581 32),Z6286,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z7087 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3514,(R Z7741 u101 101),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z139,Z3871,Z139,Z139⟩,⟨(R u85 Z1126 85),Z5682,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1866,Z6556,Z1866,Z1866⟩,⟨(R Z2835 u117 117),(R Z7306 u77 77),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z331,Z4796,Z331,Z331⟩,⟨(R Z1304 u81 81),Z5956,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2136,(R Z6792 u77 77),Z2136,Z2136⟩,⟨Z3051,(R (R Z7445 u77 77) u101 101),Z3051,Z3051⟩⟩,⟨⟨Z561,Z5068,Z561,Z561⟩,⟨(R u96 Z1444 96),Z6134,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z6968,Z2295,Z2295⟩,⟨Z3320,Z7564,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6324 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z7133,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,(R Z7775 u101 101),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z181,Z4212,Z181,Z181⟩,⟨(R u85 Z1177 85),Z5706,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1993,(R Z6602 u101 101),Z1993,Z1993⟩,⟨(R u113 Z2933 113),Z7343,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4900,Z356,Z356⟩,⟨Z1348,(R Z5998 u101 101),Z1348,Z1348⟩,⟨(R Z2184 u74 74),(R Z6859 u101 101),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3121,(R (R Z7467 u77 77) u101 101),Z3121,Z3121⟩⟩,⟨⟨Z616,Z5120,Z616,Z616⟩,⟨Z1499,(R Z6182 u74 74),Z1499,Z1499⟩,⟨Z2348,(R Z7001 u101 101),Z2348,Z2348⟩,⟨Z3395,Z7603,Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5362,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6369 u101 101),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7192 u74 74) u77 77),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4648,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1206 32),Z5752,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2029 u101 101),Z6690,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2973,(R Z7376 u101 101),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),Z4931,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z6044 u77 77),Z1383,Z1383⟩,⟨Z2224,(R (R Z6909 u74 74) u101 101),Z2224,Z2224⟩,⟨(R Z3182 u54 54),Z7498,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z680,Z5173,Z680,Z680⟩,⟨(R u96 Z1546 96),Z6238,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7058,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,Z7696,Z3456,Z3456⟩⟩,⟨⟨(R Z988 u81 81),Z5526,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6412,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),(R Z7214 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5603,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1844 u52 52),Z6508,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2796,(R Z7275 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u69 69),Z4757,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5856,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6763 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7420 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z5030,Z541,Z541⟩,⟨Z1410,(R Z6104 u74 74),Z1410,Z1410⟩,⟨(R u48 Z2259 48),(R Z6945 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3261,Z7537,Z3261,Z3261⟩⟩,⟨⟨Z749,Z5246,Z749,Z749⟩,⟨(R u96 Z1601 96),(R Z6296 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),Z7093,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3553,(R Z7747 u101 101),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5686,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1962 118),Z6566,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨Z336,Z4828,Z336,Z336⟩,⟨Z1313,Z5966,Z1313,Z1313⟩,⟨Z2155,Z6803,Z2155,Z2155⟩,⟨(R Z3077 u52 52),(R Z7451 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u96 Z1451 96),Z6142,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,Z6985,Z2313,Z2313⟩,⟨Z3328,Z7579,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5302,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6340 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),(R Z7137 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,(R Z7799 u101 101),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z185,Z4352,Z185,Z185⟩,⟨(R u85 Z1186 85),Z5723,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2009,(R Z6618 u101 101),Z2009,Z2009⟩,⟨(R u113 Z2939 113),Z7352,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z375,Z4908,Z375,Z375⟩,⟨(R Z1356 u74 74),Z6014,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2188 u74 74),Z6881,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7473 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z622,Z5132,Z622,Z622⟩,⟨(R u85 Z1507 85),(R Z6198 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2352 48),(R Z7009 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3413,(R Z7609 u101 101),Z3413,Z3413⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5391,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u50 Z1729 50),Z6374,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2612 113),(R (R Z7198 u74 74) u77 77),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩,⟨⟨⟨Z247,Z4696,Z247,Z247⟩,⟨(R u32 Z1216 32),Z5823,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6702,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,(R Z7398 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z471,Z4942,Z471,Z471⟩,⟨Z1390,Z6058,Z1390,Z1390⟩,⟨Z2229,(R Z6915 u74 74),Z2229,Z2229⟩,⟨(R u118 Z3201 118),Z7513,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u96 Z1556 96),Z6250,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),(R Z7072 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,Z7703,Z3465,Z3465⟩⟩,⟨⟨Z997,Z5559,Z997,Z997⟩,⟨Z1797,(R Z6420 u101 101),Z1797,Z1797⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7224 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1019 116),Z5565,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1812,Z6438,Z1812,Z1812⟩,⟨(R u118 Z2774 118),(R Z7245 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z263,Z4734,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5828,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6720,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u114 114),(R Z7404 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4981,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1398,(R Z6070 u101 101),Z1398,Z1398⟩,⟨Z2234,Z6929,Z2234,Z2234⟩,⟨Z3223,Z7521,Z3223,Z3223⟩⟩,⟨⟨(R Z721 u77 77),Z5203,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1574 32),(R Z6262 u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R Z7079 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R Z7710 u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u21 21),Z5649,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1850 116),Z6526,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7297 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z308,Z4774,Z308,Z308⟩,⟨Z1284,Z5867,Z1284,Z1284⟩,⟨Z2119,(R Z6783 u77 77),Z2119,Z2119⟩,⟨Z3041,(R (R Z7436 u77 77) u101 101),Z3041,Z3041⟩⟩,⟨⟨Z550,Z5058,Z550,Z550⟩,⟨(R u32 Z1420 32),Z6116,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z6952,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7544 u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z5263,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1606 96),(R Z6310 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),Z7104,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3561,Z7766,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3881,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1140 118),Z5695,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1972 u101 101),Z6586,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7318,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R Z347 u69 69),Z4848,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1330,Z5980,Z1330,Z1330⟩,⟨Z2165,Z6829,Z2165,Z2165⟩,⟨(R u116 Z3092 116),(R Z7458 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z590,Z5091,Z590,Z590⟩,⟨Z1463,Z6164,Z1463,Z1463⟩,⟨Z2333,Z6992,Z2333,Z2333⟩,⟨Z3339,(R Z7589 u101 101),Z3339,Z3339⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5309,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1654 96),Z6350,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2512 113),(R Z7151 u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,(R Z7815 u101 101),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z190,Z4468,Z190,Z190⟩,⟨Z1191,Z5738,Z1191,Z1191⟩,⟨Z2022,Z6640,Z2022,Z2022⟩,⟨(R u50 Z2960 50),Z7360,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨Z1368,Z6026,Z1368,Z1368⟩,⟨Z2204,(R Z6893 u101 101),Z2204,Z2204⟩,⟨(R Z3155 u117 117),(R Z7487 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u5 Z633 5),Z5143,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1522 32),(R Z6218 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z7021,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3430,Z7630,Z3430,Z3430⟩⟩,⟨⟨Z968,Z5459,Z968,Z968⟩,⟨Z1756,Z6394,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7204 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),Z5580,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1817,Z6446,Z1817,Z1817⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7257 u74 74) u101 101),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z289,Z4745,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5834,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6728,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z7410 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z519,Z4996,Z519,Z519⟩,⟨Z1403,Z6090,Z1403,Z1403⟩,⟨Z2238,(R Z6936 u77 77),Z2238,Z2238⟩,⟨Z3248,Z7528,Z3248,Z3248⟩⟩,⟨⟨Z736,Z5221,Z736,Z736⟩,⟨(R u32 Z1578 32),Z6280,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),Z7084,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R Z7733 u101 101),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3867,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1122 85),Z5667,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1858 116),(R Z6538 u101 101),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2832,(R Z7303 u77 77),Z2832,Z2832⟩⟩,⟨⟨(R u5 Z315 5),Z4786,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1293,Z5872,Z1293,Z1293⟩,⟨Z2133,(R Z6789 u77 77),Z2133,Z2133⟩,⟨Z3048,(R Z7442 u77 77),Z3048,Z3048⟩⟩,⟨⟨Z558,Z5064,Z558,Z558⟩,⟨(R u32 Z1431 32),Z6128,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6958,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7550,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5267,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),(R (R Z6318 u77 77) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2475 112),Z7128,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3595,(R Z7772 u101 101),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,⟨Z1166,Z5700,Z1166,Z1166⟩,⟨Z1988,Z6594,Z1988,Z1988⟩,⟨(R u113 Z2927 113),(R Z7324 u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4862,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1338,Z5994,Z1338,Z1338⟩,⟨Z2176,(R Z6848 u101 101),Z2176,Z2176⟩,⟨Z3108,(R (R Z7464 u77 77) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z611,Z5115,Z611,Z611⟩,⟨Z1485,(R (R Z6174 u74 74) u77 77),Z1485,Z1485⟩,⟨(R (R Z2345 u77 77) u101 101),Z6998,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3363,Z7596,Z3363,Z3363⟩⟩,⟨⟨Z926,Z5342,Z926,Z926⟩,⟨(R u96 Z1658 96),Z6364,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7188 u74 74) u77 77),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3653⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4536,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1199,Z5745,Z1199,Z1199⟩,⟨(R Z2026 u101 101),Z6648,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u50 Z2964 50),(R Z7373 u101 101),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z403,Z4926,Z403,Z403⟩,⟨Z1377,Z6038,Z1377,Z1377⟩,⟨Z2217,(R Z6904 u74 74),Z2217,Z2217⟩,⟨(R Z3179 u54 54),(R Z7493 u101 101),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z677,Z5147,Z677,Z677⟩,⟨(R u32 Z1533 32),(R Z6228 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z7043 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7693,Z3437,Z3437⟩⟩,⟨⟨(R Z984 u81 81),Z5511,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1763 u114 114),Z6406,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2662 116),(R Z7211 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z5591,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1825,Z6500,Z1825,Z1825⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7269 u74 74) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z294 u69 69),Z4752,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1250,Z5849,Z1250,Z1250⟩,⟨(R u112 Z2074 112),(R Z6740 u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7415 u77 77) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5014,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,Z6098,Z1407,Z1407⟩,⟨(R u48 Z2248 48),(R Z6942 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3255,Z7532,Z3255,Z3255⟩⟩,⟨⟨Z740,Z5237,Z740,Z740⟩,⟨(R u32 Z1582 32),Z6288,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),Z7088,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3515,(R Z7744 u101 101),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3872,Z141,Z141⟩,⟨(R u85 Z1127 85),Z5683,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6558,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2836 u117 117),Z7307,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z332,Z4797,Z332,Z332⟩,⟨(R Z1305 u81 81),Z5958,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2144,Z6795,Z2144,Z2144⟩,⟨Z3052,(R Z7446 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z562,Z5069,Z562,Z562⟩,⟨(R u96 Z1445 96),Z6136,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,Z6982,Z2305,Z2305⟩,⟨Z3322,Z7565,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5291,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),(R Z6334 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z7134,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3616,Z7781,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z182,Z4224,Z182,Z182⟩,⟨(R u85 Z1178 85),Z5707,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1994,(R Z6604 u101 101),Z1994,Z1994⟩,⟨(R u113 Z2934 113),(R Z7345 u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,Z4903,Z359,Z359⟩,⟨Z1351,(R Z5999 u101 101),Z1351,Z1351⟩,⟨(R Z2185 u74 74),(R Z6860 u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7470 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z5122,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1501 85),(R Z6184 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2349 48),Z7002,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7604,Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5363,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1712,(R Z6370 u101 101),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7193 u74 74) u77 77),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4656,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1209 32),Z5785,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6692,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2975,Z7380,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z447 65),Z4932,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z6046,Z1385,Z1385⟩,⟨Z2225,(R Z6910 u74 74),Z2225,Z2225⟩,⟨(R Z3184 u54 54),Z7499,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z681,Z5178,Z681,Z681⟩,⟨(R u96 Z1547 96),Z6240,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7060 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,(R Z7697 u101 101),Z3460,Z3460⟩⟩,⟨⟨Z989,Z5529,Z989,Z989⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2672 116),(R Z7217 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3858,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5610,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1845,Z6518,Z1845,Z1845⟩,⟨Z2797,(R Z7276 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R Z298 u69 69),Z4758,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5859,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6764 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z7421 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z542,Z5042,Z542,Z542⟩,⟨Z1411,Z6108,Z1411,Z1411⟩,⟨(R u48 Z2260 48),Z6948,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3262,Z7538,Z3262,Z3262⟩⟩,⟨⟨Z767,Z5250,Z767,Z767⟩,⟨(R u96 Z1602 96),(R Z6298 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2458 48),Z7094,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3555,Z7751,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5690,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1967 118),(R Z6570 u101 101),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2865 u52 52),(R Z7312 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z343,Z4831,Z343,Z343⟩,⟨Z1315,Z5968,Z1315,Z1315⟩,⟨Z2156,Z6804,Z2156,Z2156⟩,⟨(R Z3078 u52 52),(R Z7452 u77 77),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z567,Z5077,Z567,Z567⟩,⟨(R u96 Z1452 96),Z6144,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,Z6988,Z2314,Z2314⟩,⟨Z3331,(R Z7580 u101 101),Z3331,Z3331⟩⟩,⟨⟨Z883,Z5303,Z883,Z883⟩,⟨(R u96 Z1650 96),(R Z6342 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),(R Z7145 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,(R Z7800 u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z186,Z4444,Z186,Z186⟩,⟨(R u85 Z1187 85),Z5727,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2010,(R Z6620 u101 101),Z2010,Z2010⟩,⟨Z2946,Z7353,Z2946,Z2946⟩⟩,⟨⟨Z377,Z4909,Z377,Z377⟩,⟨(R Z1357 u74 74),Z6016,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2189,Z6883,Z2189,Z2189⟩,⟨Z3138,(R Z7483 u77 77),Z3138,Z3138⟩⟩,⟨⟨(R u5 Z626 5),Z5134,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u85 Z1510 85),(R Z6200 u74 74),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2359 48),(R Z7012 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3418,(R Z7610 u101 101),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5411,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6376,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2613 113),(R (R Z7199 u74 74) u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4708,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1218 32),Z5824,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6704,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z7400 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z472,Z4946,Z472,Z472⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨Z2230,Z6922,Z2230,Z2230⟩,⟨(R u118 Z3202 118),(R Z7514 u101 101),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u96 Z1557 96),Z6252,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),(R Z7073 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,Z7704,Z3467,Z3467⟩⟩,⟨⟨(R Z1014 u52 52),Z5560,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1798,Z6422,Z1798,Z1798⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7225 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1022 116),Z5572,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z6440,Z1813,Z1813⟩,⟨(R u118 Z2775 118),(R (R Z7249 u74 74) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z285,Z4740,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5829,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6721,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u114 114),(R Z7407 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4986,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1400,Z6074,Z1400,Z1400⟩,⟨Z2235,(R Z6932 u77 77),Z2235,Z2235⟩,⟨Z3228,(R Z7523 u101 101),Z3228,Z3228⟩⟩,⟨⟨(R Z723 u74 74),Z5207,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),(R Z6264 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R Z7080 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R Z7711 u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5652,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u116 Z1852 116),Z6528,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2822,(R Z7298 u77 77),Z2822,Z2822⟩⟩,⟨⟨Z309,Z4778,Z309,Z309⟩,⟨Z1286,Z5868,Z1286,Z1286⟩,⟨Z2121,(R Z6784 u77 77),Z2121,Z2121⟩,⟨Z3044,(R Z7437 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z551,Z5060,Z551,Z551⟩,⟨(R u32 Z1425 32),Z6118,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z6955,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7545 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z774 u77 77),Z5264,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1607 96),(R Z6312 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),Z7118,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,Z7767,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R u118 Z1141 118),Z5696,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z6588,Z1977,Z1977⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7319,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R Z348 u69 69),Z4849,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1333,Z5986,Z1333,Z1333⟩,⟨Z2167,(R Z6831 u101 101),Z2167,Z2167⟩,⟨(R u116 Z3093 116),(R Z7459 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z591,Z5097,Z591,Z591⟩,⟨Z1466,Z6166,Z1466,Z1466⟩,⟨(R Z2342 u101 101),(R Z6993 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3341,Z7590,Z3341,Z3341⟩⟩,⟨⟨Z920,Z5311,Z920,Z920⟩,⟨(R u96 Z1655 96),Z6352,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2513 113),Z7156,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3647,(R Z7816 u101 101),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z191,Z4492,Z191,Z191⟩,⟨Z1192,Z5742,Z1192,Z1192⟩,⟨Z2023,Z6642,Z2023,Z2023⟩,⟨(R u50 Z2961 50),(R Z7362 u101 101),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z391,Z4921,Z391,Z391⟩,⟨Z1374,Z6030,Z1374,Z1374⟩,⟨Z2205,Z6894,Z2205,Z2205⟩,⟨(R Z3156 u117 117),(R Z7488 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z634,Z5144,Z634,Z634⟩,⟨(R u32 Z1523 32),(R Z6222 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2373,Z7036,Z2373,Z2373⟩,⟨Z3433,Z7688,Z3433,Z3433⟩⟩,⟨⟨Z971,Z5501,Z971,Z971⟩,⟨(R Z1759 u114 114),Z6396,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 Z2659 116),(R Z7206 u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3831,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u116 Z1030 116),Z5583,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z6448,Z1818,Z1818⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7262 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z290,Z4746,Z290,Z290⟩,⟨(R u96 Z1242 96),Z5836,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6730,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z7412 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z522,Z4997,Z522,Z522⟩,⟨Z1404,Z6092,Z1404,Z1404⟩,⟨Z2239,(R Z6937 u77 77),Z2239,Z2239⟩,⟨Z3250,Z7529,Z3250,Z3250⟩⟩,⟨⟨Z737,Z5227,Z737,Z737⟩,⟨(R u32 Z1579 32),Z6282,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),Z7085,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3510,Z7734,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),Z5671,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1860 116),Z6542,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2833,(R Z7304 u77 77),Z2833,Z2833⟩⟩,⟨⟨(R u5 Z316 5),Z4792,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1299,Z5943,Z1299,Z1299⟩,⟨Z2134,(R Z6790 u77 77),Z2134,Z2134⟩,⟨Z3049,(R Z7443 u77 77),Z3049,Z3049⟩⟩,⟨⟨Z559,Z5066,Z559,Z559⟩,⟨(R u32 Z1432 32),Z6130,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z6963 u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7551,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5280,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R (R Z6320 u77 77) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),(R Z7129 u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,(R Z7773 u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,⟨Z1167,Z5702,Z1167,Z1167⟩,⟨Z1989,Z6596,Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z7325,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4863,Z353,Z353⟩,⟨Z1340,Z5996,Z1340,Z1340⟩,⟨Z2179,Z6855,Z2179,Z2179⟩,⟨Z3109,(R (R Z7465 u77 77) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R Z613 u74 74),Z5116,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),(R Z6178 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6999,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3393,(R Z7597 u101 101),Z3393,Z3393⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5353,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6366,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7189 u74 74) u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3654⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4632,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1201,Z5746,Z1201,Z1201⟩,⟨(R Z2027 u101 101),Z6650,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2965,(R Z7374 u101 101),Z2965,Z2965⟩⟩,⟨⟨Z404,Z4927,Z404,Z404⟩,⟨Z1380,Z6040,Z1380,Z1380⟩,⟨Z2219,(R Z6906 u74 74),Z2219,Z2219⟩,⟨(R Z3180 u54 54),Z7494,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z678,Z5150,Z678,Z678⟩,⟨(R u32 Z1534 32),(R Z6230 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z7045 u74 74) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7694,Z3439,Z3439⟩⟩,⟨⟨(R Z985 u81 81),Z5513,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u116 Z2663 116),(R Z7212 u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5597,Z1036,Z1036⟩,⟨Z1827,(R Z6502 u101 101),Z1827,Z1827⟩,⟨Z2787,(R (R Z7270 u74 74) u101 101),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u69 69),Z4755,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1254,Z5852,Z1254,Z1254⟩,⟨(R u112 Z2076 112),Z6741,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7416 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5015,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,Z6100,Z1408,Z1408⟩,⟨(R u48 Z2253 48),(R Z6943 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3258,Z7535,Z3258,Z3258⟩⟩,⟨⟨Z742,Z5240,Z742,Z742⟩,⟨(R u96 Z1599 96),Z6292,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),Z7091,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3528,(R Z7745 u101 101),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5684,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1924,Z6560,Z1924,Z1924⟩,⟨(R Z2837 u117 117),Z7309,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z333,Z4798,Z333,Z333⟩,⟨(R Z1306 u81 81),Z5960,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2145,(R Z6798 u101 101),Z2145,Z2145⟩,⟨(R Z3074 u52 52),(R Z7449 u77 77),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z563,Z5070,Z563,Z563⟩,⟨(R u96 Z1446 96),(R Z6138 u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,Z6983,Z2311,Z2311⟩,⟨Z3324,Z7566,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5297,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6336 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z7135,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3617,Z7795,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z183,Z4236,Z183,Z183⟩,⟨Z1181,Z5712,Z1181,Z1181⟩,⟨Z1996,(R Z6614 u101 101),Z1996,Z1996⟩,⟨(R u113 Z2936 113),Z7346,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z366,Z4904,Z366,Z366⟩,⟨(R Z1354 u74 74),Z6002,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2186 u74 74),(R Z6861 u101 101),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3128 u57 57),(R Z7471 u77 77),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u5 Z620 5),Z5126,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u85 Z1503 85),(R Z6194 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2350 48),Z7007,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7605 u101 101),Z3399,Z3399⟩⟩,⟨⟨Z936,Z5368,Z936,Z936⟩,⟨(R u50 Z1724 50),(R Z6371 u101 101),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z7194 u74 74) u77 77) u101 101),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4664,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1210 32),Z5788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6696,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2979,Z7381,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z452 65),Z4940,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z6048,Z1388,Z1388⟩,⟨Z2226,(R Z6913 u74 74),Z2226,Z2226⟩,⟨(R u118 Z3189 118),Z7500,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z688,Z5183,Z688,Z688⟩,⟨(R u96 Z1548 96),Z6242,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7068 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3462,Z7701,Z3462,Z3462⟩⟩,⟨⟨Z992,Z5531,Z992,Z992⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6416,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2673 116),(R (R Z7219 u74 74) u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5627,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1846,Z6520,Z1846,Z1846⟩,⟨Z2807,(R Z7293 u77 77),Z2807,Z2807⟩⟩,⟨⟨Z299,Z4763,Z299,Z299⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5862,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6771 u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3028,(R Z7422 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z545,Z5053,Z545,Z545⟩,⟨Z1412,(R Z6110 u77 77),Z1412,Z1412⟩,⟨(R u48 Z2261 48),Z6949,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,(R Z7539 u101 101),Z3264,Z3264⟩⟩,⟨⟨Z768,Z5252,Z768,Z768⟩,⟨(R u96 Z1603 96),(R Z6300 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2462 48),Z7097,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3557,Z7752,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3877,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u118 Z1134 118),Z5692,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1968,(R Z6572 u101 101),Z1968,Z1968⟩,⟨(R (R Z2866 u52 52) u54 54),Z7313,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z344,Z4839,Z344,Z344⟩,⟨Z1316,(R Z5970 u77 77),Z1316,Z1316⟩,⟨Z2159,Z6805,Z2159,Z2159⟩,⟨(R u116 Z3080 116),(R (R Z7453 u77 77) u101 101),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z568,Z5078,Z568,Z568⟩,⟨(R u96 Z1456 96),Z6156,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z6989,Z2315,Z2315⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨Z894,Z5304,Z894,Z894⟩,⟨(R u96 Z1651 96),(R Z6344 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),(R Z7148 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3639,(R Z7801 u101 101),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z187,Z4452,Z187,Z187⟩,⟨(R u85 Z1188 85),Z5730,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2013,(R Z6622 u101 101),Z2013,Z2013⟩,⟨(R u50 Z2957 50),(R Z7354 u101 101),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z378,Z4910,Z378,Z378⟩,⟨(R Z1358 u74 74),Z6018,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2192,(R Z6884 u74 74),Z2192,Z2192⟩,⟨Z3144,(R Z7484 u77 77),Z3144,Z3144⟩⟩,⟨⟨(R u5 Z627 5),Z5137,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R Z1515 u77 77),(R (R Z6202 u74 74) u101 101),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2361 48),(R Z7013 u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R Z7611 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5414,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z6388,Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R (R Z7200 u74 74) u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4720,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1219 32),Z5825,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6706,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,(R Z7401 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z475,Z4947,Z475,Z475⟩,⟨Z1395,Z6064,Z1395,Z1395⟩,⟨Z2231,Z6923,Z2231,Z2231⟩,⟨Z3207,Z7515,Z3207,Z3207⟩⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨(R u96 Z1558 96),Z6254,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),(R (R Z7074 u77 77) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,(R Z7705 u101 101),Z3488,Z3488⟩⟩,⟨⟨(R Z1015 u52 52),Z5561,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1800,Z6424,Z1800,Z1800⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7238 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1024 116),Z5574,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1814,Z6442,Z1814,Z1814⟩,⟨(R u118 Z2776 118),(R Z7250 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z287,Z4741,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5830,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6723 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),(R Z7408 u77 77),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨Z1401,Z6076,Z1401,Z1401⟩,⟨Z2236,(R Z6933 u77 77),Z2236,Z2236⟩,⟨Z3234,Z7524,Z3234,Z3234⟩⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R u32 Z1576 32),Z6266,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R Z7081 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,Z7730,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5658,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u116 Z1854 116),Z6532,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2823,(R (R Z7299 u77 77) u101 101),Z2823,Z2823⟩⟩,⟨⟨Z310,Z4779,Z310,Z310⟩,⟨Z1290,Z5870,Z1290,Z1290⟩,⟨Z2130,(R (R Z6785 u77 77) u101 101),Z2130,Z2130⟩,⟨Z3046,(R Z7440 u77 77),Z3046,Z3046⟩⟩,⟨⟨Z554,Z5062,Z554,Z554⟩,⟨(R u32 Z1426 32),Z6120,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z6956,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7548,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z5265,Z775,Z775⟩,⟨(R u96 Z1608 96),(R Z6314 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R Z7120 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z174,Z3884,Z174,Z174⟩,⟨Z1148,Z5697,Z1148,Z1148⟩,⟨Z1978,Z6590,Z1978,Z1978⟩,⟨(R u113 Z2921 113),Z7321,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4854,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1335,Z5988,Z1335,Z1335⟩,⟨Z2168,Z6837,Z2168,Z2168⟩,⟨Z3101,(R Z7460 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z599,Z5100,Z599,Z599⟩,⟨Z1476,Z6168,Z1476,Z1476⟩,⟨(R (R Z2343 u77 77) u101 101),Z6994,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3351,Z7593,Z3351,Z3351⟩⟩,⟨⟨Z921,Z5312,Z921,Z921⟩,⟨(R u96 Z1656 96),Z6358,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2518 113),(R (R Z7173 u74 74) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,(R Z7817 u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z192,Z4496,Z192,Z192⟩,⟨Z1193,Z5743,Z1193,Z1193⟩,⟨(R Z2024 u101 101),Z6644,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2962,Z7367,Z2962,Z2962⟩⟩,⟨⟨Z392,Z4924,Z392,Z392⟩,⟨Z1375,(R Z6034 u74 74),Z1375,Z1375⟩,⟨Z2208,Z6897,Z2208,Z2208⟩,⟨(R Z3157 u117 117),Z7491,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u5 Z638 5),Z5145,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1531 32),(R Z6224 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R Z7689 u101 101),Z3434,Z3434⟩⟩,⟨⟨Z979,Z5505,Z979,Z979⟩,⟨(R Z1761 u114 114),Z6398,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u116 Z2660 116),(R (R Z7207 u74 74) u101 101),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z5585,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1820,Z6494,Z1820,Z1820⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7264 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z291,Z4750,Z291,Z291⟩,⟨(R u96 Z1244 96),Z5837,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6737,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7413 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z531,Z5001,Z531,Z531⟩,⟨Z1405,Z6094,Z1405,Z1405⟩,⟨Z2240,(R (R Z6938 u77 77) u101 101),Z2240,Z2240⟩,⟨Z3253,Z7530,Z3253,Z3253⟩⟩,⟨⟨Z738,Z5234,Z738,Z738⟩,⟨(R u32 Z1580 32),Z6284,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),Z7086,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3512,Z7739,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3869,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5681,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u116 Z1864 116),Z6554,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2834 u117 117),(R Z7305 u77 77),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z320,Z4794,Z320,Z320⟩,⟨(R Z1302 u81 81),Z5954,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2135,(R Z6791 u77 77),Z2135,Z2135⟩,⟨Z3050,(R Z7444 u77 77),Z3050,Z3050⟩⟩,⟨⟨Z560,Z5067,Z560,Z560⟩,⟨(R u96 Z1440 96),Z6132,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z6964,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3318,Z7563,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5286,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6322 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7130,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R Z7774 u101 101),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z180,Z4172,Z180,Z180⟩,⟨(R u85 Z1175 85),Z5704,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1990,Z6600,Z1990,Z1990⟩,⟨(R u113 Z2930 113),Z7329,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z4882,Z354,Z354⟩,⟨Z1342,(R Z5997 u101 101),Z1342,Z1342⟩,⟨Z2183,(R Z6856 u101 101),Z2183,Z2183⟩,⟨Z3115,(R (R Z7466 u77 77) u101 101),Z3115,Z3115⟩⟩,⟨⟨(R Z614 u74 74),Z5117,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u85 Z1497 85),(R Z6180 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7000,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3394,Z7602,Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5357,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7191 u74 74) u77 77),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3656⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4644,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1203 32),Z5749,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2028,Z6652,Z2028,Z2028⟩,⟨(R u50 Z2966 50),(R Z7375 u101 101),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z405,Z4929,Z405,Z405⟩,⟨Z1381,(R Z6042 u77 77),Z1381,Z1381⟩,⟨Z2223,(R Z6908 u74 74),Z2223,Z2223⟩,⟨Z3181,Z7497,Z3181,Z3181⟩⟩,⟨⟨Z679,Z5160,Z679,Z679⟩,⟨(R u32 Z1535 32),(R Z6234 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7054,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩,⟨⟨(R Z986 u81 81),Z5524,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6410,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2664 116),(R Z7213 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3856,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1070 85),Z5601,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1843 u52 52),(R Z6504 u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2795,(R (R Z7271 u74 74) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R Z296 u69 69),Z4756,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1255,Z5855,Z1255,Z1255⟩,⟨Z2083,(R (R Z6749 u74 74) u77 77),Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7419 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z539,Z5016,Z539,Z539⟩,⟨Z1409,(R Z6102 u74 74),Z1409,Z1409⟩,⟨(R u48 Z2254 48),(R Z6944 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,Z7536,Z3260,Z3260⟩⟩,⟨⟨Z748,Z5242,Z748,Z748⟩,⟨(R u96 Z1600 96),(R Z6294 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),Z7092,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,(R Z7746 u101 101),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5685,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1948 u54 54),Z6562,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2839 u117 117),Z7310,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z335,Z4818,Z335,Z335⟩,⟨Z1307,(R Z5964 u74 74),Z1307,Z1307⟩,⟨Z2146,Z6799,Z2146,Z2146⟩,⟨Z3075,(R Z7450 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z564,Z5071,Z564,Z564⟩,⟨(R u96 Z1450 96),(R Z6140 u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z6984 u101 101),Z2312,Z2312⟩,⟨Z3326,Z7578,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6338 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z7136,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,Z7796,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z184,Z4296,Z184,Z184⟩,⟨(R u85 Z1185 85),Z5720,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2001,(R Z6616 u101 101),Z2001,Z2001⟩,⟨(R u113 Z2937 113),Z7350,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z374,Z4905,Z374,Z374⟩,⟨Z1355,Z6004,Z1355,Z1355⟩,⟨(R Z2187 u74 74),(R Z6862 u101 101),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7472 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z621,Z5128,Z621,Z621⟩,⟨Z1505,(R Z6196 u74 74),Z1505,Z1505⟩,⟨(R u48 Z2351 48),Z7008,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R Z7608 u101 101),Z3412,Z3412⟩⟩,⟨⟨Z941,Z5375,Z941,Z941⟩,⟨(R u50 Z1726 50),(R Z6372 u101 101),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7195 u74 74) u77 77),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z4676,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7395,Z2984,Z2984⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4941,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1389,Z6050,Z1389,Z1389⟩,⟨Z2228,(R Z6914 u74 74),Z2228,Z2228⟩,⟨Z3194,Z7512,Z3194,Z3194⟩⟩,⟨⟨Z689,Z5184,Z689,Z689⟩,⟨(R u96 Z1549 96),Z6244,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z7069 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3464,Z7702,Z3464,Z3464⟩⟩,⟨⟨Z995,Z5534,Z995,Z995⟩,⟨Z1796,(R Z6418 u101 101),Z1796,Z1796⟩,⟨(R u116 Z2674 116),(R Z7223 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5633,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 Z1847 116),Z6522,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7294 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z4772,Z300,Z300⟩,⟨Z1281,Z5864,Z1281,Z1281⟩,⟨Z2110,(R Z6779 u77 77),Z2110,Z2110⟩,⟨Z3030,(R Z7434 u77 77),Z3030,Z3030⟩⟩,⟨⟨Z547,Z5056,Z547,Z547⟩,⟨(R u32 Z1414 32),(R Z6112 u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z6950,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7542 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z5259,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1604 96),(R Z6306 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2463 48),(R Z7099 u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3559,Z7753,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3878,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u118 Z1137 118),Z5693,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1969 118),Z6574,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7316,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z345,Z4843,Z345,Z345⟩,⟨Z1317,Z5974,Z1317,Z1317⟩,⟨Z2162,Z6808,Z2162,Z2162⟩,⟨(R u116 Z3086 116),(R Z7454 u77 77),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z579,Z5083,Z579,Z579⟩,⟨(R u96 Z1457 96),Z6160,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,Z6990,Z2319,Z2319⟩,⟨Z3335,Z7585,Z3335,Z3335⟩⟩,⟨⟨(R u50 Z898 50),Z5305,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1652 96),(R Z6346 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R Z7149 u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3642,(R Z7802 u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z188,Z4460,Z188,Z188⟩,⟨(R u85 Z1189 85),Z5731,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2020,(R Z6624 u101 101),Z2020,Z2020⟩,⟨Z2958,Z7355,Z2958,Z2958⟩⟩,⟨⟨Z379,Z4911,Z379,Z379⟩,⟨(R Z1359 u74 74),Z6020,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2201,(R Z6886 u77 77),Z2201,Z2201⟩,⟨(R Z3152 u117 117),(R Z7485 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z628,Z5139,Z628,Z628⟩,⟨(R u32 Z1520 32),(R Z6206 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R Z7014 u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,Z7616,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5417,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z6390,Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R (R Z7201 u74 74) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3699⟩⟩,⟨⟨⟨Z261,Z4732,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5826,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u114 114),(R Z7402 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z478,Z4971,Z478,Z478⟩,⟨Z1396,Z6066,Z1396,Z1396⟩,⟨Z2232,(R Z6924 u101 101),Z2232,Z2232⟩,⟨Z3211,Z7519,Z3211,Z3211⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5192,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1559 96),Z6258,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),(R Z7075 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3496,(R Z7708 u101 101),Z3496,Z3496⟩⟩,⟨⟨Z1017,Z5563,Z1017,Z1017⟩,⟨Z1808,Z6434,Z1808,Z1808⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7239 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32240 ok32240)
