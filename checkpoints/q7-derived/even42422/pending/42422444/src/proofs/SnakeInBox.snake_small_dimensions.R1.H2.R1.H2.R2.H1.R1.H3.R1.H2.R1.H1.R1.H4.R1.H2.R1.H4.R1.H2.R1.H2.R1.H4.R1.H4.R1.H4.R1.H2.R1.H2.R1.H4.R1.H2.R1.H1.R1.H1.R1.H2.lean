import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27253 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 945840589646340122) (lf 1335429) (lf 1335429)) (node (lf 3288702993) (lf 9002758786880050085908) (lf 3288702993) (lf 3288702993)) (node (lf 135254360342726) (lf 1126008766681628714) (lf 135254360342726) (lf 135254360342726)) (lf 3342661)) (node (node (lf 95668115996815) (lf 945830694041829384) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639157) (lf 9002749782979330211866) (lf 12416639157) (lf 12416639157)) (node (lf 16174882985) (lf 9076743947946906239044) (lf 16174882985) (lf 16174882985)) (lf 734170311808974864)) (node (node (lf 50031738740763) (lf 8707610877302113878028) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 9224470999834437779482) (lf 499761) (lf 499761)) (lf 140204444672183) (lf 981877088682983464)) (node (node (lf 10920724719606218129416) (lf 7748380186566983991310) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130305886871693) (lf 945847186716180518) (lf 130305886871693) (lf 130305886871693)) (lf 3350935) (lf 1080976071694614604))) (node (node (node (lf 40134926016521) (lf 8657944626) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 1062930883168059412) (lf 3959857203) (lf 3959857203)) (node (lf 67626072629275) (lf 909834881834975282) (lf 67626072629275) (lf 67626072629275)) (lf 3391829)) (node (node (lf 96766755176584) (lf 9076743914961557405704) (lf 96766755176584) (lf 96766755176584)) (node (lf 32439015923739) (lf 891797393312661530) (lf 32439015923739) (lf 32439015923739)) (node (lf 1639378441399271468) (lf 8707809067571555745862) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 774708756306296856)) (node (node (lf 103914386186381) (lf 945832893065084940) (lf 103914386186381) (lf 103914386186381)) (node (lf 178126521434181) (lf 90167335796772) (lf 178126521434181) (lf 178126521434181)) (lf 16712114361) (lf 810743601377476654)) (node (node (lf 32438747504683) (lf 7748515294555805351950) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893157006) (lf 7453367402570055188518) (lf 13893157006) (lf 13893157006)) (lf 3490065) (lf 1135023665269669972))) (node (node (node (lf 900812294652502148) (lf 6124949611188743929864) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702859460757) (lf 891794097462362132) (lf 134702859460757) (lf 134702859460757)) (node (lf 2072795) (lf 111058056986674) (lf 2072795) (lf 2072795)) (lf 3514795)) (node (node (lf 99516339658901) (lf 7748299120674179547148) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 1125984577425653786) (lf 4094074909) (lf 4094074909)) (node (lf 16175177905) (lf 9224434997425697816650) (lf 16175177905) (lf 16175177905)) (lf 810737553593761820)) (node (node (lf 270365) (lf 891789699415851020) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 8707745998485074772004) (lf 48933166964805) (lf 48933166964805)) (lf 9372081034555501002938) (lf 963869287243235380)) (node (node (lf 130304007577765) (lf 1107963581578461198) (lf 130304007577765) (lf 130304007577765)) (node (lf 1522266157846528083) (lf 8707809049979369701414) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3309861) (lf 9297933711458680799248))) (node (node (node (lf 774704907479523460) (lf 6125057697579801018376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802102669479) (lf 9076861015148939018260) (lf 135802102669479) (lf 135802102669479)) (node (lf 729169) (lf 1126034055449444402) (lf 729169) (lf 729169)) (lf 3449251)) (node (node (lf 14362787992) (lf 6125057699778824273932) (lf 14362787992) (lf 14362787992)) (node (lf 4228341815) (lf 909811794506760218) (lf 4228341815) (lf 4228341815)) (lf 136905641320629) (lf 810737553727979550)) (node (node (lf 1368103) (lf 9076897039547911536652) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228418) (lf 8707809048879858073636) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 139104664527037) (lf 981891933633462330)) (node (node (lf 34637770743823) (lf 738671706104954900) (lf 34637770743823) (lf 34637770743823)) (node (lf 16443416787) (lf 134148203626538) (lf 16443416787) (lf 16443416787)) (lf 3309875) (lf 9297969755648862617644)))) (node (node (node (node (lf 10000343173) (lf 1125984577425514522) (lf 10000343173) (lf 10000343173)) (node (lf 7583703057) (lf 891794094777778196) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 1126010965704917034) (lf 8120901717) (lf 8120901717)) (lf 3424585)) (node (node (lf 1187857) (lf 1107960283043086344) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 747682203894595610) (lf 12416622761) (lf 12416622761)) (node (lf 16107765928) (lf 9224434994127162933316) (lf 16107765928) (lf 16107765928)) (lf 810737552788455440)) (node (node (lf 119857371906203) (lf 76969169731596) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564849) (lf 7231871364596804927524) (lf 1564849) (lf 1564849)) (lf 1144050661371822262) (lf 810742501865848876)) (node (node (lf 11342766245) (lf 78068681359374) (lf 11342766245) (lf 11342766245)) (node (lf 15906480269) (lf 1107976775717437478) (lf 15906480269) (lf 15906480269)) (lf 3547567) (lf 954876383787122766))) (node (node (node (lf 1188989886728962057) (lf 1098986069003108385) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 29140480991253) (lf 1125981278890770452) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119123) (lf 1098986069003108402) (lf 16846119123) (lf 16846119123)) (lf 3359063)) (node (node (lf 417819) (lf 9224479997138087886856) (lf 417819) (lf 417819)) (node (lf 94905178124558541550665754) (lf 84669777657882) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135039063399416012) (lf 9224317901636362715206) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 900809545872900120)) (node (node (lf 10537312397) (lf 1107962482066341900) (lf 10537312397) (lf 10537312397)) (node (lf 954875284611965122) (lf 882795691481907236) (lf 954875284611965122) (lf 954875284611965122)) (lf 69827377979451) (lf 954858789453594670)) (node (node (lf 163831125229611) (lf 7748524301755060109326) (lf 163831125229611) (lf 163831125229611)) (node (lf 7583965263) (lf 9002893904764476096550) (lf 7583965263) (lf 7583965263)) (lf 3490073) (lf 1080983768276009050))) (node (node (node (lf 42333143965709) (lf 630578722004631560) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925844) (lf 7748542319452104507412) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1745053) (lf 1062964968028782642) (lf 1745053) (lf 1745053)) (lf 3342701)) (node (node (lf 117110136348821) (lf 9076464693983683182604) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 8707745992987516633114) (lf 8389107741) (lf 8389107741)) (node (lf 16443662547) (lf 9076861049233799479378) (lf 16443662547) (lf 16443662547)) (lf 918823944650850332)) (node (node (lf 1368227) (lf 7748542315054057996300) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039078920) (lf 7748524313849688014884) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 68727732084845) (lf 1135006073083625524)) (node (node (lf 130303739076749) (lf 693635709831168020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089990970819895490) (lf 9224317884044176670758) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3424553) (lf 7822194189957278826520))) (node (node (node (lf 918828892453707908) (lf 747672308289945608) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577454263) (lf 1125981278891261972) (lf 16577454263) (lf 16577454263)) (node (lf 1925283) (lf 891820485741428804) (lf 1925283) (lf 1925283)) (lf 3277179)) (node (node (lf 10330573028833030774792) (lf 7305649320498383061004) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 8707809043382299934746) (lf 4228309039) (lf 4228309039)) (lf 1135043461982863572) (lf 927848736225869854)) (node (node (lf 1324087980348211239) (lf 7748299121773691174926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535388921925) (lf 9224317882944665042980) (lf 44535388921925) (lf 44535388921925)) (lf 69827243729007) (lf 1144016570873266234)) (node (node (lf 97318524477583) (lf 7748371182666264117268) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470319253) (lf 909834881834975274) (lf 134704470319253) (lf 134704470319253)) (lf 3375425) (lf 6862999539014284247086)))) (node (node (node (node (lf 11074117765) (lf 91268122558502) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 81371242774548) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 1108000964973576234) (lf 8120901657) (lf 8120901657)) (lf 3260747)) (node (node (lf 82209907429036952849055752) (lf 891787500392595464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 7748380193164053757978) (lf 16711622825) (lf 16711622825)) (node (lf 16846250187) (lf 9076897070334237114436) (lf 16846250187) (lf 16846250187)) (lf 927848735286345744)) (node (node (lf 15944730714125) (lf 945832893065019404) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222612656) (lf 9002758795676143108132) (lf 104466222612656) (lf 104466222612656)) (lf 2039929) (lf 927836092177694764)) (node (node (lf 12416524455) (lf 882783596854001678) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 909818389160411174) (lf 43435743043599) (lf 43435743043599)) (lf 3244301) (lf 1135020368882270286))) (node (node (node (lf 110512261111941) (lf 108860309094470) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 8707745989688981749780) (lf 64325255864357) (lf 64325255864357)) (node (lf 16846119067) (lf 945864778902454322) (lf 16846119067) (lf 16846119067)) (lf 3473755)) (node (node (lf 1946361877) (lf 5682263784414951669772) (lf 1946361877) (lf 1946361877)) (node (lf 137451705696443) (lf 882790193923768346) (lf 137451705696443) (lf 137451705696443)) (node (lf 1135039063399170220) (lf 9076897071433748742214) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 981874339165716504)) (node (node (lf 10551960982613844549658) (lf 7748515293456293724172) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1630279) (lf 1062939679261081636) (lf 1630279) (lf 1630279)) (lf 1702429936633724986) (lf 819754099167117364)) (node (node (lf 59926403964965) (lf 9076689875064563744782) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 891803993067012134) (lf 5436448785) (lf 5436448785)) (lf 3473693) (lf 1135026963804553306))) (node (node (node (lf 1207006484530069517) (lf 6124985639985762959368) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 31339772796967) (lf 9224281845351552991252) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135026967093543068) (lf 1126015363751493682) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3457393)) (node (node (lf 954862087250813060) (lf 693631311784656908) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091067) (lf 7453376403172240179226) (lf 16980091067) (lf 16980091067)) (node (lf 1126035163149394130) (lf 1126015363751723090) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 954870333855924252)) (node (node (lf 160532187643941) (lf 8707809035685718540300) (lf 160532187643941) (lf 160532187643941)) (node (lf 13490495625) (lf 9076689887159191650340) (lf 13490495625) (lf 13490495625)) (lf 14020102025498824900668) (lf 927848737836482614)) (node (node (lf 1062946280693858444) (lf 7748326146669990330388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327135158341) (lf 1125991174495911974) (lf 64327135158341) (lf 64327135158341)) (lf 3244331) (lf 6641602578033813061672))) (node (node (node (lf 1215997190170869775) (lf 74770146476040) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655849) (lf 738675004102967322) (lf 3825655849) (lf 3825655849)) (node (lf 974959) (lf 7748542345840383574084) (lf 974959) (lf 974959)) (lf 3391869)) (node (node (lf 101715094446217) (lf 9002749775282748817420) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 9224317877447106904090) (lf 12819325087) (lf 12819325087)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 100066833784994) (lf 738668407570071566) (lf 100066833784994) (lf 100066833784994)) (node (lf 59928551661581) (lf 9224434976534976888868) (lf 59928551661581) (lf 59928551661581)) (lf 17114808510) (lf 981894680869027912)) (node (node (lf 96768768655502) (lf 9224110708565712601108) (lf 96768768655502) (lf 96768768655502)) (node (lf 134704470204565) (lf 1098986069003108394) (lf 134704470204565) (lf 134704470204565)) (lf 3506497) (lf 9372026973210245202010)))) (node (node (node (node (lf 13221798021) (lf 137447141097505) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 882786895388885012) (lf 11879653521) (lf 11879653521)) (node (lf 52232909840411) (lf 135247849963562) (lf 52232909840411) (lf 52232909840411)) (lf 3440973)) (node (node (lf 792713258540826760) (lf 7748542312855034740744) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34638576115755) (lf 9076545766473557393434) (lf 34638576115755) (lf 34638576115755)) (node (lf 68727060930605) (lf 909835983762571334) (lf 68727060930605) (lf 68727060930605)) (lf 1116982327450206224)) (node (node (lf 10478020867438799912972) (lf 1125976880844193804) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1728707) (lf 891802890870800420) (lf 1728707) (lf 1728707)) (lf 13872528070710259286072) (lf 1080958479508570156)) (node (node (lf 11342749833) (lf 1062927584633176078) (lf 11342749833) (lf 11342749833)) (node (lf 113813078204559) (lf 1098969576328544294) (lf 113813078204559) (lf 113813078204559)) (lf 3293455) (lf 1080980469741125716))) (node (node (node (lf 110512261243017) (lf 1108000964973576225) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025317) (lf 9224254823753788719124) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407790235) (lf 1107994367903711282) (lf 138003407790235) (lf 138003407790235)) (lf 3408225)) (node (node (lf 29139004497941) (lf 666609714020384780) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 1062934181702942746) (lf 4094124085) (lf 4094124085)) (node (lf 8523735087) (lf 9076743951245441122378) (lf 8523735087) (lf 8523735087)) (lf 734173611149213724)) (node (node (lf 105014032031887) (lf 9076680866765797359628) (lf 105014032031887) (lf 105014032031887)) (node (lf 113263121064130) (lf 1125990074983792676) (lf 113263121064130) (lf 113263121064130)) (lf 139105067163867) (lf 927840490224205876)) (node (node (lf 59926403915789) (lf 945833994456023054) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 7748542329347709157414) (lf 1728595) (lf 1728595)) (lf 3522847) (lf 1144052854756982908))) (node (node (node (lf 112710479126669) (lf 7748299118475156291592) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161703) (lf 9076743921558627172372) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087583) (lf 1126029657402867762) (lf 6376087583) (lf 6376087583)) (lf 3309941)) (node (node (lf 14429905049) (lf 7748326142271943819276) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 9076689881661633511450) (lf 12684992669) (lf 12684992669)) (node (lf 66528305913909) (lf 1108015258624966764) (lf 66528305913909) (lf 66528305913909)) (lf 1116982328255512604)) (node (node (lf 810742502202319010) (lf 9224317869750525509644) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 181424653697099) (lf 909817292064899108) (lf 181424653697099) (lf 181424653697099)) (lf 16980599021) (lf 918836589504331834)) (node (node (lf 26941189349415) (lf 9076491719979493965844) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 111055640870954) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 7527082324569524437036))) (node (node (node (lf 96217938927759) (lf 1107960283043020808) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 7453223280784909303834) (lf 8120639541) (lf 8120639541)) (node (lf 974887) (lf 9224281871739832057924) (lf 974887) (lf 974887)) (lf 3506557)) (node (node (lf 32437673631771) (lf 747674507313201164) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 1098962979259269146) (lf 17114325175) (lf 17114325175)) (lf 8523800631) (lf 927833893154439208)) (node (node (lf 31338833174565) (lf 747675606824828942) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 91262820892710) (lf 130305886871749) (lf 130305886871749)) (lf 1056889) (lf 954875282128011340)) (node (node (lf 3288719405) (lf 7305658332095684329492) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 945864778902454314) (lf 135804116164807) (lf 135804116164807)) (lf 3195205) (lf 945837291111456788))))) (node (node (node (node (node (lf 1597573) (lf 945840592800858138) (lf 1597573) (lf 1597573)) (node (lf 7583703085) (lf 9076545763175022510100) (lf 7583703085) (lf 7583703085)) (node (lf 5973401685) (lf 945866977925742634) (lf 5973401685) (lf 5973401685)) (lf 3162439)) (node (node (lf 113260302041231) (lf 1062924286098292744) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416639145) (lf 9076536759274302636058) (lf 12416639145) (lf 12416639145)) (node (lf 16711753897) (lf 9224317900536851087428) (lf 16711753897) (lf 16711753897)) (lf 734172510832263184)) (node (node (lf 6107389979) (lf 747674511339733004) (lf 6107389979) (lf 6107389979)) (node (lf 96718788214909369626001440) (lf 9224480007033692536858) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905775308983) (lf 1080956280485314600)) (node (node (lf 97318121824421) (lf 8707610878401625505806) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480325) (lf 1062940778772643878) (lf 15906480325) (lf 15906480325)) (lf 3449251) (lf 1117004868713644108))) (node (node (node (lf 40134926082057) (lf 134148203626529) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378133375436881971) (lf 81371242840084) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12765696389844703002650) (lf 945863679390810162) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424597)) (node (node (lf 221205) (lf 9224317867551502254088) (lf 221205) (lf 221205)) (node (lf 67623924949035) (lf 909811792090578970) (lf 67623924949035) (lf 67623924949035)) (node (lf 132507057873069) (lf 945864780781600838) (lf 132507057873069) (lf 132507057873069)) (lf 810737553325326360)) (node (node (lf 10537361549) (lf 1062926485121548300) (lf 10537361549) (lf 10537361549)) (node (lf 178126521466949) (lf 1098968476816850980) (lf 178126521466949) (lf 178126521466949)) (lf 136905708437688) (lf 837765199141748782)) (node (node (lf 1342104577880981547) (lf 8707745986390446866446) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813011087502) (lf 7748515307749944885286) (lf 113813011087502) (lf 113813011087502)) (lf 3408153) (lf 1135023667417153620))) (node (node (node (lf 900812294652559497) (lf 630578717441228808) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322458773) (lf 9002902902068126203924) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794205) (lf 1098989367538040882) (lf 1794205) (lf 1794205)) (lf 3539297)) (node (node (lf 117108257235077) (lf 8707529812508821061644) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389107765) (lf 7305793443383040573466) (lf 8389107765) (lf 8389107765)) (node (lf 16175169712) (lf 1107996566927294538) (lf 16175169712) (lf 16175169712)) (lf 819744752848519196)) (node (node (lf 270361) (lf 9002902897670079692812) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 9002893903664964468772) (lf 40136939708425) (lf 40136939708425)) (lf 9372081034554964132026) (lf 981883685752750132)) (node (node (lf 130304007577741) (lf 6051225691885624573972) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 945847188595556390) (lf 120410953392339) (lf 120410953392339)) (lf 3326245) (lf 9371720687753653223440))) (node (node (node (lf 918820095555379332) (lf 738665109035188232) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577405111) (lf 9224434967738883866644) (lf 16577405111) (lf 16577405111)) (node (lf 12987084340326780502048) (lf 1126035154961088562) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3506553)) (node (node (lf 14362787998) (lf 738667307521572876) (lf 14362787998) (lf 14362787998)) (node (lf 4228341807) (lf 9002920919765170602010) (lf 4228341807) (lf 4228341807)) (lf 139104933028021) (lf 837759151492251678)) (node (node (lf 30239724216359) (lf 9224470992137856385036) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173263995074) (lf 945846089083928612) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16980549821) (lf 1080966176089964602)) (node (node (lf 61026049810447) (lf 7231862348601457147924) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916693) (lf 135247849472042) (lf 14295916693) (lf 14295916693)) (lf 3359031) (lf 9371756731943835041836)))) (node (node (node (node (lf 11074084997) (lf 1125984577896005658) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 909808493555695636) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 1062964968028782634) (lf 5973385241) (lf 5973385241)) (lf 3162443)) (node (node (lf 9346855575561) (lf 7748515291257270468616) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 7231871359099246788634) (lf 12416622745) (lf 12416622745)) (node (lf 16644636840) (lf 1098986069003452484) (lf 16644636840) (lf 16644636840)) (lf 837759150552727568)) (node (node (lf 119859250954395) (lf 882782497342308364) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 7305658340891777351716) (lf 1548473) (lf 1548473)) (lf 1117028513516011702) (lf 837764099630121004)) (node (node (lf 97318121824393) (lf 882783596853936142) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062962225558880396) (lf 1125991174495354918) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3211529) (lf 963883583041880142))) (node (node (node (lf 110510650499205) (lf 945864778902454305) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412517) (lf 7305793440084505690132) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698569883) (lf 1107993268392067122) (lf 14698569883) (lf 14698569883)) (lf 3424599)) (node (node (lf 679963) (lf 7305550241306580729868) (lf 679963) (lf 679963)) (node (lf 138001394393243) (lf 1098962979258712090) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135039063399415980) (lf 1098987168515080262) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 918823944382414872)) (node (node (lf 12684861589) (lf 1125976880844259340) (lf 12684861589) (lf 12684861589)) (node (lf 918844288368394372) (lf 891802890870865956) (lf 918844288368394372) (lf 918844288368394372)) (lf 68727731871803) (lf 981880387217866798)) (node (node (lf 1417261) (lf 8707754993589701623822) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 9076680881059448520742) (lf 5436465169) (lf 5436465169)) (lf 3375389) (lf 1080983770423492698))) (node (node (node (lf 42334217707533) (lf 639585917232857096) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296204436) (lf 8707773011286746021908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2072781) (lf 115456103563314) (lf 2072781) (lf 2072781)) (lf 3285391)) (node (node (lf 810733705035423876) (lf 9224038646573628030988) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685107381) (lf 882790196742488090) (lf 12685107381) (lf 12685107381)) (node (lf 16846348531) (lf 9224435001823744327762) (lf 16846348531) (lf 16846348531)) (lf 927831143905607708)) (node (node (lf 1351717) (lf 8707773006888699510796) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8707755005684329529380) (lf 13490512069) (lf 13490512069)) (lf 14020102025499227619436) (lf 1144013272338382900)) (node (node (lf 130304812884109) (lf 7231817312605183361044) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970954113218) (lf 9003074048749571244070) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3457321) (lf 6420241642551826022428))) (node (node (node (lf 1171471) (lf 7231871349203642138632) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 9076897043945958047764) (lf 16577388711) (lf 16577388711)) (node (lf 1990851) (lf 9002902928456405270596) (lf 1990851) (lf 1990851)) (lf 3309947)) (node (node (lf 84628054252200188107194376) (lf 7453223273088327909388) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 945840591525789722) (lf 8523341855) (lf 8523341855)) (lf 1135043461982863540) (lf 981874339568369694)) (node (node (lf 100617059377319) (lf 9076464695083194810382) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 1062939679395774500) (lf 59928551710789) (lf 59928551710789)) (lf 115457138711704186097745982) (lf 918844286085726280)) (node (node (lf 105015105872015) (lf 8707601874500905631764) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443416773) (lf 945863679390810154) (lf 16443416773) (lf 16443416773)) (lf 3408193) (lf 7896044232040197341236)))) (node (node (node (node (lf 13221601413) (lf 108856349114401) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 1098959680723828756) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1126015363751493674) (lf 1794139) (lf 1794139)) (lf 3293515)) (node (node (lf 79724190736521) (lf 9002902895471056437256) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 8707610884998695272474) (lf 16711622809) (lf 16711622809)) (node (lf 137454793089226) (lf 9224471022924181962820) (lf 137454793089226) (lf 137454793089226)) (lf 954852740864573456)) (node (node (lf 85835946946058649289785356) (lf 1062926485121482764) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 9076545771971115532324) (lf 1614019) (lf 1614019)) (lf 13872528070710259515480) (lf 954857689941966892)) (node (node (lf 11342766217) (lf 891790796242960398) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556239) (lf 945847186716246054) (lf 61028197556239) (lf 61028197556239)) (lf 3293453) (lf 1144027568137027662))) (node (node (node (lf 92919001391241) (lf 115456103563297) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299813) (lf 882786898207604756) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 1062958370958917682) (lf 138003407855819) (lf 138003407855819)) (lf 3539291)) (node (node (lf 3557007381) (lf 6051198665889813790732) (lf 3557007381) (lf 3557007381)) (node (lf 137451571470490) (lf 891797393312727066) (lf 137451571470490) (lf 137451571470490)) (node (lf 7584210991) (lf 9224480031222948347974) (lf 7584210991) (lf 7584210991)) (lf 981891931351760920)) (node (node (lf 86441664369572614550798350) (lf 8707745985290935238668) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5302198343) (lf 90167335862308) (lf 5302198343) (lf 5302198343)) (lf 140204713140467) (lf 837768497676632116)) (node (node (lf 59926403964941) (lf 9224263827654508593166) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 9002902911963730853926) (lf 7583965257) (lf 7583965257)) (lf 3490077) (lf 1144034163059310682))) (node (node (node (lf 1207006484530167821) (lf 666607514997129224) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 34638307680295) (lf 8707809040083765051412) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087639) (lf 129749754937394) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 954862087519248516) (lf 7231817308207136849932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685058221) (lf 7748524308352129875994) (lf 12685058221) (lf 12685058221)) (node (lf 2007157) (lf 9076897078030818508882) (lf 2007157) (lf 2007157)) (lf 963859940924637212)) (node (node (lf 160532187676709) (lf 945832894944395276) (lf 160532187676709) (lf 160532187676709)) (node (lf 110514207752328) (lf 9224263839749136498724) (lf 110514207752328) (lf 110514207752328)) (lf 139105067245805) (lf 954863187500105782)) (node (node (lf 1062952877965025420) (lf 8707556838504631844884) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 46734814781461) (lf 9224480013630762303526) (lf 46734814781461) (lf 46734814781461)) (lf 3309867) (lf 9297942734051098345516))) (node (node (node (lf 1216014782356914191) (lf 945830694041763848) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639543) (lf 738675004639838234) (lf 8120639543) (lf 8120639543)) (node (lf 909383) (lf 8707773037675025088580) (lf 909383) (lf 909383)) (lf 3416479)) (node (node (lf 101165338624136) (lf 9076536751577721241612) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325179) (lf 1062934181837635610) (lf 17114325179) (lf 17114325179)) (lf 8121147447) (lf 810740302842593320)) (node (node (lf 100067236438178) (lf 7305649321597894688782) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249124497688531386380) (lf 1107975676206366756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114775742) (lf 1117002669690388552)) (node (node (lf 104465417232526) (lf 747678904822841364) (lf 104465417232526) (lf 104465417232526)) (node (lf 1098995421161226388) (lf 1107993268392067114) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522881) (lf 891789696731193356)))) (node (node (node (node (lf 7231862348606289805445) (lf 108856349179937) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686377) (lf 891794094777843732) (lf 16174686377) (lf 16174686377)) (node (lf 67626072694859) (lf 1108019656671526954) (lf 67626072694859) (lf 67626072694859)) (lf 3457357)) (node (node (lf 79724123619464) (lf 8707809033486695284744) (lf 79724123619464) (lf 79724123619464)) (node (lf 67624193450035) (lf 9224119719063502241818) (lf 67624193450035) (lf 67624193450035)) (node (lf 62129722466349) (lf 9002920943954426413126) (lf 62129722466349) (lf 62129722466349)) (lf 1134996725959720976)) (node (node (lf 86322065875085) (lf 882782497342373900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 909817289648717860) (lf 1613893) (lf 1613893)) (lf 13872528070710125068344) (lf 1116987276527599660)) (node (node (lf 11879653513) (lf 78072707956750) (lf 11879653513) (lf 11879653513)) (node (lf 13893189830) (lf 1107976775717503014) (lf 13893189830) (lf 13893189830)) (lf 3408145) (lf 1080980471888609364))) (node (node (node (lf 756688309946753156) (lf 135247849963553) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702591025301) (lf 7453376399873705295892) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 1126008766681628722) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440993)) (node (node (lf 46731190542357) (lf 7231790286609372577804) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 84669777723418) (lf 4094124077) (lf 4094124077)) (node (lf 111225898279995991998988336) (lf 9224317903835385970762) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 756694358065217564)) (node (node (lf 12819095695) (lf 7453376395475658784780) (lf 12819095695) (lf 12819095695)) (node (lf 117661167575234) (lf 7305793448880598712356) (lf 117661167575234) (lf 117661167575234)) (lf 140204578660539) (lf 927848737702264884)) (node (node (lf 90673421238059478307651596) (lf 9002956941965119864846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033618231379) (lf 909818391576526886) (lf 50033618231379) (lf 50033618231379)) (lf 3178789) (lf 6641602564839673528336))) (node (node (node (lf 112711552868493) (lf 9002677715489687502856) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437260579666835947558) (lf 9224317874148572020756) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6376054863) (lf 134148204118066) (lf 6376054863) (lf 6376054863)) (lf 3252619)) (node (node (lf 14429905055) (lf 8707556834106585333772) (lf 14429905055) (lf 14429905055)) (node (lf 16980091053) (lf 9224263834251578359834) (lf 16980091053) (lf 16980091053)) (node (lf 68727329169461) (lf 9224471044914414518380) (lf 68727329169461) (lf 68727329169461)) (lf 1134996726765027356)) (node (node (lf 774711505958748292) (lf 9003074034455920082956) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 181425459003467) (lf 9002920925262728740900) (lf 181425459003467) (lf 181425459003467)) (lf 139105067180221) (lf 954865386523361338)) (node (node (lf 34637770743847) (lf 9224065672569438814228) (lf 34637770743847) (lf 34637770743847)) (node (lf 12544308436063486623764) (lf 115454224252970) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162419) (lf 7600869300864496861228))) (node (node (node (lf 113810124972175) (lf 882780298319118344) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 7748371185964799000602) (lf 3825541145) (lf 3825541145)) (node (lf 581671) (lf 8707809066472044118084) (lf 581671) (lf 581671)) (lf 3539325)) (node (node (lf 50029859676187) (lf 7231871351402665394188) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 1107970178648227866) (lf 12819226783) (lf 12819226783)) (lf 69826975031351) (lf 927848736896958504)) (node (node (lf 22542605918217) (lf 7231871352502177021966) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 882796790993469478) (lf 112713566560397) (lf 112713566560397)) (lf 1056881) (lf 954875284275494988)) (node (node (lf 3288719401) (lf 7748380189865518874644) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 1062958370958917674) (lf 14430134471) (lf 14430134471)) (lf 3227973) (lf 1098959680723755028))))) (node (node (node (node (node (lf 13020446852) (lf 84669777584154) (lf 13020446852) (lf 13020446852)) (node (lf 3288670225) (lf 81367216242708) (lf 3288670225) (lf 3288670225)) (node (lf 5973401673) (lf 1062960569982205994) (lf 5973401673) (lf 5973401673)) (lf 3211591)) (node (node (lf 113261375783055) (lf 74774173073416) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639129) (lf 9224110711864247484442) (lf 12416639129) (lf 12416639129)) (node (lf 16644964552) (lf 9003074065242245660740) (lf 16644964552) (lf 16644964552)) (lf 756694357259911184)) (node (node (lf 120409073901723) (lf 9002758782482003574796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 747687700915863588) (lf 1564861) (lf 1564861)) (lf 140204310192311) (lf 1134999476013858856)) (node (node (lf 101716168335525) (lf 747675610851360782) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758931085) (lf 91266847424550) (lf 13758931085) (lf 13758931085)) (lf 3482023) (lf 1135019267223158860))) (node (node (node (lf 1188989885655154697) (lf 137447141163041) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 1098959680723894292) (lf 1482805) (lf 1482805)) (node (lf 12765696389844702937114) (lf 1062957271447273522) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490133)) (node (node (lf 417813) (lf 1107960283043577864) (lf 417813) (lf 417813)) (node (lf 67623924949019) (lf 945840589646413850) (lf 67623924949019) (lf 67623924949019)) (node (lf 139104396091565) (lf 9002956972751445442630) (lf 139104396091565) (lf 139104396091565)) (lf 837759151089598488)) (node (node (lf 12684861595) (lf 76973196328972) (lf 12684861595) (lf 12684861595)) (node (lf 112713432342661) (lf 1107975676205809700) (lf 112713432342661) (lf 112713432342661)) (lf 2056315) (lf 918829992434565166)) (node (node (lf 163830319906859) (lf 882783599672721422) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465229) (lf 8707745999584586399782) (lf 5436465229) (lf 5436465229)) (lf 3424537) (lf 981902377450422358))) (node (node (node (lf 1155085) (lf 630578717978099720) (lf 1155085) (lf 1155085)) (node (lf 846777897163456660) (lf 9076689878363098628116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1745101) (lf 1107996566926999602) (lf 1745101) (lf 1745101)) (lf 3178861)) (node (node (lf 117110136316053) (lf 666609718046916620) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 7453367395972985421850) (lf 4094009373) (lf 4094009373)) (node (lf 16577896691) (lf 1062964968163213394) (lf 16577896691) (lf 16577896691)) (lf 837759151358033948)) (node (node (lf 270353) (lf 9076689873965052117004) (lf 270353) (lf 270353)) (node (lf 44535120437257) (lf 9076680879959936892964) (lf 44535120437257) (lf 44535120437257)) (lf 9298289549712696230074) (lf 1080962877555081268)) (node (node (lf 103915460010125) (lf 6125012668180596998164) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380739748034) (lf 9002956955159259398182) (lf 981902380739748034) (lf 981902380739748034)) (lf 3211559) (lf 9371729694952907980816))) (node (node (node (lf 918828891648401540) (lf 9002749773083725561864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819292327) (lf 1098959680724385812) (lf 12819292327) (lf 12819292327)) (node (lf 1990891) (lf 7748524331441874059332) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 1253401) (lf 738667308058443788) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 9076707896060143026202) (lf 4228341791) (lf 4228341791)) (lf 136905641074869) (lf 878304192522305566)) (node (node (lf 3154452519) (lf 6124985643284297842702) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398212802) (lf 9002956954059747770404) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980484285) (lf 1116994973108994106)) (node (node (lf 61026049777679) (lf 7305649324896429572116) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 137447141163050) (lf 134704470319301) (lf 134704470319301)) (lf 3359035) (lf 7527109346167288709164)))) (node (node (node (node (lf 13221568645) (lf 91268122492966) (lf 13221568645) (lf 13221568645)) (node (lf 11879702697) (lf 945837291111530516) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 115456103563306) (lf 8120901705) (lf 8120901705)) (lf 3195211)) (node (node (lf 82208726765350394861289480) (lf 7453376393276635529224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 7305658335394219212826) (lf 16711622837) (lf 16711622837)) (node (lf 16846266603) (lf 1107993268392411204) (lf 16846266603) (lf 16846266603)) (lf 900809545336029200)) (node (node (lf 119859250970779) (lf 891789696731267084) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 7748380198661611896868) (lf 1548465) (lf 1548465)) (lf 1144050661371592886) (lf 900814494413422636)) (node (node (lf 11879653543) (lf 891790796242894862) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 882796790993535014) (lf 1695823) (lf 1695823)) (lf 3293449) (lf 981897979403911246))) (node (node (node (lf 92919001325701) (lf 945864782056669254) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987412501) (lf 7453367392674450538516) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119115) (lf 1126007667169984562) (lf 16846119115) (lf 16846119115)) (lf 3359067)) (node (node (lf 679987) (lf 7748272099076415275020) (lf 679987) (lf 679987)) (node (lf 138001528610971) (lf 1107970178647670810) (lf 138001528610971) (lf 138001528610971)) (node (lf 1080994218401956012) (lf 1107994367904038982) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 954852741401444376)) (node (node (lf 12684861581) (lf 7305793435686459179020) (lf 12684861581) (lf 12684861581)) (node (lf 954873085387358340) (lf 909817289648783396) (lf 954873085387358340) (lf 954873085387358340)) (lf 69827243499579) (lf 1080959579020197934)) (node (node (lf 26941055131685) (lf 891790798927478798) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 7453376409769309945894) (lf 5436448841) (lf 5436448841)) (lf 3391773) (lf 1117012565295038554))) (node (node (node (lf 42334217805837) (lf 7748272096877392019464) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 909808495971876884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1679517) (lf 1098993765584617522) (lf 1679517) (lf 1679517)) (lf 3375473)) (node (node (lf 954848893111279748) (lf 6051225687487578062860) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685107373) (lf 9002893898167406329882) (lf 12685107373) (lf 12685107373)) (node (lf 16577880275) (lf 1098993765584846930) (lf 16577880275) (lf 16577880275)) (lf 927848736091652124)) (node (node (lf 29140078370853) (lf 9002920912068589207564) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 891802893555384356) (lf 110514274869385) (lf 110514274869385)) (lf 14020102025499227619388) (lf 837769597188259894)) (node (node (lf 846773498580074636) (lf 7305604288900155785236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1098969576329035814) (lf 1744981) (lf 1744981)) (lf 3162411) (lf 6641602571436743295004))) (node (node (node (lf 25840603766799) (lf 7305658325498614562824) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 9224470996535902896148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1990819) (lf 9076689904751377694788) (lf 1990819) (lf 1990819)) (lf 3342715)) (node (node (lf 10268876937) (lf 7748371178268217606156) (lf 10268876937) (lf 10268876937)) (node (lf 12819325111) (lf 9002956948562189631514) (lf 12819325111) (lf 12819325111)) (lf 1117027414004367540) (lf 1134996726899245086)) (node (node (lf 819750800968704162) (lf 6125012664882062114830) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 42336231399437) (lf 9003074047650059616292) (lf 42336231399437) (lf 42336231399437)) (lf 17114808566) (lf 927851487487967304)) (node (node (lf 855780697969049742) (lf 738671710131486740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295802005) (lf 1062957271447273514) (lf 14295802005) (lf 14295802005)) (lf 3440961) (lf 9371783757939645825076)))) (node (node (node (node (lf 11074183301) (lf 115457378631722) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 1107966880112787476) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905995) (lf 1099008059235991594) (lf 52232909905995) (lf 52232909905995)) (lf 3342667)) (node (node (lf 97316511015053) (lf 9076689871766028861448) (lf 97316511015053) (lf 97316511015053)) (node (lf 9150418326558640242840) (lf 747682207921127450) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1941613) (lf 9224480030123436720196) (lf 1941613) (lf 1941613)) (lf 981874338628845584)) (node (node (lf 10478020867438799962132) (lf 1098955282677317644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630403) (lf 90163309264932) (lf 1630403) (lf 1630403)) (lf 13872528070710259515448) (lf 963864889196724268)) (node (node (lf 11879653541) (lf 909805195020877838) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 1062940778772709414) (lf 61028197523471) (lf 61028197523471)) (lf 3326221) (lf 981901277938794580))) (node (node (node (lf 110511187435657) (lf 115457378861138) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987297813) (lf 9002893894868871446548) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 108859033698354) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 5704491029) (lf 6124985642184786214924) (lf 5704491029) (lf 5704491029)) (node (lf 137451705688218) (lf 909811792090644506) (lf 137451705688218) (lf 137451705688218)) (node (lf 69826572574767) (lf 8707809069770579001418) (lf 69826572574767) (lf 69826572574767)) (lf 1116982327987077144)) (node (node (lf 10671579279) (lf 882782500161093644) (lf 10671579279) (lf 10671579279)) (node (lf 1468220762757857351) (lf 1098968476816916516) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140204713140459) (lf 900818892459933748)) (node (node (lf 26941055082509) (lf 7748542316153569624078) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 9076689888258703278118) (lf 5436416017) (lf 5436416017)) (lf 3522845) (lf 1135039058432458864))) (node (node (node (lf 86321394720901) (lf 7305577260705321746440) (lf 86321394720901) (lf 86321394720901)) (node (lf 65425170161715) (lf 945837292990906388) (lf 65425170161715) (lf 65425170161715)) (node (lf 6376087631) (lf 1099008059235991602) (lf 6376087631) (lf 6376087631)) (lf 3506545)) (node (node (lf 12282224793) (lf 7305604284502109274124) (lf 12282224793) (lf 12282224793)) (node (lf 12685058205) (lf 8707755000186771390490) (lf 12685058205) (lf 12685058205)) (node (lf 68727597867093) (lf 9224471030620763357266) (lf 68727597867093) (lf 68727597867093)) (lf 981874339434151964)) (node (node (lf 99517413531813) (lf 9002956940865608237068) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 7748542328248197529636) (lf 1663051) (lf 1663051)) (lf 16980599029) (lf 981884785264377910)) (node (node (lf 1062952877763625100) (lf 693635713857699860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158293) (lf 107756703334442) (lf 64327135158293) (lf 64327135158293)) (lf 3326251) (lf 6862999537914772619308))) (node (node (node (lf 1216014783430656015) (lf 74774173007880) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825639465) (lf 7231862351899992031258) (lf 3825639465) (lf 3825639465)) (node (lf 909351) (lf 9002920942854914785348) (lf 909351) (lf 909351)) (lf 3441021)) (node (node (lf 1269787) (lf 9224110704167666089996) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 9003074042152501477402) (lf 12819292335) (lf 12819292335)) (lf 66528440148023) (lf 837761900606865448)) (node (node (lf 1384489) (lf 7748371179367729233934) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 1125990074984284196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1056895) (lf 1135017068199903304)) (node (node (lf 104465350049934) (lf 747678905359712276) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 1126007667169984554) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 891789700690919436)))) (node (node (node (node (lf 1122313) (lf 108860308766770) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 909808493555761172) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 1126034055449444394) (lf 50033349713947) (lf 50033349713947)) (lf 3359055)) (node (node (lf 96766755192972) (lf 945830695921139720) (lf 96766755192972) (lf 96766755192972)) (node (lf 34638576050203) (lf 84665751126042) (lf 34638576050203) (lf 34638576050203)) (node (lf 68726792233005) (lf 9076707920249398837318) (lf 68726792233005) (lf 68726792233005)) (lf 734172511369134104)) (node (node (lf 103914386186389) (lf 891789696731332620) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 945846087204552740) (lf 46734412161093) (lf 46734412161093)) (lf 16712130805) (lf 1135001675037114412)) (node (node (lf 12416524425) (lf 1107963581577969678) (lf 12416524425) (lf 12416524425)) (node (lf 113813011087502) (lf 1125991174495420454) (lf 113813011087502) (lf 113813011087502)) (lf 3440913) (lf 1117009266760155220))) (node (node (node (lf 900803498022609028) (lf 135248588226670) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915996881045) (lf 7748524305053594992660) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794261) (lf 945866977925742642) (lf 1794261) (lf 1794261)) (lf 3473761)) (node (node (lf 46732801187861) (lf 7305577262904345001996) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 1098962979258777626) (lf 4094124061) (lf 4094124061)) (node (lf 13577380161132323012656) (lf 9003074068540780544074) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 774708756574732316)) (node (node (lf 104464276209806) (lf 7748524300655548481548) (lf 104464276209806) (lf 104464276209806)) (node (lf 117661570228418) (lf 7453367401470543560740) (lf 117661570228418) (lf 117661570228418)) (lf 9372081034555501134042) (lf 954862087988478004)) (node (node (lf 90673421238059478307602444) (lf 9076743918260092289038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 9002920926362240368678) (lf 6107603027) (lf 6107603027)) (lf 3195173) (lf 6862963493724590800912))) (node (node (node (lf 112710479093893) (lf 9076464691784659927048) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544570728486) (lf 1062930883302752276) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6376054815) (lf 135247849963570) (lf 6376054815) (lf 6376054815)) (lf 3408249)) (node (node (lf 12215107736) (lf 9002704739286475030540) (lf 12215107736) (lf 12215107736)) (node (lf 16980091037) (lf 7748542322750639390746) (lf 16980091037) (lf 16980091037)) (node (lf 1675405039931916340) (lf 1108019656671527022) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 1144003926019784732)) (node (node (lf 810740302977712260) (lf 9224434963340837355532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 181425459019851) (lf 9076707901557701165092) (lf 181425459019851) (lf 181425459019851)) (lf 16980598973) (lf 963872585778118714)) (node (node (lf 25841409253391) (lf 6125057704176870785044) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486509076) (lf 129749620244522) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227955) (lf 7822230229749414133804))) (node (node (node (lf 113811198713999) (lf 891787497708077064) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 8707601877799440515098) (lf 8120639529) (lf 8120639529)) (node (lf 16712081609) (lf 945863681269973060) (lf 16712081609) (lf 16712081609)) (lf 3359103)) (node (node (lf 6107144219) (lf 7305658327697637818380) (lf 6107144219) (lf 6107144219)) (node (lf 17114325167) (lf 1125984577426145306) (lf 17114325167) (lf 17114325167)) (lf 7986667575) (lf 954855490918711336)) (node (node (lf 89462576903014139050622984) (lf 7305658328797149446158) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15906480331) (lf 891803990382428198) (lf 15906480331) (lf 15906480331)) (lf 3187075) (lf 981896879892283468)) (node (node (lf 7583703087) (lf 8707610881700160389140) (lf 7583703087) (lf 7583703087)) (node (lf 16577650899) (lf 108859033698346) (lf 16577650899) (lf 16577650899)) (lf 3260741) (lf 1098959681596850196))))) (node (node (node (node (node (lf 9463472261) (lf 84671053283354) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 882786895388819476) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 1098989367538040874) (lf 5973385289) (lf 5973385289)) (lf 3293511)) (node (node (lf 113261375897743) (lf 1098953083654127624) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622839) (lf 747682203357724698) (lf 16711622839) (lf 16711622839)) (node (lf 16644964520) (lf 9076861041537218084932) (lf 16644964520) (lf 16644964520)) (lf 774708755769425936)) (node (node (lf 102265185861787) (lf 9076545758776975998988) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564857) (lf 747687701452734500) (lf 1564857) (lf 1564857)) (lf 1144050661371822294) (lf 783720904101576748)) (node (node (lf 92919941079177) (lf 9076545759876487626766) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 1098969576328478758) (lf 130305886822541) (lf 130305886822541)) (lf 3514795) (lf 1144026466477916236))) (node (node (node (lf 1188989886728896521) (lf 945863679390810145) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 33538661834789) (lf 1107966880112853012) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569931) (lf 107759522054194) (lf 14698569931) (lf 14698569931)) (lf 3539285)) (node (node (lf 679957) (lf 9076897037348888281096) (lf 679957) (lf 679957)) (node (lf 67623924883483) (lf 1062934181702877210) (lf 67623924883483) (lf 67623924883483)) (node (lf 132507057627309) (lf 9076743949046417866822) (lf 132507057627309) (lf 132507057627309)) (lf 878304192119652376)) (node (node (lf 103914386137229) (lf 1098955282677383180) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 1125990074983727140) (lf 117111747289221) (lf 117111747289221)) (lf 69827377979483) (lf 927848737299611694)) (node (node (lf 163831125213227) (lf 7453376396575170412558) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436465225) (lf 882796793812254758) (lf 5436465225) (lf 5436465225)) (lf 3473689) (lf 1135024764781297750))) (node (node (node (lf 24740957921293) (lf 7748263089678137262088) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 9224263830953043476500) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2072789) (lf 1126010965704917042) (lf 2072789) (lf 2072789)) (lf 3244397)) (node (node (lf 117108525670533) (lf 9002677717688710758412) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107757) (lf 7748515301152875118618) (lf 8389107757) (lf 8389107757)) (node (lf 16846332147) (lf 9003074072938827055186) (lf 16846332147) (lf 16846332147)) (lf 900809546141335580)) (node (node (lf 1351843) (lf 9224263826554996965388) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 7453376408669798318116) (lf 48933166948361) (lf 48933166948361)) (lf 2072701) (lf 1116991674574110772)) (node (node (lf 130304812884133) (lf 693635709294297108) (lf 130304812884133) (lf 130304812884133)) (node (lf 1089988771796639938) (lf 9076743931454231822374) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3375401) (lf 6641602569237720039448))) (node (node (node (lf 918828892453732493) (lf 747672307753074696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322663) (lf 1107966880113344532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925315) (lf 8707755023276515573828) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 10330573028833030774804) (lf 7231862344203410636812) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341883) (lf 9224281848650087874586) (lf 8523341883) (lf 8523341883)) (lf 139104664330421) (lf 918823944785068062)) (node (node (lf 3691372583) (lf 7305577264003856629774) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 9076743930354720194596) (lf 1679437) (lf 1679437)) (lf 1139548161054703804) (lf 1135009371618508858)) (node (node (lf 91277957943850287122169870) (lf 7453223277486374420500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 891820483057057834) (lf 117112149942421) (lf 117112149942421)) (lf 3350935) (lf 7600977387255553949740)))) (node (node (node (node (lf 10000375941) (lf 91262820859937) (lf 10000375941) (lf 10000375941)) (node (lf 11879702673) (lf 1062930883167993876) (lf 11879702673) (lf 11879702673)) (node (lf 5973286937) (lf 1098993765584617514) (lf 5973286937) (lf 5973286937)) (lf 3244363)) (node (node (lf 82209907429036952849072140) (lf 7748524298456525225992) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 7453232287984164061210) (lf 12416524441) (lf 12416524441)) (node (lf 15906726091) (lf 1126007667170328644) (lf 15906726091) (lf 15906726091)) (lf 918823943845543952)) (node (node (lf 1286173) (lf 909804095509184524) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 747687705479266340) (lf 1515697) (lf 1515697)) (lf 1144050111280234678) (lf 918828892922937388)) (node (node (lf 101716168335497) (lf 945833992576647182) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556295) (lf 891803990382493734) (lf 61028197556295) (lf 61028197556295)) (lf 3178765) (lf 1135020366734786638))) (node (node (node (lf 110511187370117) (lf 108859033698337) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638464533) (lf 7748515297854340235284) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698504347) (lf 909835981346619442) (lf 14698504347) (lf 14698504347)) (lf 3391835)) (node (node (lf 1220629) (lf 8707502790911056789516) (lf 1220629) (lf 1220629)) (node (lf 104466222637210) (lf 1125984577425588250) (lf 104466222637210) (lf 104466222637210)) (node (lf 1135037413930401964) (lf 1126008766681956422) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 954870333587488792)) (node (node (lf 1302559) (lf 7453367388276404027404) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 945846087204618276) (lf 954875284410613892) (lf 954875284410613892)) (lf 1702428837122097210) (lf 1135002774548742190)) (node (node (lf 24741897609229) (lf 9002902898769591320590) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 7748524314949199642662) (lf 7583965261) (lf 7583965261)) (lf 3440925) (lf 1117012567442522202))) (node (node (node (lf 1206988891270283277) (lf 6051198663690790535176) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1499191) (lf 9002920916466635718676) (lf 1499191) (lf 1499191)) (node (lf 2072733) (lf 1108000964973576242) (lf 2072733) (lf 2072733)) (lf 3408241)) (node (node (lf 954862087519273109) (lf 693631311247785996) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107357) (lf 9224254827052323602458) (lf 12685107357) (lf 12685107357)) (node (lf 16846315731) (lf 1108000964973805650) (lf 16846315731) (lf 16846315731)) (lf 954852741669879836)) (node (node (lf 160531650773029) (lf 9224281840953506480140) (lf 160531650773029) (lf 160531650773029)) (node (lf 13490512009) (lf 9002902910864219226148) (lf 13490512009) (lf 13490512009)) (lf 14020102025499227553852) (lf 918834390481076278)) (node (node (lf 1062952877965025444) (lf 7453178241490100633620) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 48933972369477) (lf 1107976775717994534) (lf 48933972369477) (lf 48933972369477)) (lf 3195179) (lf 6641602572536254922782))) (node (node (node (lf 43433863553039) (lf 7748380183268449107976) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 9224480003735157653524) (lf 1515577) (lf 1515577)) (node (lf 133056612024482) (lf 9224263857341322543172) (lf 133056612024482) (lf 133056612024482)) (lf 3375485)) (node (node (lf 12416393365) (lf 8707601870102859120652) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 9076743924857162055706) (lf 12819325103) (lf 12819325103)) (lf 1135041812513849524) (lf 774711505823563816)) (node (node (lf 95668787273890) (lf 7748326143371455447054) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928551710733) (lf 9076861023945032040484) (lf 59928551710733) (lf 59928551710733)) (lf 140204511772862) (lf 954873083104755784)) (node (node (lf 104465417232550) (lf 9002749779680795328532) (lf 104465417232550) (lf 104465417232550)) (node (lf 16443416725) (lf 107759522054186) (lf 16443416725) (lf 16443416725)) (lf 3473729) (lf 9372062999808240975958)))) (node (node (node (node (lf 13221666949) (lf 7382319137) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 1125981278890704916) (lf 16174686381) (lf 16174686381)) (node (lf 67626341195859) (lf 1126029657402867754) (lf 67626341195859) (lf 67626341195859)) (lf 3391821)) (node (node (lf 97316510998665) (lf 9224263824355973709832) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 9002758790178584969242) (lf 1531963) (lf 1531963)) (node (lf 68727060930637) (lf 7748542346939895201862) (lf 68727060930637) (lf 68727060930637)) (lf 981891930814890000)) (node (node (lf 10478020867438799962124) (lf 1107962482066276364) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663171) (lf 882795691481841700) (lf 1663171) (lf 1663171)) (lf 113643749955258445950812216) (lf 981879287706239020)) (node (node (lf 101716168319113) (lf 945833992576712718) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 91266847490086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3211535) (lf 981901280086278228))) (node (node (node (lf 110512261177481) (lf 1098993765584617505) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973625493) (lf 9076680871163843870740) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855771) (lf 1098987168514752562) (lf 138003407855771) (lf 138003407855771)) (lf 3375457)) (node (node (lf 5704687637) (lf 666609713483513868) (lf 5704687637) (lf 5704687637)) (node (lf 1548349) (lf 945840589646479386) (lf 1548349) (lf 1548349)) (node (lf 62129856700463) (lf 945866979804856394) (lf 62129856700463) (lf 62129856700463)) (lf 1134996726496591896)) (node (node (lf 12819095707) (lf 9002893890470824935436) (lf 12819095707) (lf 12819095707)) (node (lf 118211393167559) (lf 1107975676205875236) (lf 118211393167559) (lf 118211393167559)) (lf 140204713140411) (lf 918833290969448500)) (node (node (lf 59926672416805) (lf 8707809036785230168078) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965201) (lf 9224263840848648126502) (lf 7583965201) (lf 7583965201)) (lf 3359007) (lf 1135043456478969976))) (node (node (node (lf 95118293082253) (lf 7453151213295266594824) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 9002956945263654748180) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604059) (lf 1108015258624950322) (lf 8523604059) (lf 8523604059)) (lf 3277173)) (node (node (lf 14429708441) (lf 7453178237092054122508) (lf 14429708441) (lf 14429708441)) (node (lf 16980091061) (lf 891797395997245466) (lf 16980091061) (lf 16980091061)) (node (lf 68727597867061) (lf 9224480037820018114642) (lf 68727597867061) (lf 68727597867061)) (lf 1080953531236483100)) (node (node (lf 99517145063557) (lf 9076743917160580661260) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 8707773020082839044132) (lf 50033081294923) (lf 50033081294923)) (lf 139105067245757) (lf 1135007172595253302)) (node (node (lf 1433647) (lf 9002704743684521541652) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 108856349179946) (lf 64327403610181) (lf 64327403610181)) (lf 3457325) (lf 7379508371979579588652))) (node (node (node (lf 1216014783430770703) (lf 1098953083654062088) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 7305649328194964455450) (lf 3825639449) (lf 3825639449)) (node (lf 974919) (lf 9076707919149887209540) (lf 974919) (lf 974919)) (lf 3473789)) (node (node (lf 2080612379) (lf 747674506776330252) (lf 2080612379) (lf 2080612379)) (node (lf 12819292319) (lf 9224434971037418749978) (lf 12819292319) (lf 12819292319)) (lf 8523800663) (lf 918826693899681832)) (node (node (lf 26940786663461) (lf 738668411596603406) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980293) (lf 9224471005331995918372) (lf 13758980293) (lf 13758980293)) (lf 1056893) (lf 927853686511222860)) (node (node (lf 1450033) (lf 7231871355800711905300) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822162) (lf 909835981346619434) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178821) (lf 882786895388745748)))) (node (node (node (node (lf 22541666230281) (lf 7382384673) (lf 22541666230281) (lf 22541666230281)) (node (lf 3691421747) (lf 945837291111596052) (lf 3691421747) (lf 3691421747)) (node (lf 67626072694811) (lf 891820483057057842) (lf 67626072694811) (lf 67626072694811)) (lf 3162451)) (node (node (lf 96766755192968) (lf 9002956938666584981512) (lf 96766755192968) (lf 96766755192968)) (node (lf 67624193450027) (lf 882790193923702810) (lf 67624193450027) (lf 67624193450027)) (node (lf 1639371844329504812) (lf 9224281872839343685702) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 756694357796782104)) (node (node (lf 10537361557) (lf 909804095509250060) (lf 10537361557) (lf 10537361557)) (node (lf 178125984563269) (lf 1062939679261016100) (lf 178125984563269) (lf 178125984563269)) (lf 16712130745) (lf 1144008874291871788)) (node (node (lf 6789194545579406164104) (lf 7305793436785970806798) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893189774) (lf 7305793449980110340134) (lf 13893189774) (lf 13893189774)) (lf 3457297) (lf 1117009268907638868))) (node (node (node (lf 900812294115631236) (lf 5682227753418909384712) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702859460773) (lf 8707754996888236507156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794253) (lf 1062960569982206002) (lf 1794253) (lf 1794253)) (lf 3490145)) (node (node (lf 86321931657349) (lf 7453151215494289850380) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107771) (lf 1107970178647736346) (lf 8389107771) (lf 8389107771)) (node (lf 13577380161132188794928) (lf 9076861044835752968266) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 783715955829489692)) (node (node (lf 270367) (lf 8707754992490189996044) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 7748515306650433257508) (lf 1646665) (lf 1646665)) (lf 9372081034555501134010) (lf 954870335466537012)) (node (node (lf 97318390243469) (lf 9224317870850037137422) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 9224281855247157641254) (lf 6107619411) (lf 6107619411)) (lf 3227941) (lf 7379472327789397770256))) (node (node (node (lf 112711552966797) (lf 7748326140072920563720) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639143) (lf 9003074038853966594068) (lf 12416639143) (lf 12416639143)) (node (lf 8523603999) (lf 137447141654578) (lf 8523603999) (lf 8523603999)) (lf 3424633)) (node (node (lf 14362591384) (lf 9224065668171392303116) (lf 14362591384) (lf 14362591384)) (node (lf 1564735) (lf 8707773014585280905242) (lf 1564735) (lf 1564735)) (node (lf 1675407238955171892) (lf 1126035154961088622) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 774708756708950046)) (node (node (lf 810742502000967812) (lf 1107962482066833420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 981897982156300482) (lf 9224281854147646013476) (lf 981897982156300482) (lf 981897982156300482)) (lf 16980549869) (lf 981886984287633466)) (node (node (lf 61026049810471) (lf 738671705568083988) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916741) (lf 7382384682) (lf 14295916741) (lf 14295916741)) (lf 3277107) (lf 8043591158634331406380))) (node (node (node (lf 113811198828687) (lf 909801896485994504) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 738675008666370074) (lf 8120639513) (lf 8120639513)) (node (lf 16712081577) (lf 9002956971651933814852) (lf 16712081577) (lf 16712081577)) (lf 3383707)) (node (node (lf 50031738724379) (lf 7748380185467472363532) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 9076897047244492931098) (lf 17114325151) (lf 17114325151)) (lf 140204444672215) (lf 954870334661230632)) (node (node (lf 10920688686960707141640) (lf 7453232281387094294542) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13758980237) (lf 909818389160345638) (lf 13758980237) (lf 13758980237)) (lf 3252619) (lf 981896882039767116)) (node (node (lf 3288703017) (lf 747678909386244116) (lf 3288703017) (lf 3288703017)) (node (lf 16577650887) (lf 1107994367903711274) (lf 16577650887) (lf 16577650887)) (lf 3293509) (lf 84671052791834))))))
set_option maxRecDepth 524288 in
private def p27253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370604580509b7f02b45994dbd814e27826ddc0ad165536e61b583d3064536de0ba814e9b6b0c7c6c3c5fb0c0217142e18d869b67164c2e94db182e605c40eb81751b5936be19f838d067136b60d28dab99fe053a6d4c4c70aaa15126d3c5c10ba6361a6d2cd9b06b9368e1b58cef99de0d626d0c1b106d6367e6cd83589b3b17ec31e84a09b37182c30a85bb1b1716046c3c14f1b0b06946b9c17503ae05ba6b8c3131a65354e00c832e9a9b051c6a94d4b828e34ca69ac11b021534561b783588cff046c339c00f01a518ee328863a8ccf0fc46b145b7827e16da330c1411a69044e0a081128cb715dc6a54657828235ca320c40b0c81194e0a08d708c4315dc310464b82823452323c40b1b1518d62bd8d868c6715dc6c2459f8af2167a2fac57b1a99179e0a086328a3715e428d45198af2146228ac5790a29144e2bc8512822f050408b41158282045208cc141023115ae2ba856a811b051404645178af2145a048c145012112fe2bd84be81d7050c07540e78286039a2a6c5770a9915462bb85508a9715dc2a5454f8aee153a25dc57b097516d62fa85b48b2b179c2ca45938c6a164a2c6c6350b19186e329861a8baf194c2eb462b8cc218aa311c6610c45182633086088c5f19cc31746178ce6185a316c67f0c59190e32586568c7b196c32345918cb616422c5c6670b15118e32184628c7718f423146398c76118a2f8c63908c50c0e2f883028bdf17bc1814d7d862633e2098c13f026104ce09f8132865b0064196415d828e05720e9c2cd03a5356e1618d7c811f05140474d4f8af6353a698c3131a6134de1448d369a3f0a2468f432b86260caa1b0c31706c10cbe189832e878f0c641e343c586320f12103c57b040d0ca6189832886770c5419d4339862a0ce21e4c31907910d9618b836482df05240b7435f862e0d7a1b1c31706c505c60a4817082e705240b9416d829205b20adc14702b505660a3815882bf051c0af465f8626356a2e4c6610b9117ce18184630cbe17ca2f4cb0d0bcb02b458342a986060aa42f285e88cd70c0c2fa85f28c2702b45b041f5826a020a0f8c1f1061207d22ecc67f0bb10f2e18c83ca8a630d74298866b0c25366609a810c9b2f0f4419045998c6a1662334c64b0cd1365600280c301bd364e0d881a69b2300b40704d8f88420d72336c13501c517562ea85310bce19b26c6c135010d181e30381a69b17050405d827b01d5362610a809c897b15ec25e4d8783fa12ea6c2c2c90a9d356e0068d5a9b070c741d683748b73050415e80ff022916de09884230b6e16e20aec01502b936060a28049023135fe0a082c5008e04626bec57709b615426bdc22b046a286a6bcc4c906320fa41e44d1183b634422d6c5ad0641190605d85ec8b43195432085a0811f08241db808e9aef005c0024d75801200126b9c6331ade15421a6c315001a0d341954d07828e341a6b8c2c90aa204546b7c6790b6719042d94d6d898a11ba6b5c31508dd16262c485b89a1f343c25f4d61828235826b4c409028209fc05d8d6181d6168c08a4d4b859215346a585168b4f09e40a084110172039a0bec17d0b4e172e32985ca8bdb050c6b040e9860603a42f685a58cc21692312c5ed060516760a180eb01221694330859c8b0f161c31245e38cfe178a6b3c14101f6116469481169acb198c2d4c6410b5135360fe84be8c670b2408c459f89ae35322c2c5850b3d16de2c486328b1f19fc2db457d8c1615f42c780529ac70c4c00b832e9ac303ac2d181189abf03b40704d459a8a0c826aec14702b9356e1a8832a9ab30c8c6a281509aaf001c0024d55863e16b66a2814e8b4716b433985a28ca316143284d5380220012301c3210bee180a6a8c0c30009353e10483b7097d353616185509a971974338c6730ce1188626a84090a360f6c310865c9a930c8c6a3c6010b86054a6a2c5c10bff18d42ff4d43899211ba018c0310009350600780049a7f04d40844cf186da33c269ec019000934ee1fd833c9a7308d40a94d37842605540cf433d862a0cf269acd29023134ce263846e83a7082c0e94d31887a10fc19745eb8bd60c0a697c313065934b60a38149033d34ae18a80048cbf162432145838b06197a694c4630b5a19cc31c41139a32044a310c6730c4118fe2c3863f08c519f633f867c96bf2da420e8b5e9a4f0a944844d25891a12ba691c21305a605540e64d21899611ba68fc1551a3b0b4c1234d1b891a11ba68cc5b30606161c2f84d1785da0aba332c3130cc933b61ac8ced034d19ae31a866a9a2b0b2468a45e58cfe179268ac577060604642f58d138ce616b2688c57b097a343e18186510ca617ba332c3e7079118de231862d0cfe18da314c67f0c51187633f861c8c8b1994322460799da0d6a2e8c6350c0d15fe2bf85d08b0316042ea4d0d8baa0c7c2c086009a170d74684cced0351165e33385969a0f0054002460f8cb6183a2e1c5810b85341618b801306f60cba681c1b11a03054c67fc5bb0b99187e2fb861e99fb0d2c2424cfb83be069267cc013000916ee33285ba99ef19942c745df8c96177a67ac093010933ce675835c99e30d6c677cce5063d33b62e98ceb8c6a184a674c35b19cf0c8c672c60b0bef19942fb4ce386d60c8a670c1b102a5181633386048ba317440d345c58cb617421d9c6670b89081e1d982070979) (q (ReplayFast.packedGroup 6 0xde47304e9f852603ca74ec21d0141128e25184c29d37049c74cc00f0195168e2d180e69d2f06cc6f98db3034937ee2198dfa9d2b10fc22283c89d2701a40318215013d0ad60c8826102e10ace15182a71391093615983050569092e126830b04953a4618b80048cb317fc32c456b85d615aa747c117011e16142d84e8d800e378a745c14900093a260d88db09d0f10841538d0a9d0b06cc1d54e8384fa146a740c11b00d1127e31e849e9cff16642e04e7d886a0d8a73dc1a900ef37f403b4e7981b60202739c00b1ce539de2d5858f026139d615181a89a1334241ac4e73830e056a69cc1af1a710eae1d583589ce305246904d479a8e0c7a2eac5d503510f061e883c09cdf0c540a4846e9cdb051c2374dab9b56069a6a7c02b014116866a785a1011d39ae0838055010133ce67985d29cd308ac1114e6787fe0cf2732c3ff067533e60a48cf89cc705246be4e61891e0d8272fc07f1cb139760c881709cb708442614e5985f604f272bc039051e03ca32ac4cf0ca9395610780a09ca70e3c1ac48c5827207ac04345958b2a1852318c6710bd50ea6238832d87520cb423b84bd9c1630d21d4c479016e394c00c801500220cb423b83a9014a29021d4c0a9099e0ee429284bd06d6382431881b3075206942fd81d7064637b41e68655152918c605288c4897b029451943a98c7a183c2e281b306de0d641d4835a884738240d343a988aa069424f81fd0752108c25e86510c61394e05b832d028e378a728c4371b69393e05289f89c1f0dac7074e2b85960aba6dfc4371b7d378e18c80049b730a2c140813d01b90cb605b8e2b1b720cb46f14dcf85a6082c188432d8312393c23b8ca3065a373c63e4e4f835606cc0ad801112a5393651e80a5186137560d981a49b9f0dac70481a49b7338ac23c8477016e373c00880151baa06cc6dc4dd5814e23126dcc0b71b9e005472781a50ba617fc6dc8e511ba9373e72781471c9a0c546e78189174e0dac70480a7034a27fc0d98d411205373e727815b1aba06ac0d28dcf1ca30dac7044dcf85a62e9c6f681710416373a727c019065a11dc726cbb11c970624724cded02b63574723c17104160b4c6e7c2811b9d39160568e43814e286a720c0a7143138fe1b7836b123538f61e88a009c770dbc1b588fa9c73085c2614e37814a28ba71ac5830a3518de31b84229c67028c52a4e31815224826eec39106b136e66348db914810cb618a801906963774196423984723572717c60b0bee338a716c0ad173138ae0eb80b71bda11e46f3cde7178538a60568e27814e27d26f9c1b300a137b60c4816e9b0f06cc6e043ab9be6185205bc471016d0d461a88dec816f02dc1d584771c162d3205bc3ab016e11dc0d884cf1c16389c634836b1b360d6c20983c9079a361c1914e2788ee385c1f38a41014a30d270bc4cf1c2d38961fd8de09c4714fc17c85729c270a1c2914d9f9c26018a1d5c0b70756367c5b14e2181522cba6cfc1b11b3e31f41b58477194638246d081a5071a075c19c816f067e05d46aa4d9f88ee328c0d8834b06720e346cf836706de0cac00980171c3f248405288c09c3b15fc2df4e1b899e000470cc32f087e0f2270bc4290791385605288b29c270b640e74e11965602944f24e0f86b638362098e0c816f11e405b4e0d87920f3419145b788b216da705c4291b7f0fec6da40b7816e2c3a32ac437079119361fd833a8b0f0f8c1e4420787ca0cba05bc3ab1b7e11e429281b106d602dc2e085bf0bfe33ac2e2863d063e0d641ad81a7034a127c1d3845503fa12f4326862d0206108a05bc1b106d6054c0a78e0b0ba617342ff8645063e0c8c250849f080e02dc26d820707b6161c32a4e0b8362069c0a98221172d38262e98daf8bfe33ac18f8daf06b1379623c8de49b7f11e46df4e07817203aa6fdc4cf079136fe6df8de49bd311dc23c8bae9b7f36fc1d583fb1bc711e45e14dbf9bc211e45d34db5899e0f2a694c0ad14e500962c580249063064412f8170905f048408343ab88e20eac6df463b815a23921d5c4711bd206c46f184771b6a366c0558c69106220bc56b836b014e36846fd863b06b6290414b81a50826105469a81d7128205bc0ba8193029e22442e085930bfe014c028831f0b720eac1a38d289c0b06340b74db59bd2378c0d88e051b360d641c68339067e36d46ea4e0586d60dbc6f48de302920c5405680a71432350448d4dfd8b32174a6f1cde91bc606c423b8dfd1c0702b461a4dfd86960ce41c68d9e9bc737a41b3836f08ee378c0a483131bf9378e1a5832b0026005c0568de29bfb33e46fe4e01815637fe0568ab29bfb02b448e463b86d6174c2e685ff19d616ec3228323063e18ec1ac4dfb86d606c40d38ced0ba617342ff8ceb0b761914191831f0c770d6c0a7849f079e0e9c10384150c7537e60288df78b2a18026fac33d06760e3419f8cee9bd311e46f44df38b0206922a1c34b067115062a184650a8137c60bd814e9bdf078c0d24ded801a34ba6f2c4771bc937ae1ac84b7093d37a62388de7815a2e5a6f2c4711761378e05388b89bc30d2c19d4ddf9a5e3776222832a9bb702b447c4dd98456054a6ebc31308dd37560568c269ba7029c5114dd1849e05d40b84dcf85ea0c426e6c1350101372e15582ad0621372632e86710a99371e0c1816e9b8b0e141974dc386de) (ReplayFast.packedGroup 6 0x2e0a817c3f9205140b605289f2a0570f9c814c0ad170140968128b80a04f0524812c0ad16f1408e5f781e516f540860ee81e317851cb6396870709321cba7dac3d11f69407e0ee81e517bd3d8608d8f60a00b00448024d0f8af6343a80ec1491ad93f4618b8fd08caf15dc32b4cad88f632b2746c1491d19406e08d8106a0330a2c1235017887234d280ac4c7091a39ba809c5530a7940461a7848a9a670c5c0a484911a65403e0c98170a01b0c546ba43cf86d20f3a7eac34f1fa93de60048f788007000c7254ff789c20d3c0c980091fed402e0a48e90a0130e6419e4edf898a3b7a692c5531a493e962488fa49eff12447bf500788e2327214ac19d052940166ae815f030a39ca801c26703d605ca800c6710aa13ffe262851d09d132b623a847919593ff620e8c089ff7107c64f4ff98aa612a27fbc16f1d8600fa7f3c48f1fcd17562b485d49feb0bfc2b94ff39e5213ba7f8c53d0a8a0bcc1574fc78aa63f1c7794fef8aa613ba6a5c4911a953fb60c4815a9fd70df41b14fe9854a305a7f3c37d085e0d8a7f2c36d035e181a7f1c41b0546342a5dfc41d177d3f8610a8f689fbf0e647334fdd84523d3a7edcfdb08ea11e460c4fdb970a11c45c44fd988f211d46674fd79fae11d42388a989faf2bec23c8a949f2b08ac78d45079f2a141a7bec2251ef93f5628e8f050be7122c10d84c2879f0f3c2f94fd38a3a1422276c4c509d93f462488d2089db14742764fcf82463a4a7e6c3ef09dd3f2e217835e9f933b546e74fc78a7a3f1617985729f8712447cd4fc186d637d27dfc2a1054a2c9a5a7c22d169d3ef612f8f469f7715c42874dd784e2375a7dccfb31b4d3ede0d881a49c5f38bc7534fb587b228327d9c36b1b5d189e2da86269f633e440a94faf8726328a7d6c1531f5736bc2e04fa988720e027d3cd6f0c653e9621c83629f472d3423a8b0a9f43127c1914f9f8126018a7cec54d1ade179a7cdc42d06fe0d8a7ccc2f503d93e5e1528c009f2b142c17c85709e470d841cc8f229f27188c1ed4f918b2617027c7c1b3034d3e361b881b900a53e2e11a8c549f1306bc6d84f8784d636c2316c62d0a9d3e0e1e98f829f0b0f4c1e88a5e9b0b06bc6c2845a942708ac1148a128c5b19bc31684249f070f445094f81887215127bfc43906c93df62a3863c9ef708a45074f79811200fa6d3c1b11b4d3dde1148f1a99c308a46704f7588e62e9a7b9c3d9198d127e24f85fa9ee3083c1884f6f80c2113403246598236033226ec65909b93db62228e929ed7085c10e80649ed30b4c0e74f2b9e5626027b3c24705aa03327b2c26b1d113d8e18682d505a63d8604f80608b1b16342e04f5f9daa091a7aec0ad13713d6e14580cc9eb315242974f578252033231ec153094218f42df4f55801e0e247a9c12900d13d4619983589e9f0a846c94f4d85fa14227a5c2ed06213d261768f489d67097c75981709e930bbc0b94f47831e05c27a2c3c71e8710f41e54f418252034a79fc26b02e13cf6107809e9e771804191416d82ea093c0b64f3999c615fc2fd4f3788ee267279ac2fd0ae13cce0e581c306213cc623989c188ee27024c2c98508e625f2797c34306413cb60ef898e9e5711d44dc4f29887a11141b14f2781e20102792c32119ca0d7278bcf17130100a60728028930f11dc4c34f23887e0d92754cee71d513c86054899682cb06940b2814e9e3f0d3c19d4f1d8456054278dc2a31b253c6615181a69b2706c46808d929e2f02b44bc4f15835601a2074c14301d1343e0a28d0e9baf05146eb4405874e101232bc2c90cad3bb60a38eec9d470b1c75146538aee194a77dc48f1df53b362088ecc9d03003c74044a38416128a754c4911d513c4e17f856e9e2309ac0b94f0f841607b2786c30f061a09126ebc2bb040219aa074c41104fe03a2687c209076e343a2e5c5ef0b960602299c5331bad3c2e26683fd07950e06247838106c53c261f28f0789920f22782c51d09093c0e28e84869e030e4c0f183aa8ad7117c2b54dc99b92146a315c6390c560fda77fc43f1b513bf677e89ef07a62d0a77ec3d107aa278a22dc1af029d1016202845b08c53bee1bc83629df30b4c1224ef785b63bd610581cc8c07180c19a4ef3891a131c2a985449de306cc1b786069ddf0f9c6b14eed83a21c3a775c465079537160098dc49dd313a414684ee9dcf133c74a4ee586961222771c1890911187e0dc814e87830f4430f83c09dc30e640414edf8a3a13aa73bce7702293b7608b8e350b5d3b6e22f82eb02653b66164854c9daf0b8c18140e78b4a039a76ac289050205c2769c1351b323b46221810689c30d3c19c41d5890e0a34270824883a3074418681d4873b0c5418b839c9d9f0c6418a84009d9b09fc28b4ecb838e07041884e73837e0714188461f8c3e0c821b0c39906c1391e1328172830f061c0058ded1aba391c7394ec99d920e4c1ca8c2e9d9331041c88c349d8f0bfc09e415782ae05ba762c189050e05c2761c20f00fa0272760c21109553afe17e85729d7b002c0cb815a9d77002c0cb8d5c9d7306240b84eb79c7e247a75ac343063d3ace14780dc9b6b10cc6da4eb1832605ba757c39306b93ab610982cd06213aae0c4848a9d5310cc1b14ea786d60d62281c5031c253a961fe84cd078d3a8e026849d1d43045c6b7854e8a0b0be4282856e9cc3))) (q (q (ReplayFast.packedGroup 6 0x3b760a39075009a1df43ac8ed794f214ac766c1af182d096608586d50db61b142958a6301462bda12ac8d709ca0fbc2698469088e111425784490292051c122826f05120a2c1408ed70db61b6435d869d0d8615dc163855103fe050c33a867b0cd6160c766825904aa2e5276bc14707de091414588d707c213942698469088e11142578001089201a421e82c51dae41d4026877d20f21e0a76bc7850d6e013405888c291af0fbc2728ed709a6111c2228001089201a40a39077058a41ec3c287b7009a235c1658245060e09bc14582af0d6e03d42088edc91af10f422387b1088a1e141f0844908d23ca46d4810b0ece2d7c07f836b11ad41ee2228447089241dc16283ef07c213942698469000201a421e8f29028e12743be878320f20b2c6d4810b0eb229e429580ff0372237a83cc147048a0c1c137828b0d5610446e485250a560ac43ac4f0d828e3c3283bc6db093a1b2283ac95120e702b44914ed788da00041f5832f089613a2715c5b9022a1c2c07a82f11c5507f60fe8ed6a0e30c341878248a0df005c1f38e18997f11dc65f4d5182920c6413583fd1d4a3544070506d8c02170c2fd85c51b0941ae0528a4aa097037c82580e2a0d304d406f4f2586860e447925067835e376281dc0ad17293cd608482cf056132f61b68358910f0fec7a2450d84d60ffc19d817302e2120c81d8f350a19219607680de90a732f41158b56831f062c0c78310909f214c4318865045a213a429d067110e08d44295067845608a442d50658abe13ba831c4c907ca3862830c319099e346a82fc34f007d416603d813d060a0c1c1849058a0bb02b454e505b95e20a8c55b4e7b83ba39ea558c0ad1561416604f809d07420c5468380ed001204a406580cd07de091a82bc0ab163941562488f22a0a70f446745051815a2c52827c37906960ca2826c1350cda037c825c28501e541260a98f919f223702823c48d1ce141161fc8e509b1f0e3c6c74f4b801e3d2a70ec1af1c3a116a821c009019941060048e8aa07f18541ac503d886a042281dc4cb0a1540e62e08df0a06f06bc6764d3d828e34f2193c32707913a161b781dd1d0940d6265848d1cd933ce67981a49ab3033411283cd1ab140ce58e80ab14e140c60c28170a05f40ac0b982fb062140b61b68ce8a05705c41068172a053062c0f4816ea04f159c2208f069ff708640504f71854e0a8c53947e5858a0af43f2462f8c5e2b447fd8c968c5f18bc654842115a518be20e841b15b510961ab85f10c5e1092353c467089a12ba352c6a50d4e001271ac2d9039920de17a8f70905308540e646e58dc61b940024827841e07ca3fcce350ce91fde3fb88270ff20f6441b47f7a04e1fdc1ea8828a04f0f441e987fa9ea70ff47284f0787c23c1a31ac0d9019d06ee10185d70ca206ec0ef86349e970dfc7a94f4385023d2a6e3c1e91b8d38f621e8ef2977f062479f41d39d96074a5afcb5f177e107420f8c78977f320c2108c7096bf2b3c563841b158929e65af8a8514f6106c53c4b5f96be108420f8b54951f2a3c5e48a9108422ee2547cbbf083e106c5474bbf977e2a6a6b3ca7d0a922a025c5cb8717462ea41ea89f6970f2e1c71e89fa970f0f641e98bc497070a2c06e4b7f843a0272582c2f504220c42251c18902b2128c6f64a8781e603721a2c14916f240a40a48345160a10ac5434b05829202a45bc480d87a61c4a321c36d06b517f617882b08a2304a4228428785020a1c27544df849a137615882f102110d161a2814916f202b45c08d7920590f0e08d8108868b05245bc902902920d145bd846d00020f7c70c434582922e1c5bc814708da000423480ad17020d141e683d9079227cc21f84291716110c220842b019a034c543824d05160a94123876705a6152481843458292051c5828b79170e0d1419f80ad170208ac19086010bfa170c321815309be0f0c05283e313e50f0e2a381ab029211b423483c9087e1de4257849d17050d1626e814916f2051c5828b87045611b40008ddf16f60d1439e83d107b22e044f983c9068f110c069434582920f0c4338b79028e2c145c3822b09ba1cd4000851116fa0ce46ef8b7b068e0d1440684690892111c2228f29087a1b043a4873716fe1d0c164836d11ee359c749806300f61b82288c149028e2c141e1886716f22e1c11584dd0e6a00041a18510878700040a483c30a23377c5bd43c389ba05240a38b05170e2de4115846d0a221cf41e190271e862e021e1c14916f240a40a48b79028e2c145c3822b09ba144439e800108d20f0c3a1902b007a01040ba8d5906ce0d8c5bf836d06ae23dc39c8093073d40ae0a48b7901da40b2288c14916f2051c5828b870456137439a846d07a20c745c08e950e6d13760a481470002092c6ef8b7b206a05240a384dd16fa0cec81c8247061a2de4696848b205e148a26ec1470292092c5bc800109ba40ac5bd44dd829240e48198147048e0c34696848b0a222c1443382d504962e1c5bc822b00020d0c81b80cd079a1374190503985120a342455037828e092c0a48b8705160314123876f061a0f446968b8109163a942915033828e092c0a4903316f640d60768147049605245bc8b05170e08ac0008469008205d468f819d048e0b5416b80cd079a35641b38069095e23dc1b88b82a06705245bc8001205740ac6975031895e) (ReplayFast.packedGroup 6 0x1a7436186c50af207fc0bd82e1057603a200fc001065e2d7c00f80a1003a039c0a282550f061aac3f2875901fe35a212ac04d06da0dc435080bb14950516389804d0ef1039e073814501621ab20a2c00101760f4c35280ff11b1007e0a48a8f028e29e4000803b003e1a1c34786930d021a14162804d02f6190200fc001065e2d7c0a48a8f028e29e40a180e7028a1d6c35686fd01fe007c41f414581760f4c34f817b108d050e02380490e1d039e45f88cb084222c2047c1470286023c225844f0abe039a0a1c2d3018a00040a3824b1a3a0c3c1458f570399023e16980c508da051c274828d048a023c20981430a2209620a1c2d3028e050c7b483890399050e0a284bb018a051c169846d09d20a34122808f015e134c15e8309042a084c12a81430911095634d85e70b6619e476c85250a560ac43454143818a0af40a382d308da13a41468245015e023c25d8145042a082c10984e504aa0dfc0fb8309028211341b384130792134c0d5854b0bce16c42d985850cf23b64292852b05621d8c08583b7028602422a5c0c508da104c1e484d3044a1e843da857b076e152c3d38587066e3c0c20045878e5e1ed40a3878f010a01bc25b863d12ed09560a0846d08260f24269825489cb084c1058215028211b420983c909a6051c0e8849504ab195c3d087b50d361cbc2bd83b70a961e9c24487b51e061684200806f066e1e3a0a2c4bb089a023c20984d305a6051c0a28495071220a40e68309041609520a2c44d09761b5c36d8577018a1b3c0a382d308da13a41468245000203340478413015e134c0a481d11ed2016c1bf83090416084c34186bf0d7605141db854b0da63c0c13686c301ae058c08484e48977051c10b84a71ed1023e04784bb089a10fc36a44bb828e0b4c23680c509d20a3412280af09a60af42348259025238ec36786c9092a12a423e84bb0d8d023e0a382d308da0314274828d048a02bc26982bd08d2043c04787b10f4210fc3c282591c761254254847d0eea12ee203831d1b060f74311861884b311a40a3825903a1023e08782bd05a6051c32b85e7092a16c42d981d11ed2161433c8e3b0612085410582171db210fc34a872b0f52149404782b100d601b4085813d0dd50af61698469028e01140e88829039a125418481f7061e3c341058217048e02bc269855f0952113421f8255057a1ea43d886950e560b2432983b70aa203d433b82af0ca23bfc25d84b50ae21eca15ec2d3008a348c0a3882903a212540e683090416085c187824709a6157c23484a9089a10fc1be8255028203147868001019a11b474a80af01fa194c38287a10d361cbc3da83b70af60af43ab816309ca04242a580d70f4d152e22983bb08063e4c31c44e588da3a540a48469055e3bfc54742bd8e5e1a6c06c80d50f4e020408486ed077601b44b742558daa1b6c34186bf0dae3b0c1db854b0cee19442fa40c588d2051c222844713460314022825503a20b4c12cc4a9042e0732062c259087a161c2248447088a11a47948001028e31e406284af0952134c1f784e51df20b4c10b830704de0a2414581cd00c60af436a86db0d3a1b6476184110ff2152a15ec4d30b46347c3db80b10579347e26980b10cad168e00086b10d6e0b242a886790b66045c07a80ff055e1a9212cc449088a051c24a825901cf38ec0e840c5828e092c06280af087a161c2248447088a11a4794800118f212bc25482d31a3a347c10b830704de0a340e6806301ce168c15e86b10d6e179c2d986790c66149429582b10d49168e3d687b70bce16cc33c86330a4a14ac1588764857b050423684690af210442d187850f621c1415e85250a8a0abc07a8109084a3f843c742bd8f6205240a382b102161d9c53c8a8f057a05ec2f645a38b46179a0a1c5250292051c2958a79151e05ec37a40e78daa1b6c364869d0db215dc0a184111d86039c33a854f057e1b1415780f5021210943658fe180f60e7a212c455074a1092073c41101cd3b0e292852b05621b1263cc449088a31e471dc001028e018c7f0806898f310f483a858788da051c2c38f070495268e0a383eb07da092a12ac25508921af4222870f00921a1c12c843d0e2e11a422384af000201a40a48c7906da0d5c5d28bed0e223b0c38381dd134601ec36f810901f62b2263cc14708d23ca42238445095e096461f8c7904960f8c0568cb498f311a42238445095e3ca412c8c3f07de41aa12cc255088e1c74222870f08d212bc24b871904b2253e78684c28c7711b4234890f123e3c6c6c9894f052e151212cc44904aa111c38e843d088a1c3c000806908d23ca411283ef07da0f8c12c863b029238ec1b58475126918ee4a480ad123d09662368469028e0dc41b78b3d18ea2fa46c98549052e151463c4255800211242228069087a111c2348f29028e095412583ed07c6096431d81b3037241468288b1c8c77051c841863b11d9420e0d88911210302b4484425988d212bc000806904b21b2483fd07520fb051c5a081af20f330141b68bec96832d041b68b5684b3051c12580af08d212bc0008069058a096483a804d0efa41e45b08b5720f7107420d8fa7022941e60d78edd9816235e0568bdc84b31e14026907484ab11a42238445095e00042248069087a3ca41f783e111ae09541658da90216096476e87850f621d9c02680ff11b5)) (q (ReplayFast.packedGroup 6 0x7c04780e91a6237146b183830f621c5c3af83dd0d2a011c6bf81f70b66189433c863881d3012c0a08101028e03141258001019a0a2c12382cb056e0c3418280af003e023c236854b1d2a10fc3d8810b0e2e1e543af857705c201141c48061023216d420286eb01f2144c2888d6701d20f442a48ac8880b04f403d80ed01ae0cf43c687a506a610143b842e1815e05240a383dd0d2a011c1008d7f0b6619e4310861901f21bac07680d5033e1d5438082e104e2192a30cc8d307a223622a5c04b028e03141258001019a0a2c12382cb056e02bc00f808f08a201a42a586190d0a1a0402681b903661e145918549164d1a0608c86250b6619e434046858ece12743ac4681828e18e43c2863d0c8306c415188e48c7b242c484836b054a243c21788ce85370a7c14d89088c7315243104625828e23d40d889188c43153448a82a3124d18662a58469011e007c2578001028e031412580cd0516091c186870f0e3a168e24b85a189861c622a5c469011e007c257800100d2012c0a380c504960334145824705960c342a5870f0e261c2c0fb80490d0e028401a870d063a161e6448bed054630922a5c469011e007c257800100d20314025814704960334145824705960c342a587590eb601344ad893309c60f442918ea512a1152e0fb80470a33013434783dd81da02821b0c135020d07de4ae89230546244a025c101028e03141258001019a0a2c12382cb061a0c1400f808f08d21af436a86cf0d8a10fc6988069095e1b2483b8273009607b4215842f03ed012e07a804a84e700046988429085a07de83e895b12660f444a841ed828e0edc53e404b8d92000406681ed04fa1b1c025907d12ba0a9449141ed99120a94612404b8d9211a40fb80ed0d72052405083530d063b8402581ed115e01b435f41f7827a03b41b083528203051c062824b00020334145824705960adc186801f011e11b40a4846908260f242288545021609cc24a8f551fd60e0c53c8b5f03ee1af436d86cf0d8a14642bb852b0202153c35c867b01da03540cf80a10d861aec34182e11bad07de23680c508260f2423481470516091c165801f0a8a3fac53c808f04963d5424a8305015e00041ee84e50e16146407d81f70dca148c06b80d51f75146615e83d1154a06bc46c44e581fe13d41e8851287bb1e843ad85b90a563e9a139c147018a092c00080cd0516091c1658413021611a4236801f0a8a0c34047827307ba139438987a10eb603fc295851089cb0a2c2918469028e091c165846d003e104c2a280c50792023c272871d0ece03fc2898511077614b43d384ff0f711396145852308d2051c12382cb08da007c2098545018a0f2404784e50e1603f40a385110a4e359c3b480e909fe15243ae83bb15d113962368413079203fc1de851287bb104c085846908da15141e48001019a05240a386bd0db61b3c362852b0a22040435c80ed01ae067c36986bb07762f245b4817b114509ce0a380c504960004066828b048e0b2c209810b015e007c1ee82730db21b6c26a86ce84e7031400f82cb09c611a423684130a8a0f24182808f01fe16e42d7858309ca1c743db87a10812144429687b90ade13c428983bb0f4e14143ab82730a31144e82d8aa48a23051c57b8a8503622aba272c1470a562bdc5428aaf03621c4c26a871a89c71d9c3b284d50eb50f760a380c504960004066828b048e0b2c209810b08d211b400f854508a20c1404783dd06fe139427a870b0ece15c43b4852709c513d607f8b0115560a8c55e44e588d211b42098545028e1af436d86c50a56138e66d8b770372258a1eec413021611a4236854507920004066814714f20af40fb86bd0db61b142958cdb036230720fbc0af000203ec07f86e501ae03540fb42bd95c62bb420d8b0083ef1d9c3b2875b0eba1d341dd82730c4103a657a81b11555007e0628001028e0b5c227801f04963d6c123401f888211a4225836308da03141e4844f05ae023c000814709a6138c2af8555003e091405780cd01d207dc15e810905e2042a15ec309000201a41978149028e093453c8a8f16be0af41db83dd0d8a09f408086c70d72095417b82fb09771aec36181630d7d0f7616280ff0eb21d943ad804d08120f7408c42bd89761af213ec6cf063a1b220fbc46d018a11041e480010896155404782d7089e134c271855f003e051c12280af019a03a423483630562042c0a48a8f14f20c440fb806904fa1af436c86cf0d8a0edc2bc84090576040415e86b901aa035c36186d30a1609cc17083bb09ea20e4312427d84fa12ee389871b0e1610242dc83dd857a16ba13ec27d01fe0ede1db81b9035e2a9a1dbc8db0362233a15ec58308f2144a13ec2c50eb21d943ad804d081204642d785b10b063a0c37a82190436083434587630e460ec424d81ba81d31c5c3d687950efa1b541628409009a050408c85af0b6216cc2c186230ca20f7418e877104fa0ac4074875e84fb15e416f830904aa1c040ff827d0605095601c8d2c81d30c440fb80e904fa1c0410c821b041a1a543d4872b0762126c2fa40e98af20524181851705c213c41368754803f0004034846906c60cbc23683c9060e0c3c137828905160a0411d82b10216007c38b86b10f2a1df436a80bb009a22fc46180e786d622ea00fc00100d205240a38a79151e007c35e86d90d76) (ReplayFast.packedGroup 6 0x10fc38b846d018a012c274828d09a611a40a385251dfe14f476c82cb05e619e412282af0b6602bc7158108820b041438581398596137a082c7170d7a0a5c07f852b02160ef457840e98182007c04780c5000211a41978451095e03a4082870f0e3a1af4385813900921a1c14d84970e320afe10e84c285370a6c2c3836d057e2f7460b8c05054a10bc55342bf857e316461f82a7085e2ae215fc2a305422bdc2178cc0853710b4218829b057641e41508ac906da2b7a15dcc2506da30fa14dc37106de2fa461082a1158904e6047801f020a1c7406086bd059203a438580c50e1e11a4257800100d21144197804b09a604e42928ed90cf216cc08b8119057602bc24b8f0d0b4104e616481f7027209cc07a842f022e16cc33c854d05463ada139c25112560a8446f4251854e0a8c46841398c7a2462082c0e908d2023c00f84af0002030403480c508a20cbc08286db0f0a1d9c026813903f210bc21681a10c4a0a9c31e41f9828e06dc0d8890b06d6243a0dbc8e706d623aa0d0c147076e233209cc1f7057610c40f6410581d211a4047801f095e00040608069018a012c269814704e61b243bc8759034204140fb810102720a8c0d78b3082732f7415280b50ca504160d080e904e61d6406086c9018a007c02584d30002023c0348469095e0414163857708da13a40a384990f0206dc0a181b903661a3c58a8b2716fe0a94538851d020e04e42b741b78eb2051c31286410eb2189414d86c90282051c1a288e3121206dc15283b7022e041c2d98f1306061404128874e834303a4139875901821b24062801f0096134c000808f00d211a42578451020a0b1c292842908623b6433786790bb216cc0d084990f02079c08c80af129d079e0a381b9036640ca0d0c1ed01f21b9c763806b0576050c34780790e4a06840fc82e3068a11d40f342bb92460a84489427388d2023c00f84af0002030403480c508a20cbc24e8273085210b483f42738096134c163849d0aa219e42d980c5003e0304000808f00d211a4257845101d20cbc09f827303ee41f421781ed054a0a9c5ee4105858e11b4234853f020a12742a886790b6604fc15d86dd0ed201340fb42bb858e14a4139c6c50eb601340b3c0b5023104fe080895d009a1b12082c1470eb21e1c29481010c4a06e40d98b268203051c0fb8ecd16e103a6234808f003e12bc00080c100d20314228832f02920b2c074824d056210ac217810505be0bcc17682ef0202059c36d86cf0d921b7436186b90d7e41dc2bb82c708be04fc0fc907d1266248c480894b12a209441e7416782020b2c07482b105de0bcc184801f018a0304228824d020a03d40a3846d009613a41468245015e0004047806909a60b1408a85ab0b1e059c13987b90dda1cbc76d806b00da027434d4273893a194a0b3c7870dce1c9476d806b00da02743474101859603a415882f305be007c06280c108a2093408280f5028e11b402584e9051a0914057808f0e3a1af438f86df0592117c73b40e9859611a4047801f095e031406084510096134c292853b08620abc18482f105de03a438e86bd0e3e1b7c3838ed90cde19f42b584b50b4103a6165801f018a03042288431055e0bbc18482df1a2e10b42928001028e11b402584e9051a09140668469011e12bc034832f01d2040483e86c90f0a1d3c3928141058a18cc0a1857703f219ec347866b014209c401986f6820341dc0d9804d068a1d3c0b3872481d30b2c00f80c50182114421882af061210a4292814708da012c274828d048a02bc234808f095e000403484d320ea41dc16281190b6619e40748ed90f0903a624d849d02010306236801f018a012c274828d09a6023c1128469028e0b542268443048a02bc08f8129018203a4157824d05e614f2074c46906c612bc000832f08da1514074875f0e161d6434281ed20fa252c210895c81d311b41e48469095e000419780e90e3a101417040e988d212bc1b1846d07920004197814701d20b84139907d1dae1df2074c2bf08d20d8c23683c900020cbc0a4870f0e2e1a843898a8f16be14ac205831d0a9a1c3433786750c3a188c1ed83bb0e2a11ec23a862f066e1c4422a83a506ae0e5a025c01f011e03141128469028e092c057804b05aa1134221811f0252030412384af060e09bc1468289055e03a438e87170d421c4c385871b0a56102c15f84d51b9103a6234846d0a8a0d8c1e48001065e05240a382bb05c2101407482730cea41f42d287790efa1aac37b8a8f14f2102c0bd80ea880b11a41b181470f0a1ec483e81b914f10b862348363028e07dc31282e10f0a1ec453c8b5f06d618ea170c49d05c10aee000832f0eb21a14271907d12b503a62348363057603a4139907d0a9e0b86295877c84e711a41b181470372127453c877c81d30aec0fb86210a921892025c1470496007c04780c508da000423480cd0516091c18682cb01d2151421f8069095e012c38e87a10f0a09cc24d810189861ed2025c001011e11a40a380c5049603341458247059611b400f80e90a8a10fc034804b061a02bc08086790b66179c0a1851907ba1a1a080c469011e007c0a380c504960004066828b048e0b2c23680e90a8a10fc257852500960c3431981010b461c3a080c49d0932130c3c040e9809604040a380c504960004066828b048e0b2c15b830d015e)))) (q (q (ReplayFast.packedGroup 6 0x1c4c22284ae8203007c000814908d2240445a84af088a034a07cc01f0002052402280f915262e544fe867f018a111478a40f9808a007c000814908d20e2403484a90356072c10b80c5151227d433f80cb087a042408582f101de0c42062c01f04561d2436082c9023216cc33c8633054603060d385cd0b76376204ac00108d2030404a838900d2072c0628f6b0951031600f846d0292031450089c509de13ac21e810902160bc4074c5210621031600f80010292034c1f783e31c5a2f12060c01f000205244fe8bcb07de034a04ac01f08da052423480c1140227142778445087a0252060c01f0002052423480d307de111421e8a97012b12bc047c10b00970b3412c401f88da11a4062808f003e012c274828d01d210fc07c8eff0a7a0b2c1798311012a13042554095826204140b381b102020304074843f08d2012c07c8eff0596007c236853d05e60314274828d06223a54047809520e6023c060846d01d23a54234804b01f23bfc165801f018a13a4146843f0a7a0bcc18881010262059c08281b1012a0abc07a8147048a02bc26980010292018410c8097034240ec0bd80ad1105068638286530d7502560008149178225440308095041e086404b89b7113607740bd86f082cf04c408080e908d2012c07c8eff059611b400f80c509d20a3421f853d05e60c440828e950182023c0008345034224441c480611816087410c809702ce05ec43941a188d2007c04781a1036a12ac46b41b5820203a4234804b01f23bfc165846d003e0314274828d087e14f417983110182023c000821d00c242020d0c10121020d1409880c501820004236801f009613a414680e908d203e477f82cb087e14f41798311020a023c030821d0432025c0b3817b015a21c20b3c70509321c0a098c0e908da3a540a39051020203a4234804b01f23bfc165846d003e0314274828d087e14f417983111d2a03040478001028e04c40d088ed0712018404a8b61043a083c0b38974834302b4098810101d211a402580f91dfe0b2c236801f018a13a4146843f0a7a0bcc18880c1011e00040a388e50712018404a8b31043a083c4b8816783ba1cb2098c0e908da3a540a481470bd1040606280c1028e11b400f804b09d20a34074846901f23bfc1658245087e14f41798311055e041474a808f029204c40d981af0bd203d405781470202184c5984131815e11b427481470262414209cc0ad163904c61a280f503723b74080c46908da14f426984ab043a084410d8fc70a0212ec02386530d3503e608280e9087e030409c813102ce040416281a1053614ac36a82e701f206d437542e781d210fc062816703420a6c295879501821b540988139021604142368e950096134c0a38513058e12541c1865307a62a7c0d78a74858f01140a382e68537068406080e9087e041409c813102ce04041628045021611b474a81470ebe1b1414d82c706fa0b9e0f683b7036629c2163c14714f206bc1e7429b8ebe000407d86e5036b0bfc2b841a1818203a421f8105027204c40b38101058a042c2368e95000211a40a381a105361d7c3628047022203ec34586e51d8e06d403d81af06ca29e214dc105018203a421f8139021604c40d0829b01522f92162c10b0dba1ecc3b480ff0a560682080c167018203a421f8139020214a4293875e820304140b382c70aee04c406080e9087e04e4085846d1d2a007c062804b09a6023c00081470a9a19ec0d081010ebe1b14023811101f61a2c37281b5036606bc53c837d16e106d62348c13142e107482c836518110406022846d09d211a40a382e705360d1440c8b27036a06e4081866b020205e4255847f0e010a6e0a381af05422ce20d0c1470341059e09880c101d210fc09c810b020a007c0a386db0ece1ec407f81670f7214b40d0caaf035e2a120b3c01f018a1e84074843f0f62030409c810b08da3a543b386db01fe144c1dd87a7020a04c4023869b008a012c274828d028e13fc282856f1e260c1418480dd07ba0912098c0c101d210fc09c810b020a11b474a801f018a012c27481670db61e843b387b1058a03fc08b8513034216ac20b83bb0a5a163c3d387b909fe15bc78982df02621bb20b3c0c101d210fc09c80c50536059c3ad879501fe14ac0d0429b818203a421f8139021604142368e95028e1b1436a852b03420a6c1c4837f14f20cdc7fe8c12866f0a840d88c5883430304074843f0272042c08285110712237a0b3c105058e03a421f846d003e031402584e9051a051c0b383370342091418283970a5614a437587b305ca03e42b7811709fe16ac3d2858f08ba04c21cbc14708da007c062804b09d20a340b38337034209141828105058e0304074843f02721d7c371852708b203ec3b481170ade16ac27884ff0c521d741dd840307ed068606080e9087e04e4085810508da3a5402584d3011e051c0578657092a12641cb875f0dc603ec0d08f4b14f206c41e7caa308362a921cbc0010a561ea437580f903420afe15f8060866f059c074843f003e031402583970a5614a419b87b2872f0304074843f0272007c062804b0ebe149c3b483379ffe3c4a128c2511a4d059e08282c70096134c76c86790b66059a14dc27312310416074843f08da3a54060801f011e031438e871305360412170cd6f1db10a6e047801f0e3a030435e82c901d2) (q (ReplayFast.packedGroup 6 0x1bd438080ff0a562b0404ac2290456025207ec43d021611a42368545088a007c000817702f203f425780690202053438e86bd0e161c5c16280ff0a5608a456041018e661c240d781f681fb05e40bb843d003e040407e87490d821ccc164829f05320a7207ec101088a10f40bb8179021611a423685451e520b143b386c50ebe1d6416182e7045603f44e48ab515820f8c20d8ab681fb03f436242e7828215dc00085510cae194c33d8045009203ec335868b0dca076c6c480790e450b1621e810b08d211b42a282b9053a08ac15082a316020fbc4ed429d821611a4236854502ce0a742bb829f0daa14ac2a788250c610a7e2bb81410bd619c46898633054e045214ec6db0f62050407f85b90ffe3462080c445087a05dc0bc8101021611a423685451e52007c14e87490db61d9c3d88229046a03fc55a8ac109ea106c1f08ab6853b05e40bb843d0216007c2bb811302820b2414e87330e8603fc2958633158219ec14c866a853b15dc0bc8177045208d42a8867b0cd6076c0b380f90e45059e14e829f1581044e21e810b08d23ca400f86c10d8a1b5411482350a56311c5608c61083a0f84628410188d211b42a2801f05be0c1412c80450202044c2bb81670d821b1436a82c3045208d429588250c6215420b3c577003e050416485eb0ce2344c2a88633022e08d415387328227042c00f87490db61d9c3d882c10452050407f87ff1a32045a080c10b08d211b42a2801f02021d2436d87670f620b0407f811310160a8c3ff41018216007c2bb864b0d821b1436a82c30a56153c33d866b104a0a8440440e9811e007c00080d301d204040b3873d04560a6e23a8a2284b70b7c32542539a2e0abc3a982ef02c61ca20b3c10101d2007c00080d308da059c510821914320f4450f83c9085610a41268a2905661d9c26d8732843300041c1832e82cf0404074801f08da13bc047822b0e921b043798577059213540bb817902f61d1c0b387310a06384c28087410e96100c0548141003e04546b085b30d460c0c06a82eb0dc1059e0bc817702820b242bb8253060616cc0548114820303a400f82350d8202d439e40e9811e007c07481010de61aec05e86fc8203007c0bb8179020204c43a480bd0f4104c60a0801f0aee0b242a8867b0cd60b7c0ed8131014a11b4277814908d231540f780f91d8104c639080bd0e5103e60a480f8820305e40bb801f08da13bc0a486c10db61b3c0a682c3045215dc6ad86bd104619ec33582df03b61afc07cc20b03dd03a600f800101a611b4277808f0292051c3fd8a5f144a1ff404a817702f205ec42d80e90d821b6c367814d044e356c35e867b0cd60b7c0ed82990d7e1b14787820b059a07341c48f9e81d3007c23684ef02f605e40bb87fd144a297c3fd814701d21d243d0814d044e1c7407c81150b5e16cc2d283030c8e0b7c12981db05321adc3ab872f0ece0a1410582cd1e66073207cc0f505421d9c16682af1a2e0bbc3ab81630e5d03a60548652812b051c38286bb0342195c07a82a1008a06bc37a86ef059a0abc18481cc811f007c04a86f30e0a1aec04786fd017a136c0b3408f803e0254379870505861aec0a484691e52111421e86f70e02023c2a886790b6603a41148b9917220fac1f08b8d17260db420e811681d3007c04a86f30e0a0b0c04785510cf216cc21e87010d7605240d080a90b7204c44fa408f887a11140a48235020a08ac07c8a89011e040204ac01f012a03a411a87490d82096c051821884b7134c057801f02921cf426a80bb0e8e1a8c74f82930a460d447528b8a8433007c3a4846d029211a4222843d0e86096c14d843d088a007c36082cd04b2011410c8109022217f212dc001029211a403484af0e1206bc4804111803e1cdc3a482c90a4a0aac75186330e1219e412c85b3008a045a074c095003e11b40a484690222096c222843d058a08a45cc8a89172a13ac0858109095e12a416682f1042e03a2162c01f08da052423487490d821d0c16485510cf216cc08b8045035e1c2412c82cd05371514399810b0a562a6a12dc0af003e11b40a484ef17962a5c5cc82290e7a06d474a8383171506d600f846d09de00040a4832f08a210ac5c54111812a02bc00f846d029203d40da822905421b043998111049a0864277873d179624141c48dc508a210a45c54219849a11b4000814908d2111421e853d05e60abc1668069095e24020dac0af003e11b4000814908d220445cc8b95101e13bc27583e11e52111421e8b93172212bc254841d042e1b543d887430582044411780b90aa223e4358866f0cf6018c74f82930bc6024c79982df0cd6096c0fd87551f321caa04ac01f02920254082816701522e641f789f482cf11b4000814909de034c5004131887a11a4794810502920fbc1f683e317522f145de841d0daa1ec47f28656820b007c0008149020a2e544fe80d307c602b45e04105803e00040a48469020a12bc06289f501a605244fa83e301562e4a062c1ab003e0a8411580c50e6601140254095803e11b40a48469028e025407c810103a2041412c82cd026210f42a2810b15362a24151822b0e6504c6269801f00020524069832f08a227144fa89f7085608ac5c3873c820b134c00f846d000205242228e950706034c5c589f504561cf2080c01f029211a408081af0e121c7411584db172a) (ReplayFast.packedGroup 6 0x11a411584d90f423ca4222843d0f0a018c3d880491172247c33083e3082a2482062c08f011a03a4025821b0582007c236800101961adc13b80b9029a34b400e847f0f6e13ac208829f1ac203ac2f685a9035e198c38e851b094e031414d8104829b023c074808d0d6e02e413b8001003e032c025846d02920a0c14887570f6e13ac208814d144a280412b85a71aca145a0a6c0b9029208ac14d89f481d315dc025821b011e0b04046801f08da11fc24084eb01d21dcc0a682010cea19dc33c85a50c3616cc1398783088a06ec3ce84a7017a1c6c0d7811884e716cc1608141075a18fc1398373022e360c20c879d087a1eb2139c04500921a647fd801d00661ad413b8e0684030b0400084691ab618cc2a8879d0a4a08ac7948445087a0cac3c187ad0a561d9426f82cd095e0aec080414d811e0b04046804b02ea1184203840f0f3a1ad421e8445051e1eb43c18d2d003a00cc34c8049029a18cc2a885250a5608ac3b2810102f30b3426f414d809219dc33c85850b66024408b820101fe36aa074c2c10002167c26b80e90cf2103420884090b661aa43b7828f088a34b43b5803300c61a340248d810452249a047c04b003e1b04047814d0db611fc24086d90d8e1034074414d8096023c0a6801f0d8200042208447089605e406980690d7a0b140d784df021609cc362414d803e1b04000847f09021b64363840d01d21b6c22385650ac60532074c2790b3e135c3fc408f803e1b04025846d08d2051c04786db01d212a425584451d2a10fc1be8389042613bc36786d5039a136c166854502161b1415e852b05423182074c01f0d82023c36d82c30dae012c23481bb1e52111421e86c901d21b541d78305061a0c2c696865f04fa193c338854f0aa214ac11586c505760b34080427d829217d40f786be837711b400084ef029b034c14f40e9803e1b0404786db05861b5c025800101d2032c06983ef051e10f436a814d09be1b142958c590456336a0a6c6c9075e1b6c2368001029211a429285450a7a153c179814d0ced03a636b86c9075e007c360808f0db60b0c025846d00020524234829f09a613bc2758551087a0a4433b80e90a8a14f4179814d9d5a0c4403486bd041a06bc35f81bb120103a621e84691e52137c085811301f9023e00f86c1009611b400084690882111c22583c906c61b5406986cf065e0b14047829f0ac6137c0858b5f01fa08a41e98c48811f0004223844b065e007c06984410daa11a41b1846d07921b040ba81470aca157c25684df0356084c08581cd16be018c13e814f01121b1c2de80370b16009c427404b803e11b4000814908d2051c0258441088e112c1e4836301a60cbc04686c10d9e1aec36486d5058a053413a86bd05b6137c08586c5151e0ae40bb808f02f21b5c2bd8d0f01d21a0c32882150bde073c2af87f682f30b6c0a384a502cf085c0e740e9875e12fa047c29902cd0236000844708960cbc00f80d308da11041e481790e7a1d0c0468309061a03a42aa8559011e0abc29b81090e960b9c05d86a301aa035c39887410a1e13ec1dd8cc885cf28c47c28a52811f110400f8743088e1cf4000844b065e034c085873301fe023a074c441003e1d0c223873d0002112c19780d308d20d8c23683c909be042c3998b5f01fe03a20bcc01f0002111c0698441058a05e416884de82f3007c000844701a60b14220810b02f10b162aa8559053f0a7c1148f8a853f28841158a5e82f30004223844b065e11a4220836308da0f240bc855f03b60a7415981f70eb61d7c15e89cb07a2274214eca29045629b20fbc2b30ebe108420f8a4883b708a411a80bd1886318455e84210f2905e607e8229017a316455c8111854e1d6a07ec9d31496298c21082b30ebd0236000844708960cbc00f80d308d211041b1846d07921cf43a1808d02161ccc07f808f16be03a682d84e507a6157c4e9408f8aaa156457a8ac907b2274a046c01f088e1cf400080d308da11041e4844b028e0b4426f85550ab2073c0348709035e230c4ad83d512a1012e00f800108d2023c0748f29088a10f407e829700961d2436086f30e6e1d0c164814102ee05e40bd811103b6093426f80f502120b3409784af00d21c240d7894b022e0d5c2d88e7b0e72161404688af00f61a220edc01f0e9215dc236814908d2149429e854f05e619ec33581db03de1c82088c01f0d820c2418684df012b0abc07a8110809703f4074843d088a11a4047804b02ee05e40a68095095e1c7435e870f0aee0b0c0a0829d05e607dc18684df055e149407a854f0cf219ec2d9866b022e076c0248707041e1a1a14ec7170e3a11b4234871f0a7a149c1268c5901ea08a4115865283ef0b0c1798149098607bc38c8707075e077c688409588da000423482cd04b2137c02280630a4a14f410a82f306220abc07a8109012a08a4115822703ee045c32b85af0b063fd4278851f0a2a1eda0fbc6db0a9e19d42c18ff509e2147c28a86d8812b052404a86db0aee0b0c2a7867103de1afc0ef81db103e17aa04ac1410582045c2d98d130cf218cc0a481ef0e5e077c0ed88210bd5012e23684690e0a1aec16180950096040416684df0a4a14f42a782f30cf20abc2d980f5022d04060008469095e01a4491404b808a06bc02586ee81fb03a421e808f003e11b42348545021603f437987050d76))) (q (q (ReplayFast.packedGroup 6 0x85c118822b068a1b543d8877d09ae0db43d6890908fe0a4c0e58701062205dc12d414d815e301c5f88c0f029a307420d877d06da09520a6c469182a12bc2548217015e0d1423685450a7a0b3409882f3029a0c4415780f101ea21dc0bd81a0839b06b421e8449088e11142348f290096023c00f846d039a12a42578217043208a41158a13141613ac1f08a0d045e09640228255083a106c4e38a17021614846e542558daa195c3d8422f859a042c05589c6843306b4025808f140a08d45f083e10403029c5ed41ad8096023c0d681cd03b6284c5f082351409076e00f846d20c907367bd8bdc835b012c047801f08da000423480d3025204ac226844f04b213bc2578bdd04563052047c01f000211a40d6808f01a604a4095844d0886113c12c8737065e0d8c25790791225023e00f81ad0e7a11b400081cd011e13bc2af85550896158c5079027065e302c1e98bec839b007c0d6873d08da00040e683c91c3210a4215824d0e66076c1ec89c7142e0a9450241db97aa2fd41528a9e839b007c0d6873d0376086460583d5141d06ee7da8beb07aa281a0d6c01f000211a42228447089210f439b86c1018a025438484af00d2013448940c58e861b043a4846d08d21ccc2a2810b01fe14ac557408f88da30540478c0f1d2a04141e48449018904165f0801f085210ac1268c1d15560a9439940c5803e1b042368469088e10f42578743012a1ccc2a2810b09e9023e60a801f08da11a40478f29088a111c224843d180e12bc3608743083602542a28c1c811f007c39e8219011b3e0c5f8404b803e11b40008469028e012c224844d0886113c277832f07920d8c04684a9095e085c71a80450252015c091808f0e7a1d0c0628105035a0f4c527841d13ad06b663a841d159904166268101814a295a062c04b089a007c2248443089e11b42778469011a12bc0a384a9042e38d4022812900ae048c04787370d120ec4000832f02920f2439e8b8b0e9213543a3847f0de605dc0bd80910b36185c6c1847d0e69023e234836308da0f24000832f011e08d41158a1f143228744e4841d07a21e52047c46906c611b41e480c501d2023c626822914ad023e20e808e81d3275c1148abc818b293c1148c42811f1ec43ca877d0d2a0b0c2a883b10cee186c1ba83d3015a2892046c04b089a11a4221836308da11241e48001065e007c22784ef028e023414f811f02520744074822b10a6331c4ad8af5035e107438b408d80961134234844306c611b422483c900020cbc00f844f09de1cf43a1808d011e0b9c7c28f72811f012c221846d08920f2400f81470252074438481af20e9023663d8c8518e60f5420e8a31023e2b22025c01f0002051c025808f011a0314082810101a61cf40dd821303a2073c6e2830b059a34b40d6843f0e6e018c0a680370d461cd405d831d146106ee00f80c502021cf400080d308da023c04684ef020a1d240258709035e06ec74a81cd198e256c52f83d31b8a32120e6c73d000213543a384831a5e0b9c1ec83d518f506ee000832f00d224cc4ad83d911850406082808f011a007c06287490592111421e8743035a025438481af020206ec2d986790c66149429384df0e960c142b841bb8152045a0d6c7430e9211b423487330a8a042c07f852b15ed0416062808f011a11a40828445087a12bc0d6809588da11a416684df0a7a0bcc04a41ad803e0314047808d08d2041421e87430e920b2423687330a8a042c07f852b0a9e2b0433c85b3014a0452082c08f011a007c0628749009611b40a48469028e13bc10c873d035a084c0dd81cd020a0c140ed84a90e6e11fc24087470e6a07bc26a831d0e422ea40ef8c8a83b7007c2368e95087e0df407e41bb803e1cf43a48469008a0e24254814d08fe06ea0d6c01f018a1cf4047808d0e92012c23484ab0e1206b423f81af03771a8c3a380bb09aa195a082c147042604120d6c01f018a012c00080d31cae1cd414780f300661a241da801d0e7a023c0468749059211a4255870908fe06bc0d6874701221354800859a8263051c082c2cd039903f63a1846d08d21ccc2a2810b09ca2d7a062c08f011a012c00f846d08d2051c06280fd095212ac222843f07120df410981cd09de0b3409885450216076a07ec001003e0414065808f011a012c234814703760a7c7948445087a0fac10080690426073c1668da9021602cc07e420181d208a41004105818a023c046804b003e11b42348105045e13bc1f783eb1e521114254814d040328c45258201118508be08280c5011e0234025801f08d2051c09881bb053e3ca422283ed029a03a41158853190a256c100c1af06da3bb20a6c28f000201a40318213006634b2098c01f08da00042348147095212ac2228e95087e0e241be8213039a034c166854502160a7415981f70ece1d6c3af84db05790416025828f018a023c046814908d202bc1148235045e02f40798033020a0a7c5cc84a9088a1e843498799041204c2082c08f011a007c236800108d213bc1f58f29088a12a403180e9924606bc15d8eec818b023c046804b003e11b4000821b01d2031414782551a5a1dd4019847f0d361edc27583b5081a04141148235017a1e84222878500c60124493410584f21a6c1608147020a146c32e8d13023236046bf80450f0a1c7425381d0820b15e434d82c10002) (ReplayFast.packedGroup 6 0x8ac24a801f08da000407381ad029a05e419784ef022628d41b581f70826181c15082a301d210c414e41f780960444115846d092a06b400f84ef00020cbc1148113146a0dac22883c90efa048c52b841d01d105e60a6804b092a039c0d68045022208a4113822b08da00042348147079a10f4224806900c608540e782cd0a8a05e41b581fd0f0a3e743644179889210f40858355022208a40bc83eb07de0f8451c81f7139505e6224843d02160d540888229045605e41f683df14da07dc0744179992608bc566414d8096125407381ad022208a4115846d000211a40a3814d087a1124794806900c608540e782cd021615140bc8449087a042c2348f2907de0f844e781f714a105e60548ae2829b012c24a80e7035a0444114822b003e11b423484ef0226293c1b18427023302b452b4113803e00047a040e7809606c408882290456125400f846d000211a40a381d11dda039c38e84970e320464089832f09de05e41b88c75029a28d20bcc01f000211a44a688c7029b0d1c1b14113892a3bb42348f29029a0c6c1b8811307de25320a6c147092a074422486bd08d23ca4776814d02861a1c74e865f02260fbc63a414d929a24bc1f888be8233051c025849503a206c477681110452039c38e82270456007c098836b029a10f422487170d7a04642d986791db2149415185270e161c7c1798570829b11b4000832f09de24da073c04b003e00042348441088e113c1b1832f01a6044c09880e6822722fc1b88a2c8223012c24a801f000211a40a3811302f204442258441088e113c0d6836301a607445ec8a1d036205320bcc1130096125400f846d0002051c0bc844b089a111412a84ef0e7a034c0d8870903a20dfc1c28c21143a0f6462141798226012c24a801f08d2051c0bc8441035a0d8c0e88bd903621c220bcc01f0e6e044c025849508da00040a38749092e12743a28709042e07440e782d9059a1b0410c843d1a6213bc39e80d3016a287450c8a2502f2109c2a483d118a1044e0258495003e044c11a82550e6e08c41b78709121212740d6874884ab007c23680011d2a112c226844517b613bc39e80d317c20f5450242358226012c24a801f08da00040a4814703621c240e8823106ce10fc74a844b089a111402d8385043213bc39e80d3052e0b345c581a719da073c2e985cd071a082c6758645010a1c846f5901f133508c60a3849503a2007c23680010e6e06b41b58749092e1d1410b81cf05b20b3410c843d1a6213bc39e80d3143230a41ea8549184610a461642198e661b043a4846d08d21d0c085854501fe14ac5604113809612540008219022604c448481b11dda38fc19783eb07da249c11a88b8826312540dc836f1dd9044e10c804b092a00040a381ad026208c4224806900c608540e782cd0166044a117c421045d044e2368469087a151422481130db506b60008147089e01a403182db035908c610c8001065e012c00f846d026213bc11a8c2906d61de41e980bd189a1b2422183c88433007c2368e950896111409884ef046a029c626414d8e2602f435e4111826208d40258495003e11b40a38111088a3a542778c4d17c2310c0d8837706fe30a40e8880c822304c411a804b092a007c236800108d2051c0a6821900c601a410a81cf059a044427783e11fe610f461e8bd90a8a042c6238ab5083e08be153875e822308d4057846917c2310c7948d0502f20d8c6148c61084e10bc62680e907a6044210cc01f08da11a4224844309de0d8c621414d826208d40258495003e11b4234814d09de0fac7f98bd91842247c0d883711dd905360258495000211a45f08c43124e06c47948eed065e0dc461441318096007c236800108d204c4277814d01a604a4095844d088609641978363043238fc6108371123d08663c287790e1e136c0d88be0829b007c236813109de012c24a8147140a28940d8814d0a92136c14e871303a2371450c8179143a08641b5843f0ef105e62348f9a829b007c23684ef144a12540a387a10e3a07446e28a1907a2287c74a83c90f0a109c1b58a1c8263012c23483cd1e52111421e813102f2281450e81fd14320f7c0a68a1f0a92106c3d841fd83620dac67187850efa17ec295857e82f3149421e8449088a11a4794804b07de0fb41f181fd0a921e143d8822f17b230f40d8841f0e3a2ad40bc810a845f0dac20d8c2283fb30a46218c4d06d6106c3be413188d23ca409881fd18860fbc50e41fd829a10f41e6804b08da11a410c83ef17c230a40fe8c60843311b42348a05145228640fec1b103f905361f583ed144904c621e844508d23ca41e6804b08da05240a384d3046608c409881b1029a27d450e829d0a8a0a5c0d385d30b9a17fc2dd8df1109e338c32f8a18829b012c09881b1087a112422284691e520f3423683ed07c605346288c3d184607f62a282971e7105360a4814d03422e420e6c063035b08540e741a188ea31020a6c149029a2e340bbc475184d05360d8836b0156338c7d086c90bf615ec0a081150b8a16cc0d381fd034904c61a280f188ea2f7a025c01f000211a40258345011e06b47948445088e112421e81cd015e0fbc1f683e3019605341158bdd17b22f545ed84a9095e085c0bb841d08362a745f2810b0212372c098828f01e2018c749887100f605ec37c83570ded05de23484af0952)) (q (ReplayFast.packedGroup 6 0x10fc034801f01a603f40a3804b08da13bc6e28119008e1e8426b879d0d9e05041618577008a023c23482cd01d212a423f86fd04ea094c07a8431022e0ac42d982df05de0c0c0ec872881fb011c0258149028e2c1c11689dc81f3023c023804b08da0f242158429049a03543b384db0eb503560a381308167007c000809501a6041423684ef008e012c2348147016610fc69881190f421b3c3bc814501fa15dc16184d70282012412c84a90f3a1a4c18282cd08fe3a743ad86fd003a09d407c872905c607ec2e540b3811e007c000809501a611b427780470096051c22880c501aa1e8436782c301fa12541be80b313d241ec4f340b38166011a07ec01f000202540698105011e011c025814703a21c4c06b81b3045a2cc206ac0470096051c26d81190db60e0c05e81d101ae1c72062c7b109b61e5204ac08f08da007c2778047009600042348147089a110c19783630792025459f8b2916862cf411689e30226047c09588e714ea0964150841d095e1df47788b40812b11b422183c900021134197801f09de012c0a38095018a03f408c87790f2a0db406a8123820a23c206ac469088611341b1804b08da051c096812301a90416023804b028e22cc11688e481fb02542368443079211a4226804b028e044c08f812b04b212bc5b080ab14f903162348443089a0d8c236801f09de011c0258147165a2d6c5ab822d095212bc4f38217022638d204ac46d08860f24234844d06c60004197801f09de011c0258147012a2cb45ad8b55045a0f444f3877902260dc40db409588da110c1e48001089a0cbc00f84ef008e012c0a3836b0f0a1df43bc84db02322d9408f841d1501023e236801f09de011c0258001028e2c54591822d13be034c08f844314e20f2482b40478096007c0008469028e03f4023808f012a113422184490e6e0cbc1b18b1706d62c6a04ac0fd008e023c00f8749009611b40008147012a13bc39e80d31646277c2a483d5020a2c9c58e8e1b162d025607e8047003e10f404a80c4820b03f4023804b003e11b40a383cd07b213bc59140fd8096007c236800108d2051c2258441088e113c19783630e860f2439e80d3023215542b180fb94f2137c08540478096007c236800108d2051c07e84ef0e7a011c2268443065e0d8c3a183c90232047c09580d59fe229e2023c01f01fa1cf423684ef009600040a380d3020a05340238d3108520462023c0fd020a0534292801f0002034c360873d08da13bc3a4804b028e1d0c1e4845102320e0c1c28d2f03a21c2406b80bb0d46011c08486e101f60b1c46640478096007c0a4814701aa011c398826f05261d1c26a84090cb62c4412b8b3481af27ac0d988b2808f012c00f814701e6035c01a87410d120eec02388ec829b007c00080d30e7a11b427787490096051c126814d0792114426f811906160e0c0da89f116ee0f545b441b5803e000406986c10e7a012c0a381b50d4602ec4f7854913d506d61a880f2829b012c00081471a6210ac08c4105803e000407e80d30e7a11b4277804b028e1ccc0828d31023210a421581319ee2044208ccefd167e2d941ec89e88223051c59c8fbf1509041600f87330d821d24025846d08d2051c3a1810b0a8a03fc2958a8481fb012c00f846d08d2051c21e8449012a1ccc10c810b0a8a0a841518a84812b007c22486c1088a10f43a4846901fa125404a84ae81fb007c22486c1088a1cdc0258001028e03a43848069093a013447740e98002051c0e882cd0399039e2368469028e042c2a28a788097007c236800108d2051c02584950222039c08280e903621c240e880fd087a11142248f290e6e018c10a81cf059a1ccc085854505420a8c573836b159e0fb405289da81fb051c025849501ce007c08280e903621c240e880450e9211b40a484ef0e7a044c6e281190e6e10fc74a844d00b60dfc5c586c10d120b2407e82cd039e0c241058217055e1c843a280f503ba3a3a08cc14700961254073801f020a03a40d8870903a23714089873d008a1d24088814906ce125c3a28217039e0adc16c82cd0d821ccc15082a3022e16bc2d986090cf23b6426a874708fe11f43798735063a101c1d6834902f606d4545410581ce012c24a801f000211a40a3844b0882111c0d6873706c60cbc0e88709037207e2074c34501ce04440258495003e11b400081470e9203a439b8e95089a1114277873d01a608c426a81bb0e8e0e14697848303a21bcc384817b03720d4442140e9803e039c3a4804b092a11b40008147092e12743a28709042e07440e782d9059a031421e8d3109de1cf408980e91f060c7439a847d0e8e13540828c0e81d32fc42a481bb08522fd2073c1110096007c236822b01ce04640a680e903fa08d427781130262245211ac1fd01ce044411583ef07c608c60568c0e83fb053407381110452007c2368a1309de0f840fbc0ad141905e66b78114829b046407381110452012c24a801f0002112c223844f035a034c09888b68233039c0888229003e0004234811908961104223844f06c6034c505411981ce0444114822b003e11b4000846901d20464794836309de110c0698a128233007c2368a0b1f9a301a074c0e70222007c2368001089a111406984ef1425039e08882290456007c236800101ce3a54225844d088a034c277811881cf012c0d881110452) (ReplayFast.packedGroup 6 0x2d8a088cb4904563292082ca571aea227a04ec09d007503fe1f3865481fb0d9c74040fb87d2195207ccceb1c1d03a679483c881cf09c40b1825c819f0b2408b40bd860a0c340f9409d841e027205dc34b07d60ddc19440b989523bdc256404988f62b5201cccfd1dca0a44291403789920fa41e3403585b60b5c01c87e301720b6c16b80350fae0b743e682d10faa0adc186844b088e11043ec87dd0fbe101c1d6814101fe14b4212845701761f6c231806b0b6a162401b81170f9e012403d87ba81730b5c16d85750fc600e6182855d0ae100de1728132806b0b7416d82d70f9a0b443ea830b056e0c34182844b0aba111c2b1856508821f643ef80ff017a16bc2d885a50b0a02e401c8037006a028433980f2806f1f543e687df01fe1f743ec80cf0f8e00dc050809f00d2004c08589cb06a6274c1b589cf07320d7a01bc01d006e191c3e840398f9a1f6405c87d50fbe019c3dd8049076200e406788cb0a5a15c43f140398faa1f343ef80ff0fba00e407980d3002e042c1a988dd0c3202461fd83c48073007401c8091040a1f4205cc0af017203cc72b801d006a1f443dd80490762081404840bd822e045402480af01721eec01a80f281770eb42f88d13022e0114024809d0f7502e605c87c701761f7205cc0bd01721f2206ac0d5018a2fec0dc890c81ab2d2c47481b3163103160d881af127d02ce4c090211701025616582ef0621023e17a8fc880b702b40558abc809b0fec79483c480970c3c18381ee808f11ec61c402388f62ffa00fcd4502a500060008469028e012c0118445088e1124794805b011e01a42578047003e1e1438e804d11de02540db404788d2008c223844500b6023c2578001089201a479480470096051c36486bd20ee2cc44778b4107d60fb45b6822d13d5007e2348023088e111402d808f095e000422480691e52011c025801f028e02cc0a180e7018a2c5458d8b1f16460dbc26b822d0a923bb4347878313be2c9c24c80cb07c61e0414981e7043a372a062c0e7016611a40118447088a016c04784af008e012c0a380c516622db411689eb07c6184a062c05b011e11a40118f29088a011c02581470366035438783ed06de0312073c0b308d2008c223844500b6023c257804b028e0fac0738b1501aa2cc2073c023028e0f84025813900460fbc0a380b307d611a4223844500b6023c257804b01aa02944f540d580b6023c23480231e521114025814703661c3c1b8836f167902ce011844500b6023c000844900d2012c0a388e5016623c41f78e148167012c0a3800100461114224805b011e01a4472810507c602b447640958002008c222844900b6023c034804b028e0fac1f6812280b7008c223843d009611b423481470a8a016c04a80b301aa08bc2108b151f7e1d7a06ac023087a3c1c1f184691e52011c0258147018b2cb44f3822d16b502ce011843d00b63c1c1f1846d08d2111c2a280470096051c59c89f1045a2dda04ac023087a016c78383e30892042c023804b028e29cc540822d1385023e23480231e5211242238445087a011c236800101d20b3426f849504b2149429e804500c60bcc15780f50212023c7f080950d961b6c364835708aa0b0c3164095811e008c2238445008e0b0408b85b10b66186c33c86330f0a1e3c1ab83a506e5023e0118449088e10f402387b10daa0b0c750405b88d2008c7948449088e10f4025846d028e042c2a280e70ebe03540888b15054a29c2011c04b003e11b40008469028e008c2258441089e0cbc1b183c901a6016c08c8795011e1c4c16d80950ab206b40e84095828e03ea047c0230896051c0258001065e007c22780d308da11041e4805b02321de436781ab009a01a4091405b88da008c22083c908d2112c1b18001065e113c02581470aaa076c2b181ad09be07440858a790daa1df438b875f009a07e40f68251027d008e0a3801f00020254069846d09de012c01189ef014a2cd2011c01f00020254069846d09de011c025814701f202cc0228dc502321e8436782c302261144062837f01ce04ac07a81170b62175c02d84df059a1c4c01187990932080c0de402388da007c2778147009603e4000809501a602cc6e28119008e1e8426b879d02260314228837f01ce016c26f830b059a1c4c16186cf008a04ac07a81170b5e172423f847d0dfa1dbc13a81ff0302007401180f30d59016e0238147009603e400f8001012a034c23684ef0166371408c87a105861b3c022812b01ea045c2d9867902260314228837f01ce0e2407e808f0a4a0aac2a7805b0f320afc0a3816680b701140a384990e26016c0e7869304163a3c0ee87288257012c07c8095008e044c06280b308a20dfc0738389003e000406980fd028e11b42778dc502321e84047814908d229e429e82f3055e0c341668713098607bc3cc87290932077c5b54113803e000404a80d3028e012c07c846d09de02cc6e28119008e023c089875b025604c459780ab14e504c611682a1138504ae0a3804b01f2007c000809501a611b427780b31b8a0464089875b087e1de40478047086210bc0958131045a0a8c4f84131828e2cb4598836b165104ae0238147009603e400f8001012a034c23684ef0166371408c87a105861b3c02280f5022e16cc33c81130eb6023c24a86330546047e6de8b2e8227000407c80b3012a))))) (q (q (q (ReplayFast.packedGroup 6 0x37722aac0070a51154623b8ad28a9f053c7d985c08a9b02b455d454b815a2afa245c0ad15110fae05688d081c32bcc05b8aa8805303840ba802885c300046ba42838a3a131414482b5031a0a0c1f582a885130d2c0b78ee51cb60fac1c18328850709841888f4d02e5067e00084c50a3a067c245830705060a242848edf05c215c229fc34b1cc914ee000900c8a6714cc0568ab48a6b00046b545338a662b7429a82df9d4a10f416f453786a63aaa299cae50a6611dc568453595ba14cc56883fd08ee2b92299cadd0a660954572453388e22b82296c4c9110d14ae1e68413012114a60008d2a8a4f09ac807452188e629fa214c4291e0d0f1e00083c686c7112c1b1418b812e062c01d40058002001228dc0ad1785146605289fe820302b4080451788ee29aa28acbb508e62f3a289c47b148914460538a268a1f3cd4086450b86120c34158450585960ac2280c0ad15dd13fe0568bc689eb06c40d7892289db2e3c275c475186913965c980ab1511138e0518a0481d3133407444df89be138c7f48aa689c70a8c1508af689bf2f7462c82a71571136e1fd904a89b30ffc07144b5896a39f226bceeb1cf9079605981e51e5912fe21f84be89ab10fc22283c4897712ec5eb8f97154112ee26a84bb054e30ea26acab305462b6a25fc3e7078912ee15282a1180112d623283c8895b12b44a881af16c112b60d9846111d912a64dc808b113912961ef8dc4893f0d2c1a6449d869609f224dcc2d0ad2309a24cc00120c112161fc8fc488ff413c21e8efa88df00146c68083041e353a0c0cea507fa0f340c082de876b18541da446d899a41ba1d6c17b075911a605484638146287a228c37108a111761b8845c88c306e40d8891088bf304c2a48c0e88bb127c18f445b81522f6a22cc0a7015a02ac4e44457814e2882228cd0d1ba9110e0558ab0885b02ac69444259a8e06c40d78950883b10745ed441f815a2faa20ec0a9154910660c181850621105e0d785c31b1510560d7836d0042080a207c4ed1efa3ffa010c5d30b9a164c2ff85bb00a20c7c010814e881b131c2ab84ea8817102c23c847512bd102e483847112051016202890708ee23f2202c47b080711e44a243f781da410a1f7c0a511850f86671836b1b390f761a18d9686830f5c1a0832087b317042e98d8487ab35cc10143cf86da3eac22d43c7800e3a421ddc00f1ec10ed63008e0e87633c4412e8135105d0eb61b881b91f22187a1d2c39303c6342a1cbc4911ae10dfe01a856686fb37f403a437786ee31442108c3c86ef107420f8c4686930ddc1a4897a86ef408c0ee81e3174d0dd62b884cb0ae50dce45681af12e90d96105820f1edd09760f4826104b90d7e13580e286af14741a9848a84b30c2412c43459c7a086a16bc4d306890b2624682d682f30b240bc41d385de074a171c3171a990b4600782d084ef09dc40942d7898e3f1a154c51d098a13a416b84ec842707441098d9e84eb0c4c6bb4233836217042e9814f02a6069c0d2827503f608ac11982e305510d460dc8df0869b17cc242434986922692019c03301b90d260ef898a868f02b45b14345857e0f541ec8c22866f11ec520432f865e30dc6bd8b2a81af035c0d781b1118505e60bc8ed8865f0cbc114822b14850cbe5a789e48437086c179432b891a0b9a179c48d05e3131c17342b9815a029c4e4421b898e154c7ff8319062a123410d853f1c4610047fa80e284370ae4179855304360b4c26384e9051a085c1888fff05e2094c193c319062a0c0e20080e285e7154c24684a9098e3ffc21f8fc685d33ffc2b940e78bc60ba407342eb810e020c107809485733494175843f05710bae6928553098e13a410d843f091a154c255828d1de60b2c17984c106210b9e000846e84cf10ac1f183c484c3099c130831085cb00246f142e18a6a14ca16fc4cd07950b7668a836f0116182c67b8df285b7085c78142d182360182163c0ad131d0b161a58dde858706e46e142c1814a27620ddc15b02b20054838408d8376023460742bf943e28941e88a18857b27a452b822b143d033e17080ce85770064725421b898e3fba061c26b0a1603840618e9e833f1474782848b0436067a15cc4c7091a404a12ac4cd04a90ade837801708da3a4214ec2cb1e9240ac14e42b382363a6214eced506210a6623b88788527133c837427d87ca132419483271a5d09e61a1833506ba0fd42098321079a0f1213bc473102d09ce07680dc84e3038474f850a84df3d8c123425da00640ac188425b83d6391a12cc09505f6041a12bc3111b9620ba12ac3f91e89094e1658f4284a30d44222834c846b0d2c1fc833a845f147426284ed088e13aa0a3c147000611ba10fc2ed02be35741418eac843b0c4c0068e8a83db0d2c0f64219889a0422102c3711d69080e0d781a483ff0e4c65e41fd81160dbc74b41f986da33ba0f6c01707da34ba0f3c491098e39ba0edc3fd1b6907667fd8080839f391c13282fb01b9073623d8ad2837b087c0a841b7951a11e456c41b59ece03420d6c1af1e3103e62ff80f88303104c674416788ee229a0b1c47112ad05360d78fac82930c341878246828b09ac7c44143868633ba0a0c5ff19d63d4418f413f9bea04ce1ff8b6682633e245fc412386e2048a095c2a31c39048e0dc8d46823316340a8411786ce3e92089cccd0456) (q (ReplayFast.packedGroup 6 0x16ae23c847518b9152e6818fb6834301dc0d0452b814a259a081c47b020602a425ec47509790d464438c9883cb0f7c70b414f86da3cea081c47b01563c8403b80ab03ca0d4424285af08b607740548c490a0206c42e685bb029e37c40ba8881000e138482f838d011201d42cb85cf0c1a06a4081835c8a430e7c27043518156123424283150b0e14aa0f2c0ab1e4202ac2d581e500ee121412885211c6216bc1b783510a9516be0548c3c8b5702ac0f284330a5702a40db44d988ea1362219c4cb0abd07960f28432875b11e44ab41e5815202ac4cb81e5015202ac18a852b075916a623c8a588acb11e465c41e5815202ac0f240d18196112406841e5891a0c540f241ff864633940ff444d86e23552219c0ab0909073605580a3147901de75480770aca158a03bc1cd1efe3e94773807707321594207c47b06c711d465141cd9d52103c2b2807709223c8c0e640779f8601da1a8c1b91f220d420f2c587036f11e462741a3814a283203bc47b081e1594248852502c206dc7bf8fa508720e3477384330b5216ac25681d106c611340858109052e04bc03b89b71b2626e40f8822b045207943e981790f9501de0ee8077034516ae7f381b68b533e9477385a788ea3032219cfa51dce0f5e23a8c4a836f103c2b283d709220c5c0b08587036d0f5e21983d680bb0c5c7d28439000a017469f45659f8615942d2c0ad0b4311d4599456588f615922cdc4390b423e922b2c5650b363dfc1cc84751c05168e23a8bfc8b4304d410c459b88f6159420784911e4637fa2b2c0ad0aca103c078859b1f4a0d9c2d08475133516862d08475124916860d78475110a3e446f8459f9cfe01d22cdc4751575163e2e98cfa8acb0c5c170829b814e0a6a2b1c47516c51576170889c8aa307742e98fb68a9b02a450f454b81522202295c0a90156028c1708a1e881f11ec207452181523122207c0ab081d141e004803e8a0307747db4447801e16221d6c9211892308c1d68880886737ec6da84cf08661244223440f88ea103a279c1af0ac6054a207c40f09b302a462544bf88f2329a242c0a91861103e2488433099e36d46fd840f088f111c2a284850a79103e6da847901520ff461c438f87fa26c2160c3e90435064600b800481c3170467040498322038402485331e7e3c4416f817503ae0b04207838f097e02b45788e750b9a16ec05289d1046a3c7457644bf845e122c559438f845e3c440eb8a8514f629dc5398fe3071e29fa207c22f04d6132c2af840f0a5602b47448ae8881f148453b42c183220b7c82e8aa4845f3c441358e671cbe13620c8c191045e141a0c8c191045f08bc55f850101c212fc160422f845e0384712840e857315942a5422f857207b4070c22f09e60382295cf65157113ce056848b88e62aea117c0e1045e0124056850d1565093e0f48e04845f03842a584710a990386070848b158e012453d84f3156e2a94578824f044a08ac1178aec89e714cc2658aa509e613f656984f988e62baa279c3151f720cac574448b85be038213ccceb04f10b7e1fe82de81f303e46d340e181c211560c8850687e317042f081511ba2088a0c8c47108ee2b5a070c455009203841f88191160614b457f8abf04562ab4127c2a30916093c11185db0bba16ec2e281511ae639d2245c17102e605d40eb815119fe39d2190c193202106460c88471159506461f8804901c214cc29684711552064455d8d3b0c9a0e3419f83210bc22bf457c82a31cd10c862ff8ceb064214ac1ae4191849e05c40b981910a4613f427c84f307f63afc3f740e1891603842a88aee81c30384283cad908e62bea070c4990a6611c4070448b9c161156577840f88e22baa1f8ca7f08e22a0a024c049091601245488fd700920954546819f88e62a52006c313001a0012024c0491fae067c23d853f1bfd08d633383f108963ffa0cfc0491fae11d42c7823515d5016e128834b033d012622a8ab108aa01247eb85330a0e103c2ae841b1cce39941c6833f06ba182c2fb8d9700b5141e2c784c5898a14741ff850688ab3f5c22a858f88ea11ec56b445584aa0f5a024c04908aa2ac22bac00f0a51115602484551a5111be1e8857480030004237458d8002350a1cbc001072d09d6000827485cb00041724105800204122c4c0011d21161e0008d208b0b00047e845838002355a2bfc0011bc500c600080308af700046ca4579800235b22bbc0011a8115be0008d7c88ab3f5c22a853308ea14942bc8aa908ea15bc1e885768af32aa42b98af28aef2bcc40288070aeb338c119c5ff046515ce0d883e08adf11d457c44558002132c2468d6b081f11ec6ff40499fae103c0248ac714f62bb40e68001099614cc18a8d1b0ade2ba21ebc47515d50e9e1b582330bfe33ac671831f1d4e0d6c1eb83a708aa18da2b7c803100214945528fb3046501260008fd720c2382c024856f0a6615ae1b581808a730774685440f9fae14e453d856b03990f861b5840f079a0f846a48547044a3b7a2b5c00109960c5468d8ae915d63f5455281df10be06c47db8cff1be114e67eb8e0b0a7211ec2b58ab28a73000418c8d2107d235e429c8ffe8adf11ec56144bf9dde0fec25f456b814a273213ec3e50ad609f224ec34b07ca12742b5c43f0651159605684771565158e67f8cfa8abf00041898d1a8abb02b4560455786d6) (ReplayFast.packedGroup 6 0x185e12a85aa8c2713341734609886a35e2303c0a91fad148e29184868bfb11c45f145f596b211c45ae45f3815217c66208471188908b61168b108bdf27741158a008bd70e3419f81f882bb08dc0ae436f81520e9a037cd1506de37540378df28a6f0c540058004857f061c29b428386360afa12cc30704b1016e141805a8bd3123c7f544d7886a135a0c5c0070315163618c858c81e3052c07840398072127c261830f0a4517662ec8b968baf175c61345e7964211c459245e396de11c45b545e18a46384c72e40c1854606bc060442b88563c1a2eec50d166e11c459945db89723a1a2ecc4711735175e2388c2a8b9711c44ce45c988e224a21eac36d079e38241ea45a381520122275c4370342195225fc009033a3c9a25ec47b09d50fe623d84be87af11ec16bc0ad014a28f215fc2bf05ae0f4c62641039ba6312a078c3f9020603c418c84370caa0f5c201c005018e34fa1ebc47b07ae03c405283f91ca2382c23c854e87b706bc1b68d4887af03c423d84bc86c7029451d41a1889234fa078c0f1062606440d0429b815a2fe20d0c1a102060fe4078829b08f602940db8a3c853702b40d041b7869604d421882191a7e112419441a181e20c4c0c8829b07ad03c61b181b701e206841ed80ad08ea31f21edc07707b602b42d3840f02f615d41e7847512a50f6e05685a2834302b423a889c81e305dc0db836307b6068423d817b01e211e423a85c9080637c42e084eb0aea3ecc6d7836d124517262468c35062a15d42c383cf125113661b385b2880706c427a85751865000609a800087b70f6c23d887110fa15d4422816586da06bc6d785c10ba605921edc07710fd06de1b184d9036e38dc23d858f014a01dc2d18a3d141a0c541ed8a53080606c481c458f814a21620dbc4d906c60fe4081847b186241341ff81b689b311ec1b1810307f202b40538a1b209a0ffc23c8a2686c711ec2c784d90a760d8a2c7c0ad09b211ec29d84ea8aa311cc5ef44f3815a308226cc47b0aa2172427984d9014a30c42aa892089e701142e5858f17d628bc11484f318f9163e0d180a5035e0db451e8daf0b1e29522e5cc2318620eae5ed84e1071a0eaa2e4c5510b9202b405388b90aaa286a2e4c5c90b96029c23a8a328b9702b4053836d035e286c6d7858f1445172605384751421154603b85b500ee15422daca490b53029461e4551814e02b450e44d9947a155446043f988f6154470583f900ee1364024455180ee012405484ea8a8b14f47e285448757312c49081df06da06bc1d5453580260b12295c4c70a690b6e0cd82da87f301dc1dac0ab0091079642a8293111d040e23d8103076a02b41fc81e508f2029429f8226884707b452443f9815a11e405283f9099611d4651906f1481101e650906f147d0fe665382931489089e0f68a58822b0294504410388f60454113899f00ee040c02483f91b7e2682113c3f9076a045411380a5080e0d4400785291351101e4b48e0b12cd089e1fc840700ee040c02483b5022a154429582270846382c4564423835e0db47d682210845089e45589a9035e0db432a80fb079a089c4d7452b87f201dc0818049076a045429580a512d2411423c896a8aa3154423d89a68aa302b46df89b4880f04541fc847b131a382c4c743f9815a0ed2113c22b1a91045623d811507f201dc1da8227080e02b405285c9001e0d442948c64880f11ec1da8479014a01dc0818049080e39441a88e0b0a9f0ff45224407814a02b4203800f0a5214060568362880f28f418a83db14a6100c2a843db891a161c2d44227815a11ec05283db0a0206c42e685bb1be2089c1a88c970aaa22621edc0a5080e0d4465a8c97091a0f6a203ca4b093229221fcc11507f20ed2201ca531f6628f21fcc0ad014a11ec1fc41379b9604dc80d43f98b6a003c294857f17f10d46007857e844f215c2aa8a3a822b0ed4052847b00ee040c02483b5044e101c08a8351015a100c498892d1ca20fe424c8939016e24ca201c077020601242018e0b062a14ec423817b0b9612b42a789508b9712342c383ac880724f472883fd080516e6265832a86a30d4423d893a86a302b47058948822b101c0ee83b500ee040c02481af015a0d440d285d30b9a164c2ff85bb08f2045423d85b91ca2382c2dec3fd18d916e66408c650996399c18a832b071a3a1463d4351876a02b423d80770b72133c23a83508b7301dc2d1c475196d101e1da80ad08f601dc08180490b4636fc2d343db815a0c542c38564844f0ed403b81030092089c05688c11ca20ff423c88c8844f0ed403b8103009216e40ee80ad0b7a080c2e985cd0b2617fc2dd8479022a28bc7a98a36822b06bc1b6815300a60c8c18f822b044e0454203862707b517265158e0b145d16f652484cf110e11ec51d45b9876a11ec05685b59412382c50645b19da204321dac47b076911be7218c30876b16c40d083b51336264c4c4899903be06c47db85d30b9a16ec6f8884b04a23ecc4c843b5834216c423784eb0b6a0ed40f283d6876b16e428081b10b9a16042dd8df10b7a220443d84cf076916f628085d3062a13842c1838d1f663a1448d45b99c1631222dace0b17b511be08185250b5613ac07885b50a7e11d440f882118a6309c2378c5a8b6b058402d847518a615cc61345b399ce0d622d8c47b091a16ac265853509d5))) (q (q (ReplayFast.packedGroup 6 0x1419c83251f95015618b842f00a907660ec8d8c8817063c01f43d38bfe0812074c43501d10e862b8850886bf0e8473042ed88e62ccc1768473068e0f4c1af80a91ea60122176c47316ea2c841a38b3305da25dc2058b5907220a8c23b8b73014a27b47858d51082614e4587440b88ee2dcc1afc0a914fe10d478542ed88e62ccc1a382ed06be0c6405480a5009227b41d6c3fd1d4a04d42bd435f88e60f4a176c1a10759063e1fe826b1e7e364406140dd86aa104c21b83a50542012205fc3fd1e223cfc1af82fb031d015600281351b3234fc02a82cf0562006c17680bf01b90f3e2b48421079d08661fe8f111cb20d7a0d0c435026a08640d084b480ab04d46cc8d3f059e015415882ef0101030e26683fd01863a921fdc47716250f7e00480ed201e064c7588265104e00ea016c26b1e223cfc1ef902b005a073c09a81f287c7123c2bc43df84d63cfc01680dc831f02f40c7402984d600a479f43d99aa209c21e9c47716e50d1e2398b3308e60d1a138c4cd04d60ff413843cf854e14c21d6c0a914fd0e16135866c84ab1324837411f823e029405689e883b339540fa41a780260e147e7414d823a041a08cc0ad01c1009e08c8026827f39942f58e6681c300bc070814d11da02944f481ed167e0db409f8479005e0384586818b8a1a2d9c2388b6282cb07640b7414d81c200bc18a80a50aee27a2070c35501c2053412a8165014a15bc0c581a702f600bc1d68479035e14fc4ab43ad81e200bc6d58479054614fc66b41a7805e07b442c418b814a00bc0f689fa82cb09540a6818b075a069c0bd80f1005e11d41e78165005e254a1e7cc83025624c20d3c02f174623fc1b681af0042069c1108fac875b053405283ad005e11d42ba8a54875b00bc18a857713f50a162bb8a5283170d54070802f062a21bc4458165031509560a6802f170200bc2d342278aee28320a6c14d005e07b4052850d04aa089a0a6c14d005e0a141d683d50a1a255c2388952875b00bc2868c81075711c463e4285805e0c542bb80a50a1a0a0e52c825588e229520c5c8470aee163a0bcc56f0959053601780678a1a019a048c471190101ee048814d00f60d3c23c8e651889014e0d784171b4e0dc430086490b261284029832307a605e2048c14d00f602445c8407b84a214dc0a6807b062a160c0c58255069e0a141d58283014e14ec4f0428389c20e341b683590c1633dc1a781af079e0a0c02881751ef10eae23c8e6512510a16270838d1652246c07881af185a106c67981df184d09560a6807b031609545ea836d05090a0e01780f1014e28a420d902d08f20a0c2628a26850b2c5414280f10836414c23c8be1098a2f8a184c0a714510a1658a80f117c9095618a85831211062e18a8583005e308c1d58b2e80f7094429b82550a76062c03d8e2884ab095418a8583029a02445c68979160e23e45cb826d835e099e1b68f0084ab05340488b78831705340178b931846061c0a6802f062a062c2c18920831700bc0a68b2f07aa2f6a0a6c53701c20534056802f1e3e0ffc2b2414d815a03840178bb901c200bc5aa8c03196e00bc18a8583029a01ec4da414d805e25240d78def0b9a16ec0a982291fee2922070c251015a0382099c3152069038629b818b005e05340708555026609541b6816516d20a8c270838d1a12077c5b14255805e3c7c1ff83ac826703c478f802f08f204ca0c5c0ad005e03841a784791cca30420a6c0ad005e14ec71b40e18122062c12a814d015a0c54017858311fe0db41338315005e160c47f836d09960b9c2468bc10a7600144fd800b161a36bc070414d815a00bc18a8583178e23fc1b6814d04cf2f24151853709c22c341c69036829b0db401783a91782123429b852b161a2f14115814c84ab0244056802f170108b605289fa831b02b4548418b812200bc0568ba2825b06bc0d3409180f6148203ec3d919d6345203dcf1f069e138403e900e80cf30342388c10809b073c0c58310805f0fec026900900f600bc033853280f7176c1fd82670099019e12a85f3005f019c30b802e80cf09542ed802f02c2181c026825507f60c5409a800520d219b4142826d06120bd417680811cd60282018c3550b4500be1ef802f04aa019c01885d880cf0c546a683df005e09542058d3b0bd61932018c3df005e382c026825506aa176c29683fb04ce0124326833f1a760e342b68315049a3f6c67782a106da102c2bb84db049608b403f87ed0fd61fa427b84b9179d00be18d804d04aa0fec19e802f0c3e20c426a8fc1006214a4048801b01e6136c0e7807f00f605bc0c68311025a019c0e5833b98ae11c4629409187f600c419d833f04aa0c542bb83e30122104c67885ef9252037e238892480630d54017861f0bdd00be1fd833b067a013418a8005006200bc0b7807f01bd0f7e18a83df1a7a0f7c2ed82550c3a187e1fd804d067a392c6f6801500fe136a30ecba708e22eaa1efc5db04aa0f7c2eb83550bdf01341fd85a304cf099c82645db87f63c7a2acc47d096112ae15384210bb614c224ec421054e3bc2092c125021501f60c98eb101b201f21efc49d07bd08b62f7822904590f7e1a583df09560ca22a2c4cf086e12342ac854489570e0c01c40b98172112c255461b891e3c8a03ec07d008518662bb891e809b01341cf8d3a809b221c23284270099) (ReplayFast.packedGroup 6 0xb46504261992e00ac20b80a50c2a28f43218413059e168a06acbf90056132c731855f01aa3e1a0bcc121054e10340908109006a05e4150844c8397105c1b6903e838706ac0e181cb04c236c2150c44308b60fac23981131e223cfc0eb817502a216fc2e281a9052e0a8415a83b100910fae239895307d60db40a085c088b711cc63e4443805a110a0a7c417029d113601a8121084100b6801802d0055110e0158525088610842d180f508e620d44198cc518fa0e9c6664443884211cc216ccc50ae631f2210c473196d05e60908109081a398c01584cb0abe05e47c3440d82420ae4090853287d706bc0a9847302250abe23b8c44824302b401a802b055e0d1c1da9003049e0ad429383111b9604821c3d003091a093c15a83111e66156c257434789ee30d2157c0ad068e00d42a8802b04ae0ed423980a714460e1c1358f891249095e2398508805b0abc016825709710ede23b8c5687532cc41d48b36868f0d1c595434588e631020a6c14d14110b3e801824f056a0c446e582ce84af400c12782b50a3a0c44120840c829b28fc05b8a44805b40a40a6802d026a095c00281071c6a113c353414d8556372c1308f46824304d40a684b8823b093c09a883104b6372c1888107023a048400d42af868a0abc2ad834505963b7a12bd029026a3ef412d8256870f093c09a88311b96406a1bbc47308ee3062195c47308ee330a02ec95f082a229201ac05d0a42017401a8ca30056124418b84711ce2329a167c11d021500d602e81090056124418b853308e6132c80182b5181a34cc127832b0622044c6628d931e9e06c414b8aeb006a3e0202ec443201601740568bd7186a059448e800f1c8505960d78db108e209ac61c405d8156110c0b280ad00560b3c02e848a859f402c167800908e62f7c55d8885184e24947d28343082e0d9c300831e859f166c22c42a588ee2f8a0e6c47318b90596805801708b2166c0154145870e199a019c49b185500c623b8bf2805700ac0e68145006200ca050ccb708e232e2019c049087602141178032810b2f6c0708c02806715b404285af01c2312c0198c4e810b32ec0708c50806305140188575039a162430d83992012005c0048339067e093c0508ee1010a036c0eb8171059e05d40b2891118162fac230844c828b0edc01581cd028a01241528030854f11cc60642a5849a10ec216857707d60a9c5ed8c03054a10843b042a788760a9c3b080a906ed10b61f5845b090a38c4153812d0ba633ac0548c4b1b1e30f21f5c0a918a10ede01581cd028a38840244145839a00ac0188109062e15dc0a242b9994611c4653414589fa116c27e84850a66051471841cd80560ed415c80310aea073401585890c360e64804800906720cfc12780a11dc2036c0b88175085a0fac05588cf076e113455343eb81560edc6d842b9857200ac1da42b9806200ac22182b92016003c055905d028a0faa15cc0ab0571110e1a38dba839b00c401583b52016005c2214055868607e2015c055006209d40e68575005602ec2508bdb187a308c1ea8920894303846018cbb196e25241518e1d08e205d479f8cb8817702ec597402b80560732167cb1d167e23b42288b60839b0b3c0e68030859f0b3c1cd84a103b11486618825d88e6312a0b2c4ad1b6104261a38b4880ab00c412e853b0aea143409a810902ca015420981d71da60a5c0ec838d015a17c468584b78bfa2f7a0e6c4b70399097601885210a6e097408445378a4202b429b8925166605145ef45378a4202b42398bd71656051448e44a18062046c00781350212096c80d84a10561148605685210a1230d2290c0ad08e613de2388c38896f04d41358272839b04d40e6425d8236003c09a8eb31e22406c12e84a18596100220ec13502c9100621e80d2879f32744a28bff082a22520e6c40110c900ce21082a70ad20f3c2ea838d096e075c19c85370fe100c625081cd006215344e84031806612840e680310a421072018cc4b16c600c427b861b196d14860e68033045e11fc0e68033094214842da80e10b4d148630d852108e2313c7bb8cc88a4315c457841cd806612840e68a1f01c200ac52441cd806614a429081cd006612842edc0e10b53312c2d3c471189d073625081cd0b51128622c80330a52148405380ad08d3288c0fac471144d0736019802b87320ce42c481f5005601561cc84a100a900ce2348e4d08b2073401984691c9a11a40538579948211c45224469839a169c2bc84690091169e0e685790769163e23b8a148af315e40e680330a65042609a81091b3115e60e68579006704d425c826b1e7e00cc2bdc39b010515e605380ad0aab11dc513453f88e6337a0e6c2cf0a7e15540e643e3862e0f8a2b8ca5b19963f74628456598be02945344555859e116229fc2cf0a7e11cc7198aea8a7f0b3c23980a7015627520e6c1cd15a505e60bc8461181514e605280a913a114de240816e8a6711dc298c473199d035e06b8a0f037222da296c0ad0a57029452a4521805a12e2284c47718b913de52a8c4b181a33147bb8cd089c3299c60c8cd91eee337a26dce451c9910be0568510859f04d421782ce89ab248420b8bda859f0434084c109059e3d24158432186423c7c6998503201d12e609a826b1d662a1a23fc2ed023e00bc70840bb81c22d5201cc0bb0a7e11fc01c44a1862e)) (q (ReplayFast.packedGroup 6 0xe3a067c34d0142021407f80ad03ca131c1b780cf043a403c7588e8d18ca0bd464b814d1942154c1438f3303ce00d20a6c0b70ae6329a067c0f509a60114292814d09320bcc2a982d70236325c1d181e70d9a033c3c8414d86c602940a68267016e3a241358ca683cb02b407f834d014202141b181e5000e3a3414d8e8a83cb03fc1a68085014202b41b181e509320b5c2bb829b8746328c0f3829b03c602f439341e58a4a053473181e4829b02941a8827102990d8e64b835106c50a6e0888f5f05350dbe1a685a284cf28fc07d8ca081ff0d3405080850a4a02b407f8267127a24ec49687f50fe6126449f836f06f2250a133c0a101fe02b4042834d035e02a40528049079e0f4c24c826687a706bc1338e510caa0f340a78c67016e16f21e7cc9714760ec66a883b084cf31941338ca283cb20b44158c65194a0dbc65040ff815a028407f893d014a0a4c45e40ff815a0d3405080850152029402480ff03ca126418990470571079610e81e5079e133c728906f080e02dc2a743cf9942079c16e40ff992e03fc51d4379816e15cc4a2434d81420d340568ea913510d36050834d015a3aa45a4434d869a0bc618b849105e10d3605680a1010a0d34754831720820b5a1a6c34d1d5204440548ad31f5232846c98297202e0b5a1a6c0a9069a3aa4088893d15a606bc7d2815306ce3e421a6cea9111d0c861bc8fa4822722442388894814300bc0508113015a03844da4113814202b401789b908e216144de40a1810a0f3c08980ad005e038428680a082c70dc46c34113815a044c017818a822702b4190802f1a66058c63e811301522bac2c28fa51f860d9c2f08fe7084a0cfc1a64163805e0f4c7d283671f8616141f5809102c60ffe0d780211bdd0fae23888a087a700bc054858508e22bba1e7c02f015a038401c80a508450c961cf8542810b02141928bd6866709d450d4325810a07de1f5850d17c504e628685a6822b31b42388c68810b021458c802f027102160428115014a00bc0fb429b87461cec0f3cfaf1351021604281ed0535021619281e7053602b40428447122109061208e9a809b03b47de804c83cf0c9414d841f065e02b419981e7181d0cce26980ad045602a455285850bc23f9c1a68c0b067e048a197c0ad01090a6e14d8325864a00bc7548bf6864b00bc1aa832501520124149865517ce2ff41e6898d03ff0db40ff4325805e0d44486431b80560a860168291831e15fa127c3d31b4d06960528a6280ff126462b402d805600bc0e6802d00fe0d542d184eb005500b601682910055017623b8a60805b00ac017805d070e01fc1aa85a300ba01fc016802b005e0c640d2824f18d20294520857705ca10744a0889103ae1052127c02d00fe0d54015802f063211c463680a5148a15dc172841d03ae0f3a0d2c02f04ea0316052857880bb0ddc03f83550b4601fc016802b06320314239831b0aee0b9420e81d708ee017415040c5818a00b4731821d04ea10740eb84730aca39d420684770b9a257c53385bb1a71031603f83550b4600ac03f80c5049e0c640d282a308e60c942bb82e51af2107420981d71a160ccc23b82a119e2257a192c473063711dc0528a66834b11cc23b8cde818b01fc1aa80c50b4504760528a0e818b00ac01780c506ee0e1a062c31b005601fc016802f06320474192857704ea0b84062841d03ae06942e685bb02a608ac6358893082a250a192c32f04fa3c6c0528a3e84fb0294523411d863600ac016827d081a3e5408e427d805e11dc1ff424f87ca418c264824f1062096c188856109de13a4169827d064a15621ffc53f196508be096896080ff01fc1ff41cd845e073208ec4770239105e65884711955103623b847319b90ffe015802f07630cac8038c98863700ac264831905ce124c03fc02b00fe0a460178291039b073461c4291805e08be23b8471186901fe0d0802f00fd04762398cd880ff02a422a402d805600bc17682ce805700b4117802b005a415403f85db014101fe015802d00fe0c6c82a807b062a02ac024811d000901fe016822f00fe00b408c85d7005600b482a80ab036e012203fc02b005a415403f8291086613ca1c2cc7101c2308a03fc02d00fe08be11783ff070905ae0568b2c80ff00ac016905502d601fc65a8119189101fe0b5802b005a415404283b102d601fc016802b20aa02840708fb918450ec60b5802b005a415405d416b876200b4148811917ba0ec4016816b00fe0a4408c8c2507aa248c2ba8456876300b41488119076212da1f5c47117bd0ec6016816b00fe0a4408c802b071302dc7dc8c2a852300ac0169055015a17c20b5c5e30bce00ac016905500fe17d405b8b4508fe0dac2ba88f3036601ec03f8b45005a11fc2ba802b20aa17d4015802d20aa02ac7048049034a075c20e407f805a094403f41258862372c092407f9cc607b4127834b0a86127c261848905220e240b5807f150d0ea658a83a916590e260b78ffb02e639e46f0438797fa11c45ff42cf96a211c45a642b5843630da150c47308ee3232130c477182105e623b8cd2824311dc65c40d588ee3202016c121005a148201ac21b1a4a0f3426c402d824204240bc8035081a03546328c9717f220ac416802b0a4a098449e802d194a0dbc650802b07120e1a016c12102f200d4084840d17f203546328c970ae6) (ReplayFast.packedGroup 6 0x2940108e8d0122003406ec3192081003650488bd001a28ac1368a4081230c641708a3a808700cc010805300ce0c6404880dd0086037c15180f31af2104c1d2857701f335e420982551aa225041518fe5022903ce029803300ce024402180df063215dc079822b01b235444a28471128103ce6a8841681bf35441c340dd8632327c4468bf70aee24ec04581ad035e03642e982250456164c6d88c9b009e0fa401b810f0c69024605280910af103660d681af1a01027668a85950585019e010803300a602a405682d7009232a40338bf9013a32a415180ed056608940268d9305a63d54650409d85460b5c0768009015a24f40d78dab02ea027475840678066014c0568ca90042325c054804905ae2fe4033893d019f003c08d80cf1a6a10fc74940cf9e920ac4166830d0775019e056888f05ae06b40d785d30b9a36c42c985bb04d637040a98ca706ce0db4088866707550086019802100ce02a405280cf01b2132421a8d790796153c2388a4080cf0084019805300ce02a405280cf01b210d41c080dd06a228fc7ca8a0881bb111c52140d9888e2732067c44705ad019e0528447148d008601980a9014a02b4010806711aa22f4304893c80cf019c050c0a9014235e421a80c584321152050c0d90189019e0568bf9035e36c413580ce804302b405280a90066014c0338021121a235449e8943086a3e542f4893e804300cc02980a5015a019c050831700420364820826b000a030c09840d98a4e0242010c0a9014a02b40338317018a41040678387035e06b40898db1022a11541328021086a143c1b380db09ad033e05682b881430294054827505ae282452189cd1f2a10d477d8a3e812309c416b4067948e32a4021cd51196611c4657403983720dc4028403380ce0534033802f01b2019c0198315014e15dc2868468806700cc05080670072143407f83d50bdd00e6033803300f60284029802f007230f4490838503da37842a18a1f071a028c024883101e6073c0d78db11b36036c1ae84130a1d00e601c80a70086308448d841b035e366c7578c26808707b42a18a1d11720e3420d81af1b4900e60488c2c8067019c01780d90142014c0338043006600e422380dc807300e4055850d01be249455d8fe7019e314c2c9816281bf17241ff847106e22afc7f38c5680732214238850d111100ce0198535014e111c50c40338086026c06f80391236309c0d7808b03c614342b680330f8a1f0c05e8ef481bf00e443d40dd9ba6029c28681f481b304e462540a180ce07da048c1ed0611019e0508067005e0c5402980a5015a038452485770941019e033802f00a6024402180dd01b202b444e80a514aa111c4a981af035a0084054837115d63f9c66240dd805e02b401c8c7c81b300bc0568cd08123010c04880ad0a1a0294238802f14b22284223895701520ffc57783711fce3322048c0ad0a1a00bc01c8090814300bc7ae802f015a11c428689bc810b00bc1974067805e02b403340439e3e064c807834f01b2010c24483c716fd014e04280a100a62cac4b8831501ba037c07c857708fd03e65968b29005e2cbc47280f91662405459a83d103fe2cca07cc4950a1a0ea206fc02f165e2ccc23f81e3088e23947fb8863011602ac5398fa506ce3f9c74b8b3081bb014c0508b2b00b700bc0f6811e80a7028404280531326016c60f80dd185e037c61884cf093203e461940df810a014c050899300b6307c06e8c2f01be24740a78c33183e264c06e8993183e045c1dc8c2f1d920e8c05585b315660d9c0f281cd208e1e240e18e8107e5079601a81c30399053e40d881d0a4a06c41b580b718720f8461b83d1015608cc19140df81ba30bc06f8c33022e053a06fc1af01ba30bc05b80df18720f441f08c3681bb03747548c3081bb30d40f18d33186e0c5c1e880dd0ba63edc0e685b9186503762ff80dd0645045e1e683d10569037e1b8906d0645037608b8e0080b702840298993010a0c4c02d80dd1866411c1a340dd843a21f461783131d920b7467c891c80b702840298ea91862029c19940538142021406e901500a6266402d89911f7234cc4ca405ba02a26640d88397132a02dc6d8826b1339014e06e901509a600bc050808500b634cc0298c4918463ee461e4053862a149402980df184a0f54491857708ad037e286838880a730fc61080ab014e014c30c8a1c80b7037480a802f01420214128839701be016c162854300260e340f2888118920b7449041e58a860e34162801303da115c05b807d1251037e61f8c41036237bc2e685bb1b6e0a2206ec0dd06aa021401783150142037c0f283851f72312424681e79ce216a206fc50d01ba0c54050808503ce029c06f8c2b144e0f542bb892881bf029c18a80df0aee11c451140df84ce0f5406f426788e2309a0f3c0dd03cb0d5419240dd81420374286802f0b51053628685cb1335037605080dd01fe028428680ab029a11c47f38aba829b3f9c55f40dd8142037407fcc4108e2143462240dd8a1a028404285250072175c06785ff015603747d28fc306ce0c8c1e8892700a6315206ec0ab157611c455f40cf9b4e0cea050c0a1019e02b45a48499019e02840568b49010a25cc1a68b471696133c5a6847f072603741e48665079a38bc59d40cf8142033c042834d134e02b44d480a90092394424c89ab016e)))) (q (q (ReplayFast.packedGroup 6 0x3400d804d01ea0c4c01380a5015a014c02e8cf9072208ac189847300ce026c03785c108ee054c0a881af02ea3cfc4ab406f8b3233ac1ae89530116036403740678456019c2e0847702a606bc256904712ad019e033852507221664675835d00de01c48238953011611dc450407192a2022c44d406f80ea01cc0f085b680cf06c405b854b02a6075c2e085bf0b2633ac2e2806f1e22255a02ec313149222642bb8949035e022c07e8cb680a70c4c0c88100804f0c4c67c82310456003400d80ad18060e444888873011611dc6088f3f1e2205d40eb859f02a1006e026800d00a6009c21a8ea900ce006c1c08071014a3c2c1a8809900b901c621a838100e2029405080c70bfe0d446d38a5e81430d4442d4071886a0e047548c93190a3ddc1a88a348037019c21a8ea9062e01c411580a11e16001400d80c5018e037c06c84731091037e23b88a8814308ac78580a101b211cc49a40a1992a11c4647407180ce10d418b80710142031c2fd85c51e16001400d80c5044211dc11740a19e16059a038cf0b08ee3242033c435014a019c78583510b1d019e033822b014a10d418b80710142031c06f848f01d20dda06fc6010b86054c06b80c50009031e1a184351e5e0c7c1e683670969031630085ff0b860fc40a8829702ea042c0868171018e036c1e240a19e1621e4238887480e33c2c0184067886a3c2c23b8c1a804f014c026800d004e0b1c03380a5015a25a44dd89bf0456111c06c88ac80cf0b1c7d28367014a02b44b489a1109a26ec1a1822b088e0dcc6a34027862e00340338071004e029405680a108e601fa055c57714b50286115847319a203644a9409b908e0364451402780e208ac0338053062e003405280ad17d6089c013407f8aee2952013c0ad062e2444439808b0686048c605848f05ce134479f8175004d01c600680ad08e63332033c04d062e003421c80670456026c03f8fa900e2029405682851b260a5c69a847714b101fe1158fa506ce124418b80a5015a39c4050807f035e4122050c85907d6157204dc491062e02b4738826080e3124418b8e7080cf01347d2836700a60034118806700e23ea40568cc680e30c5c05280ad020a31fc0218955063e022c0d78df880cf00340298231062e019c2bb810080cf06c424a83170662026c0e88353014a02b4082804312aa022c3df405380a60adc125800d06623aa41af84a500ce08ac0388099034a03641f740999f2a09c4052809188ee29ba038c2b7023a08ac25281d1056e3aa405280d7142e0dfc2a487e080cf0adc05282710a2d014e02980a5015a09d44b4405380ce00340268053066202b4038835f012208ac04c8ccb01b2069c4a840999f2a029413a8a5a81230034198804d00a6019c056807106be33546638f1b1eee09d415e4071862e124421c8fa51df60d9c1bd84ad00e208ac0a985c10b2639c46e0807f88ee255a038ce7102f1019e163800d06620d7c0568c0b001a0134029806706620d7c0568c0f0456117c0d381d112221184045837f0f821f840a4809880cf0b1c21c8efb1f4a0dec1b380ad1816244460784611b8208ac7d84053815a029413a8858809b0134029848b0019014e026800d01ee014c038804d001a024403380a101be01fc23b82df0722318c2558c5c80ff02ac23b82df00fd02ae05b80ab05be30aa055c3910686368a033c04d0122014c038800d0156028c4408c3d1846287c1c8834319de0db41b3836b1242019c0078477189e3c4479f81c3041a027c0324091809a003404880a305be09d42aa4091809a02ac12e800c80a7013400680530122086479b409180a60c5c026800d06620314051809101f2123c17380ff899a073207cc44714410246006804d00e2014c04880c5062e03e407f848f05ce133412b40ff849a13d449181d109be022c04d87bc81f3126410c83b6818b003402680530146031410c84470aa90316026805301f20034048847301fe086406240ff8116309c1028df70071024610c809081f30034029804d01460adc10c855480a7013407c804d00e20034055888100a6111c490808b035e312c07ec39503c60df46f74071809a01c454e40f98156265a07bc0ab132e0b7c79b40f388e6266a06fc2df055d031623b892881430b7c048c477111101c6026800d01562f6c10c82a480cf02ac62440538156118a027c473110901360068331009a02a4062404d801a02a405684f88087227c1a18c7e80673e3c6d98d86801b00cc0068b2b014a27940568b491aa20b3a019c00d0bba00bc00680ad03150086007804c801b00840298351001a00cc5eb891d035e014c0108993186a013c617826d00863c02027c00d00662f5c48e81af132630d46f785d30b26173c2cb81e300a6008418c804f0116410443e404f809e01c4087812f01ee40f45594053801a00cc010805304e20d1a029c00d0066008461a80bf09ed013632c90190cfd010e1b38eef183d0086019800d1326014c61d8c311c02029c50d8bd7008630bc20d8067183e008448e811b019e03b402683f705660f3416980fd19d1019e6188c3b185e106c2b7891d035e30bc61a8ec903c633ca021cbd7014e286c223891d02ca30d2010c41b0c8606bc6cd400d8066014c00689b3014a02b44b389a91aa20c642bb89b11156263406c822b08e226bc05080f9134d003603380430066) (q (ReplayFast.packedGroup 6 0x9400b80bf001a002479840258012009400b800d0a4e3cda004c009001a00dc00b401b9c82308a004c01b0152012400b80251d1a00240c9900f1d620bd40f982110416121c21580b90a0611947a24025802e02b4052852707be0a0a00dc00d002e00d4052847307be02fc0294009804e005c006801b004a00246128bdd006230fc1c881cb1d1a248a018cbdd078e13d423b8f8718ad002601380250036005c0068033008600246d385930bfe33ac2ab80311d1a247a018c37100723e3418f8323011202d419f8a1d0326141a004cbd907220dac2ab8cef0c1a182c0c98eb1067e165c67b85f703ae338c03a8089007e00240038a0500622422021cbd518420e4403e8e8d123500ce01380250036003400b83c700de0cc42a88473124a064c8078eb103ae0bd40f98451041e073419f840a806302d47c64025803600340138017004a00c401980a51d1a010c1c880dd141e072c46140439496354465f403380620cc41d180a51d1a0e2c1ef81d101ae11cc526839106d61f9a018c031014a28c46a88477190d00c60528e8d0066010c1c880311aa211dc49c403180fa354401840439aa211dc63b4033940e28b401988ba804b005c006801b07be11cc05f8ea908ee138200dc01b004e005c006804d0086009423b852718ad009602781b11b4e33ac2ab8024809f149c152404d809a308c6248bdb078e24841b881931d6213546d381d70c02164c2288e9706463e3419f8089016a00fc0048a1e809b029c18b90410a4e155201bc47308ee149c62e401b801a009c00b801b015a00dc1c8804d08ee013c6d085271991013e2938c10809b31ec5f581b100cd00de02e8c028037005c18b800d015a410423b80a50b06283452c801b1f0d00d600b800d015a0c5c82084730a5500ce1c8807c8053118c55b4027843a005a00dc461095a302a00bc00d002e03cc0068017066200d4006804d002e006c0198027009e0e440378343005207e42398c4b124a029c0678a2280530d0c1c88037043611cc1e68029189500de1a1839108e6312c62d83d10053180c1df8f24804f01340138033001a005c1a28331091e03a40e640278066006c00b800d004e01c4014803704ad00a612b8345068611cc6258c5b07ba17e42c5802907ea0f0420985e880e30034037c473184d010e5ea8c2508ee06c47c38c2a806f0f8c1a2401b802e006c0068331006b0f640e64033802e003423b847318a631747b28bde804f013c00640259f0e0aba00dc00d002e11cc62582751ba5005e00b800d0036010a00bc017009a00340128027006a0e4426480a508e611dc01980fb1af20fa4209835d0c16184430a85bb0bbe19a42c0806f054639d429781d70a8e13bc112822302da054201ac0a5006a0e442398477006600dc6bc83f508260d743068605066a01c41a183d9114901c62398bee80df0f6466f4035899241bc23980a51421009e00b8025009a003401384351af20294239847700670f64533402787b20caa012c00d009a009401380ad072200cc052803508e6295422d80cf00dd00d60068017004a009c01980a5015a0e440388035054611cc52a8667028a0d9c81b8952806b11dc01a4071801a005c012802700660294056839108ee00d4151807119da36ac1b381750cce0262038c1b100e100d666b823514b500ce0068017004a009c0568391014a01cc019847308ee31f4667806f038600d2019c0a500e611cc23b803280e70c4c1798313072211cc03f8cc5113a02744a94033885a14c2013c025002e01340068027006501c613a8a52806702b40528071006629240678949035e36c423b826b197100ce05683170066123c80e853280670c5c05680a508e601cc151889d18fa01fc662895306e200ca039cc83114602ac665824f12b101c605680a508e609d452a4027815a00940068017009a01c4013842080e302b4178805d996a3d940904027862e10e482382c8804b003405682a6802f005c013800d003711cc1ec89c0802f003400d8391009a009c18c8017004a08ac052805d08e601c4039847707b215dc04581cb12bd022e64a80d9127101ce1158391014a017423b83d914de217451b82a307e217442ff827880e30034026822b072211cc038846d07ce0d446b1847706ce0d6430585bb02a606bc4af40718456029402e847707b215bc53780d91191017618c83b901ea1494267847300ba0a4c23b82e7091a0f646468cd9107a20ec1d3405d87b2299c24c832d14b90096006802708e602945328d510819005e006801b0722009c18c80a507b2005c2c78577053211dc5f98055122d005e0068027003602942b7829900ba005c1f38d631a5e11dc1b3833f122e20c46ee808b036a1834072802480bb163c006405388ee299a00dc00d004e006c052833108e60ec45264027801a009c021c0ad08e626e2013c01b009a003401380a5015a014c1c880430456017422d847300e601c204ccf3f14b101ce00683310746295403f800f106209bc39d4071872201be0e5895280cf36c413580d480bb08ac1c88beb00ba21cc03385c102a605440d58175141a0b4479e816e80cf0d0c19885d10bfe33ac19a8341063e0d7423b836908a609dc40a862a80bb0e44439834303f22442021c00d00a60e4401380ad009a04040218c7f19de07e41b389550236003c7494053815a006c210800c804f) (ReplayFast.packedGroup 6 0x2eca020c0ad178900f607e8bb9005e2eb42398bba8077001c2c1401f82a62ee2003c007008a00741898319020a007c0a58067007a065c08c815d1d7a02ec75d803b00ae0fcc5c5828d0da21abc37f879f082202c4075403d803e0104021801f00ce0c640828315062e011c098803d05f60bdc17f8ecf1abe0e7402c80b30e4e1e4c3a8878b01ee13ec0f18bce807b017c025801f00ce0c640828043008e0c54181831702620c1418a88370079017e02180470739012e00f806706320414021804702620c5418b805f01c60bd41d18315062e012a02fc0431d9d012e02c87270d2201b43744047812604ec040832680870c5c18a808d062a0c5c1d18319020a007c0f880670262016439384f1029600740cc80750df609a40fd817f0ea2039c2e34041833201d201ec03d00b202b4059403d862a0c5c5bc8b91171e0e445cb81e30e4d007e18a83170736011c18c8105003e0c5418b803d026207c402c8e29016500f618c8105000e024c67a808305f6017a00fc0ed008e0c640828315062e001c025803d012e024c098801f008205d4021805980b22eb41c98bb080b30e541c88bba8087005c02181f1062a0c5c1d180b30eda01641b3831d0f12019415983b480cb02bc02280c900d234747b484d309ce125403240598eee01646ac80ca808707c418a8317074604c41898ba10692026c393401f862a00f404980470632041400b8313000e0cfc00f804300b2111406640658d9a195c3c8401f8356015c06580cd044a0f3400f4043808e3a0405a403d8096001c01e803b0902010c032844900c50196003803b007a012c24084450087001c01d803d015e011c18c810508d6007401b81b5090613a42258319062e0114032804308762a3c3bf87ab0f5e1acc3cb8697075e082413f84090b39012e18c8105009603a400380d101ad03a618a831701d1034614680d081af12fc19f819d008e0c640828017061e0c4c18a8007090e130c06b80d1060e36e206bc2b3006e08941e68f550356007e00f8f75173d031e71480b7845a2e4a05ac319020a03ca023c047062a0c5c046c0e901260c5418b808d027615ea046c319020a001c02fc36503dd011e02f8047015a0c6418a83f8803702dc00d4047862a011a02fc46b00be0c141838269011a091c122827305fe3f4a046c0b5000e03b409480ca80bf017c09e80c701ae0232063c05f000e031c18882d305aa057c034824b088a0aa2063c12f08d6059205ac319062a031c05a413d80be04bc235813d02c20b4c188816584c6147c1d0416181be017c18c831501ae0f5a09ec05f02c2035c0af8311022e08ec09e802102c71114740415f81da001c1858241024e06d4222806881af03b474d831104c6147c14a408d8632028202fc05f05b6025c0038f6e80bf066c186812f000e025c01d8f6f05620c3c799821701da0c64123805f00c610fc06b405f825e0c4c2b3831907e6005c02f815f06260c64046816181be031e18a80c682bf1cfc3bd87a30f36125c14f415386d62f02040c2f505ee0202059c319062a0c5c1d180b30e4d05466f48bc6829f11dc5c440eb84f617b4075830102f905260c48eb91bda2c142914009801206240a48170829b40bc5434149801205bc17a81f3038206ea0a2c1851daa056209cc0151c9504c60988f16826f02b406f407f80fe0222098c02f1309028e0178131014600240c389ad08e20f644d8413181460024798818707b1028e098812f026e259472880a312d904c61fe8130826f04bc267813720de25ea09bc131025e04dc0ed897e826f04bc09883190b7215ac4c14131805e04bc4c3897c825f019c0788016824b00bc5c9411184be0442091c2151b99048601583d9005904761898d3c82330a2c1478d5c822f0a045c1411585c221ba089c0ad175d04461328eca821b00bc082c18700550406056886881ef029c4f9408588f6019c29280f706aa021207ec0ad172103e60568b9c81ef019c58c80f1180103d67138b9281e71394054818c80cb084c03240e9873633d2072cde50a29037e25e8315005e037c07884750b56312c08180711cca131429d8c270aee0cfc62d8885124a0f440bd81af0b59037e03385a081bb06bc6d640c588f6019c595400d80ce0032023c479008d02ee0cb823880cf02ec062847500ce14b2062c47508f6031423a80670205035e085802881ab02940568a58819f123418c84cf1cd902ee067802f00ce02ea067c47b08ea029406240c7814a02ea062c02f186901d60088074817f0c5c2478e6c817711d419b40b988f2144a05bc0ad1c6d02d623d846e80330064831402988b214e401440ab81462ada050c0a104022812050c0ad0345027618c861280cf00e4033409b87220e4c6344099802a1622045c0ad17bd022608d84dd1a6901fe00a823d038a057a03ec36d1c1a190a033c07d097a019c03ec3151a0d01d6739815a80e706fc09b8e7280e301c4017906f099a32b2006c16108f200345a8402388f2008a038c1ed097a019e23d850080bb056c0ca83ba809f0c2c092404d805e02ea021c48d1ff100fe0a5811880730c646834037801e196201ac02b161900ce18d8008805b00b4004403182960022015c02b0011005e00b80310012158c58640318b4a00242f2402787060fb46b14025899e157a00bc02f00120bb47d1400d88f60fea004c00d05da))) (q (q (ReplayFast.packedGroup 6 0x2c2200ec47b003a00cc052831900fa01d443382e113e501d6052808300ea214410185cd0b76419c02080131af203ec4358413086a02447f2803c81070294172804a80fb27741708860803b0bb423d8033014a007402cc9f3000e23dc02c8b7b08da053a02cc059007a10d4785814e80b30db40c0814e803b11ec00e8033014a01f4754803d00b2020c23984150109020e754803d0006195421b831913ee2e94041840303fa028a03ec00d05da00340198091035217342dd85d30bfe0294049809500fa27da04ac091035217342dd80a50026010483384a51169024e019802f000e01f404988fb08da1012049c03320ce010400983e91d4a024a03ec02f1e5e0f34752800e801b048404881a90b9a16ec2e98ceb0bfe173c1d9802f001a21b423a8890801b0294017831900fa025400b89e5075a003204ac17b037a05a203ec02f161627e400388fd20ce010400984c91af22e7c03e8435007902461518095004200cc052802f012204e45234091814a0f6409c8090812b0a8c0528067005e11ec44b84bb148e2d4c003817b01ba251a049c4771755023e01784ec811b094c10f4089873e0cf2021c043031238e429140439c72010a042c903000e27fa03ac0751081020e4fb800711f5020605480a51532001c501407f800e03ca021c185008501de7f38b9480eb001c428406d89fe2e6a012c8ff000e27ea010c025005e0082035c52d020501760178c7c807f01ac00b40278afa0d6a012c0f9179100865db847317a100560aa8171011e05ba004c02f01c22e4a001c021015a0024198848d002a00fc00185870399005603a80090662015c010400980ea002400a848d004e0c542c385d8802b01d40048021091a00fc00185870312009472480150a2100961dc84711c920054081402180ea123403f8021001201dc001849903cd008624c825d066201fc2468021028e00ec263802500da0cc46f6839b030e3ae417a81d903e500962468147098e01b40c48187004a10e47d28063094e056c0ac8ed502ae025402e4021866201d4246802080ff01d4246803f00ee0cc403f802180420c5c754858702a101fe01f807700ea011a03bc075004e0024092407580ce03c403b8075009a04bc275810880eb019c078807702d603c40338137010a2c52013c027171d01ce12f903080db0704032c183037500ee00881c91fd900860108009000e11cc28c4021807602b400480cf004100ee246803b015a23fc18c84cf05cd00ee01e80ad00120bb4012806517460db401d804102821704833902480cb0024198848d013a003a01dc21b079a00241b68323205a17ec20985c50c1e3bcc7298297025a2e12004c48d00760c542c3800880030c540008338809f02b447f40098076002401780ad178e11c45e1400980ca00bc0158133202a062475c80091c26371c24384a7009e05140a44065805e00ac09c802f005604cc80a848d00ca0514257855b02910196017802b038e04340888171030a053201dc03b004d018e1a98ee280bb042c227805d06ea150202ec2ad0a820be417e8172807700fc09c803a807f00ac18c805c80770b5c18c90470a89009e0898027019e2c2a013c025173e02b45d78ea90caa00f41e68b7d004e0f6c47e80071c9d009e115803b05820102012c3130642009c02e802500c6019401e806d007e0c4c013805d064201940318b8f06960ce40db839e807f00fc089406d804e09d423f406380c60196013807101e2009408f40638626009c02e8433004a018c23b8bc680c70c4c013805d086602b4039405da08e00b2013c025004e0aec03380c680b3133c837804b88e627fa021cec5090d0066017804a8027004c2648e9480270f946a980131d4a00b2009c3e506523c2410380131aa6010c00c84c904aa11042158ee909d213bc024847d1df212c40548059007a2e545bc849d11f1016606f84e28087109c7844037817227e200cc03707ca3a9400c802c806f10a401b83e5005e2edc752847717a500ee4fc8229171d00de12a8067006e03c423f4037805e11ec61d802f08f6095413e402188e62f0a00fc0df171d003e65680e4800f007c0078e81087e001c69a82cb0111001e0078e81087e001a00fc00f1d02111433f40079a6a0ab4155800f1d02001c00f8021098e15dc233844b05d214f200fc163001f007c182800f1a6a0ab4044400f803e046c21e843f0cfe096401b803b0236003c6c68e92806f111c2ba839a803f007c08d800f007600dc7b68058806f003c01d801f0236010c0778f6d006d010e1a88007005600ec0218d37003e0c4410b81a7001e14a401d83530911010e007803b003e046c7b6867e803f007c1698135022e0c446e78122803f04d402140078236001c69f8413088e001c01d857500ce0d4421f8e81039210c421e80370cfe354c145824300da04d4739829705d63d241c6803d00820d74308866900ea00f40568ba3175e21bc00f8142800f003c08d800700c6017403081c5087e0222003c00700ba10fc03f400780ca001c04f405d80ba001e00382e080e711dc5cd405d801e0204039805c810303bc11b82b280eb2e547ac8b9c80db00ec08d800f06c23a4a032c11b001e018c10a8e8080bf00bc8124059824e003c1fb8f6301a5015e056804b971e011e2398b9680832f340208b988087003c08d840107850106020802f08e6) (ReplayFast.packedGroup 5 0x2baa004c00b000211d40458c0c8003000402f800e8003005c0098021001200041b8800b00ee02b47f38bc0800300840078017003a004c29d8001026200645cb83ff10d100660058315015a007c1ff81148013003c00b801d0026008429d80010262052c01e800902020db40d780191b8100060d78001007a0db4704812d052e0d846cc810f0826009a000c04507320002010c00b01e5007600580af003a03cc0038ddb0049007600e800f002e0264010803c80330db42c88cf70bf6182c00c4021801604fc03684711bcd007e005851a803b2c1c00580ad0069006619183bd0c85005e13a8019002e2e3200cc27502ee005e13a800f015a002c5d1847500b9003e00b800f08f602b427640178016103c007c00b001e11cc02b8bc28027002c009807f11f1004e005804f001601fa007cb7d003e044c005c013001e002c0178473039a0a445cb401388f6003e007801300323ae4016401385220062007c0190522006400780170026006400780170b1a00b4017801d1c72396c25181571fd900760c38062802f00b40c4804300ca056414084c30a45003e0078019005e003c0058291068d003e005801d005e03140238033007600bc07f8033004211cc0c38017005e22144928343039a02fc0c48c4106ae33c42098eb9001e0f2a010c01700dd007623d814b006611cc0058b96802f002c00b808f08f6011c00bc01702960a840184017802e0aec01940198016023a00bc0170016006200bc02f00160312007c503057d00360f481eb0621002e0068039001a019c052802f001e27e400b800b018615e200bc00d00ce0294017800f1c9627e2007c0a5001a019c02580a5001a0c640028187018611cc029400d815200bc0068049001e005c546802d031e162200bc02f08ea2b5a007c00d015200cc23d819e801b0294017801d001a0b7c0168036801b0c64007800d075a005a006c00f08da001c010801d005e01047528f0b079a0fa42098435086e0b940068023125a31ac0608c6e804700bc01188fd03be2502011d02d1936030464f400f805a00bc0074021803a02940178a09000e24340108be700822df4011802f1d4a3c2c1e68413086a40b45fb40419aa200b2010c02f00e211b40168b7c803b11ec00e8033014a016200ec0a5006600740eb847b00aa01d421a8ea91e16008402084770102241a020c0a501b211dc1158a031af2010203ac01d006611ec0eb80a500aa01d409881e3005e00f41c8807d01063c2c0074083882610dc1ae80210c2a16040d6407d814a021203ac0a508560104275822b00420364239808480ab0c6400b89dd00fa06846c6800704ea00f41c688e100aa)) (q (ReplayFast.packedGroup 4 0x3b4c0438505002e0e6a002c0730022005411f800d062a055c0024015802201cc000824905960b541b0800b00510046005818902b201cc6f6800d05b200440e9800106c200a2008c01104b64012008c00b00e600040148015002200ac14e8173001a0b540308079020d00ae008801502b6371c046802b118a106416a8069087e042a015c0110a520b8c1cd401b8002002c00d40198a1606246f68eb905de094c00c82b0804f00940138001004a019c71440278016000403380b6804b000423f4023817e186c0f980bd098207040ea81588013002c00080a0800f001c00580088043003c00fc00b0002136a00ec00b005606240b78e5b1dc500660e381588027002c00c800f000214b426d84710a1a004a00cc019001611d4000806a802f0c5c6a5400f801e11ec00b8019800202b4005822c802f002c007847b000203d2007c00b00562efc007401380160352007c00b08ee00040078a59014a313a007c477000210ba004c001016d001e71480018016000409c802a8003002c007800100ce002406f801300f6001c00b80f1015a038444c8cbb02f604aa00bc0df00ce02b402640138002002406f8475001e001c009800b015a3f647ef8f2a8027002c06f806703ba00fc06e817b015a14ec44e40078002002423a800b01be02a40568953000e) (ReplayFast.packedGroup 3 0x130002037c0044001800e00cc0a5800f003e000c02d800080070474000c021004e003400280250036002c00b80150002000c52980a51891000e0018001002a002c0098a1e8007002c0008015014a004400180aa802f125400b833f0039005e0c380150002005c00583151a9a387a00bc0090016114400b81b306e20c7c25985fb0b2212a40284017801206cc22e4015814e0052001c003003216c406d8088802b0004056826b08d100460c48ded05ea008a006c0251d72009a002c027004a3ae403980010022005411f800d000a002c0148265026a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27253 : (runProg 6 (evenMask 217) (s27253,get4 s27253 0) p27253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h69 h75 h85 h89 h110 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s27253 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z6321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1215 32),Z7224,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7659 u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3641⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z6832 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z7408,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u116 Z2673 116),Z7752,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3974⟩,⟨⟨Z634,Z6966,Z634,Z634⟩,⟨(R u32 Z1633 32),Z7487,(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z3032,Z4294⟩,⟨⟨(R Z1015 u52 52),Z7100,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1960,(R Z7571 u85 85),Z1960,Z1960⟩,Z3328,Z4606⟩⟩,⟨⟨⟨Z160,(R (R Z6519 u89 89) u119 119),Z160,Z160⟩,⟨(R u9 Z1260 9),(R Z7243 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2315,(R Z7689 u89 89),Z2315,Z2315⟩,Z3708⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6867,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1483,(R Z7425 u85 85),Z1483,Z1483⟩,⟨(R (R Z2759 u50 50) u53 53),Z7777,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4062⟩,⟨⟨Z705,(R Z6985 u89 89),Z705,Z705⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7508 u85 85) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u116 Z3093 116),Z4370⟩,⟨⟨Z1044,Z7130,Z1044,Z1044⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z7589,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3397,Z4666⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6718,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1352,(R Z7261 u119 119),Z1352,Z1352⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R Z7708 u89 89) u119 119),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3763⟩,⟨⟨Z497,Z6910,Z497,Z497⟩,⟨(R u32 Z1531 32),(R Z7443 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 Z2879 116),Z7811,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4138⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7005 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z7526,Z1820,Z1820⟩,Z3154,Z4446⟩,⟨⟨Z1134,(R Z7168 u119 119),Z1134,Z1134⟩,⟨(R (R Z2104 u33 33) u57 57),Z7613,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3495,Z4811⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6793,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1395,Z7285,Z1395,Z1395⟩,⟨(R u48 Z2465 48),(R Z7731 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3861⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6946,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),(R Z7464 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2976,Z4202⟩,⟨⟨Z936,Z7034,Z936,Z936⟩,⟨(R Z1920 u69 69),Z7547,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3202,Z4536⟩,⟨⟨Z1162,(R Z7204 u89 89),Z1162,Z1162⟩,⟨(R u110 Z2168 110),(R (R Z7640 u85 85) u89 89),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3560,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6345,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1221 32),(R Z7229 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),(R Z7666 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3654⟩,⟨⟨Z353,(R Z6837 u89 89),Z353,Z353⟩,⟨(R u96 Z1450 96),(R Z7412 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7762,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3998⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6971 u85 85) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z7491,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3047 u115 115),Z4318⟩,⟨⟨(R u116 Z1019 116),(R (R Z7107 u85 85) u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u110 Z1970 110),(R Z7576 u85 85),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3339,Z4624⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6557,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1315,(R Z7247 u89 89),Z1315,Z1315⟩,⟨(R u110 Z2327 110),(R Z7694 u89 89),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3716⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6883,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1489,(R (R Z7430 u85 85) u119 119),Z1489,Z1489⟩,⟨(R Z2781 u114 114),Z7781,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4082⟩,⟨⟨(R u110 Z715 110),(R Z6990 u89 89),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1759 u114 114),(R Z7512 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3109,Z4394⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7138,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2038 48),Z7594,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3437,Z4694⟩⟩,⟨⟨⟨Z262,(R Z6727 u119 119),Z262,Z262⟩,⟨(R Z1356 u89 89),Z7265,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7713 u89 89),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3817⟩,⟨⟨Z504,Z6915,Z504,Z504⟩,⟨(R u32 Z1535 32),Z7448,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2927 113),Z7825,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4154⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7009,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1844 u52 52),Z7532,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3163,Z4462⟩,⟨⟨Z1140,(R Z7191 u89 89),Z1140,Z1140⟩,⟨(R Z2134 u73 73),Z7617,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3510,Z4959⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6807 u89 89),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u75 Z1405 75),(R Z7289 u119 119),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u113 Z2517 113),(R Z7737 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3870⟩,⟨⟨(R Z590 u11 11),Z6950,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1577 32),Z7469,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2993 u114 114),Z4224⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7046,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1925,Z7551,Z1925,Z1925⟩,Z3222,Z4550⟩,⟨⟨Z1180,Z7208,Z1180,Z1180⟩,⟨Z2172,(R Z7644 u85 85),Z2172,Z2172⟩,Z3614,Z5510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6407 u89 89),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1236 96),(R (R Z7234 u85 85) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2261 48),(R Z7671 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3666⟩,⟨⟨Z379,(R Z6852 u119 119),Z379,Z379⟩,⟨(R u96 Z1457 96),Z7416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2724 113),Z7766,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4020⟩,⟨⟨Z676,(R Z6975 u85 85),Z676,Z676⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7498,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3052,Z4338⟩,⟨⟨(R u116 Z1024 116),(R Z7118 u89 89),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1990,(R Z7580 u89 89),Z1990,Z1990⟩,Z3375,Z4644⟩⟩,⟨⟨⟨Z183,(R Z6587 u119 119),Z183,Z183⟩,⟨Z1322,Z7252,Z1322,Z1322⟩,⟨(R u110 Z2331 110),(R Z7698 u89 89),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3738⟩,⟨⟨(R u9 Z460 9),Z6902,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7434 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2786 u114 114),Z7794,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4102⟩,⟨⟨(R Z747 u11 11),Z6994,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1765,(R Z7517 u89 89),Z1765,Z1765⟩,(R (R Z3131 u53 53) u57 57),Z4422⟩,⟨⟨Z1102,Z7143,Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R Z7601 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3455,Z4702⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6751,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1362,Z7271,Z1362,Z1362⟩,⟨(R u110 Z2399 110),(R Z7717 u89 89),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3829⟩,⟨⟨(R Z509 u73 73),(R Z6935 u89 89),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1549 96),Z7453,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2942 u89 89),(R Z7829 u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4164⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7017,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1860 116),Z7537,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z3184 u46 46),Z4484⟩,⟨⟨(R Z1144 u85 85),Z7195,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2144,(R Z7629 u119 119),Z2144,Z2144⟩,Z3521,Z5314⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6818 u85 85) u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1418 32),(R Z7399 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7741,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3874⟩,⟨⟨Z605,Z6956,Z605,Z605⟩,⟨(R u96 Z1601 96),Z7473,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2999,Z4258⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7084 u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1943,Z7560,Z1943,Z1943⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4570⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7214,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2182,(R Z7649 u85 85),Z2182,Z2182⟩,Z3618,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6489 u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),(R Z7238 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2310,(R (R Z7683 u85 85) u119 119),Z2310,Z2310⟩,Z3674⟩,⟨⟨(R Z400 u80 80),Z6856,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1477,Z7421,Z1477,Z1477⟩,⟨Z2749,(R Z7772 u119 119),Z2749,Z2749⟩,Z4038⟩,⟨⟨(R Z697 u46 46),(R Z6981 u85 85),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7503 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3077 u52 52),Z4354⟩,⟨⟨(R u116 Z1031 116),(R Z7123 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2016,(R Z7585 u89 89),Z2016,Z2016⟩,Z3388,Z4658⟩⟩,⟨⟨⟨Z187,Z6645,Z187,Z187⟩,⟨Z1348,Z7256,Z1348,Z1348⟩,⟨Z2341,(R Z7703 u89 89),Z2341,Z2341⟩,Z3759⟩,⟨⟨Z471,(R Z6906 u89 89),Z471,Z471⟩,⟨(R u32 Z1520 32),(R Z7439 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u51 Z2805 51),Z7801,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4122⟩,⟨⟨Z764,Z6999,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7521 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3139,Z4438⟩,⟨⟨Z1114,(R Z7154 u119 119),Z1114,Z1114⟩,⟨Z2083,Z7605,Z2083,Z2083⟩,Z3467,Z4730⟩⟩,⟨⟨⟨Z288,Z6757,Z288,Z288⟩,⟨Z1378,Z7276,Z1378,Z1378⟩,⟨(R u48 Z2405 48),(R Z7726 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3848⟩,⟨⟨(R u75 Z548 75),Z6939,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z7459,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2962,(R Z7844 u119 119),Z2962,Z2962⟩,Z4178⟩,⟨⟨(R Z931 u114 114),Z7021,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7542 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u110 Z3192 110),Z4518⟩,⟨⟨Z1149,Z7200,Z1149,Z1149⟩,⟨Z2156,(R (R Z7635 u85 85) u89 89),Z2156,Z2156⟩,Z3536,Z5434⟩⟩,⟨⟨⟨Z334,(R Z6827 u85 85),Z334,Z334⟩,⟨(R u32 Z1426 32),Z7403,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7747,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3878⟩,⟨⟨Z621,(R Z6960 u89 89),Z621,Z621⟩,⟨(R u96 Z1605 96),(R Z7483 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u51 Z3017 51),Z4282⟩,⟨⟨Z991,(R Z7096 u89 89),Z991,Z991⟩,⟨Z1956,(R (R Z7567 u85 85) u89 89),Z1956,Z1956⟩,(R u48 (R u32 Z3283 32) 48),Z4594⟩,⟨⟨(R u32 Z1203 32),Z7218,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2229,(R Z7653 u85 85),Z2229,Z2229⟩,Z3633,Z6205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1216 32),Z7225,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2243 48),(R Z7660 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3642⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6834 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),Z7409,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u116 Z2674 116),Z7753,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3978⟩,⟨⟨(R u9 Z637 9),(R Z6967 u119 119),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1642 32),Z7488,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3035,Z4298⟩,⟨⟨Z1016,Z7102,Z1016,Z1016⟩,⟨(R u110 Z1967 110),(R Z7573 u85 85),(R u110 Z1967 110),(R u110 Z1967 110)⟩,Z3333,Z4610⟩⟩,⟨⟨⟨Z161,(R Z6521 u89 89),Z161,Z161⟩,⟨(R (R Z1276 u17 17) u57 57),(R (R Z7244 u89 89) u119 119),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2318 u46 46),(R Z7690 u89 89),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3710⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6868,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1484,(R Z7426 u85 85),Z1484,Z1484⟩,⟨Z2764,(R Z7778 u119 119),Z2764,Z2764⟩,Z4070⟩,⟨⟨(R u110 Z706 110),(R Z6987 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7509 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z3101 u108 108) u128 128),Z4378⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7132,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2029 u111 111) u119 119),Z7590,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3433,Z4668⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6719 u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1353,Z7262,Z1353,Z1353⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7709 u89 89),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3764⟩,⟨⟨Z500,Z6912,Z500,Z500⟩,⟨(R u32 Z1532 32),Z7444,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R Z7813 u119 119),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4142⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7006,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z7528,Z1822,Z1822⟩,Z3155,Z4450⟩,⟨⟨Z1137,Z7188,Z1137,Z1137⟩,⟨Z2110,(R Z7614 u119 119),Z2110,Z2110⟩,Z3496,Z4812⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6795 u89 89),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1396 75),Z7286,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7732 u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3863⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6947 u85 85),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z7465,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2985,Z4210⟩,⟨⟨Z941,Z7035,Z941,Z941⟩,⟨(R Z1922 u69 69),(R Z7548 u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u110 Z3203 110),Z4538⟩,⟨⟨Z1164,Z7205,Z1164,Z1164⟩,⟨(R u110 Z2169 110),(R (R Z7641 u85 85) u89 89),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3572,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6347,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1229 96),(R Z7230 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),(R Z7668 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3661⟩,⟨⟨Z354,Z6841,Z354,Z354⟩,⟨(R u96 Z1451 96),Z7413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7763 u119 119),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4006⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6972 u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z7492,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z3049 u115 115),Z4326⟩,⟨⟨Z1021,(R Z7108 u85 85),Z1021,Z1021⟩,⟨(R Z1973 u104 104),(R Z7577 u85 85),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3352,Z4628⟩⟩,⟨⟨⟨Z180,Z6573,Z180,Z180⟩,⟨Z1316,Z7248,Z1316,Z1316⟩,⟨(R u110 Z2328 110),(R Z7695 u89 89),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3719⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6892,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1502,(R Z7431 u85 85),Z1502,Z1502⟩,⟨(R Z2782 u114 114),(R Z7791 u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4086⟩,⟨⟨(R u110 Z716 110),(R Z6991 u89 89),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1761 u114 114),(R Z7513 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z3115,Z4402⟩,⟨⟨Z1095,Z7140,Z1095,Z1095⟩,⟨(R u48 Z2039 48),Z7595,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3451,Z4696⟩⟩,⟨⟨⟨Z263,(R Z6737 u89 89),Z263,Z263⟩,⟨(R Z1357 u89 89),Z7267,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R Z7714 u89 89) u119 119),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3823⟩,⟨⟨(R Z506 u73 73),Z6916,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1546 96),(R Z7449 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2930 113),Z7826,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4158⟩,⟨⟨Z883,Z7011,Z883,Z883⟩,⟨(R u116 Z1847 116),Z7534,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z3179 u46 46),Z4466⟩,⟨⟨Z1141,Z7192,Z1141,Z1141⟩,⟨(R Z2135 u73 73),Z7624,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3512,Z5088⟩⟩,⟨⟨⟨Z300,Z6808,Z300,Z300⟩,⟨(R u75 Z1406 75),Z7290,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u113 Z2518 113),Z7738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3871⟩,⟨⟨Z591,Z6951,Z591,Z591⟩,⟨(R u32 Z1582 32),(R Z7470 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2994 u114 114),Z4234⟩,⟨⟨Z967,Z7051,Z967,Z967⟩,⟨Z1930,(R Z7557 u119 119),Z1930,Z1930⟩,Z3235,Z4554⟩,⟨⟨Z1191,Z7210,Z1191,Z1191⟩,⟨(R u110 Z2179 110),(R Z7645 u85 85),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3615,Z5602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6457 u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),(R Z7235 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2295,(R Z7672 u85 85),Z2295,Z2295⟩,Z3668⟩,⟨⟨Z380,Z6853,Z380,Z380⟩,⟨(R u96 Z1458 96),Z7418,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2731 u85 85) u119 119),Z7767,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4022⟩,⟨⟨Z692,(R Z6977 u85 85),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3073 u52 52),Z4342⟩,⟨⟨(R u116 Z1025 116),(R Z7119 u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1993,(R Z7581 u89 89),Z1993,Z1993⟩,Z3378,Z4648⟩⟩,⟨⟨⟨Z184,(R Z6637 u119 119),Z184,Z184⟩,⟨Z1325,(R Z7253 u119 119),Z1325,Z1325⟩,⟨Z2338,(R Z7700 u89 89),Z2338,Z2338⟩,Z3741⟩,⟨⟨(R u9 Z465 9),Z6903,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7435 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u51 Z2794 51),Z7796,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z4104⟩,⟨⟨Z748,Z6996,Z748,Z748⟩,⟨(R u51 Z1771 51),(R (R Z7518 u89 89) u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z3132,Z4426⟩,⟨⟨Z1105,Z7144,Z1105,Z1105⟩,⟨(R u48 Z2047 48),Z7602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3456,Z4706⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6753 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1371,Z7273,Z1371,Z1371⟩,⟨(R u48 Z2402 48),(R (R Z7723 u89 89) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3830⟩,⟨⟨(R Z510 u73 73),Z6936,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1556 96),Z7454,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2946,Z7830,Z2946,Z2946⟩,Z4166⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7018 u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7538,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3189,Z4486⟩,⟨⟨(R Z1145 u85 85),Z7197,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2145,Z7632,Z2145,Z2145⟩,Z3524,Z5429⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z6822 u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),(R Z7400 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7743,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3875⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6957,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1602 96),(R Z7479 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u51 Z3008 51),Z4262⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7086,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1948 u46 46),(R Z7562 u119 119),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4578⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7215 u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2186 u108 108),(R Z7650 u85 85),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3619,Z6065⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z6497 u89 89),Z87,Z87⟩,⟨(R u96 Z1245 96),(R Z7239 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2312,(R Z7685 u85 85),Z2312,Z2312⟩,Z3675⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6864,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1479,Z7422,Z1479,Z1479⟩,⟨Z2750,Z7773,Z2750,Z2750⟩,Z4042⟩,⟨⟨Z702,(R Z6982 u89 89),Z702,Z702⟩,⟨Z1712,(R Z7504 u85 85),Z1712,Z1712⟩,(R Z3078 u52 52),Z4358⟩,⟨⟨(R u116 Z1034 116),(R (R Z7124 u89 89) u119 119),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7586 u89 89),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3393,Z4660⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6693 u119 119),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1349,Z7257,Z1349,Z1349⟩,⟨(R Z2347 u111 111),(R Z7704 u89 89),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3760⟩,⟨⟨Z472,Z6907,Z472,Z472⟩,⟨(R u32 Z1521 32),(R (R Z7440 u89 89) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2864,Z7802,Z2864,Z2864⟩,Z4126⟩,⟨⟨(R u75 Z767 75),Z7001,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7522,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3147,Z4440⟩,⟨⟨Z1119,Z7155,Z1119,Z1119⟩,⟨Z2084,(R Z7608 u119 119),Z2084,Z2084⟩,Z3488,Z4800⟩⟩,⟨⟨⟨Z289,Z6761,Z289,Z289⟩,⟨(R Z1381 u11 11),Z7277,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2406 48),(R (R Z7727 u89 89) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3854⟩,⟨⟨(R u75 Z557 75),Z6941,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z7460,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2965,Z7847,Z2965,Z2965⟩,Z4182⟩,⟨⟨(R Z932 u114 114),Z7028,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7543,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3193,Z4526⟩,⟨⟨Z1159,Z7201,Z1159,Z1159⟩,⟨(R Z2159 u46 46),(R (R Z7636 u85 85) u89 89),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3553,Z5435⟩⟩,⟨⟨⟨Z335,(R Z6829 u89 89),Z335,Z335⟩,⟨(R u32 Z1430 32),Z7404,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7749,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3879⟩,⟨⟨Z622,Z6961,Z622,Z622⟩,⟨(R u96 Z1606 96),(R Z7484 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3018,Z4284⟩,⟨⟨Z992,Z7097,Z992,Z992⟩,⟨Z1957,(R Z7568 u85 85),Z1957,Z1957⟩,(R u48 (R u32 Z3284 32) 48),Z4596⟩,⟨⟨(R u32 Z1206 32),Z7220,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u75 Z2230 75),(R Z7655 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3635,Z6221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z6333 u119 119),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1218 32),(R (R Z7227 u85 85) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2247 48),(R Z7662 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3644⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6835 u89 89) u119 119),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),Z7410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7760,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3986⟩,⟨⟨Z660,Z6968,Z660,Z660⟩,⟨(R u96 Z1643 96),(R Z7489 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3044,Z4306⟩,⟨⟨Z1017,(R Z7103 u119 119),Z1017,Z1017⟩,⟨(R u110 Z1968 110),(R (R Z7574 u85 85) u119 119),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3335,Z4614⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6529 u89 89),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1307,(R Z7245 u89 89),Z1307,Z1307⟩,⟨(R Z2319 u46 46),(R Z7692 u89 89),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3713⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z6879 u119 119),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1485,(R Z7427 u85 85),Z1485,Z1485⟩,⟨Z2775,Z7779,Z2775,Z2775⟩,Z4078⟩,⟨⟨(R u110 Z707 110),(R (R Z6988 u89 89) u119 119),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1751,(R Z7510 u85 85),Z1751,Z1751⟩,Z3105,Z4386⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7133 u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2032 48),Z7592,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3434,Z4674⟩⟩,⟨⟨⟨Z247,(R Z6720 u89 89),Z247,Z247⟩,⟨(R Z1354 u89 89),Z7263,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7710 u89 89),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3810⟩,⟨⟨Z501,(R Z6913 u119 119),Z501,Z501⟩,⟨(R u32 Z1533 32),Z7445,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2921 113),(R Z7823 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4146⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7007,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1831,Z7529,Z1831,Z1831⟩,Z3156,Z4454⟩,⟨⟨Z1138,Z7189,Z1138,Z1138⟩,⟨(R Z2131 u73 73),Z7615,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3500,Z4825⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6803,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u75 Z1403 75),(R Z7287 u119 119),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u113 Z2515 113),Z7734,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3866⟩,⟨⟨Z565,(R Z6948 u89 89),Z565,Z565⟩,⟨(R u32 Z1575 32),Z7466,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2988,Z4212⟩,⟨⟨(R u51 Z943 51),Z7040,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1923 u69 69),Z7549,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u110 Z3204 110),Z4542⟩,⟨⟨Z1167,Z7206,Z1167,Z1167⟩,⟨Z2170,(R (R Z7642 u85 85) u89 89),Z2170,Z2170⟩,Z3589,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6403 u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1232 96),(R Z7231 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),(R (R Z7669 u85 85) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3663⟩,⟨⟨Z374,Z6848,Z374,Z374⟩,⟨(R u96 Z1452 96),Z7414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2712 113),(R Z7764 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4010⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6973 u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z7494,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z3050 u115 115),Z4330⟩,⟨⟨(R u116 Z1022 116),(R Z7109 u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1977,(R Z7578 u89 89),Z1977,Z1977⟩,Z3357,Z4630⟩⟩,⟨⟨⟨Z181,Z6575,Z181,Z181⟩,⟨Z1317,Z7249,Z1317,Z1317⟩,⟨(R u110 Z2329 110),(R Z7696 u89 89),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3733⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z6894,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1508,(R Z7432 u85 85),Z1508,Z1508⟩,⟨(R Z2783 u114 114),(R Z7792 u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4094⟩,⟨⟨(R u110 Z717 110),Z6992,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1762 u114 114),(R Z7514 u89 89),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z3121,Z4406⟩,⟨⟨Z1096,(R Z7141 u119 119),Z1096,Z1096⟩,⟨(R u48 Z2041 48),Z7597,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3452,Z4698⟩⟩,⟨⟨⟨Z267,Z6741,Z267,Z267⟩,⟨(R Z1358 u89 89),(R Z7268 u119 119),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7715 u89 89),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3826⟩,⟨⟨(R Z507 u73 73),Z6932,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1547 96),Z7450,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2933 113),(R Z7827 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4160⟩,⟨⟨Z894,Z7013,Z894,Z894⟩,⟨Z1848,(R Z7535 u119 119),Z1848,Z1848⟩,(R Z3181 u46 46),Z4470⟩,⟨⟨(R Z1142 u85 85),Z7193,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2136,(R Z7627 u119 119),Z2136,Z2136⟩,Z3517,Z5089⟩⟩,⟨⟨⟨Z308,Z6809,Z308,Z308⟩,⟨(R Z1408 u89 89),Z7291,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u113 Z2519 113),Z7739,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3872⟩,⟨⟨(R u75 Z593 75),Z6952,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1599 96),Z7471,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2996 u114 114),Z4246⟩,⟨⟨(R Z984 u115 115),Z7069,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1931,Z7558,Z1931,Z1931⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4560⟩,⟨⟨(R Z1195 u85 85),(R Z7211 u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 Z2180 110),(R Z7647 u85 85),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3616,Z5607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6467 u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1241 96),(R Z7236 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2306,(R Z7679 u85 85),Z2306,Z2306⟩,Z3670⟩,⟨⟨Z382,Z6854,Z382,Z382⟩,⟨Z1463,(R Z7419 u119 119),Z1463,Z1463⟩,⟨Z2734,Z7768,Z2734,Z2734⟩,Z4030⟩,⟨⟨(R Z694 u46 46),(R Z6979 u85 85),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7501 u85 85) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3074 u52 52),Z4346⟩,⟨⟨(R u116 Z1028 116),(R Z7120 u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1996,(R Z7583 u89 89),Z1996,Z1996⟩,Z3380,Z4654⟩⟩,⟨⟨⟨Z185,(R Z6639 u119 119),Z185,Z185⟩,⟨Z1327,Z7254,Z1327,Z1327⟩,⟨Z2339,(R (R Z7701 u89 89) u119 119),Z2339,Z2339⟩,Z3756⟩,⟨⟨(R u9 Z466 9),Z6904,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7436 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2796,Z7798,Z2796,Z2796⟩,Z4110⟩,⟨⟨(R u75 Z761 75),(R Z6997 u119 119),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7519 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3133,Z4430⟩,⟨⟨Z1107,Z7145,Z1107,Z1107⟩,⟨(R u48 Z2048 48),Z7603,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3458,Z4714⟩⟩,⟨⟨⟨Z284,Z6755,Z284,Z284⟩,⟨Z1373,(R Z7274 u119 119),Z1373,Z1373⟩,⟨(R u48 Z2403 48),(R Z7724 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3831⟩,⟨⟨(R u75 Z544 75),Z6937,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1557 96),Z7456,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2958,Z7831,Z2958,Z2958⟩,Z4170⟩,⟨⟨Z920,Z7019,Z920,Z920⟩,⟨Z1871,Z7539,Z1871,Z1871⟩,(R u110 Z3190 110),Z4494⟩,⟨⟨(R Z1146 u85 85),(R Z7198 u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2146,(R (R Z7633 u85 85) u89 89),Z2146,Z2146⟩,Z3525,Z5432⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6825 u85 85) u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),Z7401,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7745,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3876⟩,⟨⟨Z618,Z6958,Z618,Z618⟩,⟨(R u96 Z1603 96),Z7480,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3009,Z4270⟩,⟨⟨Z989,Z7088,Z989,Z989⟩,⟨(R Z1950 u46 46),(R Z7563 u119 119),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u48 (R u32 Z3274 32) 48),Z4582⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7216 u89 89),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2189,(R Z7651 u85 85),Z2189,Z2189⟩,Z3620,Z6067⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6499 u89 89),Z141,Z141⟩,⟨(R u96 Z1247 96),(R Z7240 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2313,(R Z7686 u85 85),Z2313,Z2313⟩,Z3680⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6865 u119 119),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1480,(R (R Z7423 u85 85) u89 89),Z1480,Z1480⟩,⟨Z2754,Z7774,Z2754,Z2754⟩,Z4050⟩,⟨⟨Z703,(R Z6983 u89 89),Z703,Z703⟩,⟨Z1723,(R Z7505 u85 85),Z1723,Z1723⟩,(R u116 Z3080 116),Z4362⟩,⟨⟨(R u116 Z1035 116),(R Z7126 u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7587 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3394,Z4662⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6695 u119 119),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1350,Z7258,Z1350,Z1350⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7705 u89 89),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3761⟩,⟨⟨Z478,Z6908,Z478,Z478⟩,⟨(R u32 Z1522 32),(R Z7441 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2865 u52 52),Z7809,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4130⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7002,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7523,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3152,Z4442⟩,⟨⟨Z1121,Z7156,Z1121,Z1121⟩,⟨(R u9 Z2090 9),Z7609,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3489,Z4802⟩⟩,⟨⟨⟨Z291,Z6762,Z291,Z291⟩,⟨(R Z1385 u11 11),(R Z7283 u119 119),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2408 48),(R (R Z7728 u89 89) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3859⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6943,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1561 96),Z7461,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7849 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4186⟩,⟨⟨(R Z933 u114 114),Z7030,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7544,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u110 Z3194 110),Z4530⟩,⟨⟨Z1160,Z7202,Z1160,Z1160⟩,⟨(R Z2162 u46 46),(R (R Z7638 u85 85) u89 89),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3557,Z5436⟩⟩,⟨⟨⟨Z336,(R Z6830 u89 89),Z336,Z336⟩,⟨(R u32 Z1431 32),Z7406,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u116 Z2671 116),(R Z7750 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3880⟩,⟨⟨(R u9 Z625 9),Z6962,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1607 96),(R Z7485 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u51 Z3019 51),Z4286⟩,⟨⟨Z1010,Z7098,Z1010,Z1010⟩,⟨(R u110 Z1958 110),(R Z7569 u85 85),(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z3318,Z4602⟩,⟨⟨(R u32 Z1210 32),Z7222,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u75 Z2231 75),(R (R Z7656 u85 85) u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3637,Z6223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z6335 u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),(R Z7228 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),(R Z7664 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3649⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6836 u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),(R Z7411 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7761,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3990⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6969,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),(R Z7490 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3046 u115 115),Z4314⟩,⟨⟨Z1018,Z7105,Z1018,Z1018⟩,⟨Z1969,(R Z7575 u85 85),Z1969,Z1969⟩,Z3337,Z4618⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6541,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1312,(R Z7246 u89 89),Z1312,Z1312⟩,⟨(R u110 Z2326 110),(R (R Z7693 u89 89) u119 119),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3715⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6881,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1486,(R Z7429 u85 85),Z1486,Z1486⟩,⟨Z2776,Z7780,Z2776,Z2776⟩,Z4080⟩,⟨⟨Z714,(R Z6989 u89 89),Z714,Z714⟩,⟨Z1756,(R Z7511 u85 85),Z1756,Z1756⟩,Z3108,Z4392⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7137,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R Z7593 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3436,Z4686⟩⟩,⟨⟨⟨Z261,Z6724,Z261,Z261⟩,⟨(R Z1355 u89 89),Z7264,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7711 u89 89),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3813⟩,⟨⟨Z503,Z6914,Z503,Z503⟩,⟨(R u32 Z1534 32),Z7446,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2924 113),Z7824,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4150⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7008,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z7531,Z1833,Z1833⟩,Z3158,Z4458⟩,⟨⟨Z1139,(R Z7190 u85 85),Z1139,Z1139⟩,⟨(R Z2133 u73 73),Z7616,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3508,Z4953⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6806 u85 85),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1404,(R Z7288 u119 119),Z1404,Z1404⟩,⟨(R u113 Z2516 113),Z7736,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3868⟩,⟨⟨(R Z588 u11 11),Z6949,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1576 32),Z7467,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2991,Z4218⟩,⟨⟨(R u51 Z954 51),Z7044,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1924,Z7550,Z1924,Z1924⟩,(R Z3206 u128 128),Z4546⟩,⟨⟨Z1172,Z7207,Z1172,Z1172⟩,⟨Z2171,(R Z7643 u85 85),Z2171,Z2171⟩,Z3613,Z5473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6405 u89 89),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1235 96),(R Z7233 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2260 48),(R Z7670 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3665⟩,⟨⟨Z377,Z6849,Z377,Z377⟩,⟨(R u96 Z1456 96),Z7415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2713 113),(R Z7765 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4014⟩,⟨⟨Z671,(R Z6974 u85 85),Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z7497 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3051 u115 115),Z4334⟩,⟨⟨Z1023,(R Z7111 u85 85),Z1023,Z1023⟩,⟨Z1989,(R Z7579 u89 89),Z1989,Z1989⟩,Z3372,Z4642⟩⟩,⟨⟨⟨Z182,(R Z6585 u119 119),Z182,Z182⟩,⟨Z1321,Z7250,Z1321,Z1321⟩,⟨(R u110 Z2330 110),(R Z7697 u89 89),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3735⟩,⟨⟨Z459,Z6896,Z459,Z459⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7433 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2785 u114 114),(R Z7793 u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4096⟩,⟨⟨Z724,Z6993,Z724,Z724⟩,⟨(R Z1763 u114 114),(R Z7515 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z3130 u53 53) u57 57),Z4414⟩,⟨⟨Z1101,Z7142,Z1101,Z1101⟩,⟨(R u48 Z2044 48),Z7598,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3454,Z4700⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6750,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1360,Z7269,Z1360,Z1360⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7716 u89 89),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3827⟩,⟨⟨(R Z508 u73 73),(R Z6934 u85 85),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1548 96),Z7452,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2936 113),(R Z7828 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4162⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7015,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1854 116),Z7536,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3182 u46 46),Z4478⟩,⟨⟨(R Z1143 u85 85),Z7194,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2138,(R Z7628 u119 119),Z2138,Z2138⟩,Z3519,Z5209⟩⟩,⟨⟨⟨Z310,Z6811,Z310,Z310⟩,⟨Z1413,Z7292,Z1413,Z1413⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7740,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3873⟩,⟨⟨(R u75 Z594 75),Z6954,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1600 96),Z7472,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2997 u114 114),Z4254⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7075,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1934,Z7559,Z1934,Z1934⟩,(R (R Z3260 u111 111) u128 128),Z4562⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7212,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u110 Z2181 110),(R (R Z7648 u85 85) u119 119),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3617,Z5861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z6477 u85 85) u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),(R Z7237 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2307,(R Z7681 u85 85),Z2307,Z2307⟩,Z3672⟩,⟨⟨Z391,Z6855,Z391,Z391⟩,⟨Z1466,Z7420,Z1466,Z1466⟩,⟨Z2748,Z7769,Z2748,Z2748⟩,Z4032⟩,⟨⟨(R Z695 u46 46),(R Z6980 u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7502 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3075,Z4350⟩,⟨⟨Z1029,(R Z7121 u89 89),Z1029,Z1029⟩,⟨Z1998,(R (R Z7584 u89 89) u119 119),Z1998,Z1998⟩,Z3384,Z4656⟩⟩,⟨⟨⟨Z186,Z6641,Z186,Z186⟩,⟨Z1347,Z7255,Z1347,Z1347⟩,⟨Z2340,(R Z7702 u89 89),Z2340,Z2340⟩,Z3758⟩,⟨⟨(R u9 Z469 9),(R Z6905 u85 85),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1519,(R Z7437 u89 89),Z1519,Z1519⟩,⟨Z2797,(R Z7799 u119 119),Z2797,Z2797⟩,Z4114⟩,⟨⟨(R u75 Z762 75),Z6998,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1796,(R Z7520 u89 89),Z1796,Z1796⟩,Z3135,Z4434⟩,⟨⟨Z1108,Z7153,Z1108,Z1108⟩,⟨(R u48 Z2050 48),Z7604,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3460,Z4722⟩⟩,⟨⟨⟨Z287,Z6756,Z287,Z287⟩,⟨Z1375,Z7275,Z1375,Z1375⟩,⟨(R u48 Z2404 48),(R Z7725 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3847⟩,⟨⟨(R u75 Z545 75),Z6938,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1558 96),(R Z7457 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2959,Z7832,Z2959,Z2959⟩,Z4174⟩,⟨⟨Z923,Z7020,Z923,Z923⟩,⟨Z1873,Z7541,Z1873,Z1873⟩,Z3191,Z4506⟩,⟨⟨Z1148,Z7199,Z1148,Z1148⟩,⟨Z2150,(R (R Z7634 u85 85) u89 89),Z2150,Z2150⟩,Z3531,Z5433⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6826 u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z7402,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7746,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3877⟩,⟨⟨(R u9 Z619 9),(R Z6959 u85 85),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1604 96),Z7482,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u51 Z3016 51),Z4278⟩,⟨⟨Z990,(R Z7091 u119 119),Z990,Z990⟩,⟨(R u110 Z1955 110),Z7565,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4592⟩,⟨⟨Z1201,Z7217,Z1201,Z1201⟩,⟨(R Z2212 u11 11),(R Z7652 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3632,Z6193⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6517 u89 89) u119 119),Z158,Z158⟩,⟨(R u9 Z1257 9),(R Z7241 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2314,(R Z7688 u89 89),Z2314,Z2314⟩,Z3697⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6866,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1481,(R Z7424 u85 85),Z1481,Z1481⟩,⟨(R (R Z2757 u50 50) u53 53),Z7775,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4058⟩,⟨⟨(R u110 Z704 110),(R Z6984 u89 89),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7507 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u116 Z3087 116),Z4366⟩,⟨⟨Z1036,Z7128,Z1036,Z1036⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z7588,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3395,Z4664⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6716,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1351,Z7260,Z1351,Z1351⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z7707 u89 89),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3762⟩,⟨⟨Z496,Z6909,Z496,Z496⟩,⟨(R u32 Z1523 32),(R Z7442 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2866 u52 52),Z7810,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4134⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7004,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z7524,Z1818,Z1818⟩,Z3153,Z4444⟩,⟨⟨Z1133,Z7157,Z1133,Z1133⟩,⟨(R u9 Z2096 9),Z7611,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3491,Z4803⟩⟩,⟨⟨⟨Z293,Z6786,Z293,Z293⟩,⟨(R u75 Z1394 75),Z7284,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2411 48),(R (R Z7729 u89 89) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3860⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6945,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1572,Z7463,Z1572,Z1572⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7851 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4194⟩,⟨⟨(R Z934 u114 114),(R Z7032 u119 119),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1919 u69 69),Z7545,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u110 Z3201 110),Z4534⟩,⟨⟨Z1161,(R Z7203 u85 85),Z1161,Z1161⟩,⟨(R u110 Z2167 110),(R (R (R Z7639 u85 85) u89 89) u119 119),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3559,Z5438⟩⟩,⟨⟨⟨Z346,(R Z6831 u89 89),Z346,Z346⟩,⟨(R u32 Z1432 32),(R Z7407 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u116 Z2672 116),Z7751,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3881⟩,⟨⟨Z628,Z6964,Z628,Z628⟩,⟨(R u96 Z1608 96),Z7486,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3031,Z4288⟩,⟨⟨(R Z1012 u52 52),Z7099,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u110 Z1959 110),(R Z7570 u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3322,Z4604⟩,⟨⟨(R u32 Z1212 32),(R Z7223 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u75 Z2235 75),(R Z7658 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3639,(R Z6307 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27253 ok27253)
