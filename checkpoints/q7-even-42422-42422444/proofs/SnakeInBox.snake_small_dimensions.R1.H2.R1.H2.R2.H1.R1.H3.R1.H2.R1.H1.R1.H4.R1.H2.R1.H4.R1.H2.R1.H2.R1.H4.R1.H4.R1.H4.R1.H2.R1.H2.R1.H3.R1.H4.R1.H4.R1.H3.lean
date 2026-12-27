import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s20888 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9372026969911710318676) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 129755929231374) (lf 101716168335525) (lf 101716168335525)) (lf 8117504253868195217548) (lf 3178789)) (node (node (lf 42334217707533) (lf 747686059164614682) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 7305793448880598712356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564384969) (lf 3342711)) (node (node (lf 114910844559497) (lf 141300398456900) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107355) (lf 129755526807620) (lf 12685107355) (lf 12685107355)) (lf 1777873) (lf 6346391615862070296604)) (node (node (lf 981871590655615114) (lf 129753781698568) (lf 981871590655615114) (lf 981871590655615114)) (lf 117111478853765) (lf 66528440393817) (lf 9372080988917983051816))) (node (node (node (lf 11208302727) (lf 9372081032898448162936) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 1071947981114359834) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 131405532717199) (lf 3473717)) (node (node (lf 6346382602072256233604) (lf 141298654019620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 130855441039396) (lf 11879686289) (lf 11879686289)) (lf 122060556427418) (lf 7822104113566684741648)) (node (node (lf 98966516727940) (lf 17248927946) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685058221) (lf 13557383286) (lf 12685058221) (lf 12685058221)) (lf 136355549880488) (lf 9371864809538799108124)) (node (node (lf 10551960982613844549646) (lf 1062977064535916552) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 117661167575174) (lf 745531) (lf 8855337975369133785142))) (node (node (node (lf 1188989886728962057) (lf 1157552656710696968) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130304007577771) (lf 1044946174559977498) (lf 130304007577771) (lf 130304007577771)) (lf 14027448525) (lf 3227975)) (node (node (lf 96216999387275) (lf 141298384912422) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482917) (lf 130852890525732) (lf 1482917) (lf 1482917)) (lf 14832803997) (lf 8043492064049366286352)) (node (node (lf 117658348617862) (lf 6051171642093026263048) (lf 117658348617862) (lf 117658348617862)) (node (lf 17114325175) (lf 1071965576119238724) (lf 17114325175) (lf 17114325175)) (lf 139654084813006) (lf 9371783745845017919518)) (node (node (lf 1319057) (lf 129753781731340) (lf 1319057) (lf 1319057)) (lf 128107132035269) (lf 3350935) (lf 9371846811632964010042))) (node (node (node (lf 7379454317793767399558) (lf 141296640360460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524510375) (lf 909818395200110628) (lf 97318524510375) (lf 97318524510375)) (lf 64327135158341) (lf 3178857)) (node (node (lf 7600842271574581174406) (lf 127554758180897) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825541145) (lf 8560181054193896308774) (lf 3825541145) (lf 3825541145)) (lf 17114587295) (lf 5829873772398985314328)) (node (node (lf 50029859676187) (lf 909817293809418248) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 13556940882) (lf 1548449) (lf 1548449)) (lf 9445818464107210014896) (lf 7379535391378320605224)) (node (node (lf 161631833489447) (lf 738668411999256590) (lf 161631833489447) (lf 161631833489447)) (lf 44535388872717) (lf 3326223) (lf 8855401035659521736776)))) (node (node (node (node (lf 9463472261) (lf 9371927891819419615318) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 7231862351899992031258) (lf 128104984289447) (lf 128104984289447)) (lf 8707854109071898083468) (lf 3326245)) (node (node (lf 86321394720907) (lf 891801247240732698) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 1062957275205369892) (lf 3288719377) (lf 3288719377)) (lf 16711885013) (lf 3473785)) (node (node (lf 7674638256168252833928) (lf 1157552660871446598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 111063963353158) (lf 105015911211163) (lf 105015911211163)) (lf 1712289) (lf 9371657643955939688476)) (node (node (lf 1286173) (lf 882780299258789896) (lf 1286173) (lf 1286173)) (lf 112163609419908) (lf 140754200363224) (lf 9371864818334892130348))) (node (node (node (lf 13355835527) (lf 17247928353) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 1044928582373933082) (lf 102816082665643) (lf 102816082665643)) (lf 8191291231262545068174) (lf 3440961)) (node (node (lf 7527046286980775231620) (lf 90170758676516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 129753378603044) (lf 16174686353) (lf 16174686353)) (lf 6241869853) (lf 9297843639466133225488)) (node (node (lf 116560313417860) (lf 17248927826) (lf 116560313417860) (lf 116560313417860)) (node (lf 16980091053) (lf 11409457234) (lf 16980091053) (lf 16980091053)) (lf 139104396091597) (lf 9371927859933582409756)) (node (node (lf 12819095695) (lf 129751499849736) (lf 12819095695) (lf 12819095695)) (lf 40136939708425) (lf 1153060608667254972) (lf 9371873831031705026614))) (node (node (node (lf 110512261111943) (lf 725164211797442572) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915460059277) (lf 111061010137114) (lf 103915460059277) (lf 103915460059277)) (lf 14027432137) (lf 3457353)) (node (node (lf 96217938927759) (lf 141298385190950) (lf 96217938927759) (lf 96217938927759)) (node (lf 1396149973103861798) (lf 111062084272166) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6376087639) (lf 7600833256674315042832)) (node (node (lf 1253401) (lf 7231817306008113594376) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 129755526086724) (lf 516157) (lf 516157)) (lf 139654017433774) (lf 8043708244528061857822)) (node (node (lf 1315079681447624741) (lf 1071965572361142284) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 8560262142083443769540) (lf 3514795) (lf 9298113878533520130106))) (node (node (node (lf 11476770955) (lf 93468018089998) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 1071947981785448484) (lf 131403519221927) (lf 131403519221927)) (lf 1761367) (lf 3285391)) (node (node (lf 44531361898509) (lf 15973302433) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 129755929428006) (lf 12416639145) (lf 12416639145)) (lf 761937) (lf 6198817661073102192664)) (node (node (lf 6107160603) (lf 738665113598590984) (lf 6107160603) (lf 6107160603)) (node (lf 2105529) (lf 129757942186066) (lf 2105529) (lf 2105529)) (lf 68727597867093) (lf 8043681228427855724584)) (node (node (lf 819750800968704134) (lf 1071947980309053454) (lf 819750800968704134) (lf 819750800968704134)) (lf 130306155323595) (lf 3490065) (lf 9298140907827865796680)))) (node (node (node (node (lf 1155205) (lf 9372062999808240975958) (lf 1155205) (lf 1155205)) (node (lf 97318121808009) (lf 1062939682347974682) (lf 97318121808009) (lf 97318121808009)) (lf 131405666967755) (lf 3260711)) (node (node (lf 112710479093899) (lf 129753177866266) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288670225) (lf 891802891676336164) (lf 3288670225) (lf 3288670225)) (lf 16711884953) (lf 3391869)) (node (node (lf 14295474329) (lf 141300532691014) (lf 14295474329) (lf 14295474329)) (node (lf 4094074925) (lf 130855172653126) (lf 4094074925) (lf 4094074925)) (lf 66528037642281) (lf 7527055294175667142684)) (node (node (lf 10537361549) (lf 891787498513547272) (lf 10537361549) (lf 10537361549)) (lf 179225630408775) (lf 8523849819) (lf 9372026949020989390894))) (node (node (node (lf 1122313) (lf 93467615436808) (lf 1122313) (lf 1122313)) (node (lf 102266259734699) (lf 93468824092698) (lf 102266259734699) (lf 102266259734699)) (lf 8781650092016033906830) (lf 3547567)) (node (node (lf 43432789811215) (lf 141298250973220) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 1062977066414964772) (lf 1482805) (lf 1482805)) (lf 6241755165) (lf 7379400270195359711248)) (node (node (lf 12282175623) (lf 141302814376040) (lf 12282175623) (lf 12282175623)) (node (lf 4228309039) (lf 127554758279272) (lf 4228309039) (lf 4228309039)) (lf 138554573168844) (lf 8043537107742221467678)) (node (node (lf 1318945) (lf 738667310205927436) (lf 1318945) (lf 1318945)) (lf 99135754527527676485861384) (lf 2105473) (lf 9150666024534118629430))) (node (node (node (lf 110512261111941) (lf 93469294034956) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 130857722658842) (lf 130304812884133) (lf 130304812884133)) (lf 14027399313) (lf 3162451)) (node (node (lf 113810124955787) (lf 141300398899268) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 130853293572134) (lf 12819292327) (lf 12819292327)) (lf 14967070927) (lf 7895990169053459496976)) (node (node (lf 1253513) (lf 1062934183581794312) (lf 1253513) (lf 1253513)) (node (lf 96718788214909369626001440) (lf 129755929690182) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1657395039200477232) (lf 9298140884738121613342)) (node (node (lf 99517413531813) (lf 765696608577994766) (lf 99517413531813) (lf 99517413531813)) (lf 120410416455883) (lf 3293449) (lf 9371909862027747311674))) (node (node (node (lf 13624270987) (lf 88520216166414) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 891806195714146340) (lf 105015105904783) (lf 105015105904783)) (lf 122060287959238) (lf 3482023)) (node (node (lf 82208726765350394861289480) (lf 11409473569) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622745) (lf 129753512820774) (lf 12416622745) (lf 12416622745)) (lf 1827033) (lf 9150296712871999160344)) (node (node (lf 102815008792731) (lf 747672310437429256) (lf 102815008792731) (lf 102815008792731)) (lf 9445588753034933305504) (lf 1675407238955171892) (lf 8855401018067335692328)) (node (node (lf 100067236438150) (lf 93468018491406) (lf 100067236438150) (lf 100067236438150)) (lf 112713566560397) (lf 3473689) (lf 9298276015816687157320)))) (node (node (node (node (lf 1613957) (lf 9372081016405773746266) (lf 1613957) (lf 1613957)) (node (lf 128104984289417) (lf 765703206453166106) (lf 128104984289417) (lf 128104984289417)) (lf 131405532717255) (lf 3522857)) (node (node (lf 112710479126669) (lf 88521021767706) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702697) (lf 891802893958037540) (lf 11879702697) (lf 11879702697)) (lf 121510733373595) (lf 3383707)) (node (node (lf 12147990661) (lf 141302815080552) (lf 12147990661) (lf 12147990661)) (node (lf 12685107381) (lf 127556906205288) (lf 12685107381) (lf 12685107381)) (lf 1621357445551554600) (lf 8043618171436002656284)) (node (node (lf 14832607389) (lf 130855440809992) (lf 14832607389) (lf 14832607389)) (lf 113812943986823) (lf 8389353531) (lf 9298122882434240004148))) (node (node (node (lf 40134926082057) (lf 1157533965012746248) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 909835986715328538) (lf 1417261) (lf 1417261)) (lf 5436448785) (lf 3293509)) (node (node (lf 1216014782356914191) (lf 891803996489564198) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622757) (lf 130857722740772) (lf 12416622757) (lf 12416622757)) (lf 16980353243) (lf 6198817656675055681552)) (node (node (lf 14429708423) (lf 17248911478) (lf 14429708423) (lf 14429708423)) (node (lf 12819325087) (lf 15839084662) (lf 12819325087) (lf 12819325087)) (lf 1135039063399170220) (lf 8043600158137004769310)) (node (node (lf 270353) (lf 1071947980174835724) (lf 270353) (lf 270353)) (lf 110514274869385) (lf 2105599) (lf 8043681238323460374586))) (node (node (node (lf 6198790635083801870468) (lf 88520081948684) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486540) (lf 130852219437082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6107603027) (lf 3318163)) (node (node (lf 6420178585566483398790) (lf 17248633002) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825655861) (lf 8560172046994641551398) (lf 3825655861) (lf 3825655861)) (lf 17114587351) (lf 9371864802941729341456)) (node (node (lf 12416393353) (lf 6125057697579801018376) (lf 12416393353) (lf 12416393353)) (node (lf 1564833) (lf 130857723019334) (lf 1564833) (lf 1564833)) (lf 132507192107185) (lf 7379517376979811090472)) (node (node (lf 98967322140804) (lf 909817294212071438) (lf 98967322140804) (lf 98967322140804)) (lf 113263389532298) (lf 3293453) (lf 9150666026733141884986))) (node (node (node (lf 7453250302387237781643) (lf 141303217242126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 129753781927972) (lf 131403384938639) (lf 131403384938639)) (lf 8120901705) (lf 3309941)) (node (node (lf 79724190736521) (lf 141300398178372) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 891820489767960644) (lf 16711622809) (lf 16711622809)) (lf 1810649) (lf 9150548914451132366872)) (node (node (lf 102815008776331) (lf 891806193835098120) (lf 102815008776331) (lf 102815008776331)) (lf 178126521434181) (lf 1684415537923153974) (lf 9298239969427482083368)) (node (node (lf 57727112241161) (lf 93468018769934) (lf 57727112241161) (lf 57727112241161)) (lf 130306960629957) (lf 3473693) (lf 9372062994310682837068))))) (node (node (node (node (node (lf 1138821) (lf 9372081013107238862932) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 129751902208014) (lf 92919941079177) (lf 92919941079177)) (lf 8707800064226900869260) (lf 3195173)) (node (node (lf 42334217805837) (lf 1157516374034399258) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 909834887874773028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711885015) (lf 3408249)) (node (node (lf 7674566190327676371080) (lf 141300398473284) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399583387) (lf 130855038435396) (lf 103916399583387) (lf 103916399583387)) (lf 2105561) (lf 6862900449926877265948)) (node (node (lf 981886983952629915) (lf 130853293326344) (lf 981886983952629915) (lf 981886983952629915)) (lf 117111747289221) (lf 113643749955258445950812216) (lf 7527055302971760164908))) (node (node (node (lf 13355786375) (lf 88520082333708) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 882798995788300314) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 131406606491847) (lf 3359031)) (node (node (lf 7526974222789667537028) (lf 891802896977936420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 111061681209380) (lf 16174686381) (lf 16174686381)) (lf 999920078253801626) (lf 7895891089861657165840)) (node (node (lf 116558702772356) (lf 17248632948) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685058205) (lf 127554758180946) (lf 12685058205) (lf 12685058205)) (lf 131957033337000) (lf 8855419025868775440412)) (node (node (lf 10671579279) (lf 1071984263790657544) (lf 10671579279) (lf 10671579279)) (lf 117661570228358) (lf 14020102025498824769596) (lf 9150485880549023481910))) (node (node (node (lf 92918464454791) (lf 141303082975240) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059301) (lf 129755929329690) (lf 103915460059301) (lf 103915460059301)) (lf 14027448521) (lf 3260743)) (node (node (lf 113809185431691) (lf 1157552658723962918) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622757) (lf 90167873273892) (lf 12416622757) (lf 12416622757)) (lf 16980353229) (lf 9150341744470226436112)) (node (node (lf 117659959279768) (lf 765690011105476616) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819226783) (lf 111063828414532) (lf 12819226783) (lf 12819226783)) (lf 139654084812974) (lf 8043681222930297585694)) (node (node (lf 1351717) (lf 130853293359116) (lf 1351717) (lf 1351717)) (lf 128107668906181) (lf 3416479) (lf 8043699252721969889338))) (node (node (node (lf 7379454317793767399556) (lf 141296640376844) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524510351) (lf 747687703600218148) (lf 97318524510351) (lf 97318524510351)) (lf 14564368581) (lf 3211625)) (node (node (lf 7600842271574514024582) (lf 141302814818408) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639529) (lf 1062958374851231782) (lf 8120639529) (lf 8120639529)) (lf 9371950412022486253726) (lf 6198808653873847435288)) (node (node (lf 6107144219) (lf 738665111182671880) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 13556957266) (lf 2105533) (lf 2105533)) (lf 9445818464107209818288) (lf 8855274917277769089064)) (node (node (lf 161631833538599) (lf 738668412133474318) (lf 161631833538599) (lf 161631833538599)) (lf 51132458639373) (lf 3375377) (lf 9150548940839411433544)))) (node (node (node (node (lf 1122437) (lf 9150666042126304673878) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 7305649328194964455450) (lf 101716168335497) (lf 101716168335497)) (lf 1695823) (lf 3162407)) (node (node (lf 95117487743115) (lf 111061480194074) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703087) (lf 1071964474460110884) (lf 7583703087) (lf 7583703087)) (lf 14564368537) (lf 3506553)) (node (node (lf 679963) (lf 141303083483206) (lf 679963) (lf 679963)) (node (lf 12550758555) (lf 108863060328518) (lf 12550758555) (lf 12550758555)) (lf 9445732885817342951584) (lf 7379454319987958022172)) (node (node (lf 10478020867438799962124) (lf 8560172030501967134728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 116561655931012) (lf 140754200363192) (lf 9372026947921477763116))) (node (node (node (lf 1368199) (lf 1157502079175065608) (lf 1368199) (lf 1368199)) (node (lf 96218878664843) (lf 129753781846042) (lf 96218878664843) (lf 96218878664843)) (lf 8781587041621250719886) (lf 3473729)) (node (node (lf 7527046286980976582788) (lf 1157552658589745188) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12550856885) (lf 130852890230820) (lf 12550856885) (lf 12550856885)) (lf 8389369941) (lf 5829873768000938803216)) (node (node (lf 10671562887) (lf 17247944786) (lf 10671562887) (lf 10671562887)) (node (lf 16980091037) (lf 11409473618) (lf 16980091037) (lf 16980091037)) (lf 139104396091565) (lf 9372026939125384740892)) (node (node (lf 14966579343) (lf 130851011461128) (lf 14966579343) (lf 14966579343)) (lf 57729259986953) (lf 2089087) (lf 9371900852629469298742))) (node (node (node (lf 92918464454789) (lf 738678858970333196) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 129752707514394) (lf 130304812884139) (lf 130304812884139)) (lf 16174948557) (lf 3490121)) (node (node (lf 113810124972175) (lf 141298385207334) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639143) (lf 93469629104166) (lf 12416639143) (lf 12416639143)) (lf 6376054815) (lf 7895981161854204739600)) (node (node (lf 1261056277933719577) (lf 7305604282303086018568) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 516153) (lf 130855037714500) (lf 516153) (lf 516153)) (lf 1974385) (lf 8043735266125826129950)) (node (node (lf 160531650773029) (lf 111060070318092) (lf 160531650773029) (lf 160531650773029)) (lf 7969930299079227113608) (lf 3547567) (lf 8043744288718243676218))) (node (node (node (lf 13624254603) (lf 93469294051342) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 747687705881919524) (lf 105015105904807) (lf 105015105904807)) (lf 65426781003847) (lf 3408241)) (node (node (lf 26939175854089) (lf 17248927914) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 130855441055782) (lf 12416639129) (lf 12416639129)) (lf 729169) (lf 6641539518842936737816)) (node (node (lf 50031738740763) (lf 765703205245206536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 15973843026) (lf 1450145) (lf 1450145)) (lf 68727597867061) (lf 9371846801737359360040)) (node (node (lf 100067236446375) (lf 882798994982993934) (lf 100067236446375) (lf 100067236446375)) (lf 114912724082829) (lf 3375385) (lf 9371927884122838220872)))) (node (node (node (node (lf 11074117765) (lf 9372081014206750490710) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 1071946881602715674) (lf 101716168319113) (lf 101716168319113)) (lf 114912858300559) (lf 3309863)) (node (node (lf 112711552835723) (lf 130852689494042) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 8560181053094384680996) (lf 7583703081) (lf 7583703081)) (lf 1794139) (lf 3416479)) (node (node (lf 12147957893) (lf 13557309522) (lf 12147957893) (lf 12147957893)) (node (lf 8389107765) (lf 108863060607046) (lf 8389107765) (lf 8389107765)) (lf 62129453998121) (lf 7600842270470639566876)) (node (node (lf 12684861595) (lf 1062958372837965832) (lf 12684861595) (lf 12684861595)) (lf 179226167279687) (lf 8523849787) (lf 9372080992216517935150))) (node (node (node (lf 22541666230281) (lf 93469294002184) (lf 22541666230281) (lf 22541666230281)) (node (lf 95669055742090) (lf 909834887203684378) (lf 95669055742090) (lf 95669055742090)) (lf 7583965263) (lf 3178821)) (node (node (lf 43433863553039) (lf 141298250989604) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 1071984265669705764) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8389369885) (lf 7600761199080276983824)) (node (node (lf 14429659271) (lf 141302814392424) (lf 14429659271) (lf 14429659271)) (node (lf 4228309023) (lf 127554758295656) (lf 4228309023) (lf 4228309023)) (lf 138554573168812) (lf 6862963501421172195358)) (node (node (lf 270367) (lf 738667312621846540) (lf 270367) (lf 270367)) (lf 114912455614661) (lf 1056893) (lf 9372026953419035902006))) (node (node (node (lf 110511187435657) (lf 1157532865769537548) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 129752707792922) (lf 130303739076749) (lf 130303739076749)) (lf 16174948497) (lf 3195219)) (node (node (lf 113811198697611) (lf 108863060230177) (lf 113811198697611) (lf 113811198697611)) (node (lf 1564855) (lf 93469629382694) (lf 1564855) (lf 1564855)) (lf 17114587355) (lf 9371765723749927010320)) (node (node (lf 1515673) (lf 1071941382836535304) (lf 1515673) (lf 1515673)) (node (lf 1564861) (lf 130855441317958) (lf 1564861) (lf 1564861)) (lf 13577380161131920359472) (lf 9371927861033094037534)) (node (node (lf 95119098552453) (lf 765702106136215566) (lf 95119098552453) (lf 95119098552453)) (lf 120410282221707) (lf 3326217) (lf 9150566947541339553850))) (node (node (node (lf 11476885643) (lf 141296774299662) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746027) (lf 111062084255780) (lf 131404458746027) (lf 131404458746027)) (lf 5973401685) (lf 3506545)) (node (node (lf 82209907429036952849072140) (lf 17248370806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 130853024448550) (lf 16711622837) (lf 16711622837)) (lf 1827025) (lf 9297870665461944008728)) (node (node (lf 120407194837147) (lf 1062940780651659272) (lf 120407194837147) (lf 120407194837147)) (lf 1613893) (lf 66528440148023) (lf 9150548923247225389096)) (node (node (lf 1384489) (lf 1044928581568626702) (lf 1384489) (lf 1384489)) (lf 130306960629963) (lf 3490073) (lf 9372062992111659581512)))) (node (node (node (node (lf 13221798021) (lf 9298276037806919712880) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 909818394529021978) (lf 128105521160329) (lf 128105521160329)) (lf 113813078204559) (lf 3391789)) (node (node (lf 112711552868493) (lf 141297579900954) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 111061680930852) (lf 11879702673) (lf 11879702673)) (lf 122610245001371) (lf 5756068777307456864272)) (node (node (lf 14295474309) (lf 15839346721) (lf 14295474309) (lf 14295474309)) (node (lf 12685107373) (lf 15839346858) (lf 12685107373) (lf 12685107373)) (lf 1621361843598065704) (lf 9297996768450533867548)) (node (node (lf 8117414157133615939724) (lf 1044909887320637448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 118210990497927) (lf 1040475) (lf 9372026952319524274228))) (node (node (node (lf 1188972293469110281) (lf 111061480046600) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1351112876781576204) (lf 1062958374045925402) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 7583965257) (lf 3342661)) (node (node (lf 1216014783430656015) (lf 1157533967026012198) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515701) (lf 129753378881572) (lf 1515701) (lf 1515701)) (lf 14832853149) (lf 6346391609265000529936)) (node (node (lf 14429905055) (lf 17248927860) (lf 14429905055) (lf 14429905055)) (node (lf 17114325179) (lf 15973302388) (lf 17114325179) (lf 17114325179)) (lf 140203907735759) (lf 9371765731446508404766)) (node (node (lf 1319071) (lf 882798994848776204) (lf 1319071) (lf 1319071)) (lf 128107132035271) (lf 2105597) (lf 8855337977568157040698))) (node (node (node (lf 7379382255801213173892) (lf 141296640081932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488437388) (lf 765703207124254756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6107619411) (lf 3408225)) (node (node (lf 7600770206283894702214) (lf 11409178657) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655833) (lf 1062957275339587622) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 7896134284241535614992)) (node (node (lf 1269787) (lf 765702105733562376) (lf 1269787) (lf 1269787)) (node (lf 2105535) (lf 127556905664594) (lf 2105535) (lf 2105535)) (lf 132507057856721) (lf 8855256902879259574312)) (node (node (lf 98967590576260) (lf 738668409717555214) (lf 98967590576260) (lf 98967590576260)) (lf 119860459298954) (lf 3211535) (lf 9372026955618059157562))) (node (node (node (lf 1155085) (lf 141296774578190) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 130853293555748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5973286937) (lf 3211639)) (node (node (lf 114908697059465) (lf 1157552660737228868) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150418326558640242840) (lf 111063829135428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1810641) (lf 9150566928849641881624)) (node (node (lf 120407194820747) (lf 111062084026376) (lf 120407194820747) (lf 120407194820747)) (lf 178126521466949) (lf 1684412239320891446) (lf 9372026945722454507560)) (node (node (lf 57727112224777) (lf 93468018786318) (lf 57727112224777) (lf 57727112224777)) (lf 130305886822541) (lf 3490077) (lf 9372081008709192351820))))) (node (node (node (node (node (lf 1138823) (lf 9150566962934502342742) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 6125057707475405668378) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898132620) (lf 3260709)) (node (node (lf 1207006483456327693) (lf 93468823396378) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8781505959233624260750) (lf 882795692421578788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564384921) (lf 3424633)) (node (node (lf 7674638256168252850316) (lf 111063963279430) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325099) (lf 107763548979268) (lf 12819325099) (lf 12819325099)) (lf 1777825) (lf 7600770212876601507868)) (node (node (lf 981886983818403978) (lf 93467616116744) (lf 981886983818403978) (lf 981886983818403978)) (lf 116561924391109) (lf 113643749955258445145505848) (lf 7895990184446622285868))) (node (node (node (lf 1171591) (lf 141302814277665) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123400) (lf 891806195043057690) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 131405532684431) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 1157533966891794468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653521) (lf 111061681225764) (lf 11879653521) (lf 11879653521)) (lf 120960977551514) (lf 8043465042451602014224)) (node (node (lf 116560313417880) (lf 141302814277714) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091061) (lf 15839084626) (lf 16980091061) (lf 16980091061)) (lf 136355079848104) (lf 9150566931048665137180)) (node (node (lf 12819095707) (lf 130857722511368) (lf 12819095707) (lf 12819095707)) (lf 1646665) (lf 140754468831420) (lf 9371846809433940754486))) (node (node (node (lf 110510650499207) (lf 141296371925000) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 130855440957466) (lf 95119232770189) (lf 95119232770189)) (lf 16174948559) (lf 3293511)) (node (node (lf 96216999387271) (lf 141303083221030) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058213) (lf 882798996593606694) (lf 12685058213) (lf 12685058213)) (lf 14832738461) (lf 6420241635954756255760)) (node (node (lf 117659959230598) (lf 6125012661583527231496) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325167) (lf 129755929673796) (lf 17114325167) (lf 17114325167)) (lf 131957436039342) (lf 7600977379558972555294)) (node (node (lf 29140078370853) (lf 93467884552204) (lf 29140078370853) (lf 29140078370853)) (lf 119310502109321) (lf 3449251) (lf 9371864826031473524794))) (node (node (node (lf 9597722763) (lf 725164211931660302) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 8560036937906308562980) (lf 131403519221931) (lf 131403519221931)) (lf 14832804037) (lf 3309929)) (node (node (lf 9346855575561) (lf 17248911530) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 1071965574105972774) (lf 8120639513) (lf 8120639513)) (lf 778333) (lf 7895909108658213191704)) (node (node (lf 50031738724379) (lf 8560027915313891016712) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 127556905779304) (lf 1515697) (lf 1515697)) (lf 9445818464106941382832) (lf 9150422822457658785832)) (node (node (lf 100617059377319) (lf 765703205647859726) (lf 100617059377319) (lf 100617059377319)) (lf 12249052440094493409292) (lf 3440913) (lf 8855419050058031251528)))) (node (node (node (node (lf 11074084997) (lf 9372026971011221946454) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 909817295017377818) (lf 128105521160359) (lf 128105521160359)) (lf 52232104501263) (lf 3211559)) (node (node (lf 112709673787531) (lf 88521021472794) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 882795694837497892) (lf 3288702993) (lf 3288702993)) (lf 16711885001) (lf 3187075)) (node (node (lf 10537345157) (lf 141303217700934) (lf 10537345157) (lf 10537345157)) (node (lf 855787295844155546) (lf 1044943976610463814) (lf 855787295844155546) (lf 855787295844155546)) (lf 1908841) (lf 7379472334386467536924)) (node (node (lf 10478164998020239958042) (lf 1062957273326321672) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 116561924366468) (lf 140754200232120) (lf 9372080991117006307372))) (node (node (node (lf 1630343) (lf 725164211529007112) (lf 1630343) (lf 1630343)) (node (lf 102815948431499) (lf 130853293473818) (lf 102815948431499) (lf 102815948431499)) (lf 8781650092566125297806) (lf 3506497)) (node (node (lf 1171471) (lf 141303083204644) (lf 1171471) (lf 1171471)) (node (lf 1532087) (lf 90167738777636) (lf 1532087) (lf 1532087)) (lf 6241820701) (lf 6198808649475800924176)) (node (node (lf 12282224793) (lf 141303083761768) (lf 12282224793) (lf 12282224793)) (node (lf 4228341815) (lf 129757942726760) (lf 4228341815) (lf 4228341815)) (lf 132507057627309) (lf 9372080982320913285148)) (node (node (lf 14966841503) (lf 765696608443777036) (lf 14966841503) (lf 14966841503)) (lf 57729259970569) (lf 140754602934462) (lf 9371909859828724056118))) (node (node (node (lf 110510650499205) (lf 1157515273583230988) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 1062977065743876122) (lf 130303739125901) (lf 130303739125901)) (lf 14027432081) (lf 3539273)) (node (node (lf 113811198713999) (lf 107763548586017) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515703) (lf 1044928583179239462) (lf 1515703) (lf 1515703)) (lf 6375989279) (lf 9371720687753653223440)) (node (node (lf 10330573028833030774792) (lf 909811796251197448) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 130857723002948) (lf 516145) (lf 516145)) (lf 1657395039200673872) (lf 8855419026968287068190)) (node (node (lf 160532187643941) (lf 129755929214988) (lf 160532187643941) (lf 160532187643941)) (lf 8560262142083443769480) (lf 3178761) (lf 9150548933142830039098))) (node (node (node (lf 10403045515) (lf 1157532865903755278) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 747687706016137252) (lf 96218744414351) (lf 96218744414351)) (lf 14564384967) (lf 3441009)) (node (node (lf 44531361898505) (lf 11409457185) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 111061815427110) (lf 16711622839) (lf 16711622839)) (lf 106390194915959185433296928) (lf 7822131139562495524888)) (node (node (lf 6107389979) (lf 7231871349203642138632) (lf 6107389979) (lf 6107389979)) (lf 2105521) (lf 66528305913909) (lf 9371864816135868874792)) (node (node (lf 95668787273862) (lf 891806194237751310) (lf 95668787273862) (lf 95668787273862)) (lf 121509793849541) (lf 3408153) (lf 9298239987019668127816)))) (node (node (node (node (lf 13221601413) (lf 9150666044325327929434) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 738675009069023258) (lf 128105521160357) (lf 128105521160357)) (lf 131405666967751) (lf 3326247)) (node (node (lf 95117487743109) (lf 141303217340442) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703057) (lf 1062958374717014052) (lf 7583703057) (lf 7583703057)) (lf 6376087579) (lf 3441021)) (node (node (lf 14295441541) (lf 17248632914) (lf 14295441541) (lf 14295441541)) (node (lf 4094009373) (lf 108863060623430) (lf 4094009373) (lf 4094009373)) (lf 66527500509225) (lf 7895990175650529263644)) (node (node (lf 12684861581) (lf 111059801882632) (lf 12684861581) (lf 12684861581)) (lf 179226167328839) (lf 1024091) (lf 9371765743541136310324))) (node (node (node (lf 40133852274697) (lf 1157532865501102088) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266125508746) (lf 1062957274534281242) (lf 102266125508746) (lf 102266125508746)) (lf 5436465169) (lf 3195205)) (node (node (lf 43433863667727) (lf 93469628743713) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387172460931514421) (lf 1044925281288912932) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14832853205) (lf 7895909104260166680592)) (node (node (lf 14429905049) (lf 17248927980) (lf 14429905049) (lf 14429905049)) (node (lf 12819325111) (lf 15973843114) (lf 12819325111) (lf 12819325111)) (lf 131957301805228) (lf 8043555122140730982430)) (node (node (lf 270365) (lf 765703205513641996) (lf 270365) (lf 270365)) (lf 119310502125765) (lf 1056889) (lf 9372062982216054931510))) (node (node (node (lf 110512261177481) (lf 891801246301208588) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936768500368374268044) (lf 129752707809306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 50033618231379) (lf 3277139)) (node (node (lf 113811198697607) (lf 141300533116998) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499303) (lf 93469629399078) (lf 1499303) (lf 1499303)) (lf 14967070879) (lf 7600977371862391160848)) (node (node (lf 1777817) (lf 693629117190586376) (lf 1777817) (lf 1777817)) (node (lf 1564857) (lf 129755660304454) (lf 1564857) (lf 1564857)) (lf 13577380161131920359472) (lf 9372026940224896368670)) (node (node (lf 98967590600869) (lf 7231862345302922264590) (lf 98967590600869) (lf 98967590600869)) (lf 120410416439435) (lf 3178765) (lf 9298140900131284402234))) (node (node (node (lf 13624369291) (lf 1157552657113350158) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 93469494886436) (lf 131403384971407) (lf 131403384971407)) (lf 8120901719) (lf 3539313)) (node (node (lf 82209907429036952849072136) (lf 1157533969039278148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 1071984265803923494) (lf 12416524441) (lf 12416524441)) (lf 2105567) (lf 9371765728147973521432)) (node (node (lf 102814874558603) (lf 1071947979906400264) (lf 102814874558603) (lf 102814874558603)) (lf 46734412161093) (lf 69826975031351) (lf 8855419032465845207080)) (node (node (lf 22542605918217) (lf 129753781747726) (lf 22542605918217) (lf 22542605918217)) (lf 130305886871693) (lf 3391773) (lf 9372081006510169096264)))) (node (node (node (node (lf 9597689991) (lf 9372063014101892137072) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 8560036932408750424090) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 131406606491851) (lf 3391797)) (node (node (lf 112711552835717) (lf 1157516374705487908) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 1044946175231066148) (lf 16174686383) (lf 16174686383)) (lf 122060556427466) (lf 5829855753602429288464)) (node (node (lf 14295670941) (lf 17248911562) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 15973564586) (lf 12685107357) (lf 12685107357)) (lf 132506789159081) (lf 9371783744745506291740)) (node (node (lf 1302559) (lf 129751499554824) (lf 1302559) (lf 1302559)) (lf 117661570236615) (lf 1040443) (lf 9372080995515052818484))) (node (node (node (lf 1188989885655154697) (lf 88519813513224) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318390292645) (lf 1071965573300666394) (lf 97318390292645) (lf 97318390292645)) (lf 5436416017) (lf 3162439)) (node (node (lf 1216014783430770703) (lf 111061815795750) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685058213) (lf 129753378897956) (lf 12685058213) (lf 12685058213)) (lf 14832804045) (lf 7526983229984559317008)) (node (node (lf 14429905031) (lf 17248927862) (lf 14429905031) (lf 14429905031)) (node (lf 12819292335) (lf 15973302390) (lf 12819292335) (lf 12819292335)) (lf 140203907735727) (lf 8043618172535514284062)) (node (node (lf 1319069) (lf 891806194103533580) (lf 1319069) (lf 1319069)) (lf 128107668906183) (lf 2105593) (lf 9150485882748046737466))) (node (node (node (lf 7379454313395251101828) (lf 1157552656979132428) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 7231871364596804927524) (lf 1433647) (lf 1433647)) (lf 1522266157846528083) (lf 3514795)) (node (node (lf 7600842263877932630150) (lf 11409825874) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 1071964474594328614) (lf 8120639543) (lf 8120639543)) (lf 17114587343) (lf 9372026932528314974224)) (node (node (lf 2080612379) (lf 7231862342004387381256) (lf 2080612379) (lf 2080612379)) (node (lf 1548473) (lf 15839346770) (lf 1548473) (lf 1548473)) (lf 132507057856689) (lf 9150404808059149271080)) (node (node (lf 1368103) (lf 1062939681542668302) (lf 1368103) (lf 1368103)) (lf 119860593516682) (lf 3244303) (lf 9298276008120105762874))) (node (node (node (lf 24740957921293) (lf 141296774594574) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 93469495164964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8120901657) (lf 3252619)) (node (node (lf 97316510998665) (lf 141303083466820) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341787) (lf 107763548700740) (lf 4228341787) (lf 4228341787)) (lf 2105565) (lf 9372026936926361485336)) (node (node (lf 120409073901723) (lf 93467615838216) (lf 120409073901723) (lf 120409073901723)) (lf 117111747322053) (lf 2039929) (lf 9298275998224501112872)) (node (node (lf 89464347826477860678565896) (lf 1071965572495360014) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 130306960629901) (lf 3359007) (lf 9372026966613175435342))))) (node (node (node (node (node (lf 9262121092) (lf 9298140915524447191126) (lf 9262121092) (lf 9262121092)) (node (lf 97318121824393) (lf 765702106941521946) (lf 97318121824393) (lf 97318121824393)) (lf 8707854107422429315212) (lf 3309861)) (node (node (lf 1207006484530069517) (lf 93469294149658) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719405) (lf 8560172045895129923620) (lf 3288719405) (lf 3288719405)) (lf 14564368585) (lf 3449251)) (node (node (lf 7674638256168252850312) (lf 141300532396102) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325083) (lf 107763548995652) (lf 12819325083) (lf 12819325083)) (lf 2105553) (lf 8043492070646436053020)) (node (node (lf 981886983952621706) (lf 93467616133128) (lf 981886983952621706) (lf 981886983952621706)) (lf 954875284611965060) (lf 113643749955257345633878072) (lf 9371765739143089799212))) (node (node (node (lf 11208351879) (lf 17248911393) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 111062084173850) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 131406606491791) (lf 3408193)) (node (node (lf 7527046286980976582794) (lf 111061681578020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686377) (lf 1044925280483426340) (lf 16174686377) (lf 16174686377)) (lf 122060489179290) (lf 9150269686876188377104)) (node (node (lf 116560313385092) (lf 17248911442) (lf 116560313385092) (lf 116560313385092)) (node (lf 12684992669) (lf 15973302354) (lf 12684992669) (lf 12684992669)) (lf 1117024664621220008) (lf 9298140883638609985564)) (node (node (lf 14966579355) (lf 129751499833352) (lf 14966579355) (lf 14966579355)) (lf 57729259987013) (lf 140754468700348) (lf 9371864823832450269238))) (node (node (node (lf 110511187370119) (lf 141296371941384) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 111061010120730) (lf 130303739125925) (lf 130303739125925)) (lf 14027448465) (lf 3342663)) (node (node (lf 113809185431687) (lf 141303217438758) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 891806195848364070) (lf 1499191) (lf 1499191)) (lf 16980353181) (lf 7379472327789397770256)) (node (node (lf 117659959279750) (lf 765696608175341576) (lf 117659959279750) (lf 117659959279750)) (node (lf 17114325151) (lf 130855441301572) (lf 17114325151) (lf 17114325151)) (lf 1144046262788145326) (lf 8043699237328807100446)) (node (node (lf 1315079681447624741) (lf 93467884568588) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 128106595131529) (lf 3482023) (lf 9150539925943575281722))) (node (node (node (lf 10403029131) (lf 1157516373229092878) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 1062940782530707492) (lf 97318524477583) (lf 97318524477583)) (lf 120960776315076) (lf 3342697)) (node (node (lf 26939175854093) (lf 15973302305) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 111061815148582) (lf 12416639157) (lf 12416639157)) (lf 778329) (lf 8043483061248158040088)) (node (node (lf 3959676955) (lf 1071946880394756104) (lf 3959676955) (lf 3959676955)) (node (lf 1515681) (lf 15973843146) (lf 1515681) (lf 1515681)) (lf 9445818463007429755056) (lf 7896107275837910876200)) (node (node (lf 96218610196615) (lf 8560036925811680657422) (lf 96218610196615) (lf 96218610196615)) (lf 114912724082885) (lf 3457297) (lf 9150566955237920948296)))) (node (node (node (node (lf 13221568645) (lf 9298276023513268551766) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 738675006787321882) (lf 128104447402121) (lf 128104447402121)) (lf 114912858300615) (lf 3227943)) (node (node (lf 95118293049483) (lf 1157552657918656538) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 909835987386417188) (lf 7583703085) (lf 7583703085)) (lf 14564270233) (lf 3219847)) (node (node (lf 12147990681) (lf 141300532674630) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 129755661025350) (lf 4094124061) (lf 4094124061)) (lf 66528037642313) (lf 9371720694350722990108)) (node (node (lf 10478164998020239958028) (lf 1071964472581062664) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1630279) (lf 1040509) (lf 9371765740242601426990))) (node (node (node (lf 13356032135) (lf 1157516372826439688) (lf 13356032135) (lf 13356032135)) (node (lf 837765199746654346) (lf 93468824076314) (lf 837765199746654346) (lf 837765199746654346)) (lf 8781650092566125265038) (lf 3522881)) (node (node (lf 25840603766799) (lf 141303217422372) (lf 25840603766799) (lf 25840603766799)) (node (lf 12483739828) (lf 90167872995364) (lf 12483739828) (lf 12483739828)) (lf 8389369933) (lf 6420169578360718196752)) (node (node (lf 14429708441) (lf 141303217979496) (lf 14429708441) (lf 14429708441)) (node (lf 4228341791) (lf 130857454354536) (lf 4228341791) (lf 4228341791)) (lf 139104127393965) (lf 7379454321087469649950)) (node (node (lf 8191210140627843104910) (lf 7305649320498383061004) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 99135754527527676485877768) (lf 1153061708313116862) (lf 9371927874227233570870))) (node (node (node (lf 92919001325701) (lf 1157516373094875148) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 1044919783864991770) (lf 130304007577765) (lf 130304007577765)) (lf 16174948553) (lf 3391821)) (node (node (lf 96217938911371) (lf 107763549347908) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639143) (lf 129753781944358) (lf 12416639143) (lf 12416639143)) (lf 14967070935) (lf 7527055287578597376016)) (node (node (lf 10330573028833030774792) (lf 8559982879317617229832) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466993) (lf 111063962632262) (lf 466993) (lf 466993)) (lf 1657395039200673840) (lf 9150566932148176764958)) (node (node (lf 160532187676709) (lf 129751767990284) (lf 160532187676709) (lf 160532187676709)) (lf 8560262142083443753096) (lf 3211529) (lf 9298122885732774887482))) (node (node (node (lf 11476787339) (lf 1157533965415399438) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 882798996459388964) (lf 131403384971431) (lf 131403384971431)) (lf 14967038151) (lf 3457393)) (node (node (lf 44533509398537) (lf 17248370804) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416622761) (lf 111061815443494) (lf 12416622761) (lf 12416622761)) (lf 1827037) (lf 8043492068447412797464)) (node (node (lf 87421711769739) (lf 909818393321062408) (lf 87421711769739) (lf 87421711769739)) (lf 2105505) (lf 1675407239156768820) (lf 9150539916047970631720)) (node (node (lf 100066833784966) (lf 111062084075534) (lf 100066833784966) (lf 100066833784966)) (lf 130305886871749) (lf 3424537) (lf 9372026963314640552008)))) (node (node (node (node (lf 1351813) (lf 9372026973210245202010) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 738675009203240986) (lf 128104447385737) (lf 128104447385737)) (lf 122609439695047) (lf 3457321)) (node (node (lf 112709673787525) (lf 141297579884570) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 1071965573971755044) (lf 11879702701) (lf 11879702701)) (lf 6107586587) (lf 3506557)) (node (node (lf 14295670937) (lf 127556906131560) (lf 14295670937) (lf 14295670937)) (node (lf 8389107741) (lf 13557383250) (lf 8389107741) (lf 8389107741)) (lf 1621361844068098088) (lf 9371765730346996776988)) (node (node (lf 14832345229) (lf 129755929182216) (lf 14832345229) (lf 14832345229)) (lf 118211393167559) (lf 1024059) (lf 9371864822732938641460))) (node (node (node (lf 40134926016521) (lf 891801246032773128) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266259726474) (lf 1071964473789022234) (lf 102266259726474) (lf 102266259726474)) (lf 7583965261) (lf 3227973)) (node (node (lf 1215997190170869775) (lf 1157532867514368038) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11363716799950966136868) (lf 1044925281423130660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14832853197) (lf 9371648630159615164432)) (node (node (lf 12282224775) (lf 17248911476) (lf 12282224775) (lf 12282224775)) (node (lf 12819325103) (lf 15839084660) (lf 12819325103) (lf 12819325103)) (lf 138554371571884) (lf 8043564129339985739806)) (node (node (lf 270361) (lf 8560036924712169029644) (lf 270361) (lf 270361)) (lf 128106595147973) (lf 1056881) (lf 9372080996614564446262))) (node (node (node (lf 110512261243017) (lf 1157533965281181708) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 130852219420698) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839167571) (lf 3293523)) (node (node (lf 113811198828687) (lf 13557383201) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292327) (lf 909834888008990758) (lf 12819292327) (lf 12819292327)) (lf 14967038159) (lf 7896125277042280857616)) (node (node (lf 12416393353) (lf 693629117324804104) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 130855171932230) (lf 1564849) (lf 1564849)) (lf 132507192107241) (lf 9372080983420424912926)) (node (node (lf 94569275629700) (lf 7305649321597894688782) (lf 94569275629700) (lf 94569275629700)) (lf 119860593524939) (lf 3244301) (lf 9371927876426256826426))) (node (node (node (lf 13624500363) (lf 141303083024398) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746023) (lf 1044928583045021732) (lf 131404458746023) (lf 131404458746023)) (lf 8120901717) (lf 3277173)) (node (node (lf 82209907429036952849055752) (lf 141300801765444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 130857722757158) (lf 16711622825) (lf 16711622825)) (lf 1826977) (lf 7896161310237346398232)) (node (node (lf 120407060603019) (lf 882798994580340744) (lf 120407060603019) (lf 120407060603019)) (lf 178125984563269) (lf 1684415537923154006) (lf 9150566937645734903848)) (node (node (lf 57727112241189) (lf 130853293375502) (lf 57727112241189) (lf 57727112241189)) (lf 130306155323589) (lf 3440925) (lf 9371927886321861476428)))) (node (node (node (node (lf 1122439) (lf 9372081028500401651824) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 1062940781859618842) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122609439694991) (lf 3424565)) (node (node (lf 112711552966797) (lf 93469494509601) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 129755929411620) (lf 11879686313) (lf 11879686313)) (lf 999920078253801626) (lf 6862873421732043227152)) (node (node (lf 14295670917) (lf 15973564449) (lf 14295670917) (lf 14295670917)) (node (lf 16980091067) (lf 13557383284) (lf 16980091067) (lf 16980091067)) (lf 136355549880520) (lf 8043699236229295472668)) (node (node (lf 86441664369572614550798350) (lf 130851011182600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 113263121064070) (lf 8523571259) (lf 9371783759039157452854))) (node (node (node (lf 1188989886728896521) (lf 141296371646472) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390292621) (lf 111061009842202) (lf 97318390292621) (lf 97318390292621)) (lf 7583965201) (lf 3211591)) (node (node (lf 87420906365067) (lf 91270270304294) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548469) (lf 130852890509348) (lf 1548469) (lf 1548469)) (lf 16980353237) (lf 7895918111459421437968)) (node (node (lf 100066162573446) (lf 17247944820) (lf 100066162573446) (lf 100066162573446)) (node (lf 12819292319) (lf 11409473652) (lf 12819292319) (lf 12819292319)) (lf 132507191861423) (lf 9297996769550045495326)) (node (node (lf 1319065) (lf 93467884273676) (lf 1319065) (lf 1319065)) (lf 128106595147913) (lf 2105585) (lf 9298059835337991585850))) (node (node (node (lf 7379454317793297612932) (lf 141303083008012) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 7305658340891777351716) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 3539297)) (node (node (lf 7600842271574581174410) (lf 11409563730) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639541) (lf 909835987520634918) (lf 8120639541) (lf 8120639541)) (lf 14966972575) (lf 9372080975723843518480)) (node (node (lf 32437673631771) (lf 7305649318299359805448) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 15973564498) (lf 1548465) (lf 1548465)) (lf 9445818464107210014928) (lf 9371765736944066543656)) (node (node (lf 161631296618535) (lf 1071946880797409294) (lf 161631296618535) (lf 161631296618535)) (lf 1679437) (lf 3293455) (lf 9372080998813587701818))) (node (node (node (lf 42333143965709) (lf 738678859909857306) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 93469495181348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564384981) (lf 3277175)) (node (node (lf 114908697043081) (lf 141303217684548) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107371) (lf 1044942877098836036) (lf 12685107371) (lf 12685107371)) (lf 1810593) (lf 9372080980121890029592)) (node (node (lf 837756402579759242) (lf 1044928581165973512) (lf 837756402579759242) (lf 837756402579759242)) (lf 112713432342661) (lf 66528440393833) (lf 9372062974519473537064)) (node (node (lf 97318121824421) (lf 111060204535822) (lf 97318121824421) (lf 97318121824421)) (lf 8707854109071898132676) (lf 3408159) (lf 9372081009808703979598))))))
set_option maxRecDepth 524288 in
private def p20888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f43da854f0a221d7c02a86d300ae1bd402880490f5e1a2c04f850709fa0dbc1b18bf5081210141be8bf702ee1e1c03e871703362fe603a800697ef16ec2dc87b70b7a1ed43d5856910c12fd62dc85bf0f6610fc2de87b508fa06dc5f8c07b01ee2fbe2f288fd8b8a1a5e2f7814c8b9301ec04d86d3037217222a7c09f0b7216f43da85bf0f6616ec3db85b110861a2c2a7866d0b8a1a143d786970f5615a423b85868d2f16e42de87b5013e210c3d7892d077e0f1c47e890b074a117c34b847517db0e4c5f5c379122b18cc31e47af85c60b943af80570de91a5e04f88430b7216fc3d9868b0a9e19b42e286850bde209c2de87b50b761edc2d885870ad61e540a68bea8a9f16e42df87b30b62153a345c293052a1d7c02a86d28b9310fc07b409f8b7216f43da85bf0b76140c27e8531013e11dc23c87ab0f4a0df4233409f8b7e16ec29885b90b7a1ed43db850309fa13d404f85690ad61eac3ca8467022e04741f786f50e2e06dc25983170b92170c2fa818d02b6127c3d785fb892e24522e4c5b90b7a1ed417281b70bda052a04fc09f0b7216f43da85bf0f6616ec3db85b10a0e0dbc1b6868b0e2e06d4259831717da168c1a782e305ca1a4434b875f0dea170c2e4866b0bf615540c7843b087e01ec3d286d300ae0422345c5bf0b7614c4299809f0b7216f43da87b30b622fbc2c386830d0a1a2c2e185c50b921a4433685f317e21bd40db814f00621e3c3698bf3852a10fc2aa4bf18b7616e43db85b10222043c3d5879509560c4e18985a297df0b9416f86f5021e1e525f6c3170966161c2d186830d261a425f5c1170de91e3e283836f06da026c08446959742078231cc6070567196431c409f8b7216fc3d985bd0f6a143c3d285110ebe14342dd87b70b620db41b485330a62027c1fd837f06fa1eac2b484ab02ee089c0e181d10f2a0c4c16f82b30b46187c343869482ef16ec2dc87b70b7a1ed43d585690b7e1ecc28787a50a221d7c02480570f1e2ee4093409f8b7216fc3d985bd0f6a143c3d285110ebe14342dd87b70a0e140c27e836308ce0f3c1e487ab00a2015c2b4812302ee027a5f4c1d1043d24060248051000d22c60368b7490531ea4266873a8f3f16fc2dd85328f1f1e3c3cf8073000e243c2dc85070a0620a23cfc78f121e16e4283850306de1e7c5eb806f000e20a60058019108a24041e583a90f491e7e44b88610b7213f41b1836f03361c5c283836d0e7604fc0af81510f3e04245f486d300de01f406c82290f0d1e3e43085b90a0e13f41b7836d06c620a444b819b0e2e22c4003806f10f62f5c082873b0da6057c03e80af0f3e1e1c114878e916320a443085b909fa0d8c1b7819b0e2e141c1b68003001600640848be90da601fc3d384010836037413688b09053056c2dc85bb0f6e20a42d881770e2e12cc18b818d0bf6172434b85a2978f01cc00341778b7206444308beb02ee04345e386f482ef16ec2dc87b7000e05d40bb879f0b321eba5e3c8610b72141c1b7836d06d2002c00b884502122fa436980330ebe08745e3826d11dd2fae011802917d321ec2dc850706de0db4422810701ca1b4a458c017119216e41b683691162002c422821d03ea1d7a5f3c1df17cb00fc30585cd8d1a17325cdc61517360e4a5f1c02d07452f86036800697bf16fc2dd853097bb16e426e850a97b712ec0bb819a89930ce40bc81ae895312a42648bba97b30a7c0e8821c97ab11245ea4bbb9776063a5dfc4f50b722efa5ebc35b09ea06ba0bac175000d2f4e0de84bb17a52f561be83ca97a713442854bc3888613445e68bc30a160f445e8c4870719159e2df844f0acd2f3e2df8566979b12d425b838c97970f442144bc98c4e0d425e1c4431786142a5e3c1f104392f160e8822697870ed42144bc18732001a5dfc543085d2ef603380a08cbf172c32f4bbb89da17d4349865a8c371a4c30d409f837a131404f819a909b13c421446f38de615ac378484b853e0c840e8884d10960dc25dcc29f0642074412a4bb7831e0adc2fb86870c3d2ed6190829f06e12ece017800697630b0c10081d88c830b0409045dd8bba19025d7c317175d183e30785dd8cfa17725d7c5b309660d440c78627175b1a4c2fa4bab86a219bc338862a873b0edc1ce40098a0e13f400f8007001e0024204476586da0d8c00d801504b51d8e2dd85b91756165c2ce85a110311d862df85bd0eca1d842878762975716ec2dc8ba7974e1f5c5d4c5950fbd2e9e2cd858f0fa92e565ca8390974b19643224ba383be07345d0c6010c152e7e0a8812296ff01945bf480b8b7e16f440545c18b8218525cec615072a2e6e2e086468bb71a3c2ed4b99801a075a5cbc5bf0b7a147c29083a503e60e440ef8b958c8a19643094b93802e001a3d8c5bf0b7a144c28a87b09017144c28a880a912b225408589288c1317043044b918b7e16ec3e44b8f802a0fc41c646518c6619425c2c5bf0b762e125c6c11f000d2e2e00f80069713196432b4b878102217a32ac6690ca92e16123853297070edc28f47c987de14c23e3c5bd0b761f1c2b587c8970307dc0e64b7f802a001a5bec0170251180634686008bab1a342ea4045808a041a5bdc06516f300a400346338d1a18ca5bbc1f303bd2dd6012800696e700740034b7180ca001a31fc68f0c7d2dbe347860c96db16fc2dc826f0a85) (ReplayFast.packedGroup 6 0x1400080c50dfa06dc03d877b00660a4400f86f50d2e17142f280f701e210d405687fd178203ba34bc0330b7216f42df881d05ca11f40db86968257200408e879a81df16e42df850706da0dbc08386dd0a0613d421a843d08721ff43f781c508520fc41e540c580f616ec2dc85bf103e16f440e85b10a0e0dbc1b680c50256007c0988133004a04443aa8049101a041c39581b305ba0ccc23a84cb0ae61b742598317175e2eec0778846818b00442df85b9000e0194033806b018a1cac3e287f78b7616e42df881f0b7a20742b4856b1002045c3cd47c58b7216fc1b78bd70eaa13f427a889702c2128c40b41118b7616e42df881f0b7a207408888010ad216e42de85bf103a04c40998049101a15cc49f40c58b7616e42df881f0b7a2074048808f0a72044406288008f6b19742f9476d874e240c23588f8895f01c4257475f8a261d7a38bc317031d0c4e2b5831281931c5c06488f5075623ea3b5c5bf0b721dac287876c8ed716fc2dc876b0fdd1ece1b6836917891936288864c8f5f16fc2de851e8b8f171c2f347ab825e048a3d4c077000d1e9e0a886fe8f4b053c1d8818e8cf71a3c33d40cf86de07c409f80cf0f4903461b783a3028203443d2c16f17ad1e5e0338bd68f2b05440a2471781920eb438b478f9216249c23589388f1300443c3c06b000d18e631c83788edb14543bd476b8a221daa3afc03710811cee2dd85b90b7a20842df881f0a0e140c1e787f50a1e00d442047218b7a16ec2dc88210ae6204a38bc3a912111bd62df85bd0a4e16e440e86fd0ef61fbc28a803910811b662df85bd0a0e140c1e5851e8da700ac0034693878e0e221c0c63903990a3e2df85bd041e14820e2c3810236071414780068703007c0158bdf10860e0445685b906da0da4369411b838a0e045ef85b909fa0dbc1b6836304b61e2447286930db2046c390819b00e6001c00f81c507022f7c2dc836306da096c3c488e509fa0dbc34986d902361c840cd8073000e217c45683691086039443b80270da7087446281f50ed91a4e5ef836d11ca0714283836f0cd70424082822f80de2dca0e2cbdf038a002c42141c5802200c41b4836d070216e40e2876d043a000c0008bdf0a0e13f41b7836304b604243c486d911ca217c03e80e50e4221dc0cd826d045e05c406c41c580620e045ef85b90a0e0dbc1b683630022096c08487890db222b442f81c500fa1e5c08c87208c9f07d4461464d80662102147c06900d6019c14745cb836a2eda2e4c47d029d153e00b81da870316e41c082c10f2d15362df85bd040a14821c0cbdf0b7a16e43fc85bb07021fea257c027000d0ffe1bb83e58c72072a1d8c5f50d2617b21cdc5c70cdd0a3e2dc85bb0ff613f427a836306b60c3425187c50b321fda08dc189047201f4055885e819320e441a83a71081010e0218006813f006c0078226809316e42df87b300921e9421d85bd0f6a143c04f87870b620a3c2aa866d0b8a17bc06486f505ca06dc23c814a813f16e406486f50a9e16fc3d985bd0f6a01243d2850f013e16ec3db850706de0db41b48363073615ac3ca811b125a0f9412b825b023e047403483b1000e028c0188039020e1d7c0138bd887cb16fc2de81d10a4d0ec62dc85bf0f6616f43da80490f4a143c06486f505ca11e421d85b10a9a06dc47e866c823716e42de87b501921bd417281b700921e9423c85bf0f66046c1d8809b0da60a545f785c88763046c2dc85bd0f6a16ec3db839b0ad61e5406486f505ca16fc3d980490f4a143c23c843b013e141c27e836d06c6102412d8373038607441d8875f0c9a0a4c0fe85cb0c31046e2dc80c90dea01243d28031006a1e3c36940c98a9e16e42de87b5013e16ec3db89370ad6045c3ca4049813e16e42de87b50b761edc02487ab018b15a449b405180320e32024c5b90b7e1ecc1ff87a7086e16ec3db84af009200c404f85bd0f6a16c4283850302360dcc02883cd0a1a032406286d3052a155433585c30c9e0f9403f8717023a1e541c0c56b126d03162dc85bf009200c404f850706de0db408380c5018e151c49a40c98a0e0124018850300a20f34286811b07020dcc2dc85bf0f660ffc3d384370b761edc25785b106de0db43d4807b07ca193c2e1866b0aaa0a543698b7f020d014608d838106e6027c2dc85bf0f6616ec3db83ff0f4e209c21b84af009200c42de87b50b620db41b483b7005a24b4288875f044a07c43d4807b0e760f94028864f0b86196c33584ed01921b4c14a8550819316e4283836f06da041c06680c910511ea62dc83ff0f4e0124018850706de0db40848bf50da5046e2dc83ff0f4e0124018809f0a0e140c1b7836d079600b43d4810910be1b4c03f8bf502361c5a3d4c0490062140c28383cb0f5e1cee01685b9009200c404f850706de0db4033806517ae041c43b873b0da602c43d48397028d1ebe00880490062140c283868b07950ffe0248031013e141c28184fd0a9e0df45ea83ff081201ac3d6c0110d1700b4003454f8b7616e43db85bd0f6a1eac2b4839b813e24da0bbc011000d01462dc85bd0f6a11d43d6839b000d012604f88430b7216fc3d985bd0f6a153c288875f0d161ebc02b804900aa014437a86d3036e11f421f81770f4e2fc45fac5b9013e13f41b7836d06c6217c03f80810e2e1e1c0cd8bc704b105de2dc85bf0f66)) (q (ReplayFast.packedGroup 6 0x1143d740f18b7216ec283836d06de041c36f80090b7a208402287f50a1e000443a8841019203941c483f110b901162df85bb0b72141c27a80450dbe03c420583990852007c5df834d84ba01142df85bd0a0e140c1b6836906b60f341e5852103ce087413d834d069e0ec45cb882f01ca213a1d8c83901ca215a1a7c001000a09141f880a4869b21bc5cb886681e316e42dd80450dbe16fc1b6835b005603c41a5c5bb0b721ffc2df84350f2501161b7850706da0112199c295087e03ca0a6c1b702990cbe0468006862f1b7c326878086270b8c1728781056f015c37f41c58016001a089c113000d067e0dc80b1099a03cc2f185e70d3219c42fe85f9033e0d240c541a1801216ec2dc85070a060db41b48227079a1e043af87f4831b019c0bb41758032001a08dc5bf0b76046a0b9c00f07720e220b5c5bf0b7a148209ac3b900bd044608887290e3a05ac384411182221d040b087d6818b16fc2dd81c50a720312095cbab0aa904460b2815f0ea503be2df85b90a8103162dc836d06c6217c12c80c50d6e020c36640c580fe0204387400981de007c1b180c509fa0dbc2dc85bf00121cac077800b033616ec40f800702ea2f6c3ed8599102d03be09580c510c203bc2dc85bf0a0e0db41b780c502121b7409584fd06c60024395819b0a062114072887b00da044437e80350fde04d4000801908020f2c20d83dd02e6036a09ac5b90b7e0dbc06284fd06c6002439588b1033504462dc85bf0012044439540ef8b7216fc283836d06de031408486dd025613f41b180090e56066c422886101ca21ec077806d0ef600cc37e8111821a0444003412b8b7216fc004872b0b76207c2de881d0ad215ac095411f80da2de2077c5b90b7e141c1b6836f018a042436e811f0b76207c2de881d01de1e6c2b5884510c2039443d8bdf09fa03141b1836f0b7216fc004872b033601b41b6825b002e2dd208fc1c5018a16fc2dd85b90f1614e45c3411b8a72217a077c36d06c607445ef825a81db02c443b40e784aa14ca024c36306da09542df85bb0a722392004c5bb0b7216fc40f8317096606d42de881d0b62140c27e80490b8617d434880090b4615a4400818d01ce2e4423340e782b616fc2dc84fd09ea128c2fd8816801316e42df80c506c60db4073825b0f1613f428380ed080a0dbc42f88e500fa01dc36e8009021103b607380c50b7e16e41b68363038a03b412d878b0106217a076c1c501ce01242e186910bea16ec2dc85bf103e0c5c25981b5018a16f440e85b10a0e0dbc1b683630a720c4c2d182550f3615a4400811f0e2e01fc33586dc81d701bc00340e7838601242e1861d0b7616e42df881f062e16f440e80e705821e6a074c071000d039e2b582df056d01262dc85bf036a16f440e85ed00921bf423e82e50295012606285b90b7e141c1b7836d00921b740a88108809316e42de85bf103a03bc40684750cb617fc2dd881f096606d406285b101ce0d2c16e8049025a05443aa84cb09da068407680e91055039e34185b90b7e039c3cd85bd103a03bc406847501d6189c2dd881f062e06d42d883510fee160c2b98049025a1d5419782ab0fb503ae2df85b9069e0a44146877b0f1616e42de85bf103a16c43fb815101d6161a077c5b90b7e039c3cd86830c4e16ec40f8317036a03142de881d0b62141c1b7836d025e04d43aa804905ba0ccc1a887f702a2045c08488010dba11dc148828d0b0e1dec3c580eb8a1a1eca073c6270bfe17b42dd85b90b7e207c18b81b5018a16f440e85b10a0e0dbc1b682df01de1bf408d84e708ea203409781350eaa01241998351034202b408286dd01d616fc2dc834d01ce0684097875481d716e42df85bd103a046c23c87ef08ea203427385ed01de1bf416f86270bfe16ec40f8317036a03142d8812f026a1d54024833306a2068414880eb0ef6015c415411b8b7216f42df881d05be16ec40f856b0b621a0c2c385ed01de1bf432d83b10a1a16e42de85bf103a0b7c2dd881f0ad60ac418b84b3036a062406285b10a0e13f427a836f06da0da40a881090dba01fc08d84ab0fde1dac21e822709da070c15b861f0b8a17dc0c6815b092a1a5a255c5070a060f3c00c837d02510ec628685b90b7a16fc40e82df0b76207c2b58317096603141b683690b9605440e1882b044e07ec3bd40ef85be06d423e814a818b16ec2dc85bf103e16f440e807b018a1bf40db847d05ca1e4400880ef000e16ec2dc85bf103e16f440e83b10f3615ac04780910a7224da1d8c01101de16e42df800700d612ac1d88800895716ec2dc85bf103e16f440e856912450ec62de85bf0b7212ac40e80c50dfa0b9423e81b700f616ec40f811d07621caa30bc5f10ce2185a3d2c1b70f4912ae2dd85b90b7e207c25984ab0e560474400462986a2053431486870bdd1e5e37a81768f231cac25983b18e2e0ec40a546f586de01943cb46978942205a2f2c5bf0b72150a077c0ef004a141c1b7836d003e041a077c01f01dd03de2df85b90a0e2efc2a340ef81de16fc283836d06d200b42f280250f5e08940f38bbf01ed179601285bf01de00b428185070796001400084f506da0da41ad80f708522efc1f881e704f60294122821c81ef03bc2dc85bf0dba1ff407b8791086b151c059887881ef16fc2dc836d06b6079c078c541050503be2dc85bf0dba) (q (ReplayFast.packedGroup 6 0xdb41b482d5126607bc2c08227056e0316067803101320312067c0530b7616e42de882100120dbc283836d06d2041c1138316818b16ec2dc85bd10420b9441280090b6221040a782930be6197421e408b80f60e3c2dd85b90b7a208400487f50876143c23c808b075e192433885f10f5e209406286ff05ca053a062c5b90b7600242de88210fea143c04587af02a22102045c5bb0b721fd402985bd0b7e0dbc283836d06d200c408386df006e1e0428f822680a701142dd85b90b7a2084004836f0a0e0db400b8053020e1b7c0458007018a1fd43d7850f10ea03941a7885c818b03140a4808b00f616ec2dc85bd104216fc1d280d1076e14840f980cf10f621b402085d30c4a18ec1bc856d05821e72067c5bf01a216f403d8521076e033c1d280c5029201142dd85b9002e001c045850706da0dbc02981070dbe070c1ad80e502f21bd4034875704f602bc3c9417983e616ec2dc85bd10420da41ad885310c201042e986250c760ddc1bc83df0ada046c425879c81a3033c06280450b7616e400b80070116141c1b6836f00a6041c36f85bd104200242818369079e08943c081d903ae144408b8875071a0394049885c819f01142dd85b9002e001c04580090a0e0db41b78053020e1b7c21f81b900f616f441085b10a0613d41ad854d079e03441cb881308ea067c0d7816f02f205ec39687df10320c3c06780e50951067e2a680c5008a16ec2dc8017000e022c283836d06de014c08386df0b7a20840048757028e033c07280af0f2607943c081d903ae144408b885d01260e32068c54d00f603142dc85bb0a0e0db41b78053020e1b7c02285bd10421ffc1d1812f0eae02c4067c87b10ea15fc43e40c5808a16ec2dc8017000e022c283836d06de014c08386df00f613d41ad86ff006a00cc3fa8781033e081439d80d1072e0d2c0f2813f019e0312068c50706da0dbc08384f506b6050406880c5835e1bd4091812100e60df43d980c4833f16e42dd850706da0dbc02981070dbe06e42de882108fa0b940a585f30cba19cc04580330f02002421f82950b620da4112850d0aa9022e029807b011603c407bc3b70f5d03c641a88450b7616e428184fd107e03b623384611005022e42285bb0b7216f441088410afe211a029c1c30b7616e42de8821001200c4045829301e2015402987810dfe144417180ed036e11f430b814e81e3022c04c8293006216ec2dc85bd104200242d886df037203c4288878100ae1bfc172847d062503c62dc85bb0dbe06e40458099052600c40e185bd104200242d885530cde19d433886310be21864076878100ae101437f40ed85c607f2045c03100f60e3c2dd85b90b7a208400485b10fea10ec2878479075e192c32e867301161b7c14a855281171ebc2dd85b90fea005c022836f0a0e0db4082808b002e0e2c1c4808d01362e340ed408b801216ec2dc85bd1042143c28184fd11f6119c40185bb0b720dd419787fa80f716e42dd850706da0dbc04581070dbe16fc2de80f1034203b403d851e81db0db41ad85b90b76141c1b7808b020e1b7c27a842f06960a043ff819f008a16fc003822b00e606bc29980ed0ead01ee2df85b90b76141c1b6836f0116041c36f80f1034216f421a85210a1a01ec004843f052a20842d8850309ea03dc5b6855303ca19bc3db867105ba01243448bd5100611dc2c284710e4110d62dc85bb0a0e0db41b7808b020e1b7c0d085bf0b7a0da410e852081e3067c2dc85bb0a0e0db41b7808b020e1b7c02285bf0a0613d41ad8435079a153407880f704f615043d48428886b01ec2dc85bb0a0e0db41b7808b020e1b7c2de882100121fd428787af10ea2104072885c819316fc2de850307961fd428f80c8833f16e42dd850706da0dbc04581070dbe006400b80918db2068203dc0450b7616e403d87970ead01ee02280110f0e16ec2dc80910e5a01ec004850706da0dbc04581070dbe10fc14a84fd09ea10a43ff819f02b60584251881887630fc403580a2812301142dd85b907621d5c0488176876301143cb40918b7216ec283836d06de022c08386df0b7e13d4035808f012210a429c80ed0ffd022e2dc85bb001216f4410808b0a1e1fd4288878100aa1b7c02b82930062002421f85bb0b7216f441086ff08fa0b940db85b10627053c2f9865d0ce61542045c5bb0b7216f441083b106260ec421a85b90b76022c36f81b90062125432e85f30b7a2084265878100ae172437f44cb83e605aa24ac3b101320a4c00485b1087b19cc2a9408b876200c402285bb0b7216f4410836f0a0e0db4026810500aa014c3c086ff05c616e42dd832f0ff616f4410847d00f6001c044808b0e5a1e34258843c813300c42dd85b90b7a2084004836f0a0e0db427584e9087e10dc36f87fb020a0154029809b013201ec3c086ff0f1a1cb4171843d862a1e9221ac3b1052600242dd85b90b620dbc283850309ea0db41e484350aa610fc21984370dbe1ffc3fd810507e210a221ac0310b7616e433786710f4e17c441285bb0b7216f4410840585ca1722149c0090b7616e414982950f02015436f43b18b7616e41d887a681e3141c27a836d06b603c21d8c7af029201141b7850706da002c02d8007020a0d3e0358918808b007c02240f1885e0a0c1a54045805a00242dd85b90b7a208402287f50a1e0d3c0788918869f) (ReplayFast.packedGroup 6 0x12841ed83df06de2f5c12e840b16da16f4281847105c60cb4163816b086a147c1e582ad06fe0fc411a800704720d341a481e3172e184c42b86590bb2021a196c5bf0b7a0dbc283850309fa0db41b48363028e007c3d783cb17aa0fc4290819b00c60872171cb6d0b7216fc2a0854306de09d45eb850709ea10a403b84fd09420f6c1b68369065a24ac46589331136125c2658031171611e400682e3043e07dc19944cb9266232c283850306da0da411283cd108e07e4199432d8a0613d4238832d09ea13f425082ad0ec50cb6283850306da0da40a3801f044a0f3419682df85be0022255c8d511c60e9c46844a98b7a16ec3f885910fcd0b7e16f81fc894719a433f42df8aea0b7a24ac021000d0ade15b893c88f3141c281837f079111de05980b50d7d0cbe2de832f0ec10f961f288ca88eb2424499846b12490cce2de8332887b141c28183c9079a2e4421dc76517150cce19987770a1e1da21f2c8bb08d623020fec5bd03fa0f9221ac01f1716013c0a042b7921a11ac49441fd8b7a0adc40581fc880b00040a343e5856e1f8c2888766875f002c1e74375972a078a0d0c5bb0b7206840c587d10b221f3a1a7cb6f0c6906862dd85b903421f2a1a5c6150c4a199c28d43499182042c44143338b7e16f43f288150a2a1dd2197c5110f790c560128314856f16fc15b432d924a042c4474317801216fc2de818f0b261d843ec85150f75063e2df85bd0b76063a15bc77110161f82004c5bd0b7200243b582b70a261fca18ac1a3028d0c4e0d18025000e05fc0868140808b165c2ce804485bf16fc2de82df0f621e8428887a285c722cc006884685bf16fc2de875b0eba143c3ac42c9801e2e2a15bc5bd0b721dac3bf4293804a068c071428b973a078a0fec50f0ee5068640385931011067e2348394831f206c3bc85150fd9062e2cf8599008905ee00981d682f30e9c1bb415b8406075a0a5c6cf0daa02d435e412f816202cc39b406385822df2030c0630002018208dc2a10209045626c847081eb114c154810681cf11045e540d1889212dc28540c988a20412062c28b0aa102b625f85a68123003c349408b8902135c221850a80af009406c4053802e0762024c1b5062a01f40c74045808a014c00e804900de0712029c5bb0b7216f4410836f0a0e0db402b81090dbe06e402986ff05ca11f405686870bde052a029c5070a06014c04883cf0a1a011401285b90b760db41b7805702121b7c024806f0b7a208400485b102261e7400382df022a200c23b856d0b0e1a14343808a8123011401285b90b76141c1b6836f00ae042436f804900de014c2de8821001216fc1b487f50a1e031437f81130f3a001c00b81150122200c2b68931004a01bc293821d04da0e8409780d8818b16ec2dc85bd104211e4283836d06de015c08486df03720b94056803511f902b62dc85bb0a0e0db41b7805702121b7c029873b0a1a00242d8808b8cda2fca02bc045009201bc008805680930114012804900222dc402240498116002c27e850700a60124200804500e22dcc0454049808a022c00e85bb0b720dbc27e836d06c61fec5ef82590f1a046c0248083001a1cb45f0819a811716ec2dc85bf06de141c1b6836302121b7c04580c50b7216ec3fd878d0102046a045c50706da0dbc0848053008a16ec2df850309fa0d8c1ad8401081201c4045802908360374077827d073e0f3c2a680e6811716e42dd85070192014e2dc85bb09fa011400c805700da0d8c1b7806503361cb4283836d0b7a16fc029806f0116042436f8009036a02b42d8850d17e619cc32e85e9066601f43c6807f0ff603dc28180d10a422f545dc812881a31ebc029408b878e147a03dcb9b03c1014e029801900af001c012804480a701ec02280ad0b7616e42de882100120dbc283850309fa0d8c032806d03361cb40da80530a1e14443fa8781079a0154018829300ae1b7c37f843f05ca11f45f780f480a7014c022407b808a16ec2dc85bd1042002401480d10fea143c03d800f0036022a076c26d046d03461dc80450052022c00d836f09fa0d8c5bf800700da01bc0cd85bf0b760db41b182c103b612ac062c53104b1022e02285bb0b7216f4410800906da0da411387810a22006403dc00700a701bc47140458b7616e42de882100120db41b4807b00a6011404580f710ea143c28887f50f020ee4113409987ca0de2045c04510da21ec2dd85b90a0613f40768872808b01ec02285bb0b720dbc28384f506da0d6c0458099077e041c36f80c501a206bc097812d0f6e1c8442380e5031a218a068c05300f6022c04c83bf06d20db4068821d02d5053e00880f180d2001a068c5bb0b721d5c045807b0a0e0db41b78099077e041c36f80b10ffe0e5c02280cf85aa051a062c05306d20db403d808b01320efc2dc85bb0dfe141c1b781070dbe0edc07880330f0208740ee80e50b7a208423e82e50372011427a835b05aa052c3db813f0bd617bc0d786990d0e056c31185f705920d24196818b0fbe05c43964099811616ec2dc85bd1042002406285110f020024029836d06d2089c2dc85bb00aa1b7c1498099006216f441080570dfe11f417285b103720c4a062c08b00a616ec2dc836d06d222ac06286ff02a2210411380cf0c9e1e02062c5bb0b7216f4410847d0189033e0298931008a16ec2dc85bd1042)))) (q (q (ReplayFast.packedGroup 6 0x163c3f9466b80ea2e4a022cb910cd2011447f45778afe15da022c6690b7616fc29883f50a660f7c3318b9102d6140c27e8467125211841bd863b0c1201145c288ea808b08e41b6836304aa22bc11481cf008a1f1a334c5bf0b7210642a046638cc619a420c893a8cd3013c477466381de24ea330c36d06b600a401782828cbf118422e465d80460e820e2c023038908be005822e8c97093403482328bcb0134084416b8bca192c0b5865b118d05ae2f28921172223fc49d85bb0b7e14c41ef892908c20dec31d86090a6608e44758247115e072c0f981f702d624ba32dc2d50c49196634a81ca8caf15a4323465184061932327c06b07ea0f62325c5e50c95193601081ec8c97013c47546499722013c2df85bd0b76141c281836d06c6147c29985310a420f2c1fa821704a90b8e1d382e28c8b24541c842e385c60e42318c0050006041408182a500bd18be0cd8323024d18b6260831d033518ae00d83888c4f0c9c12c4625805e07c2311c10d050200bc14c81ee8c3f0d0c0d7461d81c6036c30cc29b0211185e2be857a8c2b11ac1ca460d85aa07ba2ffc321052e0dc22fec85b10b20dc22fdc57f0a3517e623085708adf15fc2b745678036159c153838908962f3a2fbc46b0725172610281ec8acf006c2b382a70546075a055c3c70b91029e0558003014d174620a85d085db0bb423c43bb882a0eec1cf45f5874a07cc1ff45f3876e0e222f8c2f708f117be10d84788bdb00541c445eb841a0b3c0f745e98216282a2f3c4450999178e134820903d9178608589488bbf0f1c1c545d9821628f22ebc02f0b85174e00783b9071517461d9839e8b9f0edc1cf45cb83ea072a2e4c00f0715171600c83888b870edc1d045b1890611e22d7c1510b5b002c02f45ab87560e4a2d4c44d020d169e2488126858b0b140ed45a584d207fc0f6408781ca021a2d1c3a90725163622282a7179d162e0fd81ca8b0f00ac2c3458984f207b22c3c2d503e1161618d82588b07006c1c645818036076a2bcc65106f515d61dc802300b515ce2d585768253064400881288957013c25540c58b6e031209ac00f026915ae1778bb481e706e407945518b6e15422b4c6250ba5159632c85d88ac719642e845618cd219da2afc67d0bad155634786628aa71a3c2e745278d1a19821a8c62d06a114563158350815b16ec056411b8382046a064c1c101910ec600a83b08a23006c1c544ed890e2f52275c1bd17b513260dd84c889d3005c5d8410983820422081c1c10205041e0e08106820b0704082419b837a066a273c5bf0ac913362df8562899716fc2b044978b7e157a23cc5bd0b1911d62de858a887b16f42c441af837606ba21dc5b90b5d10c62dc85ac885716ec2d4436f8b76169a1a6c5bb0b490c4e034836e81eb070407a42b780ee0f72149c01f0f290a3e1a884ed0cbe18ba145c1a301b50a162128029074509fe0fb81e083a301b414941a1886213cc215410d84fe0d5c14240e7851e1b62027c04f0342153427a850701ce074421784fd06da0d8c086807707b20f74250830b046a0a2c12d809d0da50a2e2df85bd0a0e140c1f7851f051e0f2a0d0c1d101ce0d6c1b6828309ea141c21784fd034201dc1ee834d046d07460d0806f0a0613d4238804f0b7e16f427e81d100de0c2c18941d189420f6c012816b000e147c2838503120207420d0c4fd09ea1274281847101ce0adc14581a081db01bc076443580e60f96185823686eb003c1e640cf8056033a1b7c24d046907f616a836e809f07f408680770a0613d42388375046a00ac16a814503de001c157804f0f650dd603b80e70a0e13f427a830b055a12841ee842f06df09b401381f0821b140c27a847106de13f424e802b05aa07c40a3814504da2f5c039830b030a043400341fd8a0613d423881fd1186232c1f283750afe23221bac5bd0b7616e427e84f5101e20442c985910f9a20141a6c30b09410cbe5f5839085c724541bb42df8a261d820fec1fd0516140c27a847103ba039c1b6835b00e608dc189828285170c2c0fec0e7112907461bf83ca839311841bc40e78b7216fc2a0854304ea2db40e483e50a0613d423882e3061606840738bdf118907262dc85bf0a8609d417185070a8213d4214807704ba102c2de8503061608d411c81fd0a422e5c0f98911121e241c23881df0c26185430686590c4a1a3c32b86810c06072415782c703a21e3c5c281cb114907462dd81a10af6124c22e856d0ad21e620e4c1f304720ac40e881c9114907f628385b90b7e150427a854304ea10a403b82e3061608d412e8b6d0b7a16ec0fe89111212243c2bf828b058e078c30a86250d0215e4022858f0fb90a2e48489110a0613d4238836d06d20abc21e8be905bd07f62dc85bf0a82102c2a1825d0a0e13d413a842903fa0b1c145837508ea1db45c8878e83fb16e42df85410a8609d428384f5085201dc171830b046a102c12e82af087a0d340fe84750eda0e4432286590c26077c0f98317008a0cba1a6c50709ea10a45c8876507160e24073811d030907f628184f50b7216fc2a0840b0a86097423883950c8a19643098b770a0e16e42df854109ea150c13a842900ee0b8c18582350a0606840738bdf125a07f41e4843b07990d2631285e0866719642ef432d80162e2a171c5070b7216fc2a084f50a8609d4214807709fa) (ReplayFast.packedGroup 6 0x76a070c2c100a5037e06f800501c11e361df8023073d046e02c805f08a2046a3c5c2e703b11e0624084708eff121c23f83a08efb12ec250477b84a2093c0c74779864a02b23bac2b30cc91dc624083ce8b13009c2c4476d88420f623b5c48308791da601582d703e11d9e010800d0406039c32885a503b209dc0ad80088ecb111c3b1c4d1085d029600983f504a602923b0c1ef067a0b9c004415b804200340ad82f103b1056e02c80c902b51d7e1a384e1035d1c9e11e87268da71d7413082290da51d761028003000a075c11585c88e4f090c10282290b9207ac000833503b20b9c0c746d3840a08cc11a86d303aa09ac17387268eaf09143ab475b888a19dc119823d048e2f3a3acc2470a691d5e11982350a1605aa3aac4d308611d061a2833b05bd1cee19e833505bd1c7600d80770e1a076c0eb823506321c7239ac31f046919b626e866c8e6701dc39584068e5b15042a4829d179d022e04584d70a2211fc0e9472b80360e341ed862b090e134425a844303a51ca620382b701a30e7c1d184cf01a11c5e12385368e13136c30f416b802609140b587090e2e076a393c319031d1c8603982348e3f0974119471b800a000411a823303ae076c38683190e351c5e18c87168e3b0c5c119871b866e1c5e14c818e8e1f154c31a83788e1b076c17781d68427003410981d88e130914009816b05de076a37fc4db035d1bf6072803e8deb113c27346df801a080c36a46dd804e09e40f846d9897a074a36ac1d706420762369c20503ae00040f7440780ee0f62201c40709f6100a367c5690c751b361d483768d8f0bd409f46938ce6146a076c06f04da009c34980ec863708dc18d82328d7f098415382a30d7b07b400282328d6f09bc11940d189020342287c24d0a1d1ac61f683b503a51a6603b802f05be1a4e0f68233066a0ba4348466f846e1a4411944c984de1a5c3378339099208cc01581f103da0b3c348466f84de1a5c3378237067e1a4a34bc4df09c21522349c073035d1a4614f831b031d1a3e174818e8d1b113c1e64689838206fc010800d0d11144e0dd81bf0a251a2e0dd81bd061605fa344c20300b11a160e081bb0d091a1e00b81bd037e1902342c26d01b11a0e0de81bf024519fe00d83250a5202b41c6467d8a6614d4192867989860dba33bc4450a7e0a742734675874e14641c88673974a1992338c5330897112c273466f84de08dc00281f08c37135c0e9458d8a8615242c681ec8a070424081829b0a0508ee30d823a8cdb0d04218466387de0f62306c60d00fe020c363460d8e1a020435844ab83f2146c25581e0891f120424781448bff06542f6c011024116fe26d84c88ad70fec2f6450b80d208cc19b82348a0f155c27e83450a8113f62ab854489eb02a405182a1020d125e1fe83718aae14d2004c0090bfd034600480d081170024045436d80122f0a1b1c00917a50d6e004856a83a70024285418f80120dc204fc4e7092e0a74022c24104650026022800911c9013e1ef840b07b1011604f807706da0d6c022804f0b7e063c141823309fa13d41f284a107b6198c345418f813e01dc02784fd09ea106c01482b707b21284003830b0cc60c5a022c04f005e027c03b800906da0d8c0038011008a0c5c12d81d30c190116027802f013e01dc00380110012141c27e84f5055a0c2c0f784a1008a063a2a6c54d0ea119a60b0871a8cc700243b2850709fa0274204466186f60acc33c438187020de22dfc669013d03de20d83dc808b03dc02245bd8e3e1d1c0af87c282cb1c0439a81650e6516ee0fc81de851701b4145454d8faa057c393418780e6061a287c0110a1d144e16a813e8a1f01a4052450380de08ca254c02f03dd0ebe32a845c86d316443a0431780ee08d216fc077046d079e03583f107b1063e20483da82f701c41964117822e05020b5c24502f5056e010800d0406017a073c00d02b50356014839e81a700b41cf409f80122472022c36d06d2027a004c5bf0b76141c27e816b008a034c1d280d5123212a42988533049a08a420081e70012039c18b859305bd062e11c85ca81df07dc0ef40e7874a16f42dd818f0a26143c3be40d581a60e943d740d382d616fc2de85bb06da0d8c1ad80e7031603dc28f804f0a6614c41fd837f04aa153413e827b01de03540698006831701140c5891881cf062c33088e30cc205ac12e85bf0b7a16ec283850306da0d6c290851f03e60ebc07383cb04fa085c0778bdf0a66102c1ef82390cc60ffc44e8b971149198e07388f5172e22da1d7cbdf07be19841d7854d0b7e16f429081f3008a16ec299823911ee0ffc4504661808a16fc2dd850709fa14cc298824d0801079e5c2804f008a05ac28384f506da0da410f822716da09b40f383b9085a0e7a324c1f7039616e65d081de8957170433343af82d616fc2dc836d06b609f413d84250a81062e0c5850d02d6141c28184a9009e1e7c11584ab075e0dfc5ef44ab9782001c07786608953011446c418b895601140c585bd0b7213f427a84a8831705ac2df85bb0c9214cc114818a8c9301140b585bf0b7613f427a85330452127432444ab808a248a0c5c18b0b7616e425546498b7616e43dc87eb0b261fa2255c7c10b221efa254c8f30afe1fcc24e84a8808b16f42dd85b90a0e140c5c88663008a013c32483c90956238c479857f0fe2)) (q (ReplayFast.packedGroup 6 0xb86039874281db03b401382e08a2700ac289476780ea01dc50c476187ea143a3adc02901d11d5e3ad85428eab09940c7475388320e7a3a8c3ad03f61bf23a7c4190745164610785908e9b01a43ab474b80ee091c11a85350a660fcc07945b5805216d236fc5570a3d05e61d384b1174a0acc0bc4689847214da187c6df0d12080c073823d061d1d260b48b0c861f0c3c0c744cd8a4a0a9c266474794fe2ce43c789c68963181c30984b08e87092c18182348e7f111c15281068e7b155c2914739854a087a39bc24d07ea14d2398c1f303c11cae12386b68e4b093424b4723897214c238fc40f082e074c1f9849907b51c6630981e08ca3124c38c45c984860b1214bc689052d091612281da852f1b7c328820301ce07bc0ec8297067a1e540c742058b9208140ec876103ad1c6e3ca80088e330f7c0b240fd81fa063a258c1f7096116de19e827a8b6b106c14687288a2f16dc2da8516833f102c0cf4707864e08d2381c2a502cd016602c80c900bd1bbe26984a08c8b0ea432246e7874e191c31d81798722013c0bc44b1839612c4077458984061622366c2b10399191632286cc8dbb07b40f882e9044d1b1e1d483908beb016c2fa80588133118404c43c588c60f143d946c187520cba358c26f03e11a660c881228b530f741ec84cf096e1282050c0a10b5202a2345c0050022121424081230112016a342c1bd03820282333c41d0861186e2b186068bd70f6426884a08b8f08340f545bd86420c6418b43fd84720c5a0cbc01107fa065c05445b38022065412480a0866b0cd419b86248b430f743db861a8b3f00ac16786c703dd164e19b81f08b2300840f7454d8042082c0f7453d837e06f4090453b8536041a295c26f063514a613781ec81a310641ee80d107b114560fa80408a1b0ea41bc43bd805a0ef423683a08a0712d425e83da89cb15a433343eb80d610441f583d889c3173431e839289930de448a85f6896707d42e581df096308e438f44ad80460efc1d044a7805a0e82252c34f06f111f622b8378887f07dc1d38380887708fc132823282b7080c0ad44398d121d9a0b5c33702d510ae1d986b086d31cac1ec435185d21e2a1a3c3ef0f490c3e13581ec85fb1efc28142238d321892110c22306ca0882172c2470e35029603580a481db03b436e42e180de1a1216dc1bb09910a561378548830f0c2c0c34135804604d2148c06f0f750a36038879a85130d1c270423b80e61a2a0c1c33b0ea905b601585ea82d30eb41bc4167888e04120b2c07707b5058e2ab852082bf129c27784a4829b00ac13481f0825f00140a882930b7e04fa095c4b906dd044614b827a81e70c7c1b740a78026094c0eb404985320cf40f2827a8067060c019816d0066060c0b18183006606ec0de81690e0500ce0de80330e32060c0dd81668067060c3738049014e0bf401940a7838206ec0c186e702be1b0408881bd0b6e16cc2d087510a5214ac3a380a700fe208a024c1c10376060c373815f0d8213dc1ac8289052a1cdc2d080490a7a10ea024c1c10376060c373815f0d820a542d08111037a0a340b2852b06d21532019c1830dce10ac019847d05c21642019c1bb03061b9c0af842b00660b6c17287390b3e1642019c1c10376060c373815f0d820c3c21581110a0a06c40de85090a2a2f241a8839b175a1ed41488743047600cc0798049051e12cc25884ad0b7a05343a5852900620df42d083cf0a1a04aa024c1830dce057c0dd87310e860704360850906d613942a885a10a3a139c024854d06d214ec29e812f0e9101260e081bb03061b9c0af86c1022206f4295804902c903ce0d886e7061e2f2411d85150736171c0e081bb0306057c3608111037a03cc03e807f02ca16f429685930b4108ee0e081bb03061b9c0af86c1061e04440de8439087e16f42d0852d02ca01f411d46e7830606ec0ae873c82570a5421f812a8b4306ec0de872302be1d322c8c1830b221f4a2a6c183037606f42a6459d848e08c22c8c1bb037a16422cbc1bb037e00040a0452f80d60f6a0c1c1bb037a060c44581bb037a060c27b8359086204444438077062e0f6c297859b174e165c2ce88188b3716842cd8ba88cd3155c2a1462988420f722c9c2950aa111ee03583f507b504460dd81bd03060444448436986d216642c9875286d30da439e42918f6a11ec14842e18a0a0d9c23c403385c200ca2cfc50505d90a4601a814c806700cc148862882cf059c383411189ee0d6421881108b231c940af874e8967057c2598750885706ec0de81bf0dde057c3734111837606f408884ff06c210ac2cf859103761cf40de815d0e31167e0dd81bd0b3e164c2a64591837606f42c886690e7d1f0e14b825a8f8312ec0cd47bf854204223dec3ef07b51eee13a82368f730ca414b82548f6f0f6c22083dc8f67003c1c345558aaa180a3d8c44509cd1a3e129878f07f619fe29a867f0a6d19761dc865c87cb0c2c039801705820abc1f2823503b20a5c19e82430d1d1ebe185831689c31384218427184e2098c0c747a7876a0e2a3d2c66309a20f6a3d1c3b70a451e8613785448f3f04fc0a1802d08e11e761d281f30a491e6e0e081bb0052106c06d45b983ea16e42e5479983ea0ffa3cbc239039d0bae17581ee8f2b0bbc17381ee8f270c8419285368f230eb42bf83790eea146a3c7c01304a6) (q (ReplayFast.packedGroup 6 0xa36049809d0d0e01fc289807d047606ec0df88811112212443f802d01ca07d409f803f058e158c38c409d80fe01f411d809d11120a34432409d8a0a13dc0dd81bf013a00940a08471051b01f40378025051a001a049c07f0a0a13dc0dd81bf012620dc00f84710281024e0498003038a0f5403e428d837606fc016813f051a0ab40404093837e06ec016813f00fa08ec27b84ff0f52127c049803287ab08ec058c82d021620f203fc1bf0a0a13dc0dd807f07aa144c45f81bf037612742348141000a02c41ea84770c8e0e4420583d500fa08ec27b84ff09420f7448944778b8211dc0f0449d81620f5403d847783ea1882058c3d5071e141427b81bb037e11c4058883c87ab0e3c289807d0476141427b81bb037e11c43cf8141058e007c0858881105a226423583d100f50f4e0fa81cc87a31a1c2d3418180020e2a0a5c077065904f65cd81e2815f00b40a7409d821621c2041c00b0b3101f6041800500fa00cc1ac8361037606f40c0408380fa00cc0dd81bf055a04fa03ec1c103760dac1ac8513093a01f4012807100ae027406d407d80fa23740df81bb08d2050400281430b2e06f4041817f01270aac29e4083837e06ec2348141005a189c235810b111101f6289849d00fa141427b859708e20dac1ac827b09ee0d6421888e90832152203fc2c70f3d01f624e81c1037a01f403583b10126233a03ec36b06c201f4343825480fb06fc28284f703761e7c1b583590a2609ec24e808317f2001c1e983d500fa21c4085886480fb01f442c810b109101f60e081bb037a01fc0a580af0f0601f438840af815e02cc3a2408386d60d64289827b093a07040dd81bd003e04f44358851106619d407284770d6a1b2c36d808307a21b5a33ac1c1037a1c54368807d0f09189e0858898893b13dc27f849c8c431a1c4544093838206f43428093014516660e081bf0b31183e1f783888beb158c01f45df8176183c0ef45a783ea21fa05ac3b7071502c600f81408103000c27b81bb037a13fc019817f093d01fe0e081bb0b4e01fc04080830d7602d43624081838206ec0de86af016a1aaa03fc1bb037a0204058807f0e01169e2ef807f0b4d177e0e081bd0d92020c35944ab8afe12aa2d3c1bb037a1c4c05787048b33007c02d456d821622fa284c00b09290ffe397815d0e1509f608588a884af0ab43cf418183020c3204ec42104f9024e3438093013a0f7c1b0836b04ae0fd42968239114e169c4538599176620ec1b985050a120f2c48283a907fe07cc0fd856c8b4f07040df801f0be9166641d88a706ce0dac10e88bd0f320e941d6856d8a46245a29cc10b140d149e231846503a503a614f8224803b007407444eb86760c32263c4890b4d100e00b840288eb0e94292413b864607c41a1818e80c3006c108813b00c111561d38bec8807100c029445380361f7c201c69103b50bb624682ec864707bc14c81f085bb0a9408442b5867e0512154c32506dd0a860128144836b007c09f419b8882100420184c30a65046e0b781ae81fb002c3f440c9864e095202ac0fd02a20cb403b807300d201bc0da82a9036606dc0dc869d0542001400180550c6213ec226819b064e0cac15a4055836606dc0dc869d05420154064811b06be066c26284c7056b14e448d42a9836a03f4196806f00d201cc0018151036e06e419f81af09de13cc26a862f033618b41af832b020a1aa435285990d3d06d607e832d00de01a4039807702a206dc0da81b903661b8434d833f0ebe06bc15084f309be041414d8547123d0a8622982a8836308f410881d6826b0a7c31340fd806203f400182b481fb23b446d80fd08be11844668151024e048c17383230bbe238409a88f082770a840eb413582a206dc0dc81b308ea15fc37886a702760cb437c808909d6115437d40fd85aa22d400f88db036e06d40d881b3059a0b4c47882dd01fa054416082bf113e063c152805f074a04d409d86ed023a1b8209ac2b1036e06d409a88d308d61b9408e86f6826b12b409a88e1119a07dc1c042dd82a223c400f88db036e06d40dc81b300b61a6c34e86a1090e04ec26084670d4615d423588d281fb0b4c16688ed003e236c0d88151024e048407e84c10a4e063c0cd8101054a017c1b7848705da074c0d382dc8a4f064c21bc10b110903f62ff80fc873701ac19642e382a2048216ec1b703661bcc37541318262001a15ac32d106103160fb83a705c619d41c8832f086e18f432386010a4e17040e6851b03c2077c18882dd0ada0ad4310839b01891fc62ac867c8fdf09dc3b447ed8ac60acc020837902921fae22f81268fd3048409384c103351f9e0fa8ba2841309a410481ea8eab09cc3aa47e58d7e150a3f1c077060a09ac11b47e1805604fa3efc01b03b11f7603b82328fb700b4068470780e61c1c0bf47d9859a0bc409f47d782be128425b84068fab090c11a46bd83fe1af23e9c02703d11f4617f82ae8f9f131c0cd47cd80e62e2a154c2a902091f2e18284308d7b08f413086bc8f8f123421e47c58146111c06384f48f77155c3dac5350a620ca405647b3896a11fc26781d28db30e2c1c4847f0db11e961f883888f37097421a478b842e03823a1c07500ee281a187c021061d1c7e03a871e8d1711fc345429780420a5a0adc36502b5172600b85c88b6701a42d9443b80d210ea2bac00f0ae9) (ReplayFast.packedGroup 6 0x6442f641398886114406d40b988260f62055c3a1073e13b4055405582a206d201ec8db007a233409c8055003e003c5c5810b017222141498151076a04fa09cc03d119a006409c40b98b1a10dc469803d119a042c44288b110d202e420588d700ea0f7424d83d907ce0ffa0d9c68307b104e621b88d30b1a00f446681b7037206cc0858885116221a446b8bf900ea02e420583dd093612640f383d907ce06fc08181550d3a04e435140b9837206cc05c85dd0729190600c829302a214143c0838a86b313a401582d505820d622c6c43711a611ac47843d186720f4229dc02516fd1056211841489ff008c32e853b073d138600c8465024d10de21b802d007a233400c858c807b042c442803d11a6235c03a83b311cd00f60db81b90c8220c41d484ff007a115c27046418216221400f800b0b1b2fe446b44ff836e06e427f41998332063a27fc3a90e1e00f2066c447019912f6160878e84ef09dc2c6834103e1094e1d385f681eb193c1fa8253014a108407a8534833f07440cf8314841f1404426405d841e017206bc4d5097a12840af807101ae12dc1ec44bd89aa187a24ac2cd05760aba07bc07101ed110615d84fe8807134422081be868b08f40c7833b068a08da060c48d08f102ae26b8402811b003c25680ab02e61e3423f84bd09ae13b40df405d8c9a00841e3800f0122017422684950182023432041e984ce07a213dc35306be09ea354c64b0e6e19dc32746a78b86173c1db853b89ae03ea066c0cd0a751a9614c821d06aa09ea350c29904f60d54112469f8832093a34dc2d30b270c141574575802e17240ec81db053e063a291c073048e00d411a823303b61c3414c8592876b05bc3d5437d81a62f8c1da8522820b0df431740fb80320e241c5844107fd01861be81510aea0184226808d020a0ffc237802500320544105805b035603ec1ff46958f26076a348c2c70e61195e32b80408b5f007c2d746878d2a07321c8cba505660e44027c04f06ed1a0e00086828167154c31f83ab01660e42317c62f02451a160ef80b3816600fa341c1910f8919d600283f107b5070615781c1046918861ec83d700ea1882337c35306be0a02320c29b02090d361a683290e6918e61a284308a6314c43dc8534816b02d45c187a300020bdc2d885c286eb0e341ba83848c5312040df431f863e063a313c2f7031d1476153851d0de918961e1838a8c4313540d745fd88de0e8a248c449037d02c622680b085f3124417c84788b270c6419b818e86b3076c0ec82af0b260d622d3c5570a81168615887ea8b33198c3de81d30c1d0e661cc84430799165e000800507b2074c1ed456d891a110c0df453d95ea07ec534452789060512291c46f037d144e26d84708a0b136c0da4415882a06fa193c639039d0ad615a81ae85b709bc07682db046e08cc0f687690b3e0d6207ec4d10745023e00181510242023c19380fc89ff0c2c16f80090f5d13de1818706841705440a04207840e082c0c744ed888210b61e08388867f0d7417787e8819711fc238408989be032c223875f035e187c1aa8357067e041c0828293003e002c0a884ed011201a40358429085a0e5c312805f09ee087c3348b1a89ef002c32044ed888e0cb4083449f944a12760858b0a88ef2e740ef445383f21e42019c0330e3510ae0198754880700cc36c43ff8066149a1fec0330b410f9601987b287a300cc22943b380661f6a1cec033080504ee019813a840b00cc102438380661c7a1b6c0330e99034601980d086d700cc1f2436980661dea172c03305c909c6019827086cf00cc393436180661b4a1adc0330cdd0d66019869082d700cc0b5408b8066022a146c0330e3909f6019873284af00cc215424f80661ca2111c033044508ee0198368801300cc00441d380660db20e3c03317b90706019835a837f00cc0e9418f8066063a0dec3e7037e000c1ec4161806605840df85cf073a00140de41bf87660f9c1c441bd8f660f720ddc03307de0e341c2800300020edc1da83b3068e03443de81d3097214c429b82a30de90586001838307b1057603886288163026c3df40a38036075c315852d0a45027612782a703ad024e00c812081070fbc331800307110206002805a80ff03cc299407d80e21db201cc00b024500de05b815d010900d612381d6806701f4019823b016201fc1d280828067144c03e823b006600d4440403380fa08ec01a83d1006a01f411d850509ee06ec0df8039111200cc3cf807d0476223416381e11132184c305846b1712180401b40338a0a13dc0dd81bf0926095c019403980fa08ec03f83a5005a224c3a9888a806f01f411d888d037a06fc22e845f0d0e0494341887f05620aac0e383fd010100d603f807d047613dc0e081bb037a13fc0df8035006e00e434d869d02c21284352403586d6144c1b38031006a1a1c10e403580fe06ec0de81bf012600d4371815d0dd1024e0e081bb037a0d6203fc51300fa08ec1b381c1037606f41b581bf00fe024c0188687043a027403480110246028c0a7802d111222e445184ed03ea0ffa04ec36b0a260d9c04980310d0e087403f81c1037606f404e828d04fa215445c88a301ca07d41acc6ad02ba1ae213ec28d06ce0d841b5835904fa042c2fe427d813a024c07281bb037e00b409f82c7051a1a1c289827d0ada0f560fa8be503c1))))) (q (q (q (ReplayFast.packedGroup 6 0xe941c5845f08ba16542b8421b805a1a9a044ca49072e28cc51f8a4701121e2c520821b14720eee2358454843700340118007001a0b042f94089948e29245198a1b147e28340448a4103ee059c10d83a71471086e51f8a33141a290450d81f702ce0e941cb81c504331aac2d786ed038a002c149805508de017a0b3c1c90eea17ea044ca33147e291c5248a1b072e022451c84c9074a030e06182c7147e11ac2d781f303c21614308840b148a128c2b98a428187007c0058151052601542828513019613e4317868b000d02265198a47147e0e5c256878d077e11a40e285af02a2022435581f30436086416980c30c52063c0b382b10bfd02260e2805501121aaa1cbc94d143629245198397141a28fc523846108a629041d18a39005a29145218a270776155c1b682470eb2100629984c308010e5e0fa8a3f148e11843c88a41074628e41cb865903c208e430982b306f60f7c521837114890e8e1d484c8872f0b1c0fa8a3f08c21e44520802d148629145138397050a0e8c0a3875f0c3e19a21cbca410aae28fc234846f0c520ac415786d905fe1504334839708561cf417b86de8417135410545558bf615540e645bb8c7e2dbc1c9879d03c10bce17c82f3024d0d3e0b4834f0b7518a60e686070c0a2e242b0865f0b2a17e2109c2c3042517ce04781da8bcb13bc23345738dbe169c2be8572894b07841d384a48b87133c314458d8512150a2c2cb9d03c1108e12385888747108c1d144b5896a17ca195c32b0f9d13964b8899b03ee258a26cc3d7099b10443704445888a113c04140a9802a02a2194c7c90f7a0ca429a42978c56160c14b858d090e0f32194c3290255132e3d8808309950a960f986fc8517101c0e981648213139401f4097804a0a2a025c2a5089a025c0258108896b00042e14451853e161220cc0150f0d0ff60098786879f1f8c0c742f385e616c21dbc3b709990ed61f6845084cf01d413383b380ea0e0c1ec426787e60fa413383fc853706ec1f781bd07ca1ef41eb8003072e183a0c0c4cf09ae0f5a05cc0710171036e458806d03a2036c14d85e4817f091c2c0405b855e002c0a8832d00aa007c09780bf00b5058603a849907b90346016869f01a20ecc03a816101a7042c51540d188322f8c236846f01a6060422781bf005a034437f83f307ae0ed425d869c83d3042c511418983d2197438081fb15b1058620c8161056e0f74002839f0e9e12041eb846f04ae2c920b0c3b300ee2c941d9807502c200143a784cf094213ec1b98419073e120437f83cf096a12ec0688b9e810b06240424181883215140c0854082c3034420c816107b20f5c002839f0e9e120426786a309f612ec25a84d90dfe1a760dd8b9f079d136620c816107ae0f64002874f099e1a8c25a8b4901a20e320b0c41917c6136420c802d01a61a7c0b08afc89b310641f98be308da124212bc3f307d206fa0b0c16104ae136434e454b8a961502382c3f3092115e623085790cbd1c060fa865c8923034c5f1846f09210346001800101a11bfe20c84fd0b4e155c0c0c63908321aec269874f000a0f720b0c419076e05840c085ce82c310640b041ff83fe08040c7452788f20be42934627853e189a37dc305031d1be6038807d02ba108425b81d10dd606ac25046f78a06121c0df46f38dfe0512349c26105fe063a01cc1510071103e0fd87908237103c08d44c988c213222d6c1fb07561a4c2d5411b87d20f62080c045031d020600280810b5a040410f405f82a2007c355805f054a02fc10f835505de046c09046f18b5e1aac376c2cd0e7112ce303861309650c7e19b831e8dd700940714249849201a411a41e585d20792326c3f500f9081e103864c80cf019c0c646e9875a1bf2372c7b707b60fcc0df46e387e201f2370c41d037d0bae17a82ea8db719bc36e468786aa089a266c4cd0a3d1a0e0fc83ad0fd90a660fa868683cb0a640f2821c8a7b070c29e434584860d12033c0670d051b663e582ae81d700a4075467f800a1f122c4c67f0b0113fe1dc84fe8873162421c46ad80221ab214bc00f052d1b5e17287a88417007c105409d80360272369c2610fc91b4600a87a4836300340d846cb85fe1f522c7c00d052d035621280d4880712dc2014577897203ca2b7c56f0b1e15da364c26100890d6600d83590c55007600e800700b601ac318410d821a0a6c2858282867b0d0c19e813e8d8b135c26c85488d77135c26c85408d73066c29a4477953211dc53545519756154222ac46108a9122e245814482fb135419c817d035d1ad615184e684cf12dc26781be83d319744c581f712d9036616a802b00da068c2cf87e10d66044c183818f03d2099c15280d88227044c15746b383260c040bf45c587de2f44307444387de198c1a380510b8a110c1ff404380d6004c0538043014905ae189816b0c9502c613a806f046602c406e469d89e61a72357c30b055d0d6601a851d0eb1085e00b83588147085c1e380a28d5b06445de40b5876e147c24480b481570edc05546ab82a20202351c3d707b201d425040818006020234ec41d0e5919764ae8a8703f2297215ac2b5028114f632e853d12e919760fa81f7134517b653a8a7d08c229ba2c6c01b0409120e24084830dbd11461f381be886f07dc3434413854e08721dac3d707ca0e8a0dec40f037906e62308bec836f) (ReplayFast.packedGroup 6 0xbc2e781bd0bae0ef414d809483a318640e840f1802a03c21dbcaa1158229ec03b8aab0a0a0cb41db8966821b09341fa864b021a143a282caa1155629ec03b8a8b0bda042c50984430a091a1e18581a3086a13dc24a8270830f06740c3467380e61812282c4350f5e1414339831b0f851a1621a87c30f5d17b653d842f80ee17b21a9c7e305aa10d43d7802b00661aba1a3c663068e0ca4222842e863701dc1a9835f05060c6a339c02501d5141630b85e8876b101c15b849b0769100e03a8508876f0e8c55f406787ea019a04bc44d0806025a149c38f01970b540a883b705261414065466d81b218122eec5dd0175195e03a81748c5b0c1c15745ed805605d22f4c3f100ce079a164c02b083104f609e8a8f152a15d454b8a910cfe17a209ec13d153a0b245418a9b154a0e9c23581b915450b2609e8a731536298454e8aa51546094c4b0860500e60b22129c1f9067104f609e8a6514c617b452d8a6b14ba01dc230832d12b205a431a863f04a629b22f6ca5b00ee110c53345618cae0c4a1a7c077086a1ebc13987c308821acc09b86ae827b19b431686730bda01dc09e8aa7150e2ad455b83a3065a259209ec077027a042c5568a85155e0e9c1c88665065a158209ec0770d0a1a1c1d3813d08c206e42358a170c620d3c21a413d95862854235843504ba09cc09e8441058e1aba343c67f14111a16507867f861610d4170867b892a10aa339caa915122ac455d83a7037211ac55e45ed94ea29dc53785ed074e2fb42358a7e8c5b19b431680770ce60ca4331866f0a7e10d2339c62d1552042c03b81750032284418584350f5e0a44139828b08820fc435787c3026e1aca316ca7514f218b4221410188560402337c3ef0f7a0d1c25084f909f6140c1ba466d956629ec55c8abf0cda2a2c56083bb155519b603b8329088a027a32ec01f17f1017e005805e8caf0fd423d824d0aee14da320c07116e918c619689688c5b042c3a1462980ee0b22313c10b1425186630c80968c2f01d4164461184ae0f621ccc001000a198c2e283990c1d1816085800e8803155c200837088df11bc1b8439f82a2008c355839f088e18c203cc78f03b6091c03c4059867e0162122c013048917fe27e86390b4d08461088b988a6714c433c85328be700b43d44359864612a4343862281d3076407481da854f006c1238359006a14cc153844a8bcf155c05a413583b204d40ed40538586014a2d7c35f0db513960e184e485170a2c1c4451387de1ed2194c3ef06510cfe17a833e899f09ac34944cb8dea132a07ec4cf01f9120e000867e889f0fbc29b40f5808603d21dbc2d50c8103ae0398174812b02d41db85e706ca11e2026c0eb084a035403782750052151406e8233089e013404a87be81b704e406d434f84ba0d3a06dc1a301b5015614980550906144a1dfc1c50f1a0efc35587030b5d17c62d786910525012602480608b5b15fc2d6421f843e01622f7c3a5043113960ee81f509c9174e39e86270dbd16ee03a832c8b5728940688a2c875f0ebc321458783ea1962058c0250161007600f8019078e054404883e700391616016817481631084058807c8b030cb44af457d93ae03444ef457b83f21ba22baca7101a229ea2b9c3a9072115862fd81f912c5026e04d85608ab7156c21745718d560cb22b7c1f50d8e0ea43424561821a08ca0e9c01507e2079c29781d30711151e03884428a4b060c2a3451f80de09d4119451b85d6089a251c02b02da0b5425181f08a2b155c29944db8afe07ec28d44d784de161a256c26f0cb5128e191826b0d26063c248c2bf055d04ee337813b00a9120620583a50ae503ce07982ae88df1054248445b85621e5c33e405f97160154149805f0902144a02fc6f100bd0e2e00c838b0dbe1cf423185f080bf015414984db00bd02d63d18b83016a17c222cc0290d4d104e39e85ef0dbd0be633d82f8829f053c19681510c621aaa1dcc2b10fd90e5e0a4851485f3185c2dd42ed83e61cf208ac4610f21003e08a800e82e719a433684fc801f003c5228a2700561ac208ac2d5001d030e09f87090289023601786a681130b542c8407b88d6168a030c73d05da058a02dc1730ba60184196400f8112016c03d800f17160b04047858080b7286c506808d148207dc044807b001e292451f8b8b018628e42358a47022a0ac410c83a50de2016a10cc2f90bed04560e686030c0a19ec2b0856e81870ee410c408d80f602240468a39078e29240618a1a80f7045403d433988d60eac2d582f98ce617ea144c2c10d3615d208ac1151485086e0378b74822b022416080bf144d02ae01680aa80f725345068a1b03ea28fc5248a4700f62904110857f0436045451c421b88d616b208ac089005a291c5248a410afe28fc0af811508d2116c1d087c70eed04560168a47149229042bf8a3f148a174408a83a10f8e1dca08ac76b08de1ddc1ff84590edd01ee5068089143625340fa8a3f1492086c51c846b022a0b1c16681e100f618441d284a30af615f420941159492253450680890032291c10d8a39072e0ac451f8a1b03ea0abc17c81270242118c316853b148a04540a18289067206bc26f84ac822b032c08a84d7095b169c52142f982920be40a98413074a195c2fb44138a4a104c28f4397947e11ac0448a1b03ea073430186070c0a18fc5c485610bee)) (q (ReplayFast.packedGroup 6 0x14140178160810700cc3138aaa809f042c50b40338066013c5af84d7162d00ce04480fd006603c4041804f0216003c58f84c9074e06f458c40fd81e2013c58e40cf892e0ef42374033809e03c45848083009e03c4019860505aa2c7c23084a903e600bc0de818d1632103c0b3897b074a0e7c1964089809e03c459040338066022402780cf01e3013c09d4033809e00cc2518b1c8067013c01980cf81fa2c22019c04f019e2d4c0278032819f013c5a8804f005e0b542548323044e1e543578604809f020c02780cf01e204bc0c18b2a825f020c02780cf01e20dcc0c1802b05aa07bc0f98b29025e2c8c0b685270c322c942c8802b01a21b7c24783cb07d21052097c3a70aaa17ec1588665055e0e44001812f0fda25f2025c40b0095060e03b87e304de1adc29582070472060c0f581f306b6072c10686070c1215cc373899a830709bc15682de81e3034410440cf809e0704593404f8106033c078804f0306135c4fd4183830613241d183a705aa135c4f985911285060e26b89f8809f03c40678083009e118413484d7021628c403a802b05aa07bc0f98183037a2cca0c1c3a7065e0e441c0840b0cca0ac41ee8519055e060c2a5426989920e8c1d384d7021609a403a8947011228a2134c509128e06f44bf404f89ae042c51780750216135c517840309ae042c5178985009e06f430c856916621d444e240f1819e034404184d7162a2c4c230810b144a06f42018b0d081e25e2067c0cf0106042c0788b3d145a01d4284898304c30e8c59d40f1821601dc284835314b2254c1d18a56819f03c458880cf0bb1070606782d5005607c40f780c305d601dc3f181c081e3042c01780f10a0a01d40b0c65b05aa188c19a811382260cf2078c02f0b56196c16a80c300ee1f8c25482eb0381020e07880831686020c078860502c22bec0ccc26f086905860418605019e2c72041c0f101062d2c26b8afc810703c4041816109ae07a4583840308d606620dec02b05aa1fbc0b68268833325dc16a87ef029a2c142d68aff02da06f20b0c0f116060d4c20440f181060a4c041816101e2135c1c78199162e05ce0b9826083db0f3422287b48333058407884d7164903c60788161164d03c606784a3005603c416a802b064607bc00c85ec82c30584149808282c3020c0cc816103d9096e32386810901058612d816084d3178c0dec1bd031d058658d897b02c2186c2ab810b001e0b543f7816d031e0c0415783210cf905865908b1902c22c7a12dc38f04b609a40b9c1d3068e00140b942698056042c32b8a2a84c30d1c1f78003071a0e242e2868d0a25096e01582d5029a07bc0f8822705d61e542cf80c304470abc0b8809283db066458e819901060e3c1118b3507de0d1c001800507120e34289851d0aba07bc0f682d10501088e1c78b3507320fbc13c85af068e0dbc00184bf07190666217813b8216003c067c30b00e600ac16a81ef06b207c2046c077019e0662041c08d0276020c104c4d71615020e09d808d0106135c57c4083810600ac16a87ef02da135c2f1818f04c2074c587817387de1052067c26f0a5608dc18282ad0412171a041c1730fde2c2401582d503e22c3c015841907de14c4222867707b20f5c041862100062f342e180ce82e709bc21a8173000a18140ccc26f046e0c1435b852b086a0b24337825b0d7e1b4c33387a082e709bc21a82db0c090126024817282770234068813b162e0234111819884c30afc15783010c09088e01785e301a20b543f7816d0216063c00781bd8602124205ac02f0b9e196c29f80b4833304ec04680d103322bea0d3c02f0ba2196c16a8269095213fc11381bd05d61e54270837c833300bc2e8865b05aa1fbc13484a909fe089c0de82eb0b3e0df406181a7033104ee256808d811a2d4c0468b41085e2c4204ac10b1295023604a813b011a088c57d413b81fa025409d822384462d2a019c0330c09088e2828604806700bc185807305c210d411a86c904d600cc0c782cb0d5d04ee017865b0a0a0b5413080c3095213fc28d40958276025458187e300ee088c16a816d099d04ee30f80fd805e03f432d82d50a9a04ea30fc02f0fc601dc2828223049e105c30f82d50b3e133e25481c1899e0702351c10b147509e63e4844504f119b60f48afc882b1054336469f979e1e82082c151020a053a34ec9bf021626b223ec63b0c8e0e9c23e839285b701dc16d469380ea1662348c01507f61eec1c6406780ce193a345c07305b5186e13481730411171e2e3818e81f70f0c07d448188d6185424085f68b17273c072899c868f1a2c1a3455b8ea2186c2c545358a6a0dc42ad44db8756136a027c3a90c8e18ec02786c68d1716643318329000215642ab853f0db919b60b981f08c3b00ac16d41b380d606ca241c48309a21df230cc02b0f1110562ab853086fb10541be45ed867e089a0ccc01907fe13840918795033112be33285fa84f3113c35a87c8804f009c0fe8278804f19b406c84af004e07f42ebc10b145910260858a3684f32c9c58b8219804e12ba0b0c3ab03f6086206ec3b71521009e038842104f2009c03e404b82c210241ec4027804e037402581ec883f128403884f3083e1872282c07306160b5432d84a906b309ac0e040fd805e0b541ac865a81ef00a420d80f701fa1f5a0dec02f05d611b41678144812b) (q (ReplayFast.packedGroup 6 0x2600c810b001e01cc5e38435061609cc1328235092a00240c786af026e13da028c01904360f1c04881170119007600e805100b6022a028c01d029e00640308051163a018400e80dd029e00640ee8b1f162e2c6459081f7037a2c24129897b1716017c2f786f080a30fbc30780510f6a024c13c86f506be0dba049c3ef029e00642e280510f6a11140df81810c1e02b41e6820b09b1018600e801900c2151c349805d010b175c5934061803200740c1814f014603740ee8b1d162e155c34885e700c20e2c35d804916422c2404283a5078e096c26f897b0ad20e5c0a140858aae03c200ec0ab01ba007459680b5161e2c9458d8b37010a260430b80d2810b07dc19c8b38803b02d45878b251636037409989c1166a2ce4042801d1301021600c80850c8227d2042c1f501ca042c51580750126180436680848127006431e860b0bee18540ef83a5081609741c483dd0a92134c0654085803217342ea803f00760e940a4838901260f7c042413380d60fc40bb8b8f0da20f041ff867509a20f6208bc44d0ae1037e12e819e816b2c6c0688b348147006405a408b81161a3c0ee80190582076c3ef80a301be070407486a10d260b340a98495024e04840b8846302861e7c3628b1c81bf0b04109832d011e0da4169862c814700640ed8b751162023c0e0408b8032060c08b80a302221a3c0a782c101c204d40ed82dd02be09441b487e905a6055415781bf066e0f4427586690266009406f808b028d04ce03c81a102ea04cc271418387ee10b209ac1110582060c0ed82af05a60da208bc11100320fbc2a3860f00ba04d402885890f6a165c0c083690a3a06b408b81d8826b032c315858307820ffa055c0191636190458d82c10fbe00640ed81d3026a114409082af026201d40698b2480b706dc34781dd003202ac02d81bb11620b040e0c019038106ee0ee80190156016c2c2802d037506f601685d106fa1dfc3d341bb80320b043ef80e905ea0b3424a813f0b7e05120d5c0190106086c06e40fb84ea053c00c84fd0cd2109c27680fb038d037604181dd01ba29cc0dd813c81bb020c22c80dd0a8e2aa454a83b702ba01f4065810b0936284206ec1bd0106116400c88b1001e018408580dc80c300940a7855707160f041e383c3037e1aec21381ab0a8a051c0f28060837b020c00c81bd1551072600c836b058207063ef833f01d1060e1608307030506de0ee8019015606da0dec10b1162003a0ddc0190eb506e6160813505c506de27f80190582076c3ef80e9053e0ba417a835506ba096415781b70619069e0688b26833304441444079800601e204bc501012d061e01086a4830704441ce41738dc6074a0b6c0110d31056e0ad802082c30edc54b4111842a014a013c0270041020e04189db010627844ec816102da27540888077010605cc196894082e7020c1d189e282db020c08889d900ee110c4ee4161810615f44ec41118106274a078c4fd0a0e09ec0888532810703c40418a9b1522034455540f181e200840418a5f14c20344534414d861605320a7c3f908ca01420a6c67b086903c60788a73010615d2078c0f1153e01fc55040f1810601dc07885610f5a2a52078c083004203c40a680d10042042c509802d0f5e10d4127824105060e0c0aa833c829b034455c40f1827a2a5454b89af00ee013c078825d081604ec0f985df01ca1602056c0d103760a6c1f78513096a132c13c835f015904be1818248817b13c420e83b48153005403483fb062609341c680a90a6e130418e836e811b007c0a74083811a29e40468021071e04f40418a7f076e29d412d85c114de29f452d846b076e0e8c0dc83a50dbe1cf417b85b10be2256a046c021071e023409e8083017a2aa455e846b15122aec097840b056e101c24983df0af104be23083950c7a190c319865506f6194432f40bd80ee0edc2b0804f04ba03c4205813b03e602f454689b301fa18c205ec3b7071e0084097846b0c2a096c32183490b8219540ef847714ba042c32f80bd140a124c0c3413b883a155c0b1873d091a15b412b87230dc904be54289b101fa0cb44b140fd8d8e03942ee40f1856e17fc26985a6811b2a7c54d8aa5010600841db838f154611ac541813d03720e8c1d28961082613c410785fe8107020c01083b7071e023409e805d14f1032e00c83e707da02d61ff8625037d02365398083876e00841c78083027a01740e9807702ea2aa41a7810b142102260f182c7055d020e54d8a9f076e01fe085867f001d01761f785570f760ca4001838c809f13f4334841d00671d04218402f8aae0c4c126872500fd00860108033009e2a4401780d109ae29ca027c033076e008426b8a74804300cc010804f006600bc010819914fd0086010802f006601740cc8a7280bb1814010c05d005e00cc04180890806008416d80330a71022626b8a6f12b601ec1d4863d0c66072453e4083805e00cc041802105b615d2041c03300ba00bc0688a8112be00ac16a81ef03e62a64230810b0f22282c0de8a9280bb00cc02e8a9b00660174041802f011a29d202ec083005e01740de80cb00560b540a681ef044e0bbc17a82230b3d0176302802f011201740418033011a05cc53c40898106032c017802b05aa05340f781f1044e0bd40614083805e02d40d3402f80660edc54b802f00662a82017c08300ea) (ReplayFast.packedGroup 6 0x36c230810b128e01d405a89870222102c23583af0c29023e23080f9071e0424047843f065a042c03a807114560154514408f82160424158832d00ea28ac0478a31077628a2088c461092616541ed85f907be1982084c10b0b7628b207cc10b065a01d42d5402381b6004c4bd80f9161207140058b1f004600dc539810b001e047c0c68b21077e0e7c58c83a503ee059a07cc0f9164103fe0fb84370b42129207ccb1f071e2c7458d83bb09922c641d28413021613c400785ff001622c410740db8026024c00980db00122bf42dd81e881b700244bb408f80160e6c0a8808f0cba0484195851480ab012402a401381f203fc0098b35043200842c78981002703e401380f90026163c4c14013821203fc07c84e9002610e40688047021a034406d410981f213a4101810906d207fc15e854e821b261c4bf8979130a25f41dd89768213260c3f780f8820b07fc1b482c481ff03e44bd858f004d03e64b58ac9159603e419640fb9432042c56540f982161d9a07ac1fd004103ce28a867906e1018603084310cd103c620e807509360f72071c2ff060a0402070c037156e2d94070810b00ea293a070c57309662cca06ac3db0ec60f62067c5eb07b5033632583f50c9e143c08680f90199019633e80f28053019401480d5050a033c09c877081af07d41d483b907a502e6196898c804b009406b40a78052109407140438346015a009c0430025027e03b86cb048e1f74058826304e20ae40ea82150e96027c22580b8814b0c2c390401d861601cc0c240138026007405280a70c9e2dec39f40d7812e057403e86f9096e035c20f40dd831e0da41084097884201f40ae809703a1036e00d83ef0b8a017430781ed0719034e1f7823a8197068c01480d5084a036a063c3bd07660e0c38240bd80ea02f41ec40b580ea02d41ee40c1884217fa05ec3e903a102d624d85fe81572d440588b588117005c161808a806f00dc1608245006e0dac144801705860cfc0ec40a984e2063c0d48056814719f4273844b09f60aa438b405780de1bac02b844705f901ee0a987e8806f01ec01b80090146034458140a380f6002457e8037015601ec0048af900f600245828b0712ee094c57f8b01002e04d40f4407b806e028c068807b164d028e01b80ab00f6005c1608b0b165225f459583a9164e028c59181f90d0612ba051c3a90582005c08880e103b607cc3f6861303be0784592825d058e0da4334833b055d01ee01b807b01a2005c0168bf90bad01ee00b80370c8200dc055801700f62c4c4bc8b1508c22c3c229810b161a04d4512407b802e0b040e1807b014602a405a83a308d611544bf40b58e8e261c599857b0ad211f2051c0a3128502a600b80b5074602a44c040b5802e2ce4054c135021602a203dc98513f201ec59b83a90c7a00740ec85cd054a2712055c2c1002e023c0ed40a994620e8c4a3407b930a01ec59f40a3874627ea04ec1a71615023e1968075011d00de01b82c10f1e2c6a01bcb1701262c6c58f84611642005c16081d903e6002401b897b0f222c6409a8604806f005c16080370371024e0048afa80a3042c4aa401d803a0ff432780c70149011e39e80c102c5007607a801c806f084c00f8151002e076c3c78121024e09441b487e90982119c23f81a50281007632780a50eca11ea00cc1a3004a04fa004c01d0032086c004801d03ba00dc0238019006a053c29180bf05ca05ac123842307ee0cfc33e809d020a0892023c04716ce07740048037003a0db40e4801d006e00242e481b10426063c21582c1060a1f7c15785670682150a023c009003a077413e83f1006e0724146823d0b92084c0c7873b0582164a01bc01d0332002600e80190436002401b83f103ce14bc20c8047012500de0288009003a01dc2218b6b006e0144004801d00ee110c0d580d116aa02a450184e516d226742c583ab0bea12c201bc0510012007403b844316d606ac004801d00ee110c02881d300320a2c1ef80a91406028c20e80bd056e134c2a4825d133a292c4e7858b096615941998036815300743148008808f134402384fb01fe12840c883b0808f13441e2801907fe0d8c1c380470245028e00c80cb0515024e1f881e70a5e10642f4848280a3014400e8019001201dc221864103ba0c6c0e986850123042c5284051803a006400480771716002400e8077088606ac02880910146024c00c87a900ee110c2f4834e814707d402d810b149a295419c8a528123034403b84431326016c351405180321ea40588077088605cc145834f07da032c20e82b70926134c2a4825d00a2117c3178153026210ac15f87d080a30144048809382162542048c1f503be184c5c4845d021611ac52a405181a21a8a004c00916be006400e80090356028c0488998801301440048b5b035607dc5b0801d0032077410d89ff01562d3c05489951716017c0498b62815307dc5b083ab16ba02a44e58b6301ca042426d40ab8032086c4ff8b5b03ee2d840ee802d015e2d8c27f85d1139615fc110899505fa0394361843d09121e9a051c10b0f9a003a049c2c70de215fc13f83a50695024602d86048117054c0934051803a01440d58009003a00644ca81f516ba053c07d81830d2227fc05189cb01ca018412e8be7074a0e2a030c4fd09ba19a2004c0090039016e03984350616097411a82390b71)))) (q (q (ReplayFast.packedGroup 6 0xdc0068059003e077400a8b4d00b60c6c342801f03ba003418d800b00ee00e425982b3006206340d983df01360dec356845f047e05b409482b105e21f9c0c7825d06120b7a02dc00d003e002c018805a802b003402c800b003e00c400a805b8b6a02aa00ac037001a007c0ee831b0d0a003400f83f1002a0a2a02cc00900b2007c006800b00ee00e4259857302162d2202cc00b001a007c03b8039096615cc02780091469013e02d800a807300dc006801f001600c455c80b10105007e0068b3501a22c3c00f8039159e0024580403980162cdc59283a31671007e592800d166a0864010802b021619ac5154013842e009a006cb671636004c5a8800d095a2ba2006c01f001a003a00fc037153e002c5b38b1b00262d440268a0100e602bc21a80a50966273412e87c30666039405b819d09ed004e0098ae916ce135c58d401380162c6c01b8009153e2d140fa83a900262804006800f00e612cc2b182b3007e010428680e50292117c0b689cc8027002c1d48037153e07d45b38b1b00de147c2598239174a158c32c85a300820b1c2348149054100360858b5c8017002c0068b5d001a1814006800b132e03bc009400b8182002c027800d15d6004c33f8013001a013c01c805900162bac00f808101c6055c16681b5060a1bca040c237011201e2005c00b092a0202005c0130072002c1198081018201641858089803e055c16680c28017004c126830b0182020402c801f0015020601b80130072031403fc0e300f308d411b824b085501660068995001a266403f8012807300e4006801300e6036a01cc00d002601cc02c80c500de01a40028003009e00e403c8b4f00160efc0a8821f06be09042ac867d0fd101e60068673002500e603c800d002601cc0078039021600245a1403980f20e3c02c80c5001a004c039800f00de020c03480050006013c1b9810b0016054401c80810c6a18ec31f8b6f0c1202241c984690be20ad424385e48103117c0a8800500d201bc039800b06f60de41ef83a50f760204046403982a201cc034806f000600e431784c509de13e427d8429011a0f2427e822b06e102261d283a716b6155c36f845b098e11e203cc00d009e004c039805f80aa003a02cc01300e601bc001804f001a00dc123807915d61c3402f80590b39017e006803700be004c037807300f20c6400182470e1a0c1406e405f809e00344b7404f801a004c07a804f05ca091c073899901da09bc39586b10d1616741558078809f004c07a800d16ce09bc02780050eba14a413b81ff04860bfc118404f8026003430e8b66806703d435b826f046e0d9c3ab8294801b004c006803306da03d2019c00d009e00cc1cd89728067003400980cd01820142006c04f001a00cc02f810b01f2004c4a2830b086a0b8424a842b12e9017e006804f0026052c4b84033809e003407c8972801b004c03b80270d7a017c00689a50d6e09bc01982df09e610741b3869e801b080c187800d03b2056c173826d0fa5017e35e80770e56091c3ee831706c2017c18f82010146075202fc2470ce21c5a019c07700be1adc13782df06ce00cc047404f802601dc196804e80a30344354864f07ea093420e8534809f014401b80c1018a0344041801300ee013c4c8817900122622027c051006e0314068899100a2266c0098037018203140288095016a01744c48037018a155c0608083002601dc027825d04e602e412582290ba60e941c886070c26116c04440b9862e0bfc07940b5806e02e204ac3eb0876041c3b0899c80a3014401b80c1018a0344041801300ee02544c989a102f200244c64095806e0314009867f002601dc01b80c1018a034402880950106042c4a7817900122522028c037018a034400980ff00a2042404a405180ba014408485e080a3013c139825d00ee02d4028810b12ae096c26485c1074a0bb40ef4109809e09cc03b80b585c20c2c05a844108560abc174813a81ff00dc06280c1002602e41f5843b0216041c4a885b3029902e606080c501a202e4009807701060cb407f899d02f226844d3834d021611844a880f1086a0c2c34289a90c7216f4235859b0d5e117416382f90ca503fe19689928173002400980770171031606280ff133d03160858013018a01dc060808301ea042407f8953134a1ebc21a830b133e26ac11c824104ba110c141898f06aa1cec1a1864908c20874357817f13460ac408c810f023a0c9c0a182f308e903fe07f80128213004c07a897501de288207fc14b018903e60a5801281df01cc19640c580260314039809d813a003a062c32d1331030600980c5018202c407789530216267a077c6870025031600980c505220c2c06080db801e042c4ca40c5933203061178012813b042c5af408f80ee1d5c2a44059857a10aa005c00b06ca056402c405f81da008202ac10b15cd008e1d381f70dce0e4430485c10cca2e040e580ef03c2145c28c82d9018a0c44143833108661542009c0db002600dc0ee8023162e2c944be8b2714ea034404e832d000601c40a880551646017c16380fe8047004c01b8023011e256c0bd8082811f023c011810b130a16ec517408f8046036c1b98013006e023c4c180d1130203e4158810b128e01d4078810d018217fc024813b055e061c183806081f3260c06889790026036c230843f12fe26044c180d112f2) (q (ReplayFast.packedGroup 6 0x16c014801501ee0c6c00c80cd003a095c37281bf0f8204ac281801f0482013c0d7818f0fb2054c092404f80ee1cec182811305bd00e60148077002a002c02780390092042c029805116ae15cc5a5405380b600a4579405180a2002a024c05b00ee002c510804900a300dc2598160809f016c0148077002a00340058031013e05840278a2109660024024404f8052042c5ab8029001a002c018809f02c2016c03b8af3096615cc2218b4a8093002c51e8573146d010e20b85fc807300341f7807701aa13ec067402980ee00a4019c00d059a01fa014c00b006202c4006807700520004028801500fe00b615d835d00f500a6006800b006202c403b801500520b7c03c8153018500a6006802d001600c40588229006600e40b2817d005100e620e8015001a14b412b8155027e1d7c2a140338452101c15b852d0a4900b6006800b006202c403b80150466030c0a9807e803f14dc0064017805616943f7818f059e007a003c007002e009a014c0d1001a051c09f848508e21aec2968180803f1fbc0ff81ee803b055423682b48033046c0064015805200540278048802b005400f8239003a010c024801900520034126802d0396181c30185db006601d4185849500fd00ce2b2800b137227a4072808707be101c205879b017500b6024800b03ea005400e801f0472010c00c8029001a09340fd802d0066031c572824100ea00e456e85730c0e073c21a82b10d360a0a019c00b006214f2016c1f300ea0034005803101a203c401989e715c226dc01684070816014c221818880a7002c3cd80fc805b0034005803107be0fbc04381890abe0ea431b83768053012402180750016005400e802d01e200a40f981fb03ea2b34019c00d0aae1cf4290813b091a1842014c01f0472002c02481cb0c0e010c01680d1003201d400a801d001a00a44f289ed009615cc163803313d500a600f8239001601240e58607008600b40688075002a00740068053158e15cc01440538016010c006803100ce00340218019005a007c11c804900960b1c019800b0396180c5b786070aca154c31f80d100a60f7c04389bd0ade26ea029c00d00860064016801f0472012402582c70066072c3018b6f03be097430382b301e201d400a83d907b6104424c84cd00a6055402c8123024a0004190813f04aa0a8c2c6405981920d5c15184310a85014e06886f700162dbc0ef85530c7e003422f84890dbe014c2b7874880a7002c57f80b315f100ce03a866307de1ef4349841109320004266848f070a0f94245402d8032012402180750016005400e801f047200344fb8ad10b96180c31f855316de00b4588856f08862c0a016c00b002a0074568801913ee01240fa801f0472172c301855300960b1c021800d018e00b459780330292051423682668067002c006803b008203941d283ad138615ac58140198092010c00a801d003e08e400680330d0e2b4402582c700320c54029848504ce2c42029c00b0092007c11c85cb0c0618fc02582c701be16e2025c58700150126021800b0062005400f800d010600cc53d824d017a106c0b04043802a010c5398043009227bc036804a8093010c024800b003e08e42e5860316de154c31f8053161215bc0494053801607d42e5860316de077c12e8b1d001a00b458b8b21163e024c23080990f220e9458c83a100c21b7c1aa85b08097012400581f5003e08e42e5860316de077c12e863f0cb20b1c0218b1d0346067c0538b088087012402780150106010c5504049802a00745648015003a00341708435061619ec5754043803e0034126800b006209d4021403980ea00e2014c4431589008e0048ad0803f008c00a80a5003a2b4400f80091605007e00a80a5003e008c53d800b003a2b44593800d00522cbc0638b3d04c22c42014c00b03ea2cec00583ad02ce2cf2011c015014a007c03a800b0066020c01080490052008c5668acb15a607ec19c8ad4804700a401e800b0096008c5988b2307460382025c02900a6012c0048b0480a7002457f404b801a002c1d5804b16562bf425583ef0f7a113c163857702561e4c157404b8016094c0048b06809303440058ac716162c4c024804b00122be2025c46108a62c52024c029161900e6221800c8067003400580310c9a025a00fc0a5163a029400a8a7300160054052801d159207d400f8b1716422c7c0148b19022a024a014c00d06e2145426185570092019200fc0a50052007c58b402980da068c006800b0062032c29d8028803f2c8400a801d15922c24049800b07462c7a00ec0d90041005600a802b003a2e4a00ac015001a002c0188017026a0b04074401d806e01d403982171591005600a800306a200141618153024205bc09f4015806e014c100801506d62b2200ac00d01a6014c17482f500320bbc3c78215040207cc01b801701161b5c22f8ac5001626d456689e50dd21b3c0b4400d80160054006806f01a2007c0198ae300b2287c03b8435061609cc22084950d5e10ac09784f7032604dc096801d01d6049424c803908be119c3608501009501be00a801f001a2bdc02dc0f50d7a01dc36584e9079d00ce07a80770065016602d805880671adc01984e90689016e00f821701e9016600a810b15e100e656d8015801a016400a80d116aa0164006801501a2007c01c810b009e28ea00acb6b0122) (ReplayFast.packedGroup 5 0x180406b8b46803b003400b801b0c960974034824d032e142c00880130012002c018843b0a3e020c05087e7032a0ac4080803302a6049c01784670442131c17d401b802a0014003800e802f12f400640098012001400b8019802a017a00bc027001a006c00b802b0036081400e800d00320fdc002800b00622c7401a82a7017e1de4192851103fe0f3416b848e803b001400a800d00320fe41fb809d037a0df41bf846d094d0066002800d0012006458e8aeb084603d200cc009000a005400c8009000a0034211801b003e2b2200cc00f004e0152003c10b162d0016006800b006200640038003000a01c400e83ef071a17141c4802500520f3402e8023052e0082014c00d088a144a012c00d015a007600c8015003a0344042401d8052007200bc01706ba0092014c00700e2085c01040258fde005c08286d4803f005c1288694803b009400e80290032007a014c00700e2020c00c8015093e001c03580710032005434e802913a2042c4f8402980160ea400c803d03ea03941ea8be7007e097c19885530b9a180c31a863d0b96073428683770d8e168c18882d907c20f8c206845708e6237c1474025806e007600c801501f5001e00e8015001a00941ec83db019e104427c8503000e12e406887c90aae0dd2003c0150032001c33640258032001c00683ef003f00543364007803a005400383db00fa033c28184bb003e018c041401f803a001c03e800b00620f6420883db002a033c25d80250206006425c801f01a20dcc27c83cb081603ec014849d001600342b986070d12172a014c00b0b5626b42b983a90c8a181c0c5860c804b004427a401f801a009c00b82510a6d001e005801d001a00c41fa8025000e007c00e80d100322c2a003c01f00320074006801507e60f7c00580310ae60ea4322861306ee102c31a83dd0c7e0e4c23480290942134c26a85490a82097414e852d000e00ac565803903be07d404140398d4216dc20281d6805300e4006401f8032007400683f307be00540058029003e191420583dd00731bbc2d34029803a003400c801507e60f7c0058031003e0ea432283770816042c31a83dd0b52154c25084d309aa15242a0829d0a5a001c000802b0d4216dc0eb81430106052402081f503f62872003c147000e16da00fc10b0b55007600c8015010900660068077003200742a38598803b00a402d8015003a01240858af300ee00a400e80510016007c2b980150092042c5a5401f80ee00a400e80510ac6003400c86d702c2002c0fa801500b6033410d831b13fa2724072802d007605243f482b10fce097416f80450df500762f98019800200e400680770086))) (q (ReplayFast.packedGroup 3 0xbfc000807f0856063c11685590d721512000c153005a000409f80c30d2e06ba00fc01d002e006c01b80110026003400580310a3e09d411c824b0482015c02580a903520b1c0a982a105760184110876b05f5007600280150139006e0028017006e2a8400b80370022020c00580310026003413a80570352020c13a804d00c204f200cc017006e00440098009000a003400580310aae0dc4200819b089213f439e86df04ca0bdc10e40178026001400c4011800a004c00d80af00222b7c005800915ae0ea45778aed09922b9a008c00d0036192c12e80af00d2005c0088009000a002c00e816116a601440fa81df0c16) (q (ReplayFast.packedGroup 2 0xcc025829903c2000c11c82b10216184c00c8b430d062d6a000c005002a004400f801d0036003c00b803700260024006800b0062000415d82bf0856042c0108357060a0874118804704722d0c5ad89ff0ab6272a010c001057e007415d800d031e09043f84001803e00740088009000a0054006869b055e) (ReplayFast.packedGroup 0 0x28015001e001c0028015003a005c005801b03ea003c0048001058e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20888 : (runProg 6 (evenMask 217) (s20888,get4 s20888 0) p20888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h74 h75 h89 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u61 (R u53 (R u49 Z2686 49) 53) 61)
  have u55 := (R u61 (R u53 (R u49 Z2692 49) 53) 61)
  have u37 := (R u61 (R u53 (R u49 Z2698 49) 53) 61)
  have u21 := (R u61 (R u53 (R u49 Z2699 49) 53) 61)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s20888 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R (R Z7147 u37 37) u54 54),Z1017,Z1017⟩,Z1972,Z3488⟩,⟨⟨Z263,Z6298,Z263,Z263⟩,⟨Z1198,Z7522,Z1198,Z1198⟩,(R u112 Z2273 112),Z3857⟩,⟨⟨Z398,(R Z6560 u122 122),Z398,Z398⟩,⟨(R u89 Z1498 89),(R (R Z7647 u21 21) u54 54),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2481 112),Z5058⟩,⟨⟨(R Z666 u73 73),(R (R Z6824 u21 21) u54 54),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1753,Z3055,Z5417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5872,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z7419 u55 55),Z1038,Z1038⟩,Z2019,Z3568⟩,⟨⟨Z294,(R Z6356 u21 21),Z294,Z294⟩,⟨(R u96 Z1241 96),(R (R Z7542 u37 37) u55 55),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2344 u105 105) u125 125),Z4744⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R Z6616 u37 37) u55 55),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R (R (R Z7665 u21 21) u37 37) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2676 u114 114) u115 115),Z5164⟩,⟨⟨(R Z749 u11 11),(R Z6869 u54 54),(R Z749 u11 11),(R Z749 u11 11)⟩,(R (R Z1815 u97 97) u115 115),(R u61 (R u53 Z3125 53) 61),Z5668⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6008,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1125,(R Z7462 u37 37),Z1125,Z1125⟩,(R u112 Z2058 112),Z3645⟩,⟨⟨Z329,(R Z6424 u105 105),Z329,Z329⟩,⟨(R u89 (R u74 Z1341 74) 89),(R (R Z7562 u55 55) u123 123),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,(R u112 Z2387 112),Z4779⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z6734,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1605 96),(R Z7737 u55 55),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2834 u115 115) u117 117),Z5267⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6977 u21 21) u54 54),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1856,Z3328,Z5716⟩⟩,⟨⟨⟨Z192,(R Z6092 u122 122),Z192,Z192⟩,⟨Z1175,(R Z7493 u37 37),Z1175,Z1175⟩,Z2144,Z3793⟩,⟨⟨Z351,(R Z6469 u21 21),Z351,Z351⟩,⟨(R u32 Z1430 32),Z7599,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2437 112),Z4904⟩,⟨⟨Z622,(R Z6798 u37 37),Z622,Z622⟩,⟨(R u96 Z1650 96),(R (R (R Z7800 u37 37) u105 105) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2888,Z5363⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7092 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1937,Z3390,Z5775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5856,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,Z7401,Z1022,Z1022⟩,Z1976,Z3496⟩,⟨⟨Z275,Z6314,Z275,Z275⟩,⟨(R u32 Z1209 32),(R Z7526 u54 54),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2280 112),Z3862⟩,⟨⟨Z405,Z6580,Z405,Z405⟩,⟨Z1506,(R (R Z7652 u21 21) u37 37),Z1506,Z1506⟩,(R u112 Z2485 112),Z5072⟩,⟨⟨Z671,(R Z6841 u105 105),Z671,Z671⟩,(R (R Z1761 u97 97) u114 114),(R (R Z3099 u122 122) u123 123),Z5480⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5942 u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1070,(R Z7428 u21 21),Z1070,Z1070⟩,Z2025,Z3616⟩,⟨⟨Z298,(R Z6374 u105 105),Z298,Z298⟩,⟨(R u96 Z1247 96),(R (R Z7547 u54 54) u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2352 48),Z4749⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R Z6640 u55 55) u105 105),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1560 96),(R (R (R Z7670 u21 21) u105 105) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2774,Z5186⟩,⟨⟨(R u75 Z767 75),(R (R Z6876 u54 54) u123 123),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1822,(R Z3208 u125 125),Z5686⟩⟩,⟨⟨⟨Z177,Z6042,Z177,Z177⟩,⟨Z1129,(R (R Z7466 u37 37) u123 123),Z1129,Z1129⟩,(R u112 Z2067 112),Z3656⟩,⟨⟨Z334,(R Z6440 u122 122),Z334,Z334⟩,⟨(R (R Z1381 u11 11) u25 25),(R (R Z7570 u21 21) u37 37),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,(R u48 Z2402 48),Z4805⟩,⟨⟨Z565,Z6783,Z565,Z565⟩,⟨(R u32 Z1627 32),(R (R Z7749 u54 54) u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2839 u115 115) u117 117),Z5287⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7005 u55 55),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1865,Z3337,Z5736⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6121 u21 21),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R Z7497 u55 55),Z1181,Z1181⟩,Z2189,Z3823⟩,⟨⟨Z357,(R (R Z6478 u21 21) u55 55),Z357,Z357⟩,⟨(R u96 Z1444 96),(R (R Z7607 u37 37) u54 54),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2462 48),Z4921⟩,⟨⟨(R u9 Z631 9),(R Z6804 u123 123),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1654 96),(R (R Z7818 u54 54) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2958,Z5377⟩,⟨⟨(R Z983 u81 81),(R Z7103 u55 55),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1953,Z3397,Z5781⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5861,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,(R Z7406 u54 54),Z1027,Z1027⟩,Z2006,Z3503⟩,⟨⟨Z282,(R Z6330 u54 54),Z282,Z282⟩,⟨(R u32 Z1218 32),(R Z7532 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2287 112),Z3874⟩,⟨⟨(R u74 Z498 74),(R Z6596 u123 123),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),(R (R Z7656 u21 21) u55 55),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2646,Z5106⟩,⟨⟨(R u74 Z702 74),(R Z6849 u105 105),(R u74 Z702 74),(R u74 Z702 74)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u61 Z3108 61),Z5583⟩⟩,⟨⟨⟨Z141,(R Z5981 u21 21),Z141,Z141⟩,⟨(R (R Z1090 u81 81) u117 117),(R (R Z7432 u21 21) u123 123),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2029,Z3620⟩,⟨⟨Z309,(R Z6392 u122 122),Z309,Z309⟩,⟨Z1307,(R Z7552 u54 54),Z1307,Z1307⟩,(R u48 Z2363 48),Z4758⟩,⟨⟨(R u75 Z546 75),(R Z6664 u122 122),(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1577 32),(R (R Z7675 u21 21) u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2781 u114 114) u117 117),Z5203⟩,⟨⟨Z777,(R Z6952 u105 105),Z777,Z777⟩,Z1844,Z3264,Z5702⟩⟩,⟨⟨⟨Z183,(R Z6054 u21 21),Z183,Z183⟩,⟨Z1139,(R (R Z7479 u54 54) u55 55),Z1139,Z1139⟩,(R u112 Z2074 112),Z3697⟩,⟨⟨Z341,(R Z6456 u21 21),Z341,Z341⟩,⟨(R u89 Z1397 89),(R (R Z7574 u21 21) u55 55),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2429 112),Z4820⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R Z6788 u54 54),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1642 32),(R (R Z7771 u37 37) u54 54),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2864 u54 54) u55 55),Z5305⟩,⟨⟨Z920,(R Z7070 u21 21),Z920,Z920⟩,Z1899,Z3357,Z5742⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6142 u105 105),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R Z7503 u21 21),Z1188,Z1188⟩,(R (R Z2236 u105 105) u123 123),Z3830⟩,⟨⟨Z374,(R (R Z6485 u21 21) u123 123),Z374,Z374⟩,⟨(R u96 Z1451 96),(R (R Z7613 u54 54) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2473 112),Z4934⟩,⟨⟨Z647,(R Z6811 u105 105),Z647,Z647⟩,(R u96 Z1658 96),(R (R Z2971 u50 50) u57 57),Z5404⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z7111 u21 21) u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z1957,Z3436,Z5786⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5868,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1034,(R Z7411 u21 21),Z1034,Z1034⟩,Z2015,Z3515⟩,⟨⟨Z288,(R Z6342 u123 123),Z288,Z288⟩,⟨(R u96 Z1232 96),(R Z7536 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2330,Z3881⟩,⟨⟨(R u74 Z502 74),(R Z6608 u37 37),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1546 96),(R (R Z7661 u21 21) u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2651 u50 50) u51 51),Z5143⟩,⟨⟨(R u74 Z716 74),(R (R Z6859 u37 37) u55 55),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1798,(R u61 Z3115 61),Z5641⟩⟩,⟨⟨⟨Z161,Z5996,Z161,Z161⟩,⟨Z1095,(R Z7453 u37 37),Z1095,Z1095⟩,(R u48 Z2045 48),Z3639⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6414,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),(R (R Z7557 u54 54) u55 55),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2377 112),Z4768⟩,⟨⟨(R u75 Z556 75),(R (R Z6684 u54 54) u123 123),(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1601 96),(R (R (R Z7680 u21 21) u54 54) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2786 u114 114),Z5253⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6967 u55 55),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1848,(R u112 (R u96 Z3300 96) 112),Z5712⟩⟩,⟨⟨⟨Z188,(R Z6074 u105 105),Z188,Z188⟩,⟨Z1145,(R (R Z7484 u55 55) u123 123),Z1145,Z1145⟩,(R u9 Z2090 9),Z3756⟩,⟨⟨Z347,(R (R Z6464 u21 21) u37 37),Z347,Z347⟩,⟨(R u32 Z1414 32),Z7591,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2433 112),Z4875⟩,⟨⟨(R u74 Z605 74),Z6793,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1646 96),(R (R Z7787 u54 54) u55 55),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2870,Z5353⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7087 u37 37),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R Z1920 u97 97) u117 117),Z3378,Z5747⟩⟩,⟨⟨⟨Z244,(R Z6156 u55 55),Z244,Z244⟩,⟨Z1193,(R (R Z7507 u21 21) u54 54),Z1193,Z1193⟩,(R u48 Z2259 48),Z3848⟩,⟨⟨Z380,(R Z6544 u105 105),Z380,Z380⟩,⟨(R u96 Z1458 96),(R Z7643 u21 21),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2477 112),Z5044⟩,⟨⟨Z658,(R Z6820 u21 21),Z658,Z658⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z3021 u51 51) u57 57),Z5413⟩,⟨⟨Z999,(R (R Z7115 u21 21) u122 122),Z999,Z999⟩,Z1967,Z3455,Z5815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z7153 u54 54) u105 105),Z1018,Z1018⟩,Z1973,Z3489⟩,⟨⟨Z267,Z6300,Z267,Z267⟩,⟨Z1199,(R Z7523 u37 37),Z1199,Z1199⟩,(R u112 Z2274 112),Z3859⟩,⟨⟨Z401,(R Z6564 u123 123),Z401,Z401⟩,⟨Z1500,(R (R Z7648 u21 21) u55 55),Z1500,Z1500⟩,(R u112 Z2482 112),Z5062⟩,⟨⟨(R Z667 u73 73),(R (R Z6825 u21 21) u55 55),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1756,Z3075,Z5422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R Z7424 u21 21),Z1039,Z1039⟩,Z2020,Z3572⟩,⟨⟨Z295,Z6366,Z295,Z295⟩,⟨(R u96 Z1242 96),(R (R Z7543 u37 37) u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2345 u125 125),Z4745⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R Z6620 u37 37) u122 122),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R (R Z7667 u21 21) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2677 u114 114) u115 115),Z5183⟩,⟨⟨(R u75 Z761 75),(R Z6870 u55 55),(R u75 Z761 75),(R u75 Z761 75)⟩,(R (R Z1817 u97 97) u115 115),(R Z3184 u54 54),Z5669⟩⟩,⟨⟨⟨Z173,(R Z6012 u54 54),Z173,Z173⟩,⟨Z1126,(R (R Z7463 u37 37) u54 54),Z1126,Z1126⟩,(R u112 Z2061 112),Z3647⟩,⟨⟨Z330,Z6428,Z330,Z330⟩,⟨(R u74 Z1347 74),(R (R Z7564 u122 122) u123 123),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2388 112),Z4796⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6736 u21 21),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1606 96),(R (R Z7741 u37 37) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2835 u115 115) u117 117),Z5272⟩,⟨⟨Z883,(R (R Z6978 u21 21) u55 55),Z883,Z883⟩,Z1858,Z3331,Z5720⟩⟩,⟨⟨⟨Z193,(R Z6096 u123 123),Z193,Z193⟩,⟨Z1177,(R Z7494 u105 105),Z1177,Z1177⟩,(R u74 Z2177 74),Z3794⟩,⟨⟨Z352,(R Z6472 u21 21),Z352,Z352⟩,⟨(R u32 Z1431 32),(R Z7600 u54 54),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2453,Z4905⟩,⟨⟨(R u9 Z625 9),(R Z6799 u105 105),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1651 96),(R (R (R Z7801 u37 37) u105 105) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2890,Z5369⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7093 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1942,Z3392,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5857,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,Z7402,Z1023,Z1023⟩,Z1977,Z3498⟩,⟨⟨Z276,(R Z6318 u37 37),Z276,Z276⟩,⟨(R u32 Z1210 32),(R Z7527 u55 55),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2281 112),Z3863⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6584 u54 54),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1509 89),(R (R Z7653 u21 21) u105 105),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2487 112),Z5078⟩,⟨⟨(R Z692 u10 10),Z6842,(R Z692 u10 10),(R Z692 u10 10)⟩,(R (R Z1762 u97 97) u114 114),(R (R Z3100 u122 122) u123 123),Z5505⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5956,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1071,(R (R Z7429 u21 21) u54 54),Z1071,Z1071⟩,Z2026,Z3617⟩,⟨⟨Z299,Z6380,Z299,Z299⟩,⟨(R u89 Z1281 89),(R (R Z7548 u55 55) u105 105),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2360 48),Z4751⟩,⟨⟨(R u75 Z543 75),(R (R Z6648 u105 105) u123 123),(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1561 96),(R (R (R Z7671 u21 21) u105 105) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2775,Z5189⟩,⟨⟨(R u75 Z768 75),(R (R Z6878 u55 55) u122 122),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1828,Z3211,Z5692⟩⟩,⟨⟨⟨Z179,Z6046,Z179,Z179⟩,⟨Z1130,(R (R Z7469 u54 54) u105 105),Z1130,Z1130⟩,(R u112 Z2070 112),Z3658⟩,⟨⟨Z335,(R Z6444 u123 123),Z335,Z335⟩,⟨(R u89 Z1388 89),(R (R Z7571 u21 21) u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2408 48),Z4807⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z6784,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1628 32),(R (R Z7750 u55 55) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2840,Z5293⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7009 u37 37) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1866,Z3339,Z5738⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6122 u21 21),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1185,(R Z7498 u122 122),Z1185,Z1185⟩,Z2203,Z3827⟩,⟨⟨Z359,(R (R Z6480 u21 21) u55 55),Z359,Z359⟩,⟨(R u96 Z1445 96),(R (R Z7608 u37 37) u55 55),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2465 48),Z4924⟩,⟨⟨Z634,(R Z6806 u21 21),Z634,Z634⟩,⟨(R u96 Z1655 96),(R (R (R Z7823 u54 54) u55 55) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2959,Z5381⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7108 u21 21),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1954,Z3432,Z5782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,(R Z7407 u55 55),Z1029,Z1029⟩,Z2007,Z3505⟩,⟨⟨Z283,(R Z6334 u55 55),Z283,Z283⟩,⟨(R u32 Z1219 32),Z7533,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2295,Z3875⟩,⟨⟨(R u74 Z499 74),(R (R Z6602 u37 37) u105 105),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1532 32),(R (R Z7657 u21 21) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2647,Z5107⟩,⟨⟨(R u74 Z703 74),(R Z6851 u54 54),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u61 Z3109 61),Z5586⟩⟩,⟨⟨⟨Z158,(R Z5982 u21 21),Z158,Z158⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z7445 u37 37),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,(R u48 Z2038 48),Z3632⟩,⟨⟨Z310,(R Z6396 u123 123),Z310,Z310⟩,⟨(R Z1329 u25 25),(R Z7553 u55 55),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2364 48),Z4760⟩,⟨⟨(R u75 Z547 75),(R Z6668 u123 123),(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1578 32),(R (R Z7676 u21 21) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2782 u114 114) u117 117),Z5211⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6957 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1845,(R u48 (R u32 Z3280 32) 48),Z5704⟩⟩,⟨⟨⟨Z185,Z6064,Z185,Z185⟩,⟨Z1140,(R (R Z7480 u54 54) u122 122),Z1140,Z1140⟩,(R u112 Z2076 112),Z3699⟩,⟨⟨Z342,(R Z6457 u21 21),Z342,Z342⟩,⟨(R u89 (R u75 Z1398 75) 89),(R (R Z7575 u21 21) u122 122),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u112 Z2430 112),Z4848⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R Z6789 u55 55),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1643 96),(R (R Z7772 u37 37) u55 55),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2865 u55 55),Z5306⟩,⟨⟨Z921,(R Z7083 u21 21),Z921,Z921⟩,Z1906,Z3359,Z5744⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6144 u105 105),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R (R Z7504 u21 21) u37 37),Z1189,Z1189⟩,(R u48 Z2243 48),Z3831⟩,⟨⟨Z377,(R (R Z6488 u21 21) u123 123),Z377,Z377⟩,⟨(R u96 Z1452 96),(R (R Z7614 u55 55) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2474 112),Z4935⟩,⟨⟨Z648,(R Z6813 u54 54),Z648,Z648⟩,Z1712,Z3009,Z5405⟩,⟨⟨Z989,(R Z7112 u21 21),Z989,Z989⟩,Z1958,Z3437,Z5787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5869,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,(R Z7415 u37 37),Z1035,Z1035⟩,Z2016,Z3528⟩,⟨⟨Z289,(R Z6344 u123 123),Z289,Z289⟩,⟨(R u96 Z1235 96),(R (R Z7539 u37 37) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2336,Z4733⟩,⟨⟨(R u74 Z503 74),(R (R Z6609 u37 37) u54 54),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1547 96),(R (R (R Z7662 u21 21) u37 37) u54 54),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2652 u50 50) u51 51),Z5146⟩,⟨⟨Z721,(R Z6863 u105 105),Z721,Z721⟩,Z1800,(R u61 (R u53 Z3119 53) 61),Z5649⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z5998 u37 37),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z7456 u54 54),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u48 Z2047 48),Z3641⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6416,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1336 74) 89),(R (R Z7558 u54 54) u122 122),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u112 Z2378 112),Z4769⟩,⟨⟨(R u75 Z557 75),(R (R Z6692 u55 55) u122 122),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1602 96),(R (R (R Z7682 u21 21) u55 55) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2821,Z5257⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6972 u21 21),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1850,(R u112 (R u96 Z3306 96) 112),Z5713⟩⟩,⟨⟨⟨Z189,(R Z6076 u105 105),Z189,Z189⟩,⟨Z1147,(R Z7489 u21 21),Z1147,Z1147⟩,(R u9 Z2096 9),Z3759⟩,⟨⟨Z348,(R (R Z6465 u21 21) u105 105),Z348,Z348⟩,⟨(R u32 Z1419 32),(R Z7592 u54 54),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2434 112),Z4877⟩,⟨⟨Z618,(R Z6794 u21 21),Z618,Z618⟩,⟨(R u96 Z1647 96),(R (R Z7797 u37 37) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2878,Z5359⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7088 u105 105),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R Z1922 u97 97) u117 117),Z3384,Z5749⟩⟩,⟨⟨⟨Z247,(R Z6160 u122 122),Z247,Z247⟩,⟨Z1195,(R (R Z7508 u21 21) u55 55),Z1195,Z1195⟩,(R u48 Z2260 48),Z3852⟩,⟨⟨Z386,Z6548,Z386,Z386⟩,⟨Z1463,(R (R Z7644 u21 21) u37 37),Z1463,Z1463⟩,(R u112 Z2478 112),Z5048⟩,⟨⟨Z659,(R (R Z6821 u21 21) u37 37),Z659,Z659⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z3023 u51 51) u57 57),Z5414⟩,⟨⟨Z1005,(R (R Z7116 u21 21) u123 123),Z1005,Z1005⟩,Z1969,Z3456,Z5816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z7398,Z1019,Z1019⟩,Z1974,Z3493⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R Z6301 u21 21),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1200,(R Z7524 u105 105),Z1200,Z1200⟩,(R u112 Z2275 112),Z3860⟩,⟨⟨Z403,(R Z6570 u37 37),Z403,Z403⟩,⟨(R u89 Z1503 89),(R (R Z7649 u21 21) u122 122),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2483 112),Z5065⟩,⟨⟨(R Z669 u73 73),(R (R Z6826 u21 21) u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1759 u97 97) u114 114),Z3077,Z5425⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5930,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1040,(R Z7425 u21 21),Z1040,Z1040⟩,Z2022,Z3613⟩,⟨⟨Z296,Z6368,Z296,Z296⟩,⟨(R u96 Z1244 96),(R (R Z7544 u37 37) u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2346 u105 105) u125 125),Z4746⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6632 u105 105),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1558 96),(R (R (R Z7668 u21 21) u54 54) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2678 u114 114) u115 115),Z5184⟩,⟨⟨(R u75 Z762 75),(R (R Z6874 u54 54) u55 55),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1818,(R (R Z3206 u122 122) u125 125),Z5671⟩⟩,⟨⟨⟨Z174,(R Z6020 u122 122),Z174,Z174⟩,⟨Z1127,(R (R Z7464 u37 37) u55 55),Z1127,Z1127⟩,(R u112 Z2064 112),Z3649⟩,⟨⟨Z332,(R Z6432 u54 54),Z332,Z332⟩,⟨(R u74 Z1350 74),(R Z7568 u21 21),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2389 112),Z4799⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z6780,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1607 96),(R (R Z7743 u37 37) u54 54),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2836 u115 115) u117 117),Z5277⟩,⟨⟨Z894,(R (R Z6979 u21 21) u122 122),Z894,Z894⟩,Z1859,Z3333,Z5724⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6110,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z7495,Z1178,Z1178⟩,(R u74 Z2180 74),Z3799⟩,⟨⟨Z354,(R (R Z6476 u21 21) u54 54),Z354,Z354⟩,⟨(R u32 Z1432 32),(R Z7601 u55 55),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2456 48),Z4915⟩,⟨⟨Z628,Z6800,Z628,Z628⟩,⟨(R u96 Z1652 96),(R (R Z7806 u37 37) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2891,Z5370⟩,⟨⟨Z967,(R Z7095 u21 21),Z967,Z967⟩,(R Z1950 u54 54),Z3394,Z5779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R Z7403 u37 37),Z1024,Z1024⟩,Z1995,Z3500⟩,⟨⟨Z277,(R Z6322 u105 105),Z277,Z277⟩,⟨(R u32 Z1215 32),(R Z7529 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2285 112),Z3866⟩,⟨⟨(R u74 Z496 74),(R Z6588 u55 55),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1516 u125 125),(R Z7654 u21 21),(R Z1516 u125 125),(R Z1516 u125 125)⟩,Z2628,Z5092⟩,⟨⟨(R Z694 u10 10),(R Z6843 u54 54),(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R Z1763 u97 97) u114 114),(R (R Z3101 u122 122) u123 123),Z5508⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5970,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1076,(R (R Z7430 u21 21) u55 55),Z1076,Z1076⟩,Z2027,Z3618⟩,⟨⟨Z300,(R Z6384 u54 54),Z300,Z300⟩,⟨(R u121 (R u89 Z1293 89) 121),(R (R Z7549 u105 105) u122 122),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,(R u48 Z2361 48),Z4752⟩,⟨⟨(R u75 Z544 75),(R Z6656 u54 54),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1573 32),(R (R Z7673 u21 21) u54 54),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2776,Z5192⟩,⟨⟨(R u75 Z769 75),(R Z6934 u21 21),(R u75 Z769 75),(R u75 Z769 75)⟩,Z1834,(R (R Z3260 u123 123) u125 125),Z5697⟩⟩,⟨⟨⟨Z180,Z6048,Z180,Z180⟩,⟨Z1131,(R Z7474 u54 54),Z1131,Z1131⟩,(R u112 Z2071 112),Z3660⟩,⟨⟨Z336,(R Z6453 u21 21),Z336,Z336⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z7572 u21 21),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u48 Z2410 48),Z4812⟩,⟨⟨(R Z590 u11 11),(R Z6785 u37 37),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1629 32),(R (R Z7759 u54 54) u55 55),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2861 u54 54) u55 55),Z5303⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7011 u37 37) u54 54),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1869,Z3351,Z5740⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6132,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1186,(R Z7499 u123 123),Z1186,Z1186⟩,(R u75 Z2224 75),Z3828⟩,⟨⟨Z360,(R (R Z6481 u21 21) u122 122),Z360,Z360⟩,⟨(R u96 Z1446 96),(R (R Z7609 u37 37) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2471 48),Z4930⟩,⟨⟨(R u9 Z637 9),Z6808,(R u9 Z637 9),(R u9 Z637 9)⟩,(R u96 Z1656 96),Z2962,Z5389⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7109 u21 21),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,Z1955,Z3433,Z5784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R Z7408 u122 122),Z1030,Z1030⟩,Z2009,Z3506⟩,⟨⟨Z285,(R Z6336 u55 55),Z285,Z285⟩,⟨(R u32 Z1221 32),(R Z7534 u54 54),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u61 Z2311 61),Z3876⟩,⟨⟨(R u74 Z500 74),(R (R Z6604 u37 37) u105 105),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1533 32),(R (R Z7658 u21 21) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2648,Z5109⟩,⟨⟨(R u74 Z714 74),(R (R Z6856 u37 37) u105 105),(R u74 Z714 74),(R u74 Z714 74)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u61 (R u53 Z3113 53) 61),Z5597⟩⟩,⟨⟨⟨Z159,Z5992,Z159,Z159⟩,⟨(R (R Z1093 u81 81) u117 117),(R Z7448 u54 54),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,(R u48 Z2039 48),Z3633⟩,⟨⟨Z320,(R Z6401 u21 21),Z320,Z320⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z7554 u122 122),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u112 Z2375 112),Z4762⟩,⟨⟨(R u75 Z548 75),(R (R Z6676 u54 54) u55 55),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1599 96),(R (R (R Z7678 u21 21) u54 54) u55 55),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2783 u114 114) u117 117),Z5217⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6959 u21 21),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1846,(R u48 (R u32 Z3283 32) 48),Z5706⟩⟩,⟨⟨⟨Z186,Z6066,Z186,Z186⟩,⟨Z1142,(R (R Z7481 u54 54) u123 123),Z1142,Z1142⟩,Z2084,Z3703⟩,⟨⟨Z345,(R Z6460 u21 21),Z345,Z345⟩,⟨(R u89 (R u75 Z1400 75) 89),(R (R Z7576 u21 21) u123 123),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u112 Z2431 112),Z4868⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R Z6790 u122 122),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1644 96),(R (R Z7777 u54 54) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2866 u54 54),Z5309⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7085,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1912,Z3372,Z5745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6148,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,(R (R Z7505 u21 21) u105 105),Z1190,Z1190⟩,(R u48 Z2248 48),Z3832⟩,⟨⟨Z378,Z6536,Z378,Z378⟩,⟨(R u96 Z1456 96),(R Z7619 u55 55),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2475 112),Z5001⟩,⟨⟨Z652,(R Z6814 u55 55),Z652,Z652⟩,Z1723,Z3018,Z5408⟩,⟨⟨Z992,(R (R Z7113 u21 21) u54 54),Z992,Z992⟩,Z1960,Z3452,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5870,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z7417,Z1036,Z1036⟩,Z2017,Z3564⟩,⟨⟨Z292,Z6352,Z292,Z292⟩,⟨(R u96 Z1236 96),(R Z7540 u37 37),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2342 u105 105) u125 125),Z4734⟩,⟨⟨(R u74 Z504 74),(R (R Z6612 u37 37) u54 54),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),(R (R (R Z7663 u21 21) u37 37) u55 55),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2673,Z5147⟩,⟨⟨Z724,(R (R Z6864 u54 54) u105 105),Z724,Z724⟩,(R (R Z1812 u97 97) u115 115),(R u61 (R u53 Z3120 53) 61),Z5652⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6002 u105 105),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1122,(R Z7457 u55 55),Z1122,Z1122⟩,(R u48 Z2048 48),Z3642⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6418 u37 37),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),(R (R Z7559 u54 54) u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2385 112),Z4775⟩,⟨⟨(R u75 Z558 75),(R (R Z6696 u55 55) u123 123),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1603 96),(R (R (R Z7683 u21 21) u55 55) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2822,Z5263⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6973 u21 21),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1852,(R u112 (R u96 Z3309 96) 112),Z5714⟩⟩,⟨⟨⟨Z190,Z6080,Z190,Z190⟩,⟨Z1148,Z7491,Z1148,Z1148⟩,(R (R Z2104 u33 33) u57 57),Z3763⟩,⟨⟨Z349,(R (R Z6466 u21 21) u105 105),Z349,Z349⟩,⟨(R u32 Z1420 32),(R Z7593 u55 55),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2435 112),Z4900⟩,⟨⟨(R u9 Z619 9),Z6796,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1648 96),(R (R (R Z7798 u37 37) u54 54) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2879,Z5360⟩,⟨⟨Z936,(R Z7090 u54 54),Z936,Z936⟩,(R (R Z1923 u97 97) u117 117),Z3385,Z5750⟩⟩,⟨⟨⟨Z261,(R Z6164 u123 123),Z261,Z261⟩,⟨Z1196,(R (R Z7509 u21 21) u122 122),Z1196,Z1196⟩,(R u48 Z2261 48),Z3854⟩,⟨⟨Z391,(R Z6552 u54 54),Z391,Z391⟩,⟨(R u61 Z1482 61),(R (R Z7645 u21 21) u105 105),(R u61 Z1482 61),(R u61 Z1482 61)⟩,(R u112 Z2479 112),Z5053⟩,⟨⟨Z660,(R (R Z6822 u21 21) u105 105),Z660,Z660⟩,Z1749,Z3052,Z5415⟩,⟨⟨Z1015,(R Z7141 u55 55),Z1015,Z1015⟩,Z1970,Z3460,Z5834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5855,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1021,(R Z7399 u21 21),Z1021,Z1021⟩,Z1975,Z3495⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R Z6302 u21 21),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z7525,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2279 112),Z3861⟩,⟨⟨Z404,(R Z6576 u105 105),Z404,Z404⟩,⟨(R u89 Z1504 89),(R (R Z7650 u21 21) u123 123),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2484 112),Z5068⟩,⟨⟨(R Z670 u73 73),(R (R Z6827 u21 21) u123 123),(R Z670 u73 73),(R Z670 u73 73)⟩,(R Z1760 u97 97),Z3078,Z5453⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5934 u54 54),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,(R (R Z7426 u21 21) u37 37),Z1041,Z1041⟩,Z2023,Z3615⟩,⟨⟨Z297,(R Z6370 u37 37),Z297,Z297⟩,⟨(R u96 Z1245 96),(R Z7546 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2347 u105 105) u125 125),Z4748⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R (R Z6636 u54 54) u105 105),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1559 96),(R (R (R Z7669 u21 21) u55 55) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2680 u114 114),Z5185⟩,⟨⟨(R u75 Z763 75),(R (R Z6875 u54 54) u122 122),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1821,(R (R Z3207 u122 122) u125 125),Z5679⟩⟩,⟨⟨⟨Z176,(R Z6024 u123 123),Z176,Z176⟩,⟨Z1128,(R (R Z7465 u37 37) u122 122),Z1128,Z1128⟩,(R u112 Z2065 112),Z3651⟩,⟨⟨Z333,(R Z6436 u55 55),Z333,Z333⟩,⟨Z1360,(R Z7569 u21 21),Z1360,Z1360⟩,(R u112 Z2390 112),Z4803⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R Z6781 u21 21),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1608 96),(R (R Z7744 u37 37) u55 55),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2838 u115 115),Z5280⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6980 u21 21) u123 123),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,Z1860,Z3335,Z5735⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6120,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,(R Z7496 u54 54),Z1180,Z1180⟩,(R (R Z2183 u105 105) u122 122),Z3800⟩,⟨⟨Z356,(R (R Z6477 u21 21) u55 55),Z356,Z356⟩,⟨(R u96 Z1440 96),(R (R Z7605 u37 37) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2457 48),Z4916⟩,⟨⟨(R u9 Z630 9),(R Z6802 u55 55),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1653 96),(R (R (R Z7808 u37 37) u54 54) u55 55),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2892,Z5376⟩,⟨⟨Z968,Z7101,Z968,Z968⟩,Z1951,Z3395,Z5780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z7404 u105 105),Z1025,Z1025⟩,Z2004,Z3501⟩,⟨⟨Z281,Z6328,Z281,Z281⟩,⟨(R u32 Z1216 32),(R Z7531 u37 37),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2286 112),Z3868⟩,⟨⟨(R u74 Z497 74),(R Z6592 u122 122),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),(R (R Z7655 u21 21) u54 54),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2645,Z5101⟩,⟨⟨(R Z697 u10 10),(R Z6844 u55 55),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1765,(R u61 (R u53 Z3107 53) 61),Z5531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5980,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1089 u81 81),(R (R Z7431 u21 21) u122 122),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2028,Z3619⟩,⟨⟨Z308,(R Z6388 u55 55),Z308,Z308⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7550 u105 105) u123 123),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2362 48),Z4754⟩,⟨⟨(R u75 Z545 75),(R Z6660 u55 55),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1575 32),(R (R Z7674 u21 21) u55 55),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2780,Z5198⟩,⟨⟨Z774,Z6950,Z774,Z774⟩,Z1843,(R Z3261 u125 125),Z5701⟩⟩,⟨⟨⟨Z181,Z6052,Z181,Z181⟩,⟨Z1134,(R Z7477 u123 123),Z1134,Z1134⟩,(R u112 Z2073 112),Z3672⟩,⟨⟨Z340,(R Z6454 u21 21),Z340,Z340⟩,⟨(R u75 Z1394 75),(R (R Z7573 u21 21) u54 54),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2428 112),Z4817⟩,⟨⟨(R Z591 u10 10),Z6787,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1636 32),(R (R Z7769 u37 37) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2862 u54 54) u55 55),Z5304⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7017 u54 54) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1870,Z3352,Z5741⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6136,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R Z7502 u21 21),Z1187,Z1187⟩,(R u75 Z2233 75),Z3829⟩,⟨⟨Z372,(R (R Z6484 u21 21) u122 122),Z372,Z372⟩,⟨(R u96 Z1450 96),(R (R Z7610 u37 37) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2472 112),Z4932⟩,⟨⟨Z646,(R Z6810 u37 37),Z646,Z646⟩,(R u96 Z1657 96),(R (R Z2968 u50 50) u57 57),Z5400⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z7110 u21 21) u37 37),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,Z1956,Z3434,Z5785⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5865,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1031,(R Z7409 u123 123),Z1031,Z1031⟩,Z2014,Z3512⟩,⟨⟨Z286,(R Z6340 u122 122),Z286,Z286⟩,⟨(R u96 Z1229 96),(R Z7535 u55 55),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u61 Z2314 61),Z3878⟩,⟨⟨(R u74 Z501 74),(R Z6606 u37 37),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1535 32),(R (R (R Z7660 u21 21) u37 37) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2650 u50 50) u51 51),Z5137⟩,⟨⟨(R u74 Z715 74),(R (R Z6858 u37 37) u54 54),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1796,(R u61 (R u53 Z3114 53) 61),Z5624⟩⟩,⟨⟨⟨Z160,Z5994,Z160,Z160⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z7449 u55 55),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R u48 Z2044 48),Z3635⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z6412,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),(R Z7555 u123 123),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2376 112),Z4767⟩,⟨⟨(R u75 Z555 75),(R (R Z6680 u54 54) u122 122),(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1600 96),(R (R (R Z7679 u21 21) u54 54) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2785 u114 114) u117 117),Z5230⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6965,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1847,(R u48 (R u32 Z3284 32) 48),Z5707⟩⟩,⟨⟨⟨Z187,Z6068,Z187,Z187⟩,⟨Z1143,(R (R Z7483 u55 55) u122 122),Z1143,Z1143⟩,(R u9 Z2087 9),Z3704⟩,⟨⟨Z346,(R (R Z6461 u21 21) u37 37),Z346,Z346⟩,⟨(R u75 Z1403 75),(R Z7589 u37 37),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2432 112),Z4870⟩,⟨⟨(R u75 Z599 75),(R Z6791 u123 123),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1645 96),(R (R Z7778 u55 55) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2867,Z5312⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7086,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z1918 u97 97) u117 117),Z3375,Z5746⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6152 u54 54),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,(R Z7506 u21 21),Z1192,Z1192⟩,(R u48 Z2254 48),Z3847⟩,⟨⟨Z379,(R Z6540 u37 37),Z379,Z379⟩,⟨(R u96 Z1457 96),(R (R Z7623 u54 54) u55 55),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2476 112),Z5036⟩,⟨⟨Z653,(R Z6819 u21 21),Z653,Z653⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z3020 u51 51) u57 57),Z5409⟩,⟨⟨Z993,(R (R Z7114 u21 21) u55 55),Z993,Z993⟩,Z1962,Z3454,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5871,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1037,(R Z7418 u54 54),Z1037,Z1037⟩,Z2018,Z3566⟩,⟨⟨Z293,(R Z6353 u21 21),Z293,Z293⟩,⟨(R u96 Z1238 96),(R (R Z7541 u37 37) u54 54),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2343 u105 105),Z4740⟩,⟨⟨(R u74 Z505 74),(R (R Z6613 u37 37) u55 55),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1549 96),(R (R (R Z7664 u21 21) u37 37) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2675 u114 114) u115 115),Z5160⟩,⟨⟨Z748,(R (R Z6865 u55 55) u105 105),Z748,Z748⟩,(R (R Z1814 u97 97) u115 115),(R u61 Z3121 61),Z5662⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6004 u105 105),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1124,(R (R Z7461 u37 37) u105 105),Z1124,Z1124⟩,(R u48 Z2050 48),Z3644⟩,⟨⟨Z328,(R Z6422 u105 105),Z328,Z328⟩,⟨(R u89 (R u74 Z1339 74) 89),(R (R Z7561 u55 55) u122 122),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,(R u112 Z2386 112),Z4778⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R (R Z6704 u122 122) u123 123),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1604 96),(R (R (R Z7685 u21 21) u122 122) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2823,Z5266⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6975 u21 21) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1854,(R u112 (R u96 Z3310 96) 112),Z5715⟩⟩,⟨⟨⟨Z191,(R Z6084 u54 54),Z191,Z191⟩,⟨Z1154,Z7492,Z1154,Z1154⟩,Z2136,Z3764⟩,⟨⟨Z350,(R (R Z6467 u21 21) u105 105),Z350,Z350⟩,⟨(R u32 Z1426 32),(R Z7597 u37 37),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2436 112),Z4903⟩,⟨⟨Z621,Z6797,Z621,Z621⟩,⟨(R u96 Z1649 96),(R (R (R Z7799 u37 37) u55 55) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2887,Z5362⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7091 u55 55),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1924,Z3388,Z5752⟩⟩,⟨⟨⟨Z262,Z6294,Z262,Z262⟩,⟨Z1197,(R (R Z7510 u21 21) u123 123),Z1197,Z1197⟩,(R u112 Z2269 112),Z3855⟩,⟨⟨Z392,(R Z6556 u55 55),Z392,Z392⟩,⟨(R u89 Z1497 89),(R Z7646 u21 21),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2480 112),Z5056⟩,⟨⟨(R Z665 u73 73),(R Z6823 u21 21),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1751,Z3054,Z5416⟩,⟨⟨Z1016,(R (R Z7145 u37 37) u105 105),Z1016,Z1016⟩,Z1971,Z3462,Z5837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20888 ok20888)
