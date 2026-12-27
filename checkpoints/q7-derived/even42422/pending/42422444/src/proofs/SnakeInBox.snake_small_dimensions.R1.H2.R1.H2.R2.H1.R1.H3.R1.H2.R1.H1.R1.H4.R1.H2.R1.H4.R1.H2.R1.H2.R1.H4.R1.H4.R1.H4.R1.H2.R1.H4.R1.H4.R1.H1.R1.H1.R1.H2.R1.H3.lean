import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24110 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6420178589958019465240) (lf 90117) (lf 90117)) (node (lf 131404458746023) (lf 7822239238048180518958) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106587207) (lf 135249057988616) (lf 48934106587207) (lf 48934106587207)) (lf 140204713140467)) (node (node (lf 112161729937549) (lf 9371846792941266337816) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825541145) (lf 9371900852629469298742) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 135249460641806) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 10330573028833030774792) (lf 7822347314543632957468) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 1125988426656464904) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 111061680865316) (lf 1990891) (lf 1990891)) (lf 3260743)) (node (node (lf 99517413531813) (lf 9298140884738121613342) (lf 99517413531813) (lf 99517413531813)) (node (lf 990906280989769868) (lf 1071947981584711718) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974481) (lf 9076897073632771997770) (lf 1974481) (lf 1974481)) (lf 3342715))) (node (node (node (lf 1630375) (lf 6641584554839210524696) (lf 1630375) (lf 1630375)) (node (lf 7583703081) (lf 8043681231726390607918) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 738667307118837772) (lf 135804116066455) (lf 135804116066455)) (lf 14020102025499227422780)) (node (node (lf 26939175854093) (lf 6198817663272125448220) (lf 26939175854093) (lf 26939175854093)) (node (lf 3959840795) (lf 8855419042361449857082) (lf 3959840795) (lf 3959840795)) (node (lf 14832738461) (lf 90170020102166) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 85232590957988797898440714) (lf 6346436652957855711262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2105535) (lf 1157516373229092878) (lf 2105535) (lf 2105535)) (node (lf 16711999657) (lf 134151559610406) (lf 16711999657) (lf 16711999657)) (lf 3277139)) (node (node (lf 12282355879) (lf 7379517376979811090472) (lf 12282355879) (lf 12282355879)) (node (lf 122609439695047) (lf 17248632906) (lf 122609439695047) (lf 122609439695047)) (lf 68727329169461) (lf 7895891089861657165840))) (node (node (node (lf 92919001391241) (lf 6862972505321892069400) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412517) (lf 9371927869829187059758) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 7453376395475658784780) (lf 14564384969) (lf 14564384969)) (lf 9445881518900173848766)) (node (node (lf 5570453523) (lf 7822176177757792567324) (lf 5570453523) (lf 5570453523)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 14967070879) (lf 9224281846451064619030) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 52228882915351) (lf 7527046288075924013086) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393167559) (lf 1157516373765963798) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1071965570347876402) (lf 16846250187) (lf 16846250187)) (lf 3440993)) (node (node (lf 12416524453) (lf 8855337967672552390696) (lf 12416524453) (lf 12416524453)) (node (lf 5436416017) (lf 1157559257941311558) (lf 5436416017) (lf 5436416017)) (lf 69826975031351) (lf 7600815242275805528080))) (node (node (node (lf 15944059559941) (lf 7527091320773662916632) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407757334) (lf 7379535399074901999670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 90169483231246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293443)) (node (node (lf 47830836371475) (lf 7822239228152575868956) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341883) (lf 9372081014206750490710) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 108856349179930) (lf 1827037) (lf 1827037)) (lf 3309875)) (node (node (lf 270353) (lf 9297996769550045495326) (lf 270353) (lf 270353)) (node (lf 1486237360290619402) (lf 141301337702426) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826438094895) (lf 137452510462026) (lf 69826438094895) (lf 69826438094895)) (lf 3539313)) (node (node (lf 11879686285) (lf 9298122875837170237480) (lf 11879686285) (lf 11879686285)) (node (lf 119861130461395) (lf 7305541231908302716936) (lf 119861130461395) (lf 119861130461395)) (lf 2039929) (lf 8855391997673941401616)))) (node (node (node (node (lf 872488965) (lf 7379409281792660979736) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410598) (lf 9297978763947629002798) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 65426781003847) (lf 8781541966586139164680) (lf 65426781003847) (lf 65426781003847)) (lf 140204578660539)) (node (node (lf 25840603766799) (lf 8043708241229526974488) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 9002902898769591320590) (lf 8389369941) (lf 8389369941)) (lf 3227927)) (node (node (lf 32437673631771) (lf 8043735265026314502172) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 88520081489932) (lf 516129) (lf 516129)) (node (lf 2023655) (lf 137449960325156) (lf 2023655) (lf 2023655)) (lf 3539273)) (node (node (lf 12080971941) (lf 9372062969021915398174) (lf 12080971941) (lf 12080971941)) (node (lf 61028197556295) (lf 1157562554328760358) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846348531) (lf 9224480056511715786868) (lf 16846348531) (lf 16846348531)) (lf 3441021))) (node (node (node (lf 22541129293829) (lf 7527028270378879615000) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686383) (lf 9371846805035894243374) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 90169349013516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 44533509398537) (lf 7379409283991684235292) (lf 44533509398537) (lf 44533509398537)) (node (lf 12752224443) (lf 9372026955618059157562) (lf 12752224443) (lf 12752224443)) (node (lf 6376087631) (lf 9224110709665224228886) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 51129237069837) (lf 6862945487022662680606) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 9530515470) (lf 1515697) (lf 1515697)) (node (lf 16174882985) (lf 8781541983078813581350) (lf 16174882985) (lf 16174882985)) (lf 3391829)) (node (node (lf 22542605918217) (lf 8855256902879259574312) (lf 22542605918217) (lf 22542605918217)) (node (lf 131406606491847) (lf 16375881844) (lf 131406606491847) (lf 131406606491847)) (lf 139104933028053) (lf 7822122127965194256400))) (node (node (node (lf 1006739467) (lf 7822203197156533583896) (lf 1006739467) (lf 1006739467)) (node (lf 12416622757) (lf 9372062977818008420398) (lf 12416622757) (lf 12416622757)) (node (lf 14564368537) (lf 9224281840953506480140) (lf 14564368537) (lf 14564368537)) (lf 1056889)) (node (node (lf 14295670941) (lf 6862963500321660567580) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 9298239990318203011150) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 11006148634) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 86441664369572614550798358) (lf 7379481342685233922078) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 1157536164975558678) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16980517037) (lf 1107996566926999602) (lf 16980517037) (lf 16980517037)) (lf 3539297)) (node (node (lf 3154485259) (lf 7896134297435675148328) (lf 3154485259) (lf 3154485259)) (node (lf 14027448465) (lf 1071967772794011722) (lf 14027448465) (lf 14027448465)) (lf 1684415537855774774) (lf 8855220860888101011472))) (node (node (node (lf 42334217707533) (lf 8043600154838469885976) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 9297996782744185028662) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066955) (lf 91268994875406) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 10256777044238889312274) (lf 7527109337371195686940) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 15972810778) (lf 1826977) (lf 1826977)) (lf 3359031)) (node (node (lf 1319057) (lf 7822320294045380313118) (lf 1319057) (lf 1319057)) (node (lf 128656686547147) (lf 137449758998554) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407143362735) (lf 137453047332946) (lf 131407143362735) (lf 131407143362735)) (lf 3309943)) (node (node (lf 12684992653) (lf 9372080988917983051816) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (lf 16712130805) (lf 9298239956233342550032)))) (node (node (node (node (lf 1237129) (lf 7895918115857467949080) (lf 1237129) (lf 1237129)) (node (lf 1071961176664227982) (lf 8855274920576303972398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 5534662810227242549260) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034555501134010)) (node (node (lf 43433863667727) (lf 7896161310237346398232) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 7896107285733515526202) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 9224281842053018107918) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 50029859659795) (lf 8855419025868775440412) (lf 50029859659795) (lf 50029859659795)) (node (lf 1056825) (lf 891801246301208588) (lf 1056825) (lf 1056825)) (node (lf 16040911047) (lf 9224317882944665042980) (lf 16040911047) (lf 16040911047)) (lf 3293515)) (node (node (lf 1324087980348211239) (lf 7822203205952626606120) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 141301337702450) (lf 61028197523471) (lf 61028197523471)) (lf 2007157) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 8043537104443686584344) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686377) (lf 9371873826633658515502) (lf 16174686377) (lf 16174686377)) (node (lf 8120901719) (lf 9395650572) (lf 8120901719) (lf 8120901719)) (lf 115457138711704186097745982)) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16778756283) (lf 9150548940839411433544) (lf 16778756283) (lf 16778756283)) (node (lf 8523604055) (lf 10066739222) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 10478164998020239958042) (lf 7822176178857304195102) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105521) (lf 909815644944941070) (lf 2105521) (lf 2105521)) (node (lf 131956832010408) (lf 13288128562) (lf 131956832010408) (lf 131956832010408)) (lf 3539285)) (node (node (lf 101716168335525) (lf 7379535391378320605224) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 17248993398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135043461982863540) (lf 9297861653864642740240))) (node (node (node (lf 1812062219) (lf 9297942723055982067736) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 82472901722126) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 14228553884) (lf 7600842270470639566876) (lf 14228553884) (lf 14228553884)) (node (lf 12685058221) (lf 8855401042256591503444) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 1125990074983677978) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 999887088878010510) (lf 7379517371482252951582) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12101460473106039095304) (lf 1157562553255018518) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 138554573144236) (lf 130855172161606) (lf 138554573144236) (lf 138554573144236)) (lf 3309935)) (node (node (lf 163830319906826) (lf 9371873823335123632168) (lf 163830319906826) (lf 163830319906826)) (node (lf 16174948497) (lf 1157555960211685458) (lf 16174948497) (lf 16174948497)) (lf 140204310421687) (lf 9371765723749927010320))) (node (node (node (lf 42334217805837) (lf 7379535382582227583000) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220062870) (lf 9371846809433940754486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675210) (lf 909805195020877838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 118208171548823) (lf 9297996768450533867548) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 1157502079175065608) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 1126008766681628698) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 3020234789) (lf 9298059819944828796958) (lf 3020234789) (lf 3020234789)) (node (lf 12249052440094493458444) (lf 141298384650278) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8855513644349823500462) (lf 135256305746036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251)) (node (node (lf 26941189316623) (lf 9298140892434703007788) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262711230546) (lf 91268592222216) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2056315) (lf 5829873772398985314328)))) (node (node (node (node (lf 1368207) (lf 9297870665461944008728) (lf 1368207) (lf 1368207)) (node (lf 7583703087) (lf 7527172397661583638574) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631447) (lf 6124994649384040972300) (lf 122609976631447) (lf 122609976631447)) (lf 2072701)) (node (node (lf 13892722831) (lf 9298239960631389061144) (lf 13892722831) (lf 13892722831)) (node (lf 16711622809) (lf 8043708259921224646714) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 82466727739414) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 50031738707987) (lf 9298239962830412316700) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564861) (lf 1125988426924900364) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 100617059377319) (lf 6715425583125804515368) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 141304022384690) (lf 114912858300615) (lf 114912858300615)) (lf 8121131093) (lf 3473791))) (node (node (node (lf 13490069641) (lf 9371702677753190219800) (lf 13490069641) (lf 13490069641)) (node (lf 1378131176279400466) (lf 9298122879135705120814) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8120901705) (lf 130851279847436) (lf 8120901705) (lf 8120901705)) (lf 140204578693311)) (node (node (lf 3422740499) (lf 9371657643955939688476) (lf 3422740499) (lf 3422740499)) (node (lf 4094124077) (lf 9372081006510169096264) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 130851950936086) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 14832345229) (lf 9150341752166807830558) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 1157559254183215118) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056427) (lf 16375513138) (lf 2056427) (lf 2056427)) (lf 3539291)) (node (node (lf 12416524455) (lf 7600959370658021179432) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 909835987185123398) (lf 7583965263) (lf 7583965263)) (lf 2023543) (lf 7822131135164449013776))) (node (node (node (lf 5033385995) (lf 7600869289869380583448) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258007) (lf 9371864822732938641460) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 9529671694) (lf 67626072694859) (lf 67626072694859)) (lf 3227907)) (node (node (lf 30238650343447) (lf 9297942725255005323292) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 9372081013107238862932) (lf 16980091037) (lf 16980091037)) (node (lf 1056861) (lf 945847186716147738) (lf 1056861) (lf 1056861)) (lf 3162419)) (node (node (lf 1318945) (lf 7527109338470707314718) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 2105370) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1957999) (lf 115462277578826) (lf 1957999) (lf 1957999)) (lf 3441009)) (node (node (lf 4094009381) (lf 9371900844932887904296) (lf 4094009381) (lf 4094009381)) (node (lf 1522266157712302098) (lf 1157560360539963508) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 9372063017957968232630) (lf 8855337954478412857360))) (node (node (node (lf 112711552868493) (lf 7600959361861928157208) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 9371873831031705026614) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820241098) (lf 111060204470286) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244303)) (node (node (lf 14429905047) (lf 9298059818845317169180) (lf 14429905047) (lf 14429905047)) (node (lf 12819292319) (lf 1071945231127920648) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 11006263332) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 3557138469) (lf 8855392005370522796062) (lf 3557138469) (lf 3557138469)) (node (lf 114912724082829) (lf 1157533967026012198) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 9002956972751445442630) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 7449468943) (lf 9371756733043346669614) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 111059801817096) (lf 14832804051) (lf 14832804051)) (lf 69827243499579) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 155653) (lf 6641539518842936737816) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 137448081276936) (lf 48934106587159) (lf 48934106587159)) (lf 139105067229403)) (node (node (lf 112161730035853) (lf 7600977376260437671960) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 137448483930126) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 10268893321) (lf 7896134290838605381660) (lf 10268893321) (lf 10268893321)) (node (lf 9371806279240076607646) (lf 725157614727577612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16242262246) (lf 115459727441956) (lf 16242262246) (lf 16242262246)) (lf 3293511)) (node (node (lf 98967590600869) (lf 9371927861033094037534) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 1157555957258895398) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9003083080138081812562) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 891803995751956616) (lf 6715371531134182948888) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 7583703057) (lf 8855337970971087274030) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 9395453964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020102025498824769596)) (node (node (lf 44531361898509) (lf 6346391615862070296604) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254873651) (lf 9150566947541339553850) (lf 8254873651) (lf 8254873651)) (node (lf 16980353181) (lf 7453223278585886048278) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 85232590957989897410068490) (lf 6420223629252828135454) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548473) (lf 141296774037518) (lf 1548473) (lf 1548473)) (node (lf 15503794345) (lf 135251071254566) (lf 15503794345) (lf 15503794345)) (lf 3293523)) (node (node (lf 1035927981531660455) (lf 7600878305864728363048) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532717255) (lf 14094180434) (lf 131405532717255) (lf 131405532717255)) (lf 7852433461) (lf 5829873768000938803216))) (node (node (node (lf 110511187435657) (lf 7379481339386699038744) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363464596172608782372) (lf 9150666020136072118318) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564384921) (lf 8781541968785162420236) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 12147990681) (lf 8043537106642709839900) (lf 12147990681) (lf 12147990681)) (node (lf 8389107765) (lf 9372062994310682837068) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 9076743922658138800150) (lf 14967038159) (lf 14967038159)) (lf 3457321)) (node (node (lf 52231030431771) (lf 8043555122140730982430) (lf 52231030431771) (lf 52231030431771)) (node (lf 13893181639) (lf 141297310908438) (lf 13893181639) (lf 13893181639)) (node (lf 16175161517) (lf 1098987168514752562) (lf 16175161517) (lf 16175161517)) (lf 3473761)) (node (node (lf 11342749833) (lf 9150485872852442087464) (lf 11342749833) (lf 11342749833)) (node (lf 7583965201) (lf 1157560357452955718) (lf 7583965201) (lf 7583965201)) (lf 1684415537923154006) (lf 8855193839290336739344))) (node (node (node (lf 42332338626565) (lf 7600878297068635340824) (lf 42332338626565) (lf 42332338626565)) (node (lf 135802505322663) (lf 7600896327959819272246) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 8781388847497343172622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 47832447049751) (lf 8855256896282189807644) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 9372026973210245202010) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 13288128538) (lf 1827033) (lf 1827033)) (lf 3326259)) (node (node (lf 1319071) (lf 9371783745845017919518) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 141303216979994) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648379043718479918) (lf 130855977467986) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211639)) (node (node (lf 103915460010125) (lf 9371909852132142661672) (lf 103915460010125) (lf 103915460010125)) (node (lf 133055269994707) (lf 78074452492296) (lf 133055269994707) (lf 133055269994707)) (lf 113643749955258445950812216) (lf 9298113855443775946768)))) (node (node (node (node (lf 2483101701) (lf 7526983234382605828120) (lf 2483101701) (lf 2483101701)) (node (lf 1071953480082833550) (lf 7600896323561772761134) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 47834326425623) (lf 8781559980984648679432) (lf 47834326425623) (lf 47834326425623)) (lf 138005018534075)) (node (node (lf 43432789811215) (lf 9150512885654113337368) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 9298276005921082507318) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 9076689875064563744782) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 50029859676187) (lf 8855392004271011168284) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 747686058225090572) (lf 499761) (lf 499761)) (node (lf 1892551) (lf 7748542328248197529636) (lf 1892551) (lf 1892551)) (lf 3195211)) (node (node (lf 12081004709) (lf 9372080983420424912926) (lf 12081004709) (lf 12081004709)) (node (lf 43435743043599) (lf 1318962) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275) (lf 3473789))) (node (node (node (lf 40133315338245) (lf 7600815246673852039192) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686313) (lf 9371864819434403758126) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 9224110704167666089996) (lf 1777753) (lf 1777753)) (lf 69827243729007)) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 9298086864632337252424) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604059) (lf 91269531746326) (lf 8523604059) (lf 8523604059)) (lf 3359007)) (node (node (lf 51131384569883) (lf 7379454321087469649950) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515681) (lf 17248141326) (lf 1515681) (lf 1515681)) (node (lf 16711753897) (lf 7748542329347709157414) (lf 16711753897) (lf 16711753897)) (lf 3424597)) (node (node (lf 10920724719606218145800) (lf 9150404808059149271080) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8781650092566125297862) (lf 17248977012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028021) (lf 7895909104260166680592))) (node (node (node (lf 1812045835) (lf 7895990173451506008088) (lf 1812045835) (lf 1812045835)) (node (lf 12685058213) (lf 9372080992216517935150) (lf 12685058213) (lf 12685058213)) (node (lf 16711885001) (lf 9224479999337111142412) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 12080873624) (lf 7527046286976412385308) (lf 12080873624) (lf 12080873624)) (node (lf 12685107381) (lf 9372026966613175435342) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 909817289648668698) (lf 14966972575) (lf 14966972575)) (lf 3260715)) (node (node (lf 86441664369572614550798350) (lf 7600842271570151194654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 1157540563022135318) (lf 1646665) (lf 1646665)) (node (lf 16174915757) (lf 1098993765584617522) (lf 16174915757) (lf 16174915757)) (lf 3211631)) (node (node (lf 3959808011) (lf 8855364989270316662824) (lf 3959808011) (lf 3959808011)) (node (lf 14027432137) (lf 1157555959674814538) (lf 14027432137) (lf 14027432137)) (lf 140204444672243) (lf 9297942718657935556624))) (node (node (node (lf 24740957888517) (lf 9150404799263056248856) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107989974287310998) (lf 9371783759039157452854) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 138003676356819) (lf 8781397854696597929998) (lf 138003676356819) (lf 138003676356819)) (lf 3449251)) (node (node (lf 10256777044239291965458) (lf 8043618171436002656284) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 16375513114) (lf 1810649) (lf 1810649)) (lf 3424567)) (node (node (lf 1351717) (lf 7896107270340352737310) (lf 1351717) (lf 1351717)) (node (lf 128657491853515) (lf 141304022384666) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203773255855) (lf 134156391448686) (lf 140203773255855) (lf 140203773255855)) (lf 3342711)) (node (node (lf 846773498580074636) (lf 9371765739143089799212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327403610195) (lf 8781325793804024987656) (lf 64327403610195) (lf 64327403610195)) (lf 16712130745) (lf 9372026932528314974224)))) (node (node (node (node (lf 1368201) (lf 8043492068447412797464) (lf 1368201) (lf 1368201)) (node (lf 1450033) (lf 9150422825756193669166) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 78074720927756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9372081034554964132026)) (node (node (lf 9961593097067841052682) (lf 8043744270026546003992) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 9002956941965119864846) (lf 14832853205) (lf 14832853205)) (lf 3424537)) (node (node (lf 32437673615371) (lf 9150566931048665137180) (lf 32437673615371) (lf 32437673615371)) (node (lf 401441) (lf 909815644810723340) (lf 401441) (lf 401441)) (node (lf 16040911015) (lf 9224443983734231646244) (lf 16040911015) (lf 16040911015)) (lf 3342667)) (node (node (lf 161631296618535) (lf 7895990182247599030312) (lf 161631296618535) (lf 161631296618535)) (node (lf 100948774286038799349235726) (lf 141303216980018) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389599349) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 8855193843688383250456) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686353) (lf 9298113871936450363438) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 108861046964236) (lf 5973385289) (lf 5973385289)) (lf 115457138711701987074490430)) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16778772667) (lf 9298239987019668127816) (lf 16778772667) (lf 16778772667)) (node (lf 6376054815) (lf 108861718052886) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 7895963155152276619294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 1157536164438687758) (lf 2105505) (lf 2105505)) (node (lf 136354878521512) (lf 13556596786) (lf 136354878521512) (lf 136354878521512)) (lf 3359063)) (node (node (lf 92919941079177) (lf 7600896320263237877800) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 16778535034) (lf 1712209) (lf 1712209)) (lf 1117027414004367540) (lf 6198817656675055681552))) (node (node (node (lf 122891) (lf 9371729699350954491928) (lf 122891) (lf 122891)) (node (lf 31339772698647) (lf 7822320306140008218676) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626206978131) (lf 7305586271203111387150) (lf 67626206978131) (lf 67626206978131)) (lf 2105585)) (node (node (lf 116560313417880) (lf 7822203199355556839452) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058205) (lf 9298122900026426048596) (lf 12685058205) (lf 12685058205)) (node (lf 778273) (lf 11140382746) (lf 778273) (lf 778273)) (lf 3440941)) (node (node (lf 999903581619609750) (lf 7527091324072197799966) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1477229061658451976) (lf 141298384551962) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 131957100478636) (lf 134153707094086) (lf 131957100478636) (lf 131957100478636)) (lf 3342703)) (node (node (lf 163831125213194) (lf 7896161319033439420456) (lf 163831125213194) (lf 163831125213194)) (node (lf 1728595) (lf 1157559260625666158) (lf 1728595) (lf 1728595)) (lf 135805995245751) (lf 8043618164838932889616))) (node (node (node (lf 81000834017446539126980612) (lf 7600896311467144855576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 9371864823832450269238) (lf 1515577) (lf 1515577)) (node (lf 999920078253867210) (lf 1071934784022134798) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 12282175639) (lf 9371783744745506291740) (lf 12282175639) (lf 12282175639)) (node (lf 12819325087) (lf 1157503178686709768) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 1108000964973576218) (lf 2105561) (lf 2105561)) (lf 3440961)) (node (node (lf 29139809902597) (lf 8043699237328807100446) (lf 29139809902597) (lf 29139809902597)) (node (lf 12249052440094493458444) (lf 11141390374) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762365821102) (lf 137455329034356) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3473785)) (node (node (lf 3154436111) (lf 9372026947921477763116) (lf 3154436111) (lf 3154436111)) (node (lf 1531287651155091538) (lf 7305658325498614562824) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 69827377979483) (lf 6198808653873847435288)))) (node (node (node (node (lf 1630351) (lf 9371657641756916432920) (lf 1630351) (lf 1630351)) (node (lf 3288702993) (lf 7600959373956556062766) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 82472767504396) (lf 135804116164807) (lf 135804116164807)) (lf 14020102025499227619420)) (node (node (lf 927837191354318991) (lf 9372026936926361485336) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 10066542614) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 50031738707979) (lf 9372026939125384740892) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 141296773840910) (lf 1564857) (lf 1564857)) (node (lf 16712081639) (lf 111061815083046) (lf 16712081639) (lf 16712081639)) (lf 3359055)) (node (node (lf 11745435815) (lf 7379508369780556333096) (lf 11745435815) (lf 11745435815)) (node (lf 131405666967755) (lf 13288874054) (lf 131405666967755) (lf 131405666967755)) (lf 66528305913909) (lf 3506559))) (node (node (node (lf 11342651529) (lf 6420241640352802766872) (lf 11342651529) (lf 11342651529)) (node (lf 1378133375302656018) (lf 9371909855430677545006) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5973286937) (lf 134149814779916) (lf 5973286937) (lf 5973286937)) (lf 140204310388927)) (node (node (lf 5570224147) (lf 6715371533333206204444) (lf 5570224147) (lf 5570224147)) (node (lf 4094124061) (lf 9371873843126332932172) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 134150485868566) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 990895282853224588) (lf 9297915704756752678942) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 179225630408775) (lf 1157560353694859278) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925323) (lf 16509747250) (lf 1925323) (lf 1925323)) (lf 3318163)) (node (node (lf 11342766217) (lf 7822320299542938452008) (lf 11342766217) (lf 11342766217)) (node (lf 5436465169) (lf 1157536168196784198) (lf 5436465169) (lf 5436465169)) (lf 69827109511255) (lf 7895918111459421437968))) (node (node (node (lf 614411) (lf 7896017195049270280216) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 945833992576516110) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 47830836387863) (lf 9371729701549977747484) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 9298239994716249522262) (lf 1564735) (lf 1564735)) (node (lf 729169) (lf 1107976775717404698) (lf 729169) (lf 729169)) (lf 3195187)) (node (node (lf 270367) (lf 8043618172535514284062) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 141300532297754) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 130855440597066) (lf 69826572574799) (lf 69826572574799)) (lf 3457393)) (node (node (lf 3020201997) (lf 8043744278822639026216) (lf 3020201997) (lf 3020201997)) (node (lf 1522266157846519826) (lf 1157562559563251828) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9150697582724241866934) (lf 9298059812248247402512))) (node (node (node (lf 112711552966797) (lf 7822320290746845429784) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 7896161326730020814902) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331868874) (lf 115458251046926) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293455)) (node (node (lf 963870386419859607) (lf 9371846795140289593372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325175) (lf 1157559253780561928) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 909817289648783396) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 3020201989) (lf 9298113863140357341214) (lf 3020201989) (lf 3020201989)) (node (lf 14832738507) (lf 909818394999078950) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323012656) (lf 9076870049835984470086) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3244411)) (node (node (lf 61026049777679) (lf 6863008546213539004462) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416787) (lf 115457848393736) (lf 16443416787) (lf 16443416787)) (lf 1702429936701104186) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 155659) (lf 6715326495137909162008) (lf 155659) (lf 155659)) (node (lf 131404458745999) (lf 8855256906177794457646) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 7453376393276635529224) (lf 48934106488855) (lf 48934106488855)) (lf 139105067163867)) (node (node (lf 918828892453732493) (lf 7822347312344609701912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 9371927874227233570870) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 7748524301755060109326) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 8855364982673246896156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 1157503178955145228) (lf 516153) (lf 516153)) (node (lf 958501) (lf 130852890460196) (lf 958501) (lf 958501)) (lf 3342663)) (node (node (lf 98967590600869) (lf 9298239963929923944478) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535523139599) (lf 1157559255793827878) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846332147) (lf 9076870056433054236754) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 1122313) (lf 6862945483724127797272) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9150485876150976970798) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 909804095509053452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980599029)) (node (node (lf 26939175854089) (lf 6715326497336932417564) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949019) (lf 9298140900131284402234) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 8781388851895389683734) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 1286173) (lf 6641584558137745408030) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 9529729038) (lf 1548449) (lf 1548449)) (node (lf 16712081609) (lf 137450094542886) (lf 16712081609) (lf 16712081609)) (lf 3342675)) (node (node (lf 1384489) (lf 7822239234749645635624) (lf 1384489) (lf 1384489)) (node (lf 122609439694991) (lf 17248698450) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028083) (lf 6715317483540607893520))) (node (node (node (lf 110512261243017) (lf 7527055291976643887128) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136882) (lf 9298239972726016966702) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564368585) (lf 9002902897670079692812) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 14295474329) (lf 9297915703657241051164) (lf 14295474329) (lf 14295474329)) (node (lf 4094009373) (lf 9372081008709192351820) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 9076870023447705403414) (lf 17114587351) (lf 17114587351)) (lf 3522857)) (node (node (lf 34636696838159) (lf 6715398556030482104350) (lf 34636696838159) (lf 34636696838159)) (node (lf 14430052551) (lf 10805755926) (lf 14430052551) (lf 14430052551)) (node (lf 15772262573) (lf 1126008766681628722) (lf 15772262573) (lf 15772262573)) (lf 3490145)) (node (node (lf 6789194545579406164104) (lf 9298059825442386935848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 1157562556476244038) (lf 14027448525) (lf 14027448525)) (lf 1684415537923153974) (lf 6862963493724590800912))) (node (node (node (lf 24740957921293) (lf 7822239225953552613400) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 8043618185729653817398) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 9076536752677232869390) (lf 121510733439179) (lf 121510733439179)) (lf 3326211)) (node (node (lf 10256632915856673923090) (lf 9297978754052024352796) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228309023) (lf 9372063002007264231514) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 13556596762) (lf 1827025) (lf 1827025)) (lf 3391797)) (node (node (lf 1319069) (lf 7527172388865490616350) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 141303619682330) (lf 129206509478091) (lf 129206509478091)) (node (lf 1648386740299874350) (lf 134154512400466) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619)) (node (node (lf 12684992677) (lf 9298239969427482083368) (lf 12684992677) (lf 12684992677)) (node (lf 133055538430163) (lf 7305550239107557474312) (lf 133055538430163) (lf 133055538430163)) (lf 13872528070710259286072) (lf 8043744265628499492880)))) (node (node (node (node (lf 2483134469) (lf 7600770210677578252312) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410574) (lf 7896044228741662457902) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426781003799) (lf 9002920909869565952008) (lf 65426781003799) (lf 65426781003799)) (lf 138004481663163)) (node (node (lf 43433863553039) (lf 9298086838244058185752) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 9372062982216054931510) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 9224263827654508593166) (lf 8389369933) (lf 8389369933)) (lf 3293463)) (node (node (lf 50031738724379) (lf 9371900838335818137628) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056829) (lf 10805673996) (lf 1056829) (lf 1056829)) (node (lf 1892519) (lf 9076707901557701165092) (lf 1892519) (lf 1892519)) (lf 3244363)) (node (node (lf 1368103) (lf 6715398561528040243240) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 2105394) (lf 61028197556239) (lf 61028197556239)) (lf 16846315731) (lf 3506557))) (node (node (node (lf 40133852209157) (lf 7822176175558769311768) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879686289) (lf 9150512897748741242926) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 91268860657676) (lf 5973401685) (lf 5973401685)) (lf 69827243728991)) (node (node (lf 82209907429036952849072136) (lf 7822131141761518780444) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 9150539933640156676168) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087583) (lf 7453232285785140805654) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 10478020867438799962124) (lf 7527028273677414498334) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105529) (lf 891801246435426318) (lf 2105529) (lf 2105529)) (node (lf 136355549855944) (lf 9224281855247157641254) (lf 136355549855944) (lf 136355549855944)) (lf 3473749)) (node (node (lf 10920724719606218129416) (lf 9297978760649094119464) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8191291231262545068174) (lf 16509747233) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664330421) (lf 8043483056850111528976))) (node (node (node (lf 106507) (lf 8043564126041450856472) (lf 106507) (lf 106507)) (node (lf 16443154597) (lf 7379517383576880857140) (lf 16443154597) (lf 16443154597)) (node (lf 14564270233) (lf 6051207674188580175886) (lf 14564270233) (lf 14564270233)) (lf 2105599)) (node (node (lf 14228357272) (lf 8043555121041219354652) (lf 14228357272) (lf 14228357272)) (node (lf 12685107373) (lf 9372062995410194464846) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 945846087204503578) (lf 17114587295) (lf 17114587295)) (lf 3309867)) (node (node (lf 86441664369572614550765582) (lf 7379508364282998194206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453641) (lf 1157559254720086038) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980222125) (lf 111063962566726) (lf 16980222125) (lf 16980222125)) (lf 3244399)) (node (node (lf 1342104577880981514) (lf 9150512894450206359592) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027432081) (lf 1157560357721391178) (lf 14027432081) (lf 14027432081)) (lf 140204444672231) (lf 7379517363785671557136))) (node (node (node (lf 42333143932933) (lf 9297978751853001097240) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107986675685179542) (lf 7822320307239519846454) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003676356811) (lf 9529868302) (lf 138003676356811) (lf 138003676356811)) (lf 3482023)) (node (node (lf 10671562903) (lf 8855274910680699322396) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 141303619682337) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 16509747226) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 29140078370853) (lf 8855337962174994251806) (lf 29140078370853) (lf 29140078370853)) (node (lf 128657491869899) (lf 11007172644) (lf 128657491869899) (lf 128657491869899)) (node (lf 9372026984762366017742) (lf 135255903092846) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408249)) (node (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 9127018504) (lf 64327672045651) (lf 64327672045651)) (lf 16712114393) (lf 9372062961325334003728)))) (node (node (node (node (lf 1630345) (lf 8855148807692109463576) (lf 1630345) (lf 1630345)) (node (lf 3288719401) (lf 9297996778346138517550) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415315) (lf 7305550241306580729868) (lf 135804250415315) (lf 135804250415315)) (lf 9298289549712696230074)) (node (node (lf 9961593105863934074890) (lf 9150548914451132366872) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416524441) (lf 8043699252721969889338) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 9076870019049658892302) (lf 14832853197) (lf 14832853197)) (lf 3473689)) (node (node (lf 50029859659787) (lf 9298140883638609985564) (lf 50029859659787) (lf 50029859659787)) (node (lf 1056817) (lf 1071945231396356108) (lf 1056817) (lf 1056817)) (node (lf 16577781959) (lf 11140481062) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 161631833489447) (lf 9297942731852075089960) (lf 161631833489447) (lf 161631833489447)) (node (lf 100949364644900102929465358) (lf 141303619682354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727597867093) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 9150341748868272947224) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 9371900848231422787630) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 111060070252556) (lf 8120901717) (lf 8120901717)) (lf 140204578889967)) (node (node (lf 7674638256168252833928) (lf 9150296715071022415900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 9372026963314640552008) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 111060741341206) (lf 8523604047) (lf 8523604047)) (lf 3309861)) (node (node (lf 10478164998020239958028) (lf 8043537107742221467678) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 1071945231530573838) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136355549610152) (lf 14093533234) (lf 136355549610152) (lf 136355549610152)) (lf 3359067)) (node (node (lf 11342766245) (lf 8043618178033072422952) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 16778272890) (lf 5436465229) (lf 5436465229)) (lf 1135041812513849524) (lf 6715326490739862650896))) (node (node (node (lf 5033287691) (lf 6715425574329711493144) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 7896107282434980642868) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978075) (lf 9224047654872394416142) (lf 67626206978075) (lf 67626206978075)) (lf 3195139)) (node (node (lf 1237015) (lf 7895990175650529263644) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9298239993616737894484) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 891803990382395418) (lf 761945) (lf 761945)) (lf 3457325)) (node (node (lf 999903581619609742) (lf 7822239229252087496734) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270279) (lf 17247387674) (lf 14564270279) (lf 14564270279)) (node (lf 138554170245292) (lf 135253218738246) (lf 138554170245292) (lf 138554170245292)) (lf 3375473)) (node (node (lf 163831125229578) (lf 8855392010868080934952) (lf 163831125229578) (lf 163831125229578)) (node (lf 50033618231379) (lf 1157560360137310318) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957968363734) (lf 7822320286348798918672))) (node (node (node (lf 95118293082253) (lf 7896044216647034552344) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 7822347328837284118582) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967399051474) (lf 1107963581577969678) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244301)) (node (node (lf 14429659287) (lf 7896107269240841109532) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 10805641224) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 1126035154961088538) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 3557105701) (lf 9371873817837565493278) (lf 3557105701) (lf 3557105701)) (node (lf 1495245659191222284) (lf 11141128230) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9372026984762097385646) (lf 137455463252086) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3506553)) (node (node (lf 7449468967) (lf 9372062976718496792620) (lf 7449468967) (lf 7449468967)) (node (lf 1531287651155116117) (lf 9127215112) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 69827377979451) (lf 6862891440528599253016)))) (node (node (node (node (lf 1368215) (lf 6346436649659320827928) (lf 1368215) (lf 1368215)) (node (lf 7583703085) (lf 7822320302841473335342) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 7305586270103599759372) (lf 118211661586583) (lf 118211661586583)) (lf 14020102025499227619388)) (node (node (lf 1187857) (lf 9372062965723380514840) (lf 1187857) (lf 1187857)) (node (lf 67624059232283) (lf 9371873833230728282170) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832803997) (lf 891795194289274902) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 85231410240267290920763402) (lf 9372062967922403770396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564849) (lf 1157515273717448718) (lf 1564849) (lf 1564849)) (node (lf 16175128777) (lf 115459861659686) (lf 16175128777) (lf 16175128777)) (lf 3195219)) (node (node (lf 12282306727) (lf 7600869298665473605672) (lf 12282306727) (lf 12282306727)) (node (lf 114912858300559) (lf 17248600134) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549) (lf 3539327))) (node (node (node (lf 13490135177) (lf 6641611576436974796824) (lf 13490135177) (lf 13490135177)) (node (lf 1378133375436873746) (lf 8855419035764380090414) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8120901657) (lf 135249326424076) (lf 8120901657) (lf 8120901657)) (lf 9445881521099733975230)) (node (node (lf 3422773267) (lf 7379454319987958022172) (lf 3422773267) (lf 3422773267)) (node (lf 8389107771) (lf 9371900864724097204300) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 135249997512726) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 1157562552718147598) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846282987) (lf 16778215474) (lf 16846282987) (lf 16846282987)) (lf 3375457)) (node (node (lf 11879653541) (lf 7896107275837910876200) (lf 11879653541) (lf 11879653541)) (node (lf 5436448785) (lf 1071965573770756166) (lf 5436448785) (lf 5436448785)) (lf 69827109511223) (lf 8043492064049366286352))) (node (node (node (lf 1155085) (lf 6863008534118911098904) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 9372026952319524274228) (lf 65425170161687) (lf 65425170161687)) (node (lf 67626072694811) (lf 6125057700878335901710) (lf 67626072694811) (lf 67626072694811)) (lf 3260675)) (node (node (lf 47832447000599) (lf 8043591149838238384156) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 9372026971011221946454) (lf 4228341815) (lf 4228341815)) (node (lf 663585) (lf 1125991174495322138) (lf 663585) (lf 663585)) (lf 3227955)) (node (node (lf 270365) (lf 8855274911780210950174) (lf 270365) (lf 270365)) (node (lf 1486230763086635018) (lf 111061479538714) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826572574767) (lf 134153975529546) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)) (node (node (lf 11068316686594672459788) (lf 8855401018067335692328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410953392339) (lf 1157562559697469558) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957162926262) (lf 9371864802941729341456))) (node (node (node (lf 94568470151309) (lf 9150485864056349065240) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825639449) (lf 8855392018564662329398) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 130851414065166) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 10330573028833030774806) (lf 8043699236229295472668) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 1107974028146950152) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1107975676205875236) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 3557072901) (lf 8855419026968287068190) (lf 3557072901) (lf 3557072901)) (node (lf 13758980237) (lf 1157536166049300518) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200477232) (lf 9076897071433748742214) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3277179)) (node (node (lf 131403519221927) (lf 7379517380278345973806) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854716114) (lf 130851011411976) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1702428837122097210) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 141838208024580) (lf 6862900447727854010392) (lf 141838208024580) (lf 141838208024580)) (node (lf 855780697969049742) (lf 9150404811357684154414) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232641470487) (lf 7748524298456525225992) (lf 52232641470487) (lf 52232641470487)) (lf 140204578857179)) (node (node (lf 1171471) (lf 7896134288639582126104) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 9298239977124063477814) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 8781541969884674048014) (lf 6241820749) (lf 6241820749)) (lf 3211543)) (node (node (lf 17044376608779) (lf 7896161312436369653788) (lf 17044376608779) (lf 17044376608779)) (node (lf 516145) (lf 1157507577001721868) (lf 516145) (lf 516145)) (node (lf 1958119) (lf 135250937036836) (lf 1958119) (lf 1958119)) (lf 3490121)) (node (node (lf 11544101029) (lf 9372026940224896368670) (lf 11544101029) (lf 11544101029)) (node (lf 44535523106831) (lf 1157560355305472038) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 9076897078030818508882) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 7379454317788934766616) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702697) (lf 9298059828740921819182) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 1125976880844062732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345000124)) (node (node (lf 44531361898505) (lf 6862900449926877265948) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873627) (lf 9371927876426256826426) (lf 8254873627) (lf 8254873627)) (node (lf 6376087639) (lf 9076536757075279380502) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 33537051025421) (lf 6715371534432717832222) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 10805690382) (lf 2105533) (lf 2105533)) (node (lf 16712081577) (lf 7748524314949199642662) (lf 16712081577) (lf 16712081577)) (lf 3375445)) (node (node (lf 31338833174565) (lf 8043600163634562908200) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717199) (lf 17248927854) (lf 131405532717199) (lf 131405532717199)) (lf 134706483601589) (lf 6862891436130552741904))) (node (node (node (lf 900812294652559497) (lf 7600842268271616311320) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136868) (lf 9372026949020989390894) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 9076689873965052117004) (lf 16711885013) (lf 16711885013)) (lf 1056893)) (node (node (lf 14295670937) (lf 9371702679952213475356) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 8855392031758801862734) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 90163309215770) (lf 14967038111) (lf 14967038111)) (lf 3195179)) (node (node (lf 52228882882575) (lf 6862972508620426952734) (lf 52228882882575) (lf 52228882882575)) (node (lf 14430101703) (lf 909815645481811990) (lf 14430101703) (lf 14430101703)) (node (lf 16980517069) (lf 1071967769371164722) (lf 16980517069) (lf 16980517069)) (lf 3514795)) (node (node (lf 3959808045) (lf 7822347321140702724136) (lf 3959808045) (lf 3959808045)) (node (lf 14027448521) (lf 1157540566511796298) (lf 14027448521) (lf 14027448521)) (lf 1684412239320891446) (lf 7600842263873569800208))) (node (node (node (lf 42333143965709) (lf 7896026202248525037592) (lf 42333143965709) (lf 42333143965709)) (node (lf 855785096552431766) (lf 8855274924974350483510) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138003542139091) (lf 9224110705267177717774) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 10256777031044749778962) (lf 9371765730346996776988) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8523341879) (lf 9372063014101892137072) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 14093533210) (lf 2105567) (lf 2105567)) (lf 3424565)) (node (node (lf 1319065) (lf 7600959365160463040542) (lf 1319065) (lf 1319065)) (node (lf 119860593524939) (lf 141303753916442) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407411798191) (lf 135254024044626) (lf 131407411798191) (lf 131407411798191)) (lf 3277175)) (node (node (lf 11611185293) (lf 9372026945722454507560) (lf 11611185293) (lf 11611185293)) (node (lf 133055538446547) (lf 82472499068936) (lf 133055538446547) (lf 133055538446547)) (lf 13872528070710125068344) (lf 9298122862643030704144)))) (node (node (node (node (lf 1171593) (lf 7822131139562495524888) (lf 1171593) (lf 1171593)) (node (lf 8781505959783715618958) (lf 8043618181331607306286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65427317907479) (lf 9076707886164538376200) (lf 65427317907479) (lf 65427317907479)) (lf 9372081034555501134042)) (node (node (lf 43432789794827) (lf 9371873814539030609944) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622761) (lf 9372080996614564446262) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 7748542316153569624078) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 32437673615379) (lf 8043744272225569259548) (lf 32437673615379) (lf 32437673615379)) (node (lf 466993) (lf 17248124940) (lf 466993) (lf 466993)) (node (lf 16577847527) (lf 9224281854147646013476) (lf 16577847527) (lf 16577847527)) (lf 3260747)) (node (node (lf 30239724216359) (lf 7379481348182792060968) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104501263) (lf 141300532297778) (lf 52232104501263) (lf 52232104501263)) (lf 1126035163149394130) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 7895963151853741735960) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653521) (lf 9298086850338686091310) (lf 11879653521) (lf 11879653521)) (node (lf 5973401673) (lf 7305658327697637818380) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 9298113886230101524552) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054863) (lf 9224119716864478986262) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 10478164982626875817996) (lf 7600815249972386922526) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1450145) (lf 1157533965415399438) (lf 1450145) (lf 1450145)) (node (lf 136355549855912) (lf 9224317884044176670758) (lf 136355549855912) (lf 136355549855912)) (lf 3490133)) (node (node (lf 97318121824421) (lf 9371765736944066543656) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 16509837430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982863572) (lf 8855139796094808195088))) (node (node (node (lf 5033271307) (lf 9150368770466037219352) (lf 5033271307) (lf 5033271307)) (node (lf 1098981675520925860) (lf 9371765743541136310324) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711884953) (lf 675618012786769934) (lf 16711884953) (lf 16711884953)) (lf 2105597)) (node (node (lf 14228553880) (lf 9297933718055750565916) (lf 14228553880) (lf 14228553880)) (node (lf 12685107357) (lf 9372081009808703979598) (lf 12685107357) (lf 12685107357)) (node (lf 778333) (lf 1107975676205760538) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 855771900802154638) (lf 8043591150937750011934) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 48933166964745) (lf 1157560354231730198) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554573144268) (lf 115462009143366) (lf 138554573144268) (lf 138554573144268)) (lf 3285391)) (node (node (lf 163831125229612) (lf 9298086847040151207976) (lf 163831125229612) (lf 163831125229612)) (node (lf 16174948553) (lf 1157562556744679498) (lf 16174948553) (lf 16174948553)) (lf 140204444672183) (lf 9297978747454954586128))) (node (node (node (lf 42334217674757) (lf 9371765728147973521432) (lf 42334217674757) (lf 42334217674757)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 891790796242960398) (lf 138003407855819) (lf 138003407855819)) (lf 3514795)) (node (node (lf 100615985504407) (lf 9150422815860589019164) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 725156514947497992) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 16778215450) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 24741763391493) (lf 9150485867354883948574) (lf 24741763391493) (lf 24741763391493)) (node (lf 1679437) (lf 17248321572) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 137454926381166) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424633)) (node (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 1531274456747122770) (lf 90169080578056) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9445854497302812229816) (lf 9372080975723843518480)))) (node (node (node (node (lf 1237135) (lf 9150296712871999160344) (lf 1237135) (lf 1237135)) (node (lf 3288719377) (lf 9371783754641110941742) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068499) (lf 7453124193896525578252) (lf 135804653068499) (lf 135804653068499)) (lf 9372076526007534436538)) (node (node (lf 9961593105864873598986) (lf 9371909843336049639448) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 9224443971639603740686) (lf 16980353243) (lf 16980353243)) (lf 3490073)) (node (node (lf 50031738740763) (lf 9371927859933582409756) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 1157559254048997388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 891803990382493734) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 161631833538599) (lf 9371729708147047514152) (lf 161631833538599) (lf 161631833538599)) (node (lf 100949364644900102929432590) (lf 141303753916466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867061) (lf 3441023))) (node (node (node (lf 11342585993) (lf 9297915701458217795608) (lf 11342585993) (lf 11342585993)) (node (lf 11289668611578937106450) (lf 9150548926545760272430) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5973385241) (lf 115458116829196) (lf 5973385241) (lf 5973385241)) (lf 140204578824383)) (node (node (lf 1812127763) (lf 9297870667660967264284) (lf 1812127763) (lf 1812127763)) (node (lf 4094124085) (lf 9372062992111659581512) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 115458787917846) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 12684861581) (lf 8855193846986918133790) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 1157555955648282638) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 15972810802) (lf 1958123) (lf 1958123)) (lf 3391835)) (node (node (lf 11879653543) (lf 7527172394363048755240) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 17249026170) (lf 5436465225) (lf 5436465225)) (lf 1135043461982617780) (lf 6862900443329807499280))) (node (node (node (lf 221195) (lf 7379508360984463310872) (lf 221195) (lf 221195)) (node (lf 65424633258023) (lf 9371846808334429126708) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626341195803) (lf 78068681228302) (lf 67626341195803) (lf 67626341195803)) (lf 3219847)) (node (node (lf 17044108140563) (lf 8855220867485170778140) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992669) (lf 9372026969911710318676) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 909818389160312858) (lf 761937) (lf 761937)) (lf 3506477)) (node (node (lf 8191210140627843072142) (lf 7379535385880762466334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512009) (lf 1318938) (lf 13490512009) (lf 13490512009)) (node (lf 138554572898476) (lf 137452242026566) (lf 138554572898476) (lf 138554572898476)) (lf 3408241)) (node (node (lf 1417261) (lf 9298113868637915480104) (lf 1417261) (lf 1417261)) (node (lf 1522263958689046546) (lf 1157562559160598638) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9372063017957968363702) (lf 8043681215233716191248))) (node (node (node (lf 112710479126669) (lf 8043618169236979400728) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 9298086854736732602422) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967399051466) (lf 108861181181966) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211535)) (node (node (lf 118209782161559) (lf 8855337961075482624028) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 909815644542287880) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 91270471270436) (lf 2105553) (lf 2105553)) (lf 3506497)) (node (node (lf 2751766533) (lf 7896161313535881281566) (lf 2751766533) (lf 2751766533)) (node (lf 14027432139) (lf 17248337958) (lf 14027432139) (lf 14027432139)) (node (lf 9372022478413690945710) (lf 9224281872839343685702) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3187075)) (node (node (lf 4228243471) (lf 7379508373079091216430) (lf 4228243471) (lf 4228243471)) (node (lf 14564368595) (lf 108860778528776) (lf 14564368595) (lf 14564368595)) (lf 68727731871803) (lf 7379400274593406222360)))) (node (node (node (node (lf 1630359) (lf 6420223625954293252120) (lf 1630359) (lf 1630359)) (node (lf 3288670225) (lf 7896107279136445759534) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164759) (lf 8781325796003048243212) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 9346855575561) (lf 9372080980121890029592) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341811) (lf 8043735281518988918842) (lf 4228341811) (lf 4228341811)) (node (lf 16980353229) (lf 945838390623027222) (lf 16980353229) (lf 16980353229)) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 9372080982320913285148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564833) (lf 747686058359308302) (lf 1564833) (lf 1564833)) (node (lf 16711999689) (lf 130853024677926) (lf 16711999689) (lf 16711999689)) (lf 3227987)) (node (node (lf 15503532199) (lf 7896017203845363302440) (lf 15503532199) (lf 15503532199)) (node (lf 131405666967695) (lf 13557309514) (lf 131405666967695) (lf 131405666967695)) (lf 8389566517) (lf 7822104113566684741648))) (node (node (node (lf 13490266249) (lf 6715398552731947221016) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 9150566940944269787182) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 137448349712396) (lf 14564384981) (lf 14564384981)) (lf 9445881521099197104318)) (node (node (lf 5570256915) (lf 7600815248872875294748) (lf 5570256915) (lf 5570256915)) (node (lf 4094074925) (lf 9371927886321861476428) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 137449020801046) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 17044242358287) (lf 7379472335485979164702) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 141297310711830) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040943819) (lf 909835981346619442) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 101716168319113) (lf 8043681228427855724584) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965257) (lf 1157555959406379078) (lf 7583965257) (lf 7583965257)) (lf 66528440148023) (lf 7379454313390888255504))) (node (node (node (lf 15944059559947) (lf 7379517368183718068248) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633159703) (lf 9372062981116543303732) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072629275) (lf 738668407570071566) (lf 67626072629275) (lf 67626072629275)) (lf 3285391)) (node (node (lf 30238650327059) (lf 7379517370382741323804) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228341791) (lf 9372062999808240975958) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 409626) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277107)) (node (node (lf 270361) (lf 9150422816960100646942) (lf 270361) (lf 270361)) (node (lf 1486237360156401674) (lf 141300800765978) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856700463) (lf 135253487173706) (lf 62129856700463) (lf 62129856700463)) (lf 3506545)) (node (node (lf 11879686309) (lf 9150548923247225389096) (lf 11879686309) (lf 11879686309)) (node (lf 133605092925651) (lf 76974940848136) (lf 133605092925651) (lf 133605092925651)) (lf 9372058511608756486326) (lf 9298086833846011674640))) (node (node (node (lf 112160656195725) (lf 9298059816646293913624) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639541) (lf 9298113876334496874550) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 134149948997646) (lf 6241869909) (lf 6241869909)) (lf 3440913)) (node (node (lf 84628054252200188107210760) (lf 9371864809538799108124) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 1157560353292206088) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 108862657576996) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 10773132750418941878276) (lf 9150566932148176764958) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14832738445) (lf 1157540564095877158) (lf 14832738445) (lf 14832738445)) (node (lf 1974511) (lf 9003083075740035301450) (lf 1974511) (lf 1974511)) (lf 3309947)) (node (node (lf 131403519221903) (lf 7600878309163263246382) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 134149546344456) (lf 1761367) (lf 1761367)) (lf 1702429936633724986) (lf 6346391613663047041048))))))
set_option maxRecDepth 524288 in
private def p24110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4414a8403030630a2201c18903d5094e012800b001205840538029004e00ac12983df01aa169c09f84031cd139b629c85548807049406a8e3508561124226844f08860344495896b12d225bc24586491cda24fc16284029cdb06046144e6b8a56205a734c7fd185206d46164e658a72154a72dc22b05a206040f54e59824a035471a8e5b08561124226844f088624fc4b5896912de0b142458649080704d435186a50cd219ac39f872b08060fba700c2c11c01395e0b38e3509e60cd2701c5890a05169e04381631cae053a1efc13f01aa009c01480a502c2021c004800b07be09cc18d83231caa0aa472782bb1cbe1ff414782891006380440243df9cb2094c092813f01aa00ac0138029014a058404e80870012002c01283df06320c7c7018e570ffa202406680cb0b4e1114733824f010a126c1fe81b50b1a349272bce51021a395a701c1251c6a138c224844d02a2034449589690916399449f82c51c0539960c08e670b0a34221efc12501aa395473287fd1012033406585a7088a399c042849b07fa162c2c683df0a5609ac6ba8811102e16fc4024e6783020b441274e65824a38d472d8449089a24fc4b482c50916380a731c7fd051e032a72fc2bb04e60a4414a828b124a249c700c23505ba38041214e599cb2094c0058e5e9cc314642814e5f9a1233dc72ec5391c8d396e0b38e3509e6112422680d112560b4411583349cb3079c092809d00f9395e18f808702a20bf427184c1099638d4426808d111139560b1814e9ca714e42814e51863e021c0a882f305fa138c2658e3510e602344204e4f92520a544034e4d8d520c5c33786f69c9713042394e49906e38dc4e24e478a1a140a722c2a11a29390e17782a89c8309240d881889c7f252471b88009c7b1d3c3654e3b889238d271cc35d1b5e074a71bc167089a041271ac167020938ce1c58d4e9c63058c179814e8cef19dc3bc870a9c5f145c28a80229c5b1c3438f4e2b8e761dfa714c0971c4f101c37f4e258a22140a70cc2c91c31388e04b86b9080f1d9433c4403880e100c26f4e218a1e140a70fc6fd0cae1c2c1ae468b8006097c3454e1d8a0e18d42ef46338c8a12d43194e1b8c8a18ca70cc64709220c5c09a86f10f0e1a8a70bc64b0af6385618b875b0eba1bd2709c58b07cd3846001800102461a7432f870f06c1383e3c387569c1b1c7c3bdc7650ef51a2e072868b0cbe1aec0ca47338f261cca705c7551c131e4c38d4e079b5e36d2129c253005207cc0008e0589b20742129c0a502c2002400582c504a6380e09a86a70cda1b540ee4dff9bde13666de86c684b709340c54253827e009c01481f31bfe094c12d82c5001600240b080a509b20c5c37886690da20772700c6e50dce19a433586f10d4a0c5c26c81349bff000c0c880e51bfb1aec6fdc74f0d151c0e39d87029be30d846d781d49bdf014c0f981d48ccf199c3674de38d9a198e00386618cc619826e8c6670d7d366e35f833f1517199c3824613951614f4327864d064e0c8430985891bc5362e3bc8676971f37440cb4613951614f4329864d1bde0c84545853d0c9e19341938b8f0c252f0e32986510a5a14bc1a581a50676064c381873b0d792e3e1c18b8f151637c423783a31b162f0c6cd8bb09bf3141c2964d9b8a7a194c328864f0c9a095c6fc86570db608f414d861109fe15bc0f681970d7a198c3818d9b067537e632986510d6e1bf40ca833b034a0d2c29a4bc39b162a2c329865117862d6c12b82a11bd61b6c32b85070a5e1adc6fbc1a5032937c61908a8b0a7a193c32684ed09ce0c9c6f884729beb1bf432b870b06c137ce1ed8ded9bda0cfa5c7ca8b0a7a193c326832706422e3c5c88df18b1a378a6d8c5070a052e3e5cb8a8b1be236c41e98b5509da139c2288b8f08e537c629e86530c9a37be283856c971f0e0c1d18b8f08120cfc6c68ded8dfa1de438e4db1951614f4327864d1b61184e15486128e1b1d943864a8b8c9e193429c8a8b1b6336c43094deb84ae08f2545ca8b17192f062848bd90812142c5e04de784ae10246f04de58b2e16546ebc23b1bbe0f62391c73b0e452e963a787209517375c29c8de50b0a16245458ba4961f0d8c2a74a8b975613b427384731b16379c0c68321065a09a42288a8b0cbe1b2c5d386530c9e153c2a8837d03ae2d64587804b1bd307d40e84a8b8ca2193c36f872104722a2c1ec4de784ae2ec26f2c5391ba9378e15486109b1703046c54de187b608f46efc7230e761b826eec1fb032d376e3bc86da9bb32f541c48bc29baf14e42c68dd58c9e19346d886109517166c2d08a8a9ba706546e8c6b70cae1b6c11e4dcf8ca6194427b84f30a1637361ac85348eef09545a746b38eee1aca6e5c24104753726328864f07f616ba6e3c74f0dbd37161af8dc3800e1c346e0c7650cb136fe01c80b29b7b364c0c94dbb83a6075c2a84db98a122f526dbc5c1149136d602d835e9b6736b41b04db1864e0c841544daf8d9a36b639d87109b5701641b04da98712369e1b0833f1b3a1c2a6d2c6510c9a106c2ea4a3d8ca6193451e8a410ab60d826d1cd9503a9368602b81d49b3f1b340ea4d9d8ef21bf2364c7650d91366e1a5852c9b3307d46c78d97832e36563638d938ef21ada6c8c389067d363e02b81f503a9363605f83da9b1702f45b04265818202e45bf82651695) (q (ReplayFast.packedGroup 6 0x166c21a8137057e0adc490811d023e1a644968657090e1a1c14480e6826f192412386e50cd21bc43b6831704ba178a072c0e5026e0c7418c813f004e0094005800902c2029c05280290056094c0fb814f0fe205943fe80c9101e0c0c3ff819f10161b5c163830d1032128c09d430d813a067c012800b004e00ac0b080a7014a00a409f825303ee053c3fe8137063a03941818080833f04fc01380250016058405380a5005200ac12981f7029e1fc43fe8137063a039418187ff0192203c40480d5010e0c341b8880d068634440cf819b1c7e071c0018001100e047417a86991036195c322868701ce12c41f783cb075a0ec41b285290add0dc616d880902c2023471f82f705fe201440d85290a56205440b855b04f6385a186c0250016058405380a50052009c015813f04a607dc0a787f101ca04dc18c8165094204ec3fe831d06061ffc064880f10120354043800300020c3415c8807023a0bd41788699103638fc32b808d0d0e2034073834309620dc41f7c4bd102611fc1ea437187960df41d64303827e202406a8087030207142918021033633fc71f808d101a0f1c1ac84e308820eb41d888110a7e102c20885031a06162c683411f82ca128403d813a81cb0094005800902c2029c0528029004e00ac09f825303ee053c40480d5026e200c72c8e3f011a203419083190fe205943fe80e50ffe0afc29488151a1e25a409d849d0942203c36b880a81cb04dc18c813f004e0094005800902c2029c05280290056094c0fb814f0fe20594722880f01ca04ec23e84990942128c409880b1032398c32385a11cd217dc30f87890f1619ac336872b0e2e0fcc22d837081cb04fc013814f004a002c0b080a7014a00a4015825303ee3914407880901aa04dc72c8e3f011a20341e383210fe205940018001027201ec40584871cc639a414d8e6f10360c0c322825101ca1a1c32b8699023e12ac1ea88110882130c27d43d5885a0f5426f83ef1ce31cfc394c7870e5139be1e3832105b60bec264880509f6090c2258649102d39a616d80030002201c08e82ef05ea1a64402881b0cae09d43228687062e039c37b842d09621d16337874509bd39661788e59100d398e243813705b6053c012800b0012058405380a50052009c015813f04a607dc06a800300020c3415b8807023a0bbc17a82f10d32201440d8e3f0cae023434380e7085a12c42e084df0e7a1cfc33986690f221c5431783711cbf117c7084e45826e0c8409f8027004a002c0b080a7014a00a4015825303ee053c3f8816510121ff406a8087093a1114722829b1cb238fc046880d078e344427d819d09920c0a72cc2db05ee0bfc402881b1ca319141214e45804a002c0b080a7014a00a4013802b027e094c0fb814f1012111409b80d5100e0bc471f808d101a0f1c1a18358826f04fc0138025001600240b080a7014a00a4015825303ee053c3f8813705a6059440487fd01aa021c064880f12ca1ffc3698335044e38fc04681b710191b5e24386d6836f06dc6884e0189c60eb2688c34300451b4e32786511032205c24482c70b2a10d41fa81dd0e561dc4369496585a608ac0c08b6e826f04fc0138025001600240b080a7014a00a4015825303ee053c3f8896505ae04dc0c58c288e3310ac220844b088a204440b880f04fe166c24482888daf07741ba86d70e8e1c624b2c161014a009c09f8253004a002c00480a7005200ac0fb814f100625943f8816510121ff406a8335045608c411387ff102a38fc15f864b011a20346878969027611f424e84a3101e20642d081dd0c461b543ae878a92d3059409c89689a1f192c15f80030002129426484c310362044175855d1a1e039434386570d32071c08e4d0f84ea17044b7c3171c361bbe377896b8f261e424b4c3c709f6111406749658016000c00086430c9a193c328881b1032205c161859704fe091c37286690de20c5c17082e7023a039434c89578ef21a1a4a6c6430c9a193c328881b1032205c175893f858609fc1efc597081d053e012800b02c2029c0528029004e00ac09f825303ee03540438163029e054417c82fd0602394427184e5098e132c2d3887907be207c046882a90f3210c046887887bf0c7401283df1cb20712494c5bd0b822252345cd1108b6343a1efc027005214ac29181b50bba391434582551a75090e15b8275046a0c5c1ef824291531e1c372469b90a6023444745a7907e023443141f781aa021c0b38e350856138c27584f308921134227844302a224ac4b5896912de22a432480c3129a166c13f81f70512121c244896512e20b6419a813b05b601ec49f82bf081f091c18b83df8dca1e1c37842898c920fd439486690e7e1db426f840f0bc507de1158227127e38fc15f82470dca19a437881f7062d094e09f80d5004e00a40528161010e002400582530be20f7c139831b064639542d387fd051e0a2440188051c020abc72745a786460c6c14a8e5f055e24a2201c1230e3e1d9434d43df804a009c06a85a7027e00ac0048161014e00a412983df12ae0c642014e5980420d62201c5f10562100a4abc025004e169c09280cb12ae0b2c20149578be2255a5b7cb6f16da0cd24abc2af08070a9c40343df81aa38d42268e59063217c415882a712ad094e09f80d5004e00a4043800900160f7c129831b1caa049473183290646) (ReplayFast.packedGroup 6 0x2041d881810c76333a0cec3c703c6204429588170c920324407819f102604dc19086d312ca1ffa011c343033a008a15ac64d0bb22d9a121c8170c920f1c09b8813033e0324407413782ca0f7a073c0250016029c0528029004e00ac0a8812d03ee03940b0808701ce05140a3808b04860b7421584f30882112c22282eb05fa094c11381650606219c44a889104ea19242cd811d026e21d415a892c8607089c0b280e310d62194324827f0606166c0cf8335051221a4243883f10c10bf644382530ddd0b7611380d505fa0b741e3852b057e094c0b283e110ce2254324811d10ea0b3c17883350c9a176444b85bd16cd0f86071886b06060f84326886f0bb216ec5b343e182ca0cd417f82f110de21742dd823110d20f7e24c8800860709fc32482b505b20c5c43686f10b2e19a4372824685bb089c0b2825310c609d4181852b1116192408e8873059e0cd432782dd11190c0e17f82f1111e394443942fd81aa216415f82eb90b6038c42a825385ee094a15fc3c709860d0421284290762162c28485670a05090e04480d502c21e4441e83c7048610ac275844108961114425884f1092192413f859b033e0a244268487108a0d8c1c0807b03163322121c3c70112051c0a281610a56213c324827f03c6212c071869b057e090c327885105bb0b0c1ef424382ca090c27d42bf89321274426819f1091090e218827f0c9212f4264884d10a616ec118884105ba08ac41d82bf062e0f54379423184fe192418140e7804a002c05380a50052009c0158151025a07dc0728161010e200c11881ed044e396412988051cd604b40b28151004e02940b0800b00060004324827f023a090c4038097059e19e419a865b0c9e1a2440c80e70586165c218813684a7089c0ccc199040d090e13f864902ca047440382cf066a193432786531036206440a82e70b7a0b0c2ad82fd0c6508c606a81610f2238fc401894d02ca08c427184eb0e32206416c8969027508c60b28803129a14ac40b8649078e078c40882430462094c27d423184fe192425284bd0992204c40d85bb05d608c416e880706070adc2fc830285bb059416782ef066908c6175827f0c9208ac11887ff102a0afc2ae896e83c70f1c0f14243900605944a6852b102e192413f83c7102210c4121880f0b360a240cf847d1002204a121c817100a20442df83c702ca127427d84c90dad07de06a81611c6a38dc06180c50856138c275844f088607dc044814507c2089c16e840f0892090c13a827f14dd103e17b84a08487112426582430c922ac40718a6e85bb0b3c1788e568487090c16e82b714de166c20744cb94c2038c5484449949a038c52a43e182c2169c50e8a1f13ee28942cd827f0c920a240cf84871442286414bc36304bb0f8423941f7824a07da096c15101ca00ac0138029014a0584004812d04e6097414b8827125622f41488299028a266c22489c2852f09cc1478295052e215c40487f7129221f212ec12d06520c6c139815101ca03540138029014a0584043800900160094265898d0ffa1fcc04481450116207c4158a1b04ba0b0441082870526208c10680e30ad620bc22084c306821a642144a1b8c92192c41a85251065263614881891991259e191831b055125260a284498582192412e412f83823322096c15101ca035401580270052029c0b08009004a132c0968827125622f471a81470856112422789bb1386122c324812e825b132c0a880e501aa009c01480a502c2002400580251c6e1ff4044808b103e04b4415492d85e20cd240ec5850a0504b606a8e370ffa035471b812d078e0bdc41180e3105e11040f1c34106b104b606a8e370fe6032c4968825057604b4353866d0daa035471b87f3019624b441282bb03c6077440e492d85960aa20f1c22503c5248637e833c900312f427d479190021e42440c1f31bfd21e625d84fa90e3126c1c0483f897a0f1c190831f092a0d8c27d835507592006046808b1c7d129e17f82f105ee129a3c8c80d0112211a3a4c6f1062d078e5ac8cc918462d5c0f146ef81c6218a34dc805011220fa0f1c1e30669132e07280090016132a1f0c3e107c617762c684768997027466485dd0996079c61145dd9846060403e45a78b4e023404589488b4f259c0448a1a899701f40c58c20860718bc17ec6ef062d0546181816301aa009c01480870bba0bf40a8881f011a132c415415182c6035404384cb02a10be63c886730eaa15ea0a8c5dd06020bf417c830301ca00ac01385a710f21a6c0a884c70a5624a436bc5d919d905460b180d5010e054234cc5d91c5e175c2c583450849132e2658150894f129c440468782c605422eec0d5010e39522ecc5d909fe177232bc6450c922272294c2a30479148e3388748894f19141f944a18332099a1f9c85f10ae0474438430381aa021c0128303063639521f7cddb0d0d0f562f283718cd61dba097c12f06cb137c35187870e7d0c364d782eb13190c0e0b180d51c6a138c0a842dd955a294c53686490485067e23f819e84bb3934096425388fa126424e8813101e067e25383d4823b0b7412140e582c2029c0528029004e00ac09f825301ca021c06a831b1caa04743fe8809004a0ca418d8087029e2004046880d037234420a7c19b040d047619182730016000c0008291052a0a2c14c88a1124e249449c80c51262))) (q (ReplayFast.packedGroup 6 0x9416e87d107bf088c1e1857c87ab193c3268a8f0c8603140618a81149e12241b2c2c30c450c0e142827f10de030c52742fd859212442f386230eda0be63c3878485bb13dc199833105b90bae6e7852e85bb01e405a42d38b2a10d424485e707e21ca43b64297852e1944329852f09fe19343288a8d0c9e2a3c6e4859317550a5e14b82bf8b0e372214bc64d0ca6193c0a88551065a0a5c7338a4e852f19343288a8d0c9e2a3c2cb8baa848f08842be41518c9a1944546864f151e190c169816b02a2293c0c58597058609fc2a2824714e61b9c246866b0f12188a0a8c2d302a20afc29c853b09fa19343288a8d0ca6193c54784f7064e0c841558a6b052e165454088710aae060429741518a020542169c64d0ca22a343278a8f05a6293c2cb85010b622eaa169c5010ca2193c196832705a616bc12742d38a7214ec327864d151e13b427383270642032447382af08ee29ac54282cf821a17dc5b542bf8a7201743268651151a194c544864f151e0c9c190816b03ce27ac0c5821d058e077436a82ab0cda29ac35382970b2a2a0406380c910de239c0af849102690a5e5ed82a317290a562ba84fd0ae50a2e2768333064e04ea144c131050f1aa4337878d0c4509d602a835c84e72f141c48bd684bb0a8c129c0c11bc1090e329864f0a6e153a118c3db03fb001c390874f0cb907de287856c83c71afc0dbca8b0679067e19883210042006c103419d84aa2e3a0ccc3310642007400b8206830711641ec41518ca2193c0a3c24d0b6104de32684c909f504be24c813a825b0b8c13a8316823b08ac0c081c481cf039c15e82b9119d039e46482c711e103961e58358813b0d9409a40298642139c0aa40238056009c01480a5014e0584005802501ca0544096802304e60cb404e812f0ffa209c0a28147011620ac50d83c701ce20b40ce842b09d61104225882f106a038c0cf882310620a1c410859b0512121c4148363070201ec0c140e7878e0cb40b2849d088a13ec09b84c9098620c441c882f01c6208c1468287106a20842dd8231104a0c8c721409d82c20a4414a828b053202740a3808b01ce266c4d089c30c9204744b389b081cf0a64145829505220cb4139844d018a039c1e381370332078c4cf89df13a6276c32484350b3611fc15a419981c6269c4cc89a5135611fc21a859b0511039e4e6899d1346192408e89671365027614c828b052a0a4449289271272192408e89671c9d008e096815101ca03540158027005202940538161013a021c00580250046039c3fe8827011205140a3808b103e20ac0cc81b70c86193c3288e49106a032416e882c836f0b4c0b28a1b019220b40ce84e309d6110441780e3033e208c41882f7066a08940b2825d02760d8c040419981aa20840cc86430c9e1944724893f106906664108827078e059406a8a1b033220b40ce842b09c61104225882f106a038c0cf827f0b36208c418828905ee1224243883710520b641b18335075e07f4133419d905a0f1c09b81e31062067c4174199904e111441383c702ca127427d84c3105e038c41182f703320cd4112818283330b5c0c1c1831991039e06a81611c6a38dc06180c50856138c275844f088624ac4cd89bb138626f4045859b0c9209fc0cf89b9051226fc2438297136d008e096815101ca00ac0138029014a029c0b08087001600940fb8023101202240a281471086039c0cc86430c9e194443f887d01920b7443d419985a6089c0b2833505ee217c6648cdf036a095466940e7844e059442b84a701ce0cd4321864f0ca221fc49f887c81cf129c11382cf05b221fc323819907e5008e012800b0012029c0528029004e00ac0a8812d03ee059407280d501ce0b4c0ce81b709e611042258023044e0cd417f82f70bb2090c4338897125233b2121c2ff05ee176417540238112035404387911096038c011869a836f022c0a3814501aa05840438243036e190c32786510192094c15f888b111a221416ec43505b9094e12986510c9a176417c8867112e24a45b342f98ca21934175c0e310de21ac2dd8cec836f089c169816501aa0cd417f82f105ee14ac32b82eb057e223c4398863111616f413d80c9110a10d40db8889093212ec27d83cb1106121c26f83d50e810bae1698165044e0cd417f82f105ee14ac32b82fd078e04dc06482eb10ce225444b88751122224c21a8929036d0bae0718865033e21a2121c147011203540b0879103c6212c0648849085a090c321864f0ca2214442782dd8b2a122415ac4df1ce20fd2121c3c7026e21340cf86490a56213a0cec2d302ca0584043819d044e094c402824309e6110422583351022205c17f85bf0dad090e129880505ba203415f88110a56205c2df82b50486204216ec253100a0b74321864d0ca2194c40d8817102a12d417385bd0ab60be470d42dd84a6201411382d302ca0cd416d82ff05e2206c40384b505d614ac40b85bd0192203c21a82dd036e204c24c8878836f191423f85f909be06dc31742eb85a60594113833505fe206c12988051022170429586d685bb12d432283cb079e202c40a84870ab6137c70d81b792d61cf20cec161013a021c3c8819d09c613ac2798441089611144088817101e19240cf8813036e008c40b8811100a16fc16e86d6836f0b4c0b281b706690b761e382d302ca04ec12e83630686) (q (ReplayFast.packedGroup 6 0x1bcc3a08029130e02a426f84b709662b2c56e83b101f20544172831706b2085c52385690a5902a6326865309ee0cc419980b30fd613cc1e083591569027602e864f0c9a194c574865115ce190c27b833306620c0c076801101e603d400b80c5130e05442ec8add0166246c0ad827b05ca10c425985bf0fd612441648e19013a02a457f440f8c9e19343298ae90ca22b9c2ca859715ae031c52e43f383f22e0a16ec7930dd10316327864d0ca62ba43288ae7018a15ac56b859505b90c0e198832d064e0c843688e5685bb1934328865315ce03cc07a81510bb22b742df8bd885a70a142f181010eea08763a38696828f08642be412d8ca61944327864d0c8613dc2798331065a0c840a383590a5a14d410e84fd0a0e1434284854f023a082416e82d306062b9c3f68a5f14920efc0b08223058615f43ad866d0dea04b41348150860713cc27b83590a0e14341698321066208243268439060627e41b2cba703ea2dda181c6430b2e09fc20784a085a70c8419882090ca2193455b8a571452165c5c281f517a504d616481348517165c1b240c3818616541f486530ca20a2c008801306060fcc28482d30a590fce5c28b4d065a0c841378bd904be0542181c6530ca2193c2d7830309fe0b4e01f852e851713dc2798359043a13dc279835901860fa4196828b088638d407a80f302a209ec21a859507d2194c328864d0c860cb4181852d0a6a0b4c2078bc1023a128452d428b89e613dc1ac86530ca2033c29a83f3094d087632986510c9e14b427e855081871a6c24483e90ca6194432684f709e62b9c36280c3113a10dc06680cf0d4e0a2c02e837d00f601dc4fa87ed043a1b9c00784cb06b213f429646e78ca2193432184f709ce0ccc01483ad13122b3425b808b09be02ac34087428dcb1aac39e44cb8ca6193c196800f0032132c08e85508daf13dc19983310dad1a9e32686510ca62b9c27b833306620ee41e186a7159a1fb41be86d7813202c2369c6930ee21d02061c6c50ca2193434d84890186247416486d28d0319b434046d38ca2193448e865315ce190c27b84f306620cb4193832101da262436883591cae2adc07a8433077e2b7c259809d00ba13dc27683810ca2193407689890da62b341b18ae502162d6236ac6710e711b4e328864d09ee13cc1998331065a0c9c19086d106b202d472b8ab70fda03d400b808b15be0ce459746d18ca2194c01e86d081db139c199832101da054a061c6510c9a15ac0618a5f0b422eaa368c03b0a691b16328864d02ba057c48e889d0ad6030c57685a114bd1afe3aa86ab8f261aaa354c5070add1a9e32686510ca62b9c27b84e707720f0c56687ed01320eb234dc2eb0c9e194c2ab86510c9a153c27e8bab0b2a168452f86530ca20cb4733852e8d13172432dc6db0caf1de43b14633836606222d3c6510c9a169a2dbc6510c9a14542eb45a7884217522bac6bb0ae7371c11c414789e613dc1ac86530ca2193c29a852d094e13fc0a3456b8ca2193c06280c30b6d159e2df8adc8a8b1944327864d15d616fc57044e389be179c1b8874088570934065803b03110bae175842a88870cc419683270642004c00e8e5685d7093422182eb0042129c265c6530ca213cc27b8dcc85d7194c3288331065a071417544438ca619443278443099614b226dcb970eee2e1a26ac6530ca214d2221c6530ca2193c01f8442899713f42a7447d8ca6194432783030a5a032423e44a78ca6194427b84f306620cb40e283590a1a14b2250c597058609142f386e50f0e1db224ec6530ca214340dd852e893319c4342447d89fe16c20eec21d058e07742be8e0f0da1113618b86f30cd61dbc2f344498c861db42f3440f865a0c842868509170a2f64134824384ae0542099c2430266193c32985570ca2103c0c084438a9e13f429742438266193c326865115862b1452c842b0b2e103c1218189036a2f4c3268331064208245c281f51455103e3278653081e155a215c6530ca2193c2d885010a9d0ebe35187870d2104ce328864d1586193c56281330b2e10ac52c41338c9e194c2ab805d0c9a2b0432184f709ce0cc4190854f048614e429d813311fe01d43ee816104460f0c2be875f0cde1a0c0558087041a0ebc515808d157504ce326864f158a190c27684e7064e0c840ae84910592188c3c6866f0d5204cc1578477152e043455f44418cda1d6a215c64d0c9e2b143288ac30b2a2af432980c911fe0b24248864302ba017409a86a90cde1e34310854f0a7617c4326864f158a13b4273832706420abc23b8a970bee2afa207c331064e07aa1f9c6530ca2060429a43e18ce21b12181c6530ca2193c2d784ff0a590a5e21a85e682a305443268651151a194c544864f151e190c27984ed09ce15442a782970606135426d8431086a10f45418a8110de0ff42c880c5018e239c2d882c90b06188c2138785020619a416e87570fa2088c2be4303852e193c3268651151a2a3c27984ed060616442ca83fd15010f5622f8bc6860719343288a8d0ca62a243278a8f0c8613dc19983310606239c0ae849105920bf4311830f05060a143c2878d135e21bc334866f0eae1aa42be8135077e0f0c02e8a710fa2011405a43038ca6193c0a8854f0aa219343288a8d1512190c18185e70eda1dbc3ba86690cd619bc3c287590d2e0f54437815f0202) (ReplayFast.packedGroup 6 0x193c574865115ce13cc27680db01b22b740a8804501462b5c1ee8475084e15042e9861081470a1421e82c909220574321832d0642165409886a3014609aa022c0410c9a194c19084e701aa0ccc0a9898701b2036c06b865115ce10f402184510c9e2ba4164849102ba0a6c022807715ae165409886a516aa19ac6f080a58e560fc2021c64d0ca60c84273804101aa0ccc0a9898702122aa4022804280ef1934329832109ce010406a833302a6261c27980db01b22b740a883dd00ee109a051c6690b721db42f140a18cd61cac1fa4045864e0c842a082ae80871934329832109ce010406a833302a6261c09f807506620cb419380a1008a04cc1b486d70fd6019c582800f0032395c57881c50086226a022c35b0ca619341b1804515950286020813f01aa0494279832d0142028c71a840f08562ce2051c6530c9a010405b810709ee0cc4199807501621fac09f8b0500c2001c32e865f0dbe0424092889b0196036411f82371645028606a86530c9a0cc419683270642003c00d80191cae226c06d80d9018a2b740a880778a12174c28140458c9a194c19084e7008203541998153130e041c05b8141027e01d427b8331065a0c9c02287830f0a1e2433986690cd61c6c39f80a1001e006405a8e57038a1fac44d89e700ee1352050c64f0c9a194c574849102ba01d43288ae70c8613dc199833101622c1458e87eb001a0eec00384df072619942188439036d0116327864d0ca62ba416484910ca22b9c321832d064e0a2c3118a5d0b22093a020c6530c9a193c57482c9008219a43c284910c8618842f886a302ba0c9c19082ab02620a9c5544043805e279a020c64d0ca605743288ae70d22010444d843d050a03f2020c64d0ca6011452e876d0ca22b9c327832d0642010420780c7169a2b5c21a804304f6054413585830b5d010e196840f169a0c8432686510ca62b9c32185e30b7209ac0a882bf01e9010603a864d0ca2194c27b8333066202843f580b50082010c29a40a18c9a19443298ae701422b74218873f0d5a193c574849102ba01d432180a5060a09ec0a880ef0206261c25984df029a029c0518af0814b1db432686530ca22b9c0508add08620294378864f15d20b240ae8643064e0c8418b840f0bc616fc0a880ef130e0b7c1548aa8814b0c3c32686510ca62b9c321840f0bcd02863268653008a29743b6865115ce190c07b815104f6103c063829715ad011637886ad0d22193c326865315d20b240ae80750ca22b9c32184f706660cc413f812d11360514268843108722b7455a80a101e203dc4c3815105ca0c5c0a6808701621fac02280a481430cc41968327064200f472b40458ca61934279832d060e087c05089e7029a01144c380f11c69029632686530ca22b9c0a28439156a10c456e84d10d2204b444d827f0de21ab43278ae90592057403a8643160e03c407b898702a20b9418b814d043e02944f3804515e1051632686530ca22b9c13f864f15d2165c224412d84fe057421e80fc823b1d7436140f58c9a19443298ae709e6139c5a784270acd03ce3b8869281cb1bcc18b40c9855a2aa2061c5370ad902a629b856e8073194432984f706660cc40598039006e14d204ec6530ca237e203dc3310642053a03bc21f005e1934328865315ce0a1421e815f0c861a4c360876f01fe035403b81ab0bca06342dc80c480ef194c32684e706660c841a1801b15962bcc0ab808b130d01d632686510ca62b9c04e889b050a10f402e864f15d20cb4193807706160b2416182c7123629744f9811f00ea04cc3f583bd01e6009401789e7023a060401084a680ef1934328865315ce027444d8285087a01743278ae90c860ccc05484d709221224246891b15ae04cc064807b00ee29744f987eb0b2e086c0618029130e03942f340f382be040405780ed8d261dc433f40e582be1dbc3ba866b0cde19fc379869701560c5c0a280fc8187193c326865315d2194457380c914ba165c44d84f30036003c0728ab508fa00c457d40a98c9a19443298ae7013a226c142843d0c8602a4061801b003203b42f285e70b72164406280f281db1934328865315ce027444d8285087a057c2738333065a0c843ba866f0d2e03f40a9898701b2099c0a840c58ca6193427984e7065a0c84214826f15ba03740a840c381521934329809d113613cc27383330642055c4c380c5042e036c56e80f5085216e432686510ca62b9c04e889b050a10f40af805d0c9e2ba4321812d018600940768ad6842f1934328865315ce027444d8285087a057c3278ae90c8613b42738b4901fa03cc34885910cd21e1430f85f108ee2cfc22f8ae2818b02a406240f98cde1cba062c37d018903b608082d30d22165c07640f58ca6193427b833306620d1c00a8345159602cc55a87eb0062022c57940c58c9a194c27383210666055c4c3809d1136194417580f301b62b7407a836706d2031427e83450a5903d627b84e7068e03141d8853f06d503ce32686510ca62b9c04e889b050a10f40af805d0c9e2ba45a680fd0b2a165c3488ad701db297433480c90d4604d448d40c58c9a194c27383210666055c4c3864f15d2194457384f3084a0f7456b859516ca2ce409f8b4c81531934328865315ce027444d8285087a057c32184f709e6139c199833101aa004400b801f01fa02cc34987eb0cd6)))) (q (q (ReplayFast.packedGroup 6 0x193c3268a17142a17cc5878a0e80ef0c84196826909fa194c327828903ea2e4c12b8b0f00ed07be190832d04d21934169828903de2e0c315804115390b4e32986510c9a282c50b8a13142227ec2de855b17a907be190832d04d2194c321828903ea07bc5c9825702a2299c531862d077215ec7058394858f2e2416382d2841b0c9c19082af0a0e19341988b3d166e083458d850d0a120a9c5908b3b03ea18ac50b43038ef22482175c4db04ae097c5a142d396d62f745cc80bd059f095c5c742c797ae07d45c442c38c561592107c6510c9a083c16185bd0b76280a161c64d0ca2083c0a885bf14750afe3858565052b1de43a5428997aa07d45c3427f9b36065a139c4fd0ca6193c2a7855106de075c16140778c9e054453285f314d1010e03b84ed09ce11dc1938321055e141c0218bcf17960cc4190850d0a1208241398bcc8087142c021850709da139c23b832706420abc32684f706620eac13f82c70a1a14241048dd9141e285c315828884ff0c9c19082af06620a1c153850d0a1208245b382738c560afa021c05b0a0e0c9c19082af09fa194c32783310a9e15441b7811f03ae0744366873b0e220d74021827f04e501de0f6832706420abc27e86530c9e141c14a805b0a9e15441b7811f03ae010c388873b0d9a074c14381f50a1a01da14ac4ed09ce11dc5e78b5f17960a9c0fa804116fa0a54163c64f0c9a2a6454e85f315350b0e02d8e38857f193401c8a410bee285a14bc8c900ce1f1214ac4f709ce144c28c83aa851727bc2fa89f0808b381c0e9404386b613b427384771b6a0d741448043008315842af80408087194c022855b1422235c2fc804285132d8c22f8bd6850f2d8c1538bd6850702fc1ec427f8a32082213dc097000e370433c42478c96091a137c56306ba36b43a84233897e190210bc4c50845083e5038db7146d06de6ca81ce83430f4411980b283370f2c24a84fa8333192c2bd4157859218820a9c4cd0602190431f81358b121424729413382b60ed4048812d89be1b940a641058292118436a86b081b7161c1fd83e4813b137c36980fc807300e4327864d09ee13cc1988321001e006c00c8359013a08241b28a4a80f7078c0ca403f8a2a162c6d2403d86a600ee34286fb0e1100e6327864d09ce0c84199807b0022055c4c5815b0026005401280410ca200f455c83bf0ca6190c27b8331007214d43f7803b0446227c06d857b0ab20ec4107803e81b7193c326865115d60a1421c8041077e190c27984e70eb61d7c3ae87470ee61a5438385e501fe0d442dc8411025901ee327864d007a2ae419984f709e6139c198832d064202cc3f7807b0042007c0828157113e262c0188af3011202741078a4a80f7193432784f706620ccc05987ef007a194c32884e7064214d404e83b1007e066c107403f8c9e193456780411496157c0a9403d80f60d0c06e807b026615641a180410c9a193c09a87ef0786088c0b0865115d6190c19984f309ce0c840128011007e00f40ab89e9113e262c141843d0af61d6c3ae87730d2a179407f85b901b5037627b84f306b101ee326864f026a1fbc56780dd00f606640a9c64f0c9a2b3c3298a4b052a023459b407b8c9e1934567815301ba04d43f78653066613cc273832d064204140ab889f1316022c5798b37005e0a5403d89e882a7037402083b90c9a193c09a87ef04460584321833309ce0c84012801102ae262c045857b015a053e3af81458e8e1a0a09ac33309ee0cc46df40dd8c9e1934020865109e6139c19883210ab2157c525820f0886068400e80130042227c547869901b904ce27b84e706860ec2098c223078602aa06dc0db025b10a457040dd88520372083c5830207142428140f782ba0b24248828702690376327864d0a8a037457040f58b06140a06ec0dd169d028e051891711e6045c45c40a38146258c0858aa681df142c28140c5818a0a9c1508b98819319c435840c596d60a8c5aa40a79c2a15f2051c10d0212260a022c64d008a236a03bcb8916a601d615381d2808b193c3268a4b14820b3c50b4043821a2daa020c64d0ca60ccc03a84ed064e010409d891a808301d4327864d0ca62ba43288ae709ee0ccc198832d064e0c8402080d5008a02d472b87eb1136010c099806715e200bc4f382eb162e165c52e8e5b0aad010e32686510ca62b9c27b80750086193c57480770b2a21c456b40778c9a19443298ae706620c84193832d008203540228e5711360a1421e864f15d2190c17e40458c9a194c01280a715ae028c44d864f15d2124416480770ca22b9c21e8044814701dc327864d0ca62ba4164849102ba190c05140778086010406a86530c9a13b427383330642054c4c3810902162aa4571847708e6183430580771136103c6e48baa814f010c02080d50c9e19343298ae9059212443288ae70c8613b427383330642165421a80a702a6261c0858ae308ee11cc2f883d30c3e02963c4866b0149029e32686510ca62b9c3278ae90b2a0b24248815d0c860a22022c15d050a04041d7813080870d6c329864d00862b8c32686530642139c02080d50666054c4c384ad0216193c57482c90922057419381310d4219cc39a84630be217dc06440438c9e19343298ae9059212440ae86430086011444d80a3881e0a22022c0430c9a194c19084e7008203541998153130e) (q (ReplayFast.packedGroup 6 0x2ddc5c68bb107fa2eac12b8461140e1654504404381ba0cb41908043003e099a021c0dd0086083c21081c5176d083e328864d041e17645d841c5894e0e4a021c3930c9e194c280854f01ba194432684df007e160c2ec855d0e12010c0e28a4514860f2c5c641c5808600a432986510c9e156c38881c5145d1c462ad865109da139c2f98593147e28b41b184708e132e545a6825517090f2e2f983cb169609545bf455d8052194c3288a050ab607144ff44df8c9e083450484df0c562eda26fc20d17ba2e5c5c38b4f0bea02e45c7446194fa15745004073809201ca1e5c0c10bea37921c9c0a9174d07161a0852c81bb071405484df177e12745c18393166e194432980290a5a003c06e439387260f2c21a41c58ca2194c014852f0a5a137c06e81c308c207d40e28b9c88c312745bb41c58ca2194c014852f06620cb40c68435038a003c230470788821e6237ec53b06fa0da227bc04d03a1137e29d80290ca6194432784f709e60cc4193852d0aa2153c297835906fa070c0f540a98052194c32680a8861f058426f85e30d0203cc056830f02011bee24984768df3111421f83488def2c9c59584fa860b0c1419d46f5869614c2347c0bd0d1d1bce21c82388de3061c377c18903ae08fc29a468f85421a3a36bc0c10dad1bb617c87488dd7378c0e946e9811a02b2373c259017208f233dc1d70cf51b9612681888dc70b4411283348dbf378c0e846d784ae08e236ac23f03111b4e1f986ba86e30dc42f346d187fe0f5a337c0bd0cdd1b3e0fa81f919ee0064630469d8d3a1c4a362c2a10a891b0e6e384488d83185430882fb04650a3614685968a6b074c138c535047509b6138831b04d91ade05e82a11bd51ac608b8096820b12b4082446b88a20ffc356446788ce11ac27d46af9a3a07cc63d46ad8b1a0f9a353c3891c3e3642352ce2d07b119c622d86708d470a1c36646a183fa0f5a34fc25f032d1a7633381d08d3707e40e846998016198a34bc01b003e313234ac01f18a11a4e4ab80ea8d1f095c2a2468d83e6065a342cd9703a11a0e0058bf08cff1b240e8467d83e6074233dc1a5030d19e633186e1047119d6125818a8ce7030467c467186c238b433040e5843203922f2c1ed03a101ce04f800908621794039466f854219b611d81d30cd708fc0eb818a82670ba40994303860616f2334c23907de03a2332c23d0c821c4a2e1c6290b85198622d8d8c8cbf0e2c19f465d8b920f6c31484510c2d04160ad810485fb191c17e44618ab211820a9c64d02a5077632381dc8cb3057470c41578c8e055a0a3c64b028d179e32485e68c5f191431746318c8a18c230ec6470c3902be0b080ae81570584055457d8c9615f2080c15f020103f60af80fc81ff057c07f461f8c8e187a311c6470c45186e323861a8cab1d1c38346438e8e1aba003c6ed000d190637686e28c7f1bb4347463d8e761a7a316c73b0d19189e3ae87168c431dc439546138ee21baa306c7870e6d182e3c387148bdf1d3c34e45e58eca19d226fc74309bd178e3a084de8ba71cfc26f43178dee0c5a2dfc6f5062d001e33280068b7b1954003414982b605220a5c15b029502b60b080ac829b056c0a643bf877e091a119c64d046504c60b0813087bf192c1ef45a78052169a097c165025d02d60b480b4816705a405940b182d202c209dc165027516ee32686408b2f19442f7415582c605522bdc64d0c7d15ae326863c85af193c31341a182d2068208fc2d7023d15a611e853503a5148e18b84df0a461be22b3c3170df61be22a2c23d03aa14d671e86de8a330d8471683da89b7102422c84db000a37ca26dc40908b2369a108c0c11bcd082e105831d0421135e2c3850289ab03041eb44cb8786137c3a1875d0eb60f7a24ec0290ca6194427b84f30a5a12741ac44a78c562ec2250c58d0a0511f62ff8e2b0e2111861c983891665112632e80068887027c04a44399b3a1b6a21ac029178510ae22e83da875f09441ff827e86671bb433e430b9c46065a143c73b0cf5023e208833e80870c2c5c440298a1a010c2858028808713fc27e8dd480530c9c19082ab0086141c1e584e709ee021c1d88331040e194c328864d018a282c5088a13142e00a42ad85bd085500a602183cb075e065c35b87790d8e00a45e2839117ad00a61938321055e0ccc0438029011e0a1c153839116b5023e1e583310642021c1038947011e0752218c659000d10ae2838db8884f165451a440f867e171c38083f38e9e1d9a1eac74f0ef90ebe5bc839117050e4e1d78393177d0f2e0f983f287770cfc6ce86c6875f0e341c88bba87270e2c5e5436786ce0f545b0436788ba11645af42c7858e1bfa1a9cdc306c10d1e02c845f06c10d160cb8343800e198435e430b973209545a842eb854a0672169c62b058f1d943a6856480871424021428983b6074a021c50d008509ce20583068087010c28584fd0c9a13fc32786110c1e114428382890536194c3098b53170e2de402b827316fa11bc5bf80bf08120f6c390874f0d9636ea139c38904e50a263098b82841b0bac5a084db04b22dc20f7c40b07b5010e286804280ef1b3c2ff86ed0f01010e28483310642141c104820d064e0abc021835b065a09a406282c703de0b4c144807717062dc4315815104b2005c5a04307867e0c1600386fd0ef21952169c4fd0ca6) (ReplayFast.packedGroup 6 0x1d0c07a80a30972191414681690fa6059c43b88eb02b2088c1e183df0ebe1d840a28127136a14ac5498031087602bc0948744824f00bc14080af024e159a145c1690fa6059c43b857f0a4e14944da81dd808e00bc0d6cb0115fa18ac57c40f589d20c7c2bd856b0b9a14dc07a41818bd20196195832509de0cbc18f879105ae2ea428285f704d6164c08e806516dd04765ab8767154501965d4832509de1e4416b85f704d6167c323850516ae05a40b1815902ca059c3c980a30f3223ac43b87d3051a2944164811d136a14ac0e18065152600c4580411d843e00bc14085bf023a06b2032c1690fa60594475826b0a56149c0c08a9315420a2c1e0806503b91e660b1816516ae1e4419284ef05ae1e4c05185f50f311e4e19584f50b2e1424274831f0f251e663c88bb284d72d5c0b1816504d517de19284ef0f220b5c5ab87990bee2eca3cccba9064a13bc3c882d716ae13d419583930b261dc42cb8bb30a122d5c274816302ca0c7c2f980a30f2715ec2e581508f2304d43c8858d0f262e8a3c8c53909d20c7c3c8479389ea0594277816707a60ff406647918c2e36c42dd476782c605943b347878a721e1a3c6c1ed01351e1e2bf8db10d5218042a747858ad61aa629b857f0d511df628780f48ef3143c0a847778b16106c1f34759874e1cfa2e7c2230331148e29b8db086cf18ac2e443178a760df41b5421d8172198a0cfc1c3030d050e204819e82830e340fc80dc82630d9c31840fd82820f0c1118523062e04a40a2821d026204fc07e41418446050c0a08317043a03f2146c16312b6059417682e50146299427a84e9063e173c3ac828c8b5316442f340d38b5616a406945f782c6059408b810d0bee22da3b8c16302ca257c08588ee8727058c0b283928edf058c0b281670fea042c4034767922604244bf4765821212444c0476382c605940b3881302121fe22fac16302ca17e42fa826a8be7058c0b285f307270e4c4b0475d83ea1a3a33ec0530cf91d6e0fc85628eb315ac26f85ba816b08b405a474f80a202f4003474d818208c23a5c057000d16561c681fb0b2910ae29c8616836706cc0ea440388561174201474786d60f141b647438a72161431286148e831c4c1b044fb8dba1c7c11d83d9047e0fa406844cd899a15aa193c05907120c9c6c84435878a163421a858d0d5a13ec1f2473f8a7e0db239ec3d91c1a17f239dc1b50a611ce60b4816500fd07de31a81f68e6f05a40b1832f063e026c00c82088e6b1034129472f81f6007c21142cf800a0b3a395c40b04aa094a38dc71b00ae0134584872182d205941be807e8def1bdc0298b308def015427a84e909f213bc37b471b80b6015c5ae47198bd216c238bc6c304791c560b48167034a00bc0238aee8e23079c0c547098f7603643d045e384460f0c0cc40ed81da02b2044c08905d2053220cc3bd090e178a0aace3105e6055420c84c107cd077e0f281df05651c1e28685308dc7145c70146d58a7e0e9c1b4469d88160f5a1e4c3c9076312f41d8468786fa079c04046718ce219de33b838d072234fa33bcd4707163502338cc7318de0e246384653836a0a4c0c446518992193e17d856a837f06fc0c4464d836a061a31fc45907b51766264857a8a33116428c45b7881219c22d3c38d06c116561b08677012d08ae11582cd056515c60da850d0a650d061a083ac8abb014c00342d58aa2154c16a8557893e0b5a263c4c70d0d1476075833f0c7e1c1227dc43f09e7130c18c44ed88de0daa275c25501720d0c0ca44e78a820daa26fc53d0a0e2072253c41f0b160f8a24ec5430a3a140a238c5891c41119e2bf850708c20bfc2b644618a0e15fc2b84435892a126c1f2429189d604e41fc80d1019a0a4471a44278afe154a014c0290dc50cd60148466833700a40cd4319805213ea159c02906690ac61588319056510862e08564883b11441c1836c87970dbc1c1836884d709ac4c04393821623c20e7c67b039d0d9e383819886cb27b4465810912810d764518943021a24f2198c77b0bf90cb615381d4864f117c6fa43218172095411c426b954a042448a42658546151212ec053012906ce3518096833f095c13f40398366061a014c03903da0cc4190819f093a08240148383093a2e7421a8b76833f067c01c424380b637c2106c0c11bad037602d80dc805300a4329864d018507160d286d482a314dc28140dd8d3a0d7203bc13f012d00fe03b81d4807300fc29d8038815307ec0c9403f807e14e401cc0390052140a01fcbb7015200fc5d340c585f2174a01fc5f101ba13b427380c5007e2ec2020cdb30d9900fe01f847100822e82062c03901ba16e431580c50042054400f820c818b17c427684e7065a0c8413580c5083a11dc1f340c58be20c9c19082ab0c9a13b42738471018a0d9c5534041865a00e406e85b70642169c133818d0052193432885d507fe094401f80a90ca6193c02d81c517a22e4415182650a8a15a411e804103ae1b842ab8dad041f0dbc02141c580b6116412e8b93168602ec1ed871f0e1a0d840208a3c8087016c1ae403981ba008401c80a906c900e606e802101ba194432684f309da010c01c8a49038a00fc2c1820e838b2ec402181c4841f2eac1fe8426838b2ddc196832104d2090c5c640438726194c328864f09e613b41968321008616142c6858904d2))) (q (ReplayFast.packedGroup 6 0x126a238c6350c2d0f8623885de835706ac1f0876089db012433144e38aea0652266cd8b0125132e091863d0dc112ae20882590a39126e20880ea891b0e440fc813f03651216366867c8907101c04b447b80a2198a23cccef054234f2238c6290ac9119e34986da88c337b41eb445780a2001a22ac2a103a50c8638287250641094e204833c82271c741298957022603aa226c2590d1110f63208780850b116c02c8284886b015c5f6441d88160cfa0fec1fd06b91066205833c8807102419f43bd897a1bea040c1a1010101f60b2816900f90dfe2058df28273377c1eb408386fe04e4041439b817a08ea1c9c36d0e8e13ca065c16702ca032a1bcc1e903c20aca141c45b05050dce22d82a104190dc622d835e86bb02ec34e43219b1a107419f43018926126c1b5424184820c8217ec2410dad0bb61cd837906d10b7e19f841d07b50b162378181086a0db2160c45b00b2371215ec05b03a50aee0d281928573015c15086c31b950ade23a8046853b11bc18b428d87061bf2145c0cb1c760342142c1fd07b10a0602b866e84fb030427d4069886e01a2135c64b0995029e0b080a68367014c0d9424580ae1a3a112c0570eb9086e02c85b6843302fc20141278a0e049a086c2230219028e10c80a2808b016c02241f78a7a11c20eec53d03ed06b629b8460833314dc23341818a8213b20acc5891c39055e248815682570c04266412988a20ffc1f341278afe14ba08ec39103f609fa086c3c30156053c2e7410b88f6138423c410988220cf207ec49705ad03d6112820681a7079c0c340a38abe0662050c4bf0af501a608083f50e521a42032c4910c45011e5ab816902c605640b2816700ca16443a1804700d2047432480f50212256c43b87d301a610f405184b901fa0b14160812b059227bc5288aa50b5a153454f8a950142106207ec06902c604244ad816516ae01943a180d301460bb4023811d02ce21dc142843d02d21f4c324859102b203f44f7821b089903f6034810902b22d5c0b1895b02d21f4c07a816710ee011c08e8649050a0594032874301a6028c176843d01fa2a8425c85910a92152c1358a950922188c1de80c4821303d40238069023a01942c88b570ec610f4142810905fa09aa084cb5700d20564023811d01ea0aec3b1828502d2058c08487bd02ca01943a180d301460b8408581290a8e15244b9808500ce0a9c58c410b8c92029e11183c3014d03d60238069023a192403287430b222d5c0b4816302b205940b388eb0f5a1fe4458843d050a034c05184b901ea0ae415e82b7119a245446e854d0b5a23f44848371083103d6085816302ca01a44588b5700ca1d0c06980a3097223ac16f8047023a059c3fc8285087a05a43d686490b220564086821b044603d4466812904d6152c30e88fd05f20ef424685d2821b19240ac844c8217058c0b28b5700ca1d0c03480d3014623ac45882df008e04740b387f9050a10f4324859102b20a742fa844d01eb05940b487ad11d62d5c10d8223119a152409440d389d20c7c07a406980ca1d0c5ab84e902c6059418f806901a617e405180f58af615ac073c5830ef1034e5ab8069021a058c0b38165022e1fc402388b5050a10f432481690f4601943a1859109d2056418f80d311560ef424085e70ee61dd4220874507be12ac45980a30afe15ea069c16302ce05943f888b5050a10f42c885e702ca05a40b187a30eda1dcc17c844101ea22dc2a383df116501a602380650b222d5c0b481650ede1dc421e828500d21e9c06980e711d2179c3b6877305f211041ef88ed0a8e0e4c07ac4830c35039e0b18165114e12b40b487a70ede0a1421e864902b20ef424084e281a7058c0b28069114e12b40b487a716ae1dbc0238771050a10f432480650b22056422a80d311d20ef427140d396ae11540b1816500d2229c25681690f4e1dbc0238771087a1924032859102b2034c3b6877505f21d141e188ed0a8e152c1c980e70c45034e5ab876f008e1dc4142843d0b520192034cb570ede011c3b88285087a19240b4816302b2042c24287b701a60e4c034845f08ae03d44ac85470996257207ac3bd00ce174c305837280d3058c0b487b700ca1d0c2c88b5702ca179c3b9844107be25742a38549010a25641ae80691631034e5ab876f008e1dc4142843d00ca164417e404780ca1d0c5ab816302ca011c09380f50146034c2f98bb2824f1d0c2c88b5702d2058c0b28167021a045c3d187f101ea028c2fc84ab05c2034c45b82bd0c3a1e0c3c5896b088218bc31885b90ab20f7c45985270a4a077445040d382ce0594069404780ca1d0c5ab84e902d2058c0b2831f024e1d8c02381290c9606042b580a305c209f43d6822307be06b43b0875705f20a0415e82b7048a245213ec64b16ae1d8c2c8816902c6056408482bb0f7a088c1ef87610eae159c17c827d129e16ac13587650c450a062c8815902ca18742b3891504fa09162d588dc835b058c0b28b570e8603d405188b105be1d8c2c88159053a17d415285ab11ba09f43a488a90489011e09380650e8617a4023412982c60594488810912f9011e0b1816516ae13a418f856b01461d8c0b481670afe149c2928047025206b401780350fad04a60b181651186042449a412780ca1d0c5ab816302ca03d40518127154217a4145412782c6256c0b28b5700ca) (q (ReplayFast.packedGroup 6 0x772127c5891ca5009e15787390b1a39740134209836a14340d140dd8b161de206cc67d01af365434640279016009c27484ef055e11cc033c53d0b1a36c2013c24f03ce13a427c880907561cdc37b832f063e08240eb816902ca009c06c80d7177a2e0459a8b15071607cc03340d781b20cbc18f820902d205941ee80d7163e2c0c0fa806791a2019c3e340d7865e0c7c104816902ca059c0fc81d111a2211c3e386c700ce36746c98b0b1622064c38a834b0675009e27484f9075605a40b1816716262ee45bd8bc916620e440fd88470f8e252c013809f01ae203206cc0dd165a05045de402782d2058c0b38bb916f62cc41c881fb090a211c3e3894b09ba009c06c880d95ee00445a348098a160c7c274832509de0aa4023847708e61dc62c68e528e7313a419284ef063e1dc21eec389071a2cb2020c04103a1093e127832f064a1ce40f540cd87ba0332157c4e909de11dc15745dd816e2d5a127c36f03ae093c57a8013173e003c00a85dd164e2e6c2918808849f093c5c58b6d03ae002c406801d16e6121400b8b26849f2e2c1958165064a059c0608ba3019603341fd824e901b2db4005880d01722d12406c1d706de2e7c02d80070cc61c4c366880c8ee30aa43b845ab816e16aa409c24d01951e7e01a879e902307cc0c942af808e0c9418f82ae901f378c03a45d981721762406cdb503a6114414d80468bbb13a4277880b0bba13a4277847290170c9418f860c81bb202459a8b1f03ea0e2406e48098716050406e81f317011836154804689bb0004342422b831208ac0c544d388a2036a24fc1b50311118e15382a3198d0d461c0849f0aa10c4e2e9860d08c50c2619c835082631374189830909a6156c09848078afe141c29845b58b0e16d236fc3cd0aa513b627686de900b0a841388454900702fc331480183ea064a249c6250a721d0c30884bf092611ca3ffc2a10d9a1b8422a87fd82f208ea3fcc6b700ae1b0a3b3c0c100121212271c18b09c6061a3a2c493097e0c62345c051016e1d9a22ec68b0e8a116c22e8d608e8b35a422f8d588d1733bc673845919c9128e2518cd1199a116466544a38d16117c22e8d0a87270e4c6978cd908be34aa1c9c39308ba116466b43938e8a3372180c3010725110e38582c3852a0b0a21fc5070aed04ee251813a880f08e436d8d9d02110e4e21f83928323101c22141858322075c0d281848fef1c1439282de857302f415c4133896e04ca352c0bf0d4913ee02a84fa83fb03040fe426b82c209aa053c64b014d165602a8594858b150416240f78c8e03da051c3b901450bb629f82ec83370d540cd47f383e615123d1c2a1033b07cc0ce465b8b0a14e473042cd859a0aa2307c6250c1d07c609287f2823706d4069411584aa1e8a089c40b0182095432d8113023604540f8465b84aa102c06084490e9a196c38b47f58a1a150440e47f3847e03423f8c1c30311158e2b1856c8fdf189473646f584ae1a32296c57f0a59181e31285508adb36746c9833b0dea064a1b6c36d0c0e15b23bac5850ee91b5e12f868c8cb737ec08b80ea8227102c0898d8c8b8f16d42d7823f0bc208e432d85c6839f14247014139881204e41eb871d0e4a364c32081cf0dad14ce2e3834b0bc214ca3f6c2550472073c11e45a58b4a15423f5c1f5036d073e11f82351bee062209cc409027237aa0dbc1b7047e08ec36d86dd1b261b240e78192836f06240c581a503ae06dc0c947dd8c8a191c2fd47d7874e06b23bec53f0ef91c662c187188fa714ec0834203840606b23e8c5830bd216ba39ac2590e6901d602b80748f8b070c06947bd8a6e15523ddc6bd01511ede312854e8f5b079c12d47a788b636aa117c22f016510f621e85fe8deb069437a47a38e22034c271c23f034a138a3d0c05705421c5a3cec1f90659158e2bc85628f3314e440e4793868637722ddc6250b761d0a3c8cd931bb91dd631285b48ee704fc0fd89448c93095c6ee45a98892371c32484ea86cf11641b385a907b51dc623980468edf013460b476d80b201446474767827e048a352c45b0d4a0dc238bc2550e2d1d960fc81d48ec7075c041454784aa151a3b0c05b05461c5a2a3c2a30a8d1d7622c82a304851d2630c85548bcb016c1b042b78546014c2f242818e1e1c4c6e3866705010ab618f84ef064a0ab415b474588b634b23a0c2d503151ca60fa867e8dbf1af40ca432d80ae0cb2250c53d0941121602984848b57014409f85ab0891149e29385d48d3b071436b46938d92075c22a460b8d9a182a2fbc4490cc617da337c5830cdd1a4670d814d0d1f03243ce46898a82380a337c5e90b65188e126862304b517d638f85f50e4919260e282388c4706240eb81a51c0918760fa81d10cf6064a30bc5e90ba9182e37082808bf3097c0ca45f79b8e1b3414045bb8c1e0bd42dd45f58d92190414045f38a8212822f3c2a104aa36621a2c255068917966f18dee8bb3095433c45cf827e0a840d944cb899608f22e6c1d70bc916fe0258c168b6f013461244858cc612122d6c1f90dbd16ae2f781228b531c8c3b4457b8542363a2a6c2f7040d152612a8ddc8a8f07d45c745278bb60bec2ec437180b20dc2292c0590716115c3a044fb8716369a233c76b0b8d07c6233823c815f102c3304093827e025c04981f1015d13ce15181d488ab015c22a449b827e) (ReplayFast.packedGroup 6 0x10b432380c587720312325c9d91262264418789c68c3f10b42aa4617886603122e9c4890c35155632384890ba60be430d442f82c210bc2aa44e189c212542dd460f81c6028a17fc2ff0051178e0b18380835709dc0c781aa8bbb118424a8e4a8b6f125425d8084833711843a186390335146e28d8e52865f161429c85030a7218942a88585065d0d2628a841b069110f621e86e68b670e34358844e87430e841cc8085088e0f0a161c42503f20b0c36345ab83ae067a01bc0d3006e1a1a068c24d01a113660f984d90cf9169e00486628b43014c0548d950d35166e12b81948aef10246f945558782174a258c8e1120e1704486430f85d20c3a017c215005e1ba2186c4af09622742171c30d05ce0b8c4cb454d8a9a1e7c3ea454d806600bc43d44618b0a14e430740c38a0e030a207c0c10812103c19f84610b361bca114c53d03ba15dc114854c8a33000c00082550d8913e609f8e5e89ef0a8412144f5849601fa14cc24d093d033e12683fb0b0e16cc14c80ce89df000c00084e9854614d2273c64d036a1bba0d0c5370dfa0df40f38687074e06842a944cd837a061a25cc05b00ae16da15fc2bf089d11c62788e00889f01542d3444d8092027c26685bc814b029430f444b897a0f1404244438896165a21dc5090c2d10e633582b2884b014c3b243cf87160cea047c08f08721b9a1e1c58b07ca0f8c232841501090866028813f081608621cbc1f509ed0cae143825c862b075c06c43119c6631ea139c0bf0096002422441ef817607ba130c0bb04e5057e13b818f04c102760af848b013906ae1df803303550c3e25c80910ac21a42051c0a301220ba419542ad8772157c0518e0b072d03fe17284b7029900c60188279087603fa0a7c2ff0ad504062f1814f055903b61878311062a03b408043bd8b0e0fec1f1406585920192062c15d092203140ab437f8546355a096c4b702590a6614c844f1c69039632580e4855b0f0c15643798b16105c1f342cb85960bc403f43658182371c5d283d504760f642d085fc818715fc0614363871207d4121433580b61a12196c44d0dcd0cae35f814c82930a7c25c82a105460524347862e864b0a841518cf4863f102c65e43198352002c406430183b600346f184f6858b1b3431e81208567030411d42ad844602b2155c69f027e388a154c0b904aa065c6fe80ea852f0e342218360807f0a9c01f42678b1214f4238423187c60ef41f3422b818201541c585188327366c0c941df878e0f3c0ee419b859601fa013c02706010606013874482d3009c1154167804e066a0b2c0270589058e0138378826f009c0ef4029804e00a2066c027066902d60138136810b009c18c407f804e0aca03ec079016901ae1c1841c80c714e437140618c821fda02fc6630dc21b9a027c389068d011e22c835e804f009c228880a804f013c0238b0d00fa0df4013404790320334195816902c6059418f8b57008e00245c58af5001e004c5938b7304ce04fc12a88a500c21ed2023c4ef09f2013c02e838105562d5c02586630d9a017c5d18b57009e05a40b18325063e2e2c15482ad1036011c5d9881706c61e34196405f903202ec031805f00362e6c2058b57009608c45ab806300be006c5cd8819001201ac5c58af500261cac5b9405f80be1cbc5c5405f90322c9c5ab813f009e0dbc02f81d700c602ec0398af500922e2c00984cb04aa2dca02fc4ef09f2013c031805d0702206405d83d3019a13d4274816902c6059c03f801b173610942058085001e2bd402f809b0e3600640f680070b7a2dcc3828d93101a0cf40cb80330e11017e40c840b017605a40b2838306c60c1c487805f0fc90216006800916da067c57a407f80c6206405d807f001a00245b68b8b15ea004c5b9825509c501fe5ab881700d70a845c5406380c60f4c39c40638e422c32027c16902ca01fc192831f0dee20645ab804f164e04fc066832b02c60c7c5c5806b00122bd40098b7304ce0954031895280d7013c5ab82a1102d013e02782ab00d6206400d86d50e6e139c0c08b9b070611441bf8ba2809f009c0428b0d17162e7c0b4816302ca0c9418f804f16ae0aa4150829706c9013e0ed8b6d009e20645c580b9064a0c7c5ab82a90542182c023863d1b5a11441af807180e20482042c16902ca009c042432f8a3616ba157c45f0b550aae2ee88188323198c6cf406d8a6e3892031c16902ca01b403187a481970644218406b855e20645c580b909de0c9403582d716ae14ec0658555047e075c402406b80d605a40b2807f80fe2c32035c325063e0aac5c58b5710360abc023871b08a220645d9832f00d617f429d874880d702e43bf87810c7a199c09081d300d6198a197c05d064a0cbc40981ea90370a841518b68903303345a24817819a2d5c59385ab1689205620587f683c7078c0cb480d8686064a3e3c38d0f4d18364ca89cf012224ea06bc0d71bdd0ab6192831f08de1832066c80b055a058c0b281670f8e0332404c1f304891f1e00e87c7055a0cac18f82690a12162c281853b055d1f1e156858d1ca60ab4405832b02c6059418f81670a1a142413480cd819a03ea3bccdcb00161b0a397c2a116ad1c560d48192855b13d4274816302ce0ab438a872e855b142415686890e711c56195831f003a09a237bc4510c190f76361823a855b13a415643ab8afe))))) (q (q (q (ReplayFast.packedGroup 6 0x91c03e403b812202c447c87b11232236405588e4805f161429186250fa214e401d802f08c213142dd402f8076161431285af0eea0a4c19782d10a72153c2f687d1013a019401480790a06143429182230a3e03bc05a80310b2217c42db84bb0c12047c1d9842308520f4c06a8087015a0434062848b011a03c404d83f10e621cb424c8441048e1fa4522802f1131026e21b843310fd023604d808c818b2abc56a8a7f0fc602ac519408d82ba164424580c5044203cc3af80f907e210cc513808d0fb503164c28ab30fd2291457482e9011610cc322812c815b035424881570f061e243c586ab0c421104056824700fa0fc426884330fb2288c044896c80fb2b1c4bc8a7d00fa1f82056c2f30599021e06a8591018a03c4179815500fe021c10980ad120a246448d88f70f5e242c3fd84b5086600cc24480ec815b15f43aa875f0eae25ac0a282f9015a174c072810c815b1ea42a680ac81cb247c47282e7096a156c31840c58b22026c04880b1021a1ec448c808d11b102c630d85d3099e242c48088d3014622b2048c7830f161aac2208247120a238c45987af00fb022c07f403b8c4a14e42a785850fa20274291803b06ee13942dd805d87c611ca01dc5850c4a16bc3ba8293065e14e42a785ed0fa20274032802900f200ec281850d0a46088c28f80b5006216442f88085094a01f405884bf08da047c1c0805d02c6078416d80f701ca031404840f781ee191c25885d3091202443c582f9035611041df842f0f5d02c631285390a9e16142d785ed0fa2027404284610c720b34197407d8b0a148c0a984c108c101e61e6822d00fa01e400780b080771dd42c286250b5e0a4c19780290a721f44281850d0a46088c28f854f0bda027403280b5006204340808085094a00ea080c6250a72153c2c285af0bda1f4404e80650eea0cbc05a80310a06147c149850d0a46088c014810d01de0ecc27283770b7609a4304809b02022b6c5228a87130a2ba407185c1061d0406110815b0afa1d7c32a8147011b157c046810118d609340d48c62821b2aac53b8a2f0fbe02ac564403b8b0a18942d785390a06147c2a785ed0fa2027403280b50062043455987e915b62b545228433076e00cc10f808d061200ec056410d8b0a18943ba85390b5e0a4c3e885030a1a148c111851f01de153c2f6809d00ca02d4018810d02b71f6c3f387cf0f960ce40c7855f1a51043611080f30ebe19543aa8e09077204340a3ca331472289c2168033061104361dc855f011a0e54086835b03d504c630a84bf0c2103ce1dc857c816b14e42c285210a0502762c2852305b901961e2844b016a1182018c5850c4a16bc2f687d10a72153c3ba832f05a20a4c2c885f10262140c07785230a1a147c11182dd02b618442308029023e16dc25d83b3079a10a406a814701e20bcc03f8213006201944eb89e9138a26b446288370c8a10cc13c89cf096a0272032c5d300ca2302018c7890f1603cc220857d138220cc3e180311351056e2f8815305fe1314042842907660f3406a811f028f056c26781470eae0be430d89cf096e24ea0a3c147096e1f041ef89ca828f24dc0a3892282b7056c45f89b90f82272c4e389cf092210cc135415b82be056c4f28995014624ea0afc9311322028c4ea415b82b6174c2aa878308661aac495898f01121efa098c5850c4a16bc29c81310a3e140a098c5850c4a16bc2f687d10a72153c19787750526201c16e813106ee0214236819b0e860c7416641318b0a18943ba85390b5e0a4c3e88707100e088c2a7832f0b2217c4134815f07660f3409882ff02b605844e48933137a274c4f084b705dd05860b084af096624ba0b0c1610c3e273c4f289c5132a183419c82ac82c326944988991138e183c4ea415b82b605843d9413182be0ecc40382690b0a18943ba85390b5e0a4c3e887070446153c19785910be21844014811f05c604c4186864305ea191c1e085c11176268430b89a487831a144ec41319392278c4de89d313c2277409884b505df10cc2aa415f900e14c413482ef0c4a14e42a787d105ba16143ba85af05261c1c111850b0bda0cbc2c885f1010a129425f8611023e00a417186430702017403c809b07822724499899313ba19c40af80a287830bd407b88c70b8222ea17ac9e90b8226b2177c8070c4a14e42a787d105ba16143ba85af05260cbc23087430b760bd427285e285bb14e42c284e084d3189429c854f0b0a054c1f185dc84471b04177826880530bc401441eb80ba0e020d5c8df0b8223ea0afc2590172171a0a6c0bd1009031621685d30f0625ac35582dd0e6618bc0d580c502b6038c0a685550826057c1c38a30818b191c45c8987018a25d20d5c64714f2239c0628a888157088c0d540918ba603dc3c5890311aa1eac45788f50d02024410a83c101550396168829300fe0b6c2c880e503d625dc5698ad114f6241c0ad864700ca088413b82c90dd9039632582770cb218bc4868a3515b22b5c164815f0c26057407246598f2a1e5c17c861302be234c0ab8a328c972a044aa8a01061e29d20f5c2d1052601fc16d8591049a07ac02e80790c96238407b8a7e8c97038c13b87b9115a25ec4bc82230cb1190e32189d3134a24c4071864a8c871a1431787950f360be432185d313c226b449d860d139e038c07f468593c627a44e889e7118e) (q (ReplayFast.packedGroup 6 0xacc0bc82bc882f030466f42038706080a209cce3076f008419840f983ae07b407c42fb99ce104c1db8cc90a0a33ac2f483fb01b60ef417d841708ed10de1ff84511c2510be183846b06a5104e20983b688530e246c8846b0bc9104e2c58e52876f0edc673437787060d2c1bb43b788260edc664833119ca338c2148341077110a66768cef059a33a43158389079a114406d83b8884f015434c441399da0edc2098cc88847002c5f6441399ca016c00f8c9b19be0b3405c86e70dc2005434c8bec881b161c07743fd84b202e433c43cd88fa1792198c1eb19a508462c583fc841b08ec10686dd0b3a0cc20f5c1eb079a0f4c1088ce5199211741dc82cd19be160c2068ce306c60544674440d99de007c64d819d07bd101e6c9817110010f360f5821119ce33246728cef0b16148c67481f5059a337c18986c707de0f3467143fd883602843bb41eb84220edc6648ce50a7216240778ce300b607ac674838903ea0d9c66f86c7018237a40bd85bc87e3030405d8c9887df07d41c4836683d7016c31a857f01861aa41c181ed0ada1b1c385831303d60d821e8c41f02b10e8e0e783fb01b618143e84367852a158a16dc38909b5084667283a319a60f441e9810b19de11646768cdf05b6338c166821085b733b466f8257018233bc22c836705b6148a1f2c1750cf10b6e66f8cef05620b2c02d854514ca07b416d436799da337c12b80c119de33a41b3840d07c3007c64d43df803631621e8ccd3074633946648ce707a2338c6698ce719da33bc6648cdf04ae141467585870a460b4c67443d199de337c1e6c50519d6161c0a8801f19d2045464d42f98c560be21e1c1ad0ca21aa2169c1f507120b4c0cb43c183ae083a1dfc1ed034a1aa409386290bc21712169c2d30d710ee62828cea876f1dc467343a586de0e521d1c79919d6141466442db8d520b6c0d643a18696201a1cec2a305650d5e15180530ef106ee0dd8357100d0e560eb826a831f102c12a818e86470e440fd819285170c8c1454381847e127a1bdc2590172101a0dfc249037d0b1e6c88389058d0dde07b80c30bc2170a1b6c2a31ba50d160bd817d09dd009e2c583e5004e384a16dc4c905b50d0628982e6867307e40c8432f82ce064218ec0c10b3e168c39e431380b607520c0c5150b1617540c08e1282770b6409d430f8b160f0c23483e4846f0e7411b430d827e0954066430986120a841538d44861333841518cf0860314542c583a10a4d0bee2c380db092e16ba17cc1f505890bd6285881c845b0b4429d822d06d20e640d542f39a7a18ac69b42ef8a161dc2174c47f06250b9e2c3815085c71c0c19d42dd881613ea16dc5d10c9d06ae23481aa85a30dec1bb8084859b11e4165c2a70546337a0cec2a301720672162c25f058a1a7a164c25f0bf20b1636985c8836306c4006800917dd06c6614800b17bd06be029805718b1059e029805718b504b663681f31a2903961d181ad018615fc0d78167029e039409641678746030c0d7853f0e7e0da403681670b9603da0d7c3a3097e1cfa03fc1af036201fa160c1870312075c11f84ee857f102432f42ad80aa198a155c2570542019214bc39107761092149c38b09b50a3e12b82a301ad0a16240810484f310243fb40eb827e102c0754277851e0b2a0dcc4fd037217ac29785010c9a12742b8420f835a09ac1c1820e84d714dc213426986fa1b52123c05303e6203211cc38d03f2090a116c747045a0daa119ccc90466141c2848d051a0e089467c4237874a0212119c50d19ed08b61bd808484470a9c16142218d46097203bc05100ed087e0fc85ce842f0fbc373421580162f9a109c25107c1029612a80a483d70a6c228826683c3016c279408d83c2023463441e183e607e468f41ab88ca0212050c5e90202176c17d80a0830311140c0419b89860d020c7c4d51bbe04320b1c04d06010586249802e82bf02f43fc415d81720d120adc0b70f41055e02985ac82ab00242264153871a0afa01fc057007d051e02a8296828b014415540e589fe039209cc0bf058104c605f8284815702f4055412d8a82389208fc50d0e75045605c8546821b030411c41018b0610ea07fc0530d3503e602d81d081ef141c29640f3892a112a078c0b90fd903b6060813881cb14fc1b640cd817a132a062c0b9022902c605c8716815b016c1a940ab854208da052c2591a4500d66ce80350679028e02b8cec806b364c4ab80e9006a065204ec057017a0a841628da0813702f4150819081230f4436f408d83ea31f2020c05b0081022e12b8cbc8113111c1fe408788a236a203ec0570182200c3ff4079817a0304679406580a61fca02ec0cd0d5900ee2828d6a8063307c60885a1183100be01785850c4a146c2d7402f8eea0cbc2c286250b5e0a4c29c85910be2153c3e885ed013a019405a80310a0603bc291850d0a3e088c01786150c2204c40a982ff0466021403c82db0766017410b842907a6035408f803b00fa122c043810d01120fc4393872d0d5611041238985150e03fc04587e88113134421989711566028c51340878916057404382c902ae09dc052878309a210cc35587cd12a202244fe405d8b0a189429c85af0fa2153c04e85ed005e04c4042837700ba1852043c6470592055c3c5878f0882159c1238215043e1f2203ec0c502ae1e0c3c586ab0882) (ReplayFast.packedGroup 6 0x357a040c7c70e16364c0bb80a880c3020463d8061017a020469a40ad83e602b46c58097021e044412140ad8d8e1c2c08c8dee80c3018402580811ab20e2c0f980ad04f6045c19740a783f60e2c6ce8d93052a197c2108ddc810302040258061046602fc22b870508f61b8436686bd00a207cc05382470d1a0694128816101ea07342bf880702b207740ef819a839b351c15c8d7e81eb0b4c6a380f51a91058629c858502c20a6c0e681d702da181c159857f1a8d08ce05f845b0a4903d620483a10679018607a8061190a142c3cc8412823304642f240f58096018429c876d1a9e0bd40f9809b07ad01860308081809631e429c81cf08b6016c05f818d000e1c4c6da85e508e60dbc1c1826b0f0e066407a406180c2012c1198539039e0bd4172801508b602fc02880070e2636d4242836f03ae020473242e580a2200c3708d3305a71adc15c8d80846702fc6a6845b00a2001c38981f31b6a1794242809b06de0e5433b41d984a23772030c0611a9e076424e40618096018405f8233186a304c15686e1000e1c4c3e38c3905ca07dc61d8c3105fa30f2119c23318ee14e416942e5805e0fa40984233817e11e20edc5051ab90766285879880c3016402885be809701842f9804b0465018602580611a05012e0b280610096339a0b9c50b0be504366368bf502e634da030c0611992018420b806103b607642a081cf0dfa0c5c0868cec83b30ccc030854103b2000c2118c590022326c190840b067233a425a86d705c90ce608e825519bd0c8600a8ce283b3076c030854103b20ce405d8c59193600445f681a910221af438186fd0706100c190433980c2076c0ec81af18b216f40f980a719d2141c37e857f070615b2053c391014d0b960fb8cec83b307640608ce1003e0fc20ecc2df0dfa0e0c62c80a783ea014c242827b0aba091c2de879303b20b943a981a71b161d6c053825c85bf338c0728ce883b7076c0308cc883b7018461182df00c21504006833903b6013466f80c10862001c36487f7072e10246748ced074e0eaa19cc2df0667018400d8ce285bf0b7c060806119bd0b7e03082df18450c860e78cec85bf01842358c5885a7141417a8c7e84f7014c0f9827a82e7014c1db411380a60ce2030c06105a605cc02585410226341c00b804b1942179c16f406180c20b4e0b980bd0096150463082ab05a50b7e0fb8d0485a7073c6834173809633e20b3c7230e06102416f40618096006c67f404b80960a740b980610a820a340058bfb001e059a146c2b902be35940838d6682cf05940308173017a059c0058c7b0f460a320b3c541017a059c33186cd039e0ae40af857b092a361a146ccb700222fea0b9c061094904361c184510aed0186169854100c2043414685410226005c08683328227124c32086b6821b02fc089825508161fdc6e88641032a05cc086428d80c202fc2a0828d00fa002c5f182ab09310a3605f8541004a004462882ab039e0c82030c2d3051a150403081cf096234ea030c40b017e018224cc1cf18010a361468497802e32c2199c1cf19790c862378cbc851b012c1698497093212cc2a08321039e0ccc02b8c81027e07cc14680968643102c2a0832089671504258c1770965126620580bf0a82018224bc057017e0634658812d00220c645fa446f80223002030c74b0641012e025806102ca30da030c04b05a6150405f8c31054211bc0d88011183609542058061047911be03e8c308097126424b84b103b6012c00686630d9a0e5c22a8d351a6e11bc3ac449785a61504006804b017e001c24988030d9a076c22a8496896b37443fb44b3892637442fc449d8a0a359224cc5410932304c636800d02be0ae4640810718fd12662a08499186202f424e4499893211ac258c0bd094b059469a44998a8202fc24c8c31093b0aac0e78c3c893307cc05f8162892f073c69d43bb87220eec1cb449589be3612239c8030d9a12540af847318e5125663a857b1929124e20483208897145434442d388960b4c00585410a16207400a84918a0a2ffa169c44b01ca0b4c2858541103a122c6b582b91a6d122e02b84728913141463f444b8896150440e82da88fb350c6be82ab191111e60ed848488e7200c35e846d8d9a20040b88de888d707cc0b1444d890a05c4123444b8896141c6a8444b8a12111e69882251aa911162848507080d110602883b685a70b4c28581651a9d10ee23780da880f35046bd8809190d0b6e2828d5285a7150416d881d0be6101c16944138a0a324a203c5410d12207400f83d7044a179c66143d78a0a352a1dbc1a90d321eea16dc541103a17cc16d80e50a0a360a16dc541103a0b4e2828d78828f07ec0a3408781b6021c1de420380b611641c481f506c20104203870a8327339410181930a16141c284850d19a633b46748ce319be33bc12b82d28327339410185070a16142428682db1992334c6768ce919c6339c1c4805b03ea10246c881930dfe05c4394433180b60bee0fa815c85b733242828ceb057b0fec017422b818202e464f408787fe021a101c2fb0662339466f83b719c6080c677801d1936102c115801918b10a4e22c83528407093c17d833119ca104c67682bd19de0a4c16d84db18b2080c67442bd85f6104c6648ced082e337c20483d319ca1414675858502c200bc14d83e907ae1c7c39286c90c82))) (q (ReplayFast.packedGroup 6 0x97c29b818d025a0b121cac2af01620ccc02a818d025a188a199c0550172095415686bd0bb208fc0c2406d8b1601b2173c6670cf90b1619a857f072908461248188830b07cc0c2848483d71da435e83a281630bbc05881eb05ce0842058c0b118da0abc05882e7003e038602a8d3b196234dc179825f071a07ec162879301c20c2a173c1eb028f161c03640b18a1602c4173801f055e314463e8115190502c628581eb05ce051c1578055003e0d6c199825501610cce1998ca4816302e43c980b0828f007c02a82af028e32f46b681fb02b9051e02a81dd017232e465f84d3028d0b9e17381eb83d60e9206fc44f0b2a1c2c06f879083d70abc1d0801f00aa045c0f9815c816302c40c68d13054a07aa08bc11719410e960928cf88747097c34f83bf0bf10e862448c6086ab1af412a84eb032e06940f68807024e1aa40d683550b2e0ea418d856a872f13d40c5436786ce3422157c021055d0e560eb8740855f345401082ef055e007c65542af9a4a31a41578cd28603039418040a18a120282114c63504510846284821084ef02dc24d422b817a08aa0cdc3c70335068601b81a0844f089c13b403d82d600f2114c50f04510e3e05e87fe8137015c04d406180c233da1c3c2a50cca0d1a1b3c5051ae50abe15282ae867334141618d06866732a46538c4d05460cbe1c682c286470f040e940618a0a348202cc059017e0182038c07103a502ae36180aa86430ffc1de43138b7a198c6c9846c850f14241f7427f8712050a13ec50906cd065600581a90182065211ac1a9001613aa0e3c4eb02ea17620cac3190cc61ad435e86cd0dc206540e38179046a074a0e3c17f038e0aca054c38903ea09fa053c3e90da101f62288460807b012c01e819300fa02a413e800b00020a1c18980a717f10a1e0078286851b006c619427d848634d2054c321051a012c0c9803d015202f405b84968153012c01e80a900b202b42c685390a46073c69b815f1ad902a605480570cc61af40078bf90352200413e432180fa012c0c98d591a6a016418fc0bd05cb198c3ff428d863e0bbc025819305ca016403e8d35051a026c29e81f51ac50c7e18f8505057a354a18fc07d1a9d0c4e007803c85fb02f46f18454850f006c5fb407d80fa0a1c02582f58486064a03ec287009601f40c942e58096353429c82f503b50a1e143803d05a7002c155c00f17e90a1e0258193050e137c0924287891634da13dc409063d03e60d680f904d509d61c3838f08660ba2137c1ed028509060f9825702f613720efc2e5196500f6025803d0325074629c87ef0c0e0dbc2bc826e80870e2c02a857f0a0e07cc2b686c70e1607441d2804282c315e43ad40f58a1203d208cc3890f4d018600387130f4d01761c68274807b017401e806102c2016408c4161807a077a08cc48909be021c63e40ad871210ba040c0bd016e313a02ec061007a0bbc63b403d8096018401e805d001602045fc8051014f124404384df17f9020602e803d00c2002c1778bf680bb029c040804b00ba02a605e8d3281030e2c04040a780ba00f4030804b016e029c0d480ad0152019c6a88111803e32e2054c05103f60e3408880a8815b0bbc6a640a7816e029c03380ac814f02dc05341118d7a0a1c6d680970222113a056cc09003e2faa053c0a7071a0202053cc05003e2fa202ec03d00c202b405380510b7a364c02581190352166c0ca84eb04a20aac65a805d07a2357a08cc05100960aac02885bd1b26046426f81608233302c32482d3181d02b6030804b014e01441558d32814f018401e804b014e0bbc05640a780a2019c02e409381520c8c35e83ff1b5a0f9c228844e80bb2fe41db8d5a807b018413d81190482003405e802500a21634189838b0022029c17e813f04aa14741ff840507c60fdc02e83b302ee065435e8703050e0f3c01e809285fb32f41d181178a0a32ea053c38b0b1a029c08b82fc8627202400a8d5507460b6a120c06104f6046402880bd0556090217ec5231971090600882d304810b9620f8d5483bb16f46c9825707ca166a08bc0bd03b9029e1c58257017a01440fd8b8f0616029c08b870b089d0aae1c5842e8483014405e85bd1b2611246e382ab0482152400a840709be11f2155c2e500ce02f41558cc485cb014405e84310d9215ea08cc27b009602f408c427b84f601840258d3307160634008812d1962051469d82d38a121dc213ec0671ab50206028808084f701841778d30815b014421886c90b7a362c003871303e61dc418985b3088902060f980ad04f6064408b835280c30204030824382f605f40a64081810231b20efc04b18f1077609f84aa81eb17a408083af0bad0206040806100162fec07a808100c206343578519002232da07acd350103018402580f5010101de03b8e27083907360bd817709b105862828c0c81eb03d40b0838b08b605be0f984f682c303d4005800317f20466150806504aa004465a40f5831a34cc096838b08b601042f2816f0e16364c408408181ea020403081190a7a0bd40e7800b0006049400a82ab180104962828d388233116c69881f3054202746f7810d824a1b2413e40f58102018402585070006093c07a408180c204342c4804b0232020429c80ef1aa104660058d4d002a2fe2086c06102320054005800318020aac0864119888e101a07acd330556) (q (ReplayFast.packedGroup 6 0xe9204ac62b08be02521d4c50d0ee102de05b80b9198d0d4620883a8858714342f9407787220b0a015c0231a0200ac6508cf9017205946848115054633dc03b800100323184367839104fb0a5c0d980e30a8901de67c80b900320d42015c023005600040b280171a121b3c00e8c6119ee33e41c882a303aa0ce413e86c6805733e400e8cf703ea026c66440239a0a340c01580231942003c630807719910ede1c8830680570044011cd05005633246508d03004633e42f3801919ed00ae00b8bef18c2332467c81f907220efc15084250d8e36746c5802a8323118c0c8402397de3184650839100a6008a1d4c2a301610d563398d0286a333e468482af18c10b76228833a8273116c16e407188b602fc02d800904e6169c09c85ef0d9a01c219dc41f1c2502a6208825f0151025615383cc8047008c1304077872207e403b4023872207e4011841d1c4e0252015c33b00560972065c00901950d2622d8192868707d40cb42f988220be2111c39104450cd61c88402865b06ac168c3f7061d08de29d823705a20da20eec15d03b90c062bf835104d50bbe1a186f485d70a8c10f42df81820912136c2a3045901b612a806c848b1bd41aa8342846310e40e941c589da071433c422d84aa0eaa02ec05d1b5a054210ac6411ba21a742cd420b995600f465040038036000a0b9c1ad029e030a0a3cd9703c104ae02d805719c901b605c84e303ae0cd2001c06d0256000c6368021000601b40728230816318ac196400380da04ac0018021028e334c1d48cde80070084058814700da0394001808d059a007c6558cb1017a06da095c58b0a2a07ea058c0b10a2a106c2c5806d028e1ddc1f1846508d20c0437c822c8163051c01080b11a4634ec0ce8d7481630cdc001806d01ca051c010808d01aa09b410582b101620b3409584c7142e27ec2e08a0c828f05cc03640b1841602342dc8245042a334c05882de80db01b463c83b700da0bbc0a3802100da346a0a3cd33033a3582058c05306aa0bea001c00301ca01b4680806d000603940a381da8007000c058834883f714ec28140b1874a14ec206400380420bbc0018d050162317463381150d2d02c66848cf701620f3a088c8091a0d02c60fd80b904aa2e3c1528cc880070084177800318fa35bc088819d1a3d000e01082ef0006320c00f8c69022a3142001c3d70042000c00f8015016232ac64d83e117cd02c605c82ae8007000c00f80150101000e00180150162108c0fd82ea87af008417783d687c302f422043bf817a0efa1ebcd2507ae007c65f43d78bce33ba1e8c4430a5d0f3e00f8ca080bf02e4151805300bd0efe1508112869301b46998349076f01b400f8cb486930084177806d1a36356c08a8d60855f0a8c0894291994600f465642459a76337c69b8d1504be1dca118cc8118b202341228c68843f07cc0db4215814a04fc4a2406d85de01b20c0c38d043d03360628c5081030854650406d802a0d6c066858b003e106c03683b7010206ec1f182910eee08c423b834909ca060429580d281030edc1ad80cd0b16106c1f1877704621bec1a484e5030214ac06980cd0836162c28a877707c60d6c37d84bf0bbe094400f806d00020abc1208213010207621dbc06d01be01b41d982f50362033428a858b003e106c000835b05220ef43bb819308ee12fc2ef82510102045a1d9cd09075f002c60143ab8ad2075c27143a999de0a3c67641d983b22fb2066c01f01990e8e5f8800918590bd667c800b17e9054e3418cf6819b0334628801502a60334036802118d231b406281bb982600245f14153819a01b40dd8c6918c232040a98c6c83770d6c17a80cd03260e8c62f8c6718ca0a9422f843d0c5606ec63143a3819a01b41218c6c85eb033403680df97c6002c63040cd81be32c406f80cd00da0bd465e83558006095c18a84e285eb037c0108caa855f306c0048be681bf037c69d82af04be0b3406b42af81be008468a421397ea002461840df802a037c066806d04260314120cc03001230fa109c19d01bd07ae6008009187907660048c2281bf037c0108d2481bf037c0108d2281bf01b400082590102008466940cd80da033406f8cb082bb000c12b817702fa15d42cd40df81be32820a9c255000605dc0be85750bf1037e1ad82f48163008405840cd80da033406f81cd19f1037e06f819d1a11037e0ce82411ae9020609f82a501010336010806d19ee02c600a86828103117c066406d81be1a5402d80df02a601b463982af01aa02c40a880810cc5054635e86cd0c3901b6036815082a7016c05880b9055e09542d4415185de0542040c08118ad054615780df02a231b402d818d011a05720a8c51102a2161c15780df02a602e4636415380b6198c0a9866306a9054e0f58c7481c3145412740df85de084c06f80e10a2a162c20d82af022207ec3bb8451089e054c38586291b2607642ef42c5817a326a109c51101c2162c0a840e181c2037c0c2c01f1961038606f80e1017a0f82070c2af055a1af437a82b71ae9037e0c282c5055e0384109877708a2037c69b42138b16106c28a8055055a1d4469b838d03f6084c3c9439589d606940c4823f0bb1038615782c5030a03540704185855e02e415686bd00aa176411f8255030a02c2199c485048f19ec12342c580da02c415783331a7602c41ca82af0666) (ReplayFast.packedGroup 6 0x39410b80590326128c00a801f00a1016607280550326014c05f80e70221015603e8cff01ea012c68080f50096015400a819308b6016417a8d05071a05ba02cc0591a09044668382ef19f1015607a804b002a04e40c9867300aa044417a405185ea3284150805080ab116c02a82ad089204c437085ef07d207c467c413983ee03d2080c1e903ae121207ec1390bc903d61d2807d19fe34240ce801f022d01f610b807d1a0502de0f981e080fb025c67b80f500fa03f41c5835b016e33f207ec0c1071609ac1ad834880fb03d40ef802301fa18d403e863509f60ffc08041df99f20e2c68481f30eb903d60ef804b19f6077c02580fd0b0a008c29e80c101ea343412b86f500ca1af435d829b0e460fcc13e40f583be025c07e81f30b0a008c28786350bd203d42eb83830451077e07e825303be340401185070a7e140c67e857f03f2374433388110cfa06940eb85a5024d09ae2bb8d0684a73404011877d01fb086407e804b012e094a075c40b01821c0c3168723083a106407584d504ea0f6a07ec2171a06025c67b809704a60e940608023042e14fc684852301fa163c029826b036206740088ca084d7198c35e826b0706030c0d685cb03da09e615d812684d716f42bf850f060a0d2c2b680f703da172c354425d84ae103a129c02319ee010c68042338a7e162c710405180a20c3207ec57f06fa03f418b4219812e33da10bc0030212025c06e80670a6e141c26b83a519ee077e684828f1a0d05860018cfe82731c2c6c5825c821f000c6ab41058006338a058c53b04f1025e04b80b119f101c61508070816302c404b8c608163041404b810f016204e400e801319420ecc68082a3071613e40c94139812e043c058810503261d3c38981608163041404b8023027233240ef82a1003a32840588d0683bf162c0ef41619a1205846804139812e340c0828097021e3424151801d19420864664410f820a025c01182e1012e340c0828097021e34040c98139003a3282087c3551a063324011853d021e004c291857f07a206c2087c0230a2611ec3a787690e0a1a240878d0683e30a8409081f1047502c610b80b0844334d405f8cde812f004c04b41f98e0a1dac08741e98afe14dc135855105aa155c16c828a821f1024201837704a5025e04b82f5012e043c66f4113865a009a087c09718da07a404b810503f2044c1638321021d044e08982c683f3041404b81f91a6608cc69a41f9812e0a5404b81f908f61b3469e82a700ea1e7410581d71a6e30c41be826a83f31fd40f4410f83f20e4402b8297067e043c714411382260ea416640ff872207e411080fe858f0d0469b42bf9a6a0afc69d4295817e34d20f4c125012f07a4211809683d3090c04bc0970292316207ec26b0a9e07a407e414980ae0c7a04bc0970292064a04bc105012e052414a858703be10ec67782a319d20c8414b429582920ee20efc5130a7e140a04bc14919ce0524082801d0182157404b8ce9193614fc40a4149817a11ec1c740978182014c2de8d8b0aba1d4c382839103f2044c19a82610aca052404b41798182339a0b0c38b068d04161e980211a62008463b8013020a0b1c010816102f202e46ab82a31a9a0b6c2c383bd03be148c1978d5082f30d5c02a8bf71aae0a8c21386cd0dc208ec0bc81d2820b008416e801300420b1c0b08357052a353c2828bf70016116402a82ad000e0d4c3a686cd0e4a1c4c1c2818306be10b424383f50e5a189c082837486af35dc602800b00a60a8c17ec6630dd61b843fe42c780420b1c05e80b906ad0b1e1eb82fd00260b1c0108161077e1bf418b84bd06fe014c375876308e90d5e00e8c9c858f008416383d705fa0b760608d4e858f004c163426580a60992163c29500420a8c10582dd17c20d5c157801d188a310c60e877d00be311a14ac02102c2355a0e8c05b0edd05861638d310cb60b1c1d241418a720e340fc805303a2075c07f81410d8e0dbc14a81610f6d0b1e16383d3804233fa163c02107a60f5c16380211a9a00bc0c943d780420b6a1e9c3a91a9d0b1e0108cff00420b1a1e8c31706fa180c2a743bf80162fda105c00d04150ce60068c3e8647000c69842fd8a760bce2c38e4685c3144c25042dd801a002c5f042c78fea0b6a144c00b17f500be22d80c1005e0fa435283d906de1c7c34987ee84fb102432e427780b60c8a11cc2f31a75086e02b82fc820b0a8c082420b809a378c0824109804633fa04ac38901290416026828881bf1044299810881ab0f4429840cb826e154a02cc38d00b102de10d81928163096413b40498092032a015c4110161008e68280230056035405b820b01be07e42c68cf904721ab41ff8297058e0a6c314842a81bf016c1ad8c4d18be02e405680df0326179c0098c5c816f082c06a802b18c20e2402d81f9194233e468480b7054609f206ac2dd01aa082c01580230be2016c1c483d319f231840fc82390d5a0ffc14b8da90d4e364416382e10542120437f8105090508e61ad845104720a840c942dd8056082c011838919f2342463082a306720b7411c420b8056008c00b83bf07c2082c1eb43e1877e0ea41ebc01307ad0efe02d835b00320f5c1df8ca105ea0f840a9420b86b6082c67c8cf707c3179c0c943d7994233e4684811519ed02de05b8ca0877f0d6c0c98389077e02f421743bf810e)))) (q (q (ReplayFast.packedGroup 6 0x30400a82b700122ffa02ec0f5008200a402e8c35186e30fc0c88c1280bb00a402e8d6918f6353c0ce801f196d0176060805d054601b422c806e80db31e46a682b7002a00245fc405d805235846418d57002a300c10c87671ade075c00f81e8808300a40208d731a7235946ae8459054603041b181b7043e35ac0f680cb18fd0106014805d186234f46998d3508b2010401482cd1a6634d40148d3d08b20d8c69b809d019501060c68c6d025a0e2c02080fd03ae027c0cf8bf480bb00a402e8c35186e30fc06082a30fd606dc10f8c3903da032c609405d805202dc070806d00ba00a46b482a31ab21fac0db8d6303da032e07881ad0c520e0c22e83cc80db00a405b80e1009a030407680cb00522ed407680c100da094c677406d81ce00a41ca806d04aa09040fa84e3038635bc09b8807024e03c431d844281db03040148d61023a0a8c6ad81b703da14dc07380f1035a0e0c1cf825d0602357c31d813681c301346418c7901c231ea05bc02901da03046b48d59008602dc1478d630d8e0a1c6b340ed83e600a410f82a31ac20e2c0368049197e004460140e18182032e22c82a300df0c741b285350e1e112403781c08133032c37e80990d0d022e6988ce303c231da014c02902ca022a068c3fb01a1022e0148067011600a40018d311aa200a4001853901d9022e29c81cf005204ac0708d33011634da070c12b01c2022c6748d6d01d7095c0f840e199ca356c1128d5e811705443818dad085100a604580291a6903664038443024d022e06c801b0052063406c808b01c234ec29c812d18da043412480ef01d634dc2bf80f301860e0c66f8145030903ae636805b02a236b43e38cde81b3022c0148d3101b2016c0758d3702a236b408c8cde81b300a4698808b00b631b429c80431a6e054438181cf057d022e045801b011600a46998c6d01ca014c69b8151002a02cc10980d88167005406986fd0d0e06f41cc80b281b30884331408b8052022c06c85391a6234ec6998409002e32c405d825f0fee37440cb834303da1f5c69b40d98052022c6988d3b1a66032c0148c6d028200440cf8cb103ae097c06c4141842608840298409076e15740fc8d36821b06240a0818a811716246998541020500a608680290116359c114801b18f5022e045801b00510436070802881ef0e5411682a103b1022e014810d018203dc0ac80e103ce031404584e282b3016c00a80c101c205a41ca815882d3016c0f582450375043601480f70219044600d80f4821b030408681110036112c0b480c500a631420b4c0c502b332f41228c50822304340628cb4821b043400d844b01ca030400a81110287014c0268c1282230634046811104ae138c0cb81d70cfe1ae2088ccbd03d60bec6b6410d802a32d461a816917f103de00f80288197068437e868707920c5a05ac1f50712010202ec0bd19cd00a601486e5049a161431280b50b6100a602e80eb0196017428380290d1231dc6aa880919c500a60658d4f00ba039c0c6810d03da00a4088819905ee11c407b80c104ce056422883ff03360f6c403871d034a36f207bc597024e03dc0e183c706b1044609b84cd040d032e02e80cb01d6141c63d80431ab21a2413540cb819603ae07380f10c6e04dc0c3818b037a13d2065c5070a7a039c2f880cb06b61a24281857f034203cc2b780c3070609bc0608c81187a07cc0758255197a012423740f38a7a18dc30081370aa103ae6408053187a2eb45d780c10d1a071435e81eb01d6004465e40cb81ce032c08681ed01e6095c20482150286078c3b5837681e7357c0218c808197030429e80e70c6a15fc08680c300520e0c238826708a203cc6f980cb07fe0bdc0ac410d8afe14f435481df035a18dc1d683c5019503c604e86a88053039c1788111044e00a40c3409d81ce08140ff8137072d017602e8d511a9e02746a6854101db073c6aa822519c5027667181f508b60a842bd810d0139017602e813501da358c6b3822519cd03b607882471ad603b46b64247818207d43f582a1023a0e2412340f18182150400b827b0fee3744320821501e232f2129c05b0182116c2fa860b05421984141863d1b5a06dc091840107da1e9c099835e823b03043f582a119c9017602e8541039e047463b805304a504762a081cf023a31fc63d8c8101db095c0768409042a1664233411d8a82073c08e826b9ace08a64048ce6823b08a412b880908120474674422983c233b202ec22900ba04d463b805b04a7353c16f8d5480bb08a42f8813500ba06340468c7d18f609fc640405d83e601b40f0838b00b6094c6b18d6702a2017412b8dad01ae0c2c2f2829f0509094e0f081f30716091e0a18cec8453353429c81cf18f207cc6ad8d591abe0e440a14219813e085e0f98151071a0caa108c2470ecd07de3338dd1009a18720f8c2a1017a0eaa0f0c0bd0542087a03dc07b0e0205d42b941df835a132435441d18012182c05e8662838311646da4191854611641b286cb016d05be1b2827282d3013400483948283075c0d284d88143160c0504139817a0e1a098c3391a110446073816881eb014c0e840e78382084203ec019012d01662c38db080ab161c291405198c2085c681821900fa33fc02c805100aa012c68281411a0101666848059002a0bd40ce83ce80b319cc684805303e60642028c05509be) (q (ReplayFast.packedGroup 6 0x3860da809681b731a406cc01f007a0142068c0bd02f1012e00f804a80df08cc3ac846900dd033e7238589019d01fe03f81370ce9033e72381b50b0a049c32980d8819b077c3c240cb807a0eba062c01f19fe00f46ab40b5851e010a049c05705c9021618782d107f2024c042409d86d60ec41b4409383560de2023c0e5002a2ff2021c047000e000c0218c6d039a088422640438036001e00f800700a231b46988043007e088429d803d1a7a049426b87d30a0e34ec66f82231a6d010e0038c6d003e014401e8d3d1a6234cc02180c51a6e024c1018d348127161c049809102e20b9a01fc1cd0899001e01f80471a6a34c400381250fa634ec04e80bb092d027629d803d02ce1af404e8d37100206a41554007844234d401e8d3d1a66116402d80071a6e0c4c0bd80b4800f34d469e8d3305a6016c0034047803e33e2003c293000e198c1c187130d9a03e41b78046817f007c0c9409580b602fa01fc0cb003e03142c38d3119f200f469e809500b234dc11c81f519be134c01f4095803e33e401e8d3d1a7634cc2918d37012a064a065c0c50196036c1de846908ca105411b40838a7e020a065c0dd018a34cc6988d3700b6021a062c01f0749030e6018be7022a2ff204cc05b09d102461c587050e26197c09485e4806f00dc04c868701a6079c29d801b012208ba05fc04d188102de15180b387ba19ac37540a980ae0134611409d8a460e9c3ac87d7018607b425f814f0b9609e202cc53f00b1022e20f858701420f9a044c1f51b460d0a037c3a702e500ce3e98c4a8053034403787ad0275007e019801f000600a4698801f0006067c3f881d7047e0534671402980661f14045809d1a6600a469e8033037e007c66f82cd0112117c1b18d3701ba011204ec08b0066007c0148d3d037e022429d806b0022011469d8cb105f234da045c0330f8a00cc00780290286022c64182a300220274628408b8066003c0a18029059a078404e80111935020e176811280df0fec12685b4808b070c06c403380de007c04580cf1962000c6988033008a34cc07380831a6e037407880d91a7618a40d284110591020e02d801f000634c4054838902a234ec3818dad1b2210dc2f2404580de007c0458cb1005234f40018d31006614ec022806b1a6e0be469d40718a7601aa037c01f000600a4045806f059a027c03880c5196632fc65a8c9b08be007c0678029197e32d415181e706c607a465c406f8052022c01982cd013e020c09580f717ce306c0378c9a813f02e4162409d817208b2045c0170065022612d80db01a207940974033803e000c014818d011234c45fa8d3d18da04b4029810d0c4609240198d3b059a220403b81a501b234da019cc6d00a6007c0018d310b1601ac06e853b1a6e19c40198d32811300a400f8003031a0b340d7808b0112316405e80eb036e320406e808c8113007c0f0888101ae2fb40d28257030e034c67680dd03ae308c674806d813e03fa019c2170126054401982e280d7162c081404184aa374a00fc041003e34d40148d69054601ac00b8cb70172095408a8529171e358c36e81ed0a7e1d641d3877b08a217fc314843e80d734d463d81e119cd007e020801f011232c405d80e7016631b4036809d186200540cf8d3103ae04dc205867d07761b1c69b8d9d00d60662059c53b0176006c0228d31013234dc2058c3103ee1fda04ecc6d00da084c1994089803e010400b8c6d002201b41098221066501b60598098803f0104060801f00da00dc0148089059a020a044c1430112095413684e3062a320a044ccbf05d63142036c01f01820104014806d00e20a8c0628cbe80e3087c0db81f5019a0314038406d818200a40368083054630fc65f8241009a0e52041c1b703ea01c4116804d008a30e2038c0451971007e00880290082005c00f806d8182050c03681bb1906112421882a31b8e1b24118406d8182087c1518c3f04820844601401f803e0262022c09d0fad0106020825b03ce011469a8041008a096c0eb824d186e1fc45fd80090436339a022c041049a1fc412d81d7010601c4022821300b601b466f404588b2016c2c882a3018201140e985690d9a1b2c12b8dad0e460f542f2863f03061f741da84af07d2121c216866f175a0ad2038c0291a7a010412687f1010600a461f8c0300e233ba041cd590082096c0eb824d00521fc461a8d331ac22fe402682a3018200243754041817e010404180d3034a34d415180c5110232dc00b8c7a810702fc05b804103ce1c4411f80831a72030415182b3036e1b840f681f51b5a083c6b5408380821c4412581e7016e02fc22c802901060b5c166810b05622a942c9859d1546022454f40bf805235a40208d3d0182031465f801719060b3410f405d83ce017438840b7808200a46b08d590e2202dc69986dd018a0a8c3648cb51bde005c63c40b7847e0e74699406d817e203a02ec5370afe0b52020c04100ba34c46188d33002a0444109801b17ea00a469a8c6d043234dc00f8cb10176040202ec04100ba01b46b28d5d1aa630ec060805b002a2ffc675806f801217da036c28d009a01b46a7801517f60744673406d809a030403682a300de11641b286cb03a6075c0c5823f041901be0148d4d002a2fe422e816f19c901b60148d57002a09042fb8cee80bb0104014805d1ae635946a98c3b18fe) (ReplayFast.packedGroup 6 0x36015802700b200340388013075207ac03e81b5031208fc0098001011e0dec0168099180500ae013807d010601c4006821d0d9a00ac040c2510101020e01380190285020610485cd0c99016602c80031866020c01b80808107000c013801918ee04546718081004e003400182a10302182c6a8863d05c21a2c22f8d56810301f4013405980b20ea401340618b16145c0fd4059809a009c038810f013201f2015c3810cf1009e00680270056044c04080ff020901160288759004500ae0138045001a01840d7801f00560164025825500e2020c16680d71905020e0e382cb02ee0102030c045004e0034015804b001e09a4030809f01850186015800f003e01640258071000201840558cee80c3007c015805900e20b2c21a81a9008101660288269004500ae054805900560d140e3402b8096007c01540598096007c038813100b2018402680ab184d01860268c2a80b3007c0258131038e00ae028806f0045009e0388059004e334c15080e0804f003408c804500c214ec05e82a31a3e00ac013806b19b5009e151802b0a7612346348d23004e11a4232823709e20212030c04500b20034119806100ce3492030c0710546029429486e1185a017e038804d0cc6034c1d14059823201140068059001e017c01b805080bf31a414e8d2500e2334c1668053091a347c0418d23014a03bc02f4059808a046401b815300c2348402c80230292334a030c15319ee0ae4669404580c2011408c4061808a003412a80610102000c06280710ec20452040c03d04aa000c0058bf7001e0196038800306fe0192030c01f02c20116040800d00c2011400f80870046019c684801f010e008c283825500e20a8c2948b8f00821b6c37086dd03da06946ce86571b5a1b2406f827701ba3432043c25500e2141405a80f9010e31fc0078c0c816b00f40944045803e0154011803d001a095403880c3008a021c007803d00aa003403880b9089a02d464840b9807a090c67740b5807a11340818c96810f016c15180ef0ec10186043808100c22fc4056c7f1033e08fc0eb814d19a5022628280ad0045021e02a8d1b00b6021a040c00d0102022402a805b013e021e0438d1e813f007c11a8022811f104405c4089801a0204044801f001a027c0568d1f19a60e2415080e3011e349409a8d22815b016c00f8071016e34940568d1e813f016c00f802500e2019c69280b7003e01741d1408980c2022402d802304aa01c40338129022214a415181ed0dc215a46d683c08113002c02d81c6810303d468d808103b63402040c00d00aa011608e80f71ab500360448cb5008a0034038809f1956314400f80510102113204fc09f058632fa04fc07d008a01c462880530131011600c8cab003e045c096800d00b232ac00f80230102052464d4031809a0262006c089001a32e465a8031001e08cc02c8013008a019c066403180b2045a006c12d0ab2022404f80db00fa008c0bd817d02ee13bc006810b19810036006800f006202d414e81cd195d036e00f8013195502f60b28d24816b036c62a409f80e2003c04f80b50b56055a05ac01f002631a204fc55900e2008c08f844d18a10226044801f19560224286805b00e202643b88cbe813306d416080b6811301f40388cab00b6328401e8cbf05460bf40bd817d013101c604f8071017a007400f8cd280e302f408280bd032601c4011805102ca01ba038c0bd011201c40c9408980fa02f4044803d19a5022605e8cef017a01f466980bd19da0a8c05e8193000a095c05a808918b201bc674412d800632ca094c01f06cd049e2ae8090824b010c68a411f80fa32aa08ecd01007a358203ac00300e9019668c806518ed02ae021821b00ae095405541198006346208ac0031a99044e00f816081cf0af469040b98172039a088c1470085033e29e80ce81b30364641410d81a20882085c0f50521040e198804280cb0194021410182be010a07fc15b008503f615b804281f3067402140f7822a010a07ac01f1a3503ce0ca8042815702ac0b684ea8157015c05540f185423682071c2a508be0e241938e1101c604e2049c243012503be0bd856881db00dc00f8d190e2208fc69180031a3a03045ba8d1b00b6334c150860b0736116c1b9863d1b5a1b7409185e50e6a0d7c1f583ed0d9204cc6d04097812e010a066c31b0652081c06640eb9c820352070ccf7041630b203ac0431a2d013e0278daf00e9034e0e186f0812f030401f407f812e01fc14c8c7e80ff007407680eb01c201fc63e80db190631b46288351190101fe04b81b501a61434075858b03f603d403581b901da01fc24f864d04c6075c2a18209023e07b417f834b0bbe0ffc19e867f0dfd03ae0098097023603b419b80e1037603ac6418c7b028600746368c5101820a8c0fe85a307b903b6010809701de004c5f281b5026a034c00e8c8d182a314c004804d18de03b415180b907b903be04b8c8b002606d45f280d3182a00240268097093e007411f8c6f07fa314a070c0ef012e144c03f820101c2068c13183c280ff390409b807f030d03be29b80cf012d03ae0758c7681db0e0404b40eb80c631ec6408c7d0be2025c00981b501a610245928b2917c606ec0a18c6d18261d340608303060e12a42d386a1069a0d3c1c4860b05d1039e12c866881cb1fc40cf823f03ae026206dc3a901b5))) (q (ReplayFast.packedGroup 6 0xa8c17e84b90026000c06082a3041614142dc853b0059005e2dc80030012006460180f3009a01dc01981288017004c0048003018200fc00e800d0016007c004801901b2005c65f401f8006004c00480cb0a0a030401f809304aa102c0e3802b003e06a401a834f00821c740e5829f06ba07bc154847f07ea12b40a580c90e61007e00c8c028017004c001800900360304151800b008206a400f400b8006006c00f800b0026000c00480c1003600fc00f81a90042094415182fd005e004c15182b3047e00c40098583054614242f487190046175c30c871f0c521dec2fd4031800e045c00b83a0805f004c0048003000e006c060803f003e06a436d86e10db2364c39186b30e2a20040e4817f047e008c0ed803b04d20e82011c0130a1203042c185e90cde029c2ed402180260db4004401f800614145fc87d317fd007600180130012030401f809307bd006e1ad80070026000c060809303250066004803d0005004e02180098012008c001400980fa001e0b580038006006c022800900420034009801900fe014c00e864d036a075c0f38189047e001c05d801f029a00ba00fc053004a34cc618801f0a760f2c0394007836a062411f864d03ce007400c807f00a6306c0038cb08027000c0098bf5003601145fc800300420024018801900fd00c600680311806018c6008bed08120a8414b80cf17f900c6060803700622f7a004c0011ab2000401b8c371a6a00e45fd80d1001100e60008d350c6600e411f81d7029a339a004c0011a6a013400486630c16339a022c0010006006c0228ce7021a004c00e864d17f6008400c8cb703ce0c4403f813f02aa30da022c01b0006016c009801d0c9a06d4010801903ce0624006807f047e0e2c00f8021001a0074009805b008a2fb4017c0071845007e0008d3504260984658400380360494000801f009600dc68d805b0e2208fc5ba8d1d0182012411d80030dc21b7431e8dad0e46013c6698051005e04d40768d20809f000468d805b1a4a0e4c027405180b6116c1418661024604843d38371015e10b42478132809f000468e86c90e1a1dec0e981d503820d842ff85fd03ae0dbc2b086190f7a347a025c001003e30b40268d1d1a2a0304024804b074602ca025c001003e34540248d1d018230b402680d280930a84669404587160a043d3401b80fa33dc0008d0300a2006c021804f1a02012c68482a300a2003402284510091013e1ad804300a202fc150845b00360034024c72b002e3282016cc3d020e30ea015c07b067900a600f81b08047008c09280c10126334a013c17b02fa14d2011c0011a3900360138cff000200a4011803d0086016c6a7837f0182003400783bf05f9008e0118029804e01f468c402380463532013c027005630ca013c02d0052004c013402d8002353a013cd3117ee002467182a10182009c0158095016500ae00f811b1a31009e0138d308053007c68c4027804e007c0158029005a338c02b82a109cd00b65f98cd5000231a40298d270c16200c0048037185d00ae00c8d188047009c00f8cff008600a401182a3018900a600082dc8047010c5fb820b0016008c17e8c33008609a416d8d510fa607d41678d548047000400f80510046301c04b8be48047000400f80510096010c0d4802900463212014c3091101009e01380131a31009e0008d4f001e010c011c0c1001b007c02880c5010a31da003c001045601f400485a70cf21b34040400384e20752000c007001a000400f81188003001c00680750002019c0018cff1a32008c6aa8257002e0192011c00d000e000c03a806700020cec20f80dd01420b6a006c00d0646001e003800d000e0154011802700a2007c01b8c69003e014c0338d2500e230b4151805f0d9a1b843364023800e000403880670046007c07a8d25005a00ac014805d01ca0122011c00700aa000400b8050800f008c003807d1a6e0d040da850d0afe037407540078006001c68a40238006001c68a80550ab2008c001804f0a7601840da850d05e6390406a8019030e152c2c0809c809f34cc02a85590046019c69e80590072075c0278cde80b3016461880550ab2008c5fa81b5030e075c00c806d00fd016602a85590236008a02ac08300860164041805500ce01ac0ae810119dd01ae28280550a6e019c291806b0b0e362202ac07100ce021428280dd00aa148c037858703b635c402d81dc80ab015463f4085839a03f2041c16b00fa34542828d210b0e148c02c40678a7216347238083003e019c0018d1900b23452041c58d0006020c1d4803d0a0a039a041c523021101de026805b18910166000801700b200ac011800d000201c403b803d01062f8c0468c8306320a8c167848901163202041c02b004601dc038803e80ef01640158023001a01dc63480711a3e1a0c0468163055e30b414e8d2480ef003463480590056008c0388d1b0d06049c04485871a41016600880008057003400f80ad005500b6029801718d100ae00680010056005c0164049874602da016c01f1a4a0a8c5f88d1f000201c4634808d04ca01dc1c8804903660a5c1288c2d1a4604f41ff84a701f6031c388402b803e2fc468f80710b1a009c634808d07220124616829d1a36024433380f119a5009e00b8000801b0074000c02700fa046c0158001004e01f4038800d0a2e093c00980990481) (q (ReplayFast.packedGroup 3 0x1c0008013001601e400980050006009c17e400b802600640038324800b004c00180090002002c002800f0022095c01081a917f6004c0018009001e0a8c00882cf03ea001412b8021035204ac023800d1bd619040584011800e028a005c003002600240128005001e0a8c2828053002a0044006801704aa010411e800b034e05d436d840b0e56063c4ab80e908a601a2007c01900ae33ba003c01300060004003800f05120524673400f8026000c0048007001607cc0e6809b000e0004673400b8002003c63d40078012000c00d800b001e025c00383a10fa631e200bc00f18a1002e00580130012000c01480c1002e) (ReplayFast.packedGroup 0 0x12000c0098001000a001c08681dc800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24110 : (runProg 6 (evenMask 217) (s24110,get4 s24110 0) p24110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s24110 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4923,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1192,Z5525,Z1192,Z1192⟩,⟨Z2191,(R (R Z6846 u34 34) u98 98),Z2191,Z2191⟩,Z3132⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z5020,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5692,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),(R (R Z7135 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨(R Z591 u10 10),Z5165,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1608 96),Z6026,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2515 113),(R (R Z7523 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩,⟨⟨Z920,Z5305,Z920,Z920⟩,⟨(R Z1972 u98 98),Z6434,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7815,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z3872⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4939,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1219 32),Z5546,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2235,(R Z6932 u77 77),Z2235,Z2235⟩,(R Z3182 u54 54)⟩,⟨⟨Z356,Z5057,Z356,Z356⟩,⟨(R u21 Z1483 21),Z5743,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2389 112),(R (R Z7310 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3451⟩,⟨⟨Z643,Z5193,Z643,Z643⟩,⟨(R u96 Z1647 96),Z6120,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2663 116),(R (R Z7594 u34 34) u98 98),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3703⟩,⟨⟨(R u67 Z979 67),Z5353,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2014,(R (R Z6540 u34 34) u98 98),Z2014,Z2014⟩,Z2965,Z4745⟩⟩,⟨⟨⟨Z184,Z4968,Z184,Z184⟩,⟨Z1316,Z5580,Z1316,Z1316⟩,⟨(R u112 Z2273 112),Z7001,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3262⟩,⟨⟨(R u1 Z426 1),Z5081,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2431 112),Z7376,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨Z737,Z5213,Z737,Z737⟩,⟨Z1796,Z6244,Z1796,Z1796⟩,⟨(R u113 Z2724 113),(R Z7701 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩,⟨⟨(R u116 Z1030 116),Z5378,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2048 48),Z6592,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3018,Z4791⟩⟩,⟨⟨⟨Z258,Z4993,Z258,Z258⟩,⟨Z1385,Z5653,Z1385,Z1385⟩,⟨Z2318,(R (R Z7085 u34 34) u98 98),Z2318,Z2318⟩,Z3325⟩,⟨⟨Z525,Z5131,Z525,Z525⟩,⟨(R u32 Z1576 32),Z5862,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2472 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3560⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5266,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6324 u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2807,(R (R Z7747 u34 34) u98 98),Z2807,Z2807⟩,Z3832⟩,⟨⟨(R u118 Z1137 118),Z5406,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6722,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3052,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u85 85),Z5530,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2203,Z6852,Z2203,Z2203⟩,Z3147⟩,⟨⟨Z308,Z5031,Z308,Z308⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),Z7142,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3425⟩,⟨⟨Z621,Z5173,Z621,Z621⟩,⟨(R u32 Z1630 32),(R Z6042 u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7530 u34 34) u98 98),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3660⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5311,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1989,Z6448,Z1989,Z1989⟩,⟨(R u113 Z2930 113),Z7852,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3876⟩⟩,⟨⟨⟨Z153,Z4943,Z153,Z153⟩,⟨(R u96 Z1236 96),Z5550,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2240,(R (R Z6949 u34 34) u98 98),Z2240,Z2240⟩,Z3211⟩,⟨⟨Z372,Z5063,Z372,Z372⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5749,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2403 48),Z7319,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩,⟨⟨Z680,Z5197,Z680,Z680⟩,⟨(R u96 Z1652 96),(R (R Z6131 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2673 116),Z7601,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3708⟩,⟨⟨Z992,Z5359,Z992,Z992⟩,⟨Z2020,(R (R Z6558 u34 34) u98 98),Z2020,Z2020⟩,Z2984,Z4761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4972,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1347 74),Z5585,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2281 112),Z7015,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z504 74),Z5091,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z5833,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7401 u34 34) u77 77) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3521⟩,⟨⟨Z747,Z5225,Z747,Z747⟩,⟨(R Z1812 u97 97),Z6264,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 Z2775 118),(R Z7710 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3764⟩,⟨⟨(R u21 Z1045 21),Z5391,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u112 Z2065 112),Z6614,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3025 u51 51) u57 57),Z4822⟩⟩,⟨⟨⟨Z263,Z4997,Z263,Z263⟩,⟨(R Z1408 u89 89),Z5661,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2332,(R (R Z7097 u34 34) u98 98),Z2332,Z2332⟩,Z3331⟩,⟨⟨(R Z536 u3 3),Z5139,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3572⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5270,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6346 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2832,(R (R Z7753 u34 34) u98 98),Z2832,Z2832⟩,Z3856⟩,⟨⟨(R u118 Z1141 118),Z5417,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2136,Z6771,Z2136,Z2136⟩,(R u116 Z3080 116),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4931,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1200 u85 85),Z5538,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2209,Z6885,Z2209,Z2209⟩,Z3153⟩,⟨⟨Z320,Z5036,Z320,Z320⟩,⟨(R u96 Z1451 96),Z5711,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),Z7151,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3433⟩,⟨⟨Z631,Z5183,Z631,Z631⟩,⟨(R u32 Z1638 32),Z6066,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2613 113),Z7551,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3668⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5333,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1996,(R Z6508 u89 89),Z1996,Z1996⟩,Z2946,Z3880⟩⟩,⟨⟨⟨Z159,Z4947,Z159,Z159⟩,⟨(R u96 Z1245 96),Z5565,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3235⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5776,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R (R (R Z7343 u34 34) u89 89) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨(R Z694 u10 10),Z5201,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z6138,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3715⟩,⟨⟨Z1017,Z5363,Z1017,Z1017⟩,⟨Z2028,(R (R Z6564 u34 34) u98 98),Z2028,Z2028⟩,(R Z2994 u114 114),Z4766⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4977,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨Z2295,(R (R Z7058 u34 34) u98 98),Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5107,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5839,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R Z7410 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528⟩,⟨⟨(R Z772 u77 77),Z5248,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1843 u52 52),Z6292,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7737 u34 34) u98 98),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3824⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5396,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u112 Z2076 112),Z6640,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3038,Z4848⟩⟩,⟨⟨⟨Z267,Z5002,Z267,Z267⟩,⟨(R Z1412 u89 89),Z5671,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2342,(R Z7120 u89 89),Z2342,Z2342⟩,Z3339⟩,⟨⟨Z545,Z5146,Z545,Z545⟩,⟨(R u96 Z1600 96),Z5956,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z7460 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨(R u50 Z896 50),Z5275,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1946 u34 34),(R Z6408 u89 89),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2836,(R (R Z7766 u34 34) u98 98),Z2836,Z2836⟩,Z3861⟩,⟨⟨Z1154,Z5501,Z1154,Z1154⟩,⟨(R Z2159 u10 10),(R (R Z6808 u34 34) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3105,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4935,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1210 32),Z5542,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2228,Z6919,Z2228,Z2228⟩,Z3158⟩,⟨⟨(R u67 Z333 67),Z5052,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1458 96),Z5727,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2378 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3443⟩,⟨⟨Z637,Z5188,Z637,Z637⟩,⟨(R u96 Z1643 96),Z6098,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨Z967,Z5340,Z967,Z967⟩,⟨Z2004,(R Z6532 u89 89),Z2004,Z2004⟩,(R u50 Z2960 50),Z3884⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4951,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5575,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2259 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3253⟩,⟨⟨(R u1 Z420 1),Z5072,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1521 32),Z5788,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R (R Z7358 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨(R u74 Z715 74),Z5205,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,Z6160,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z7694 u34 34) u89 89) u98 98),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3741⟩,⟨⟨(R u116 Z1024 116),Z5374,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2038 48),Z6570,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2999,Z4777⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4983,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1376,Z5624,Z1376,Z1376⟩,⟨Z2312,(R (R (R Z7072 u34 34) u77 77) u98 98),Z2312,Z2312⟩,Z3321⟩,⟨⟨Z518,Z5113,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5852,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2463 48),(R Z7416 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3553⟩,⟨⟨Z777,Z5259,Z777,Z777⟩,⟨(R Z1866 u98 98),(R (R (R Z6312 u34 34) u77 77) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2787,(R (R Z7741 u34 34) u98 98),Z2787,Z2787⟩,Z3828⟩,⟨⟨(R u21 Z1100 21),Z5402,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6704,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3048,Z4864⟩⟩,⟨⟨⟨Z289,Z5013,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5686,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2346 u77 77),(R (R Z7129 u34 34) u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3385⟩,⟨⟨(R u67 Z558 67),Z5155,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1604 96),Z6014,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨(R u50 Z901 50),Z5294,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨Z2840,Z7779,Z2840,Z2840⟩,Z3868⟩,⟨⟨(R u21 Z1164 21),Z5520,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u74 Z2169 74),(R (R Z6840 u34 34) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3121,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4924,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨Z2193,(R (R Z6847 u34 34) u98 98),Z2193,Z2193⟩,Z3137⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z5021,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),(R (R Z7136 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨(R u74 Z593 74),Z5166,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1624,Z6030,Z1624,Z1624⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7524 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3649⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5306,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1977,Z6436,Z1977,Z1977⟩,⟨(R u113 Z2921 113),Z7827,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4940,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u32 Z1221 32),Z5547,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2236,(R (R (R Z6936 u34 34) u77 77) u98 98),Z2236,Z2236⟩,(R Z3184 u54 54)⟩,⟨⟨Z357,Z5058,Z357,Z357⟩,⟨(R u21 Z1484 21),Z5744,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2390 112),Z7312,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z644,Z5194,Z644,Z644⟩,⟨(R u96 Z1648 96),(R Z6128 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2664 116),(R (R Z7595 u34 34) u98 98),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3704⟩,⟨⟨(R Z984 u81 81),Z5355,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2015,(R (R Z6542 u34 34) u98 98),Z2015,Z2015⟩,(R u50 Z2966 50),Z4751⟩⟩,⟨⟨⟨Z185,Z4969,Z185,Z185⟩,⟨(R Z1328 u10 10),Z5581,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2275 112),Z7005,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨(R u74 Z497 74),Z5083,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1532 32),Z5815,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2432 112),Z7381,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩,⟨⟨Z740,Z5217,Z740,Z740⟩,⟨(R u67 Z1798 67),(R Z6252 u89 89),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u118 Z2764 118),(R Z7702 u89 89),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3761⟩,⟨⟨(R u116 Z1031 116),Z5379,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2050 48),Z6596,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3020 u51 51) u57 57),Z4795⟩⟩,⟨⟨⟨Z260,Z4994,Z260,Z260⟩,⟨Z1404,Z5655,Z1404,Z1404⟩,⟨Z2319,Z7091,Z2319,Z2319⟩,Z3326⟩,⟨⟨Z531,Z5134,Z531,Z531⟩,⟨(R u32 Z1577 32),Z5865,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5267,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,(R Z6336 u77 77),Z1899,Z1899⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7750 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3852⟩,⟨⟨Z1138,Z5407,Z1138,Z1138⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6738 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3075,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4928,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u85 85),Z5534,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2204,Z6859,Z2204,Z2204⟩,Z3150⟩,⟨⟨Z309,Z5033,Z309,Z309⟩,⟨(R u96 Z1445 96),Z5705,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),Z7143,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3427⟩,⟨⟨Z622,Z5174,Z622,Z622⟩,⟨(R u32 Z1633 32),Z6050,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7539,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3663⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5312,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1990,(R (R (R Z6494 u34 34) u89 89) u98 98),Z1990,Z1990⟩,(R u113 Z2933 113),Z3877⟩⟩,⟨⟨⟨Z154,Z4944,Z154,Z154⟩,⟨(R u96 Z1238 96),Z5558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2242,Z6958,Z2242,Z2242⟩,Z3222⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R (R Z1514 u85 85) u89 89),Z5766,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7322 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3460⟩,⟨⟨Z681,Z5198,Z681,Z681⟩,⟨(R u96 Z1653 96),(R (R Z6132 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2674 116),Z7605,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3710⟩,⟨⟨(R Z1014 u52 52),Z5360,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2024,(R (R Z6560 u34 34) u98 98),Z2024,Z2024⟩,Z2985,Z4762⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4973,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1350 74),Z5586,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2285 112),Z7036,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5093,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5834,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R Z7403 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3522⟩,⟨⟨Z748,Z5227,Z748,Z748⟩,⟨Z1818,Z6268,Z1818,Z1818⟩,⟨(R u118 Z2776 118),(R Z7715 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3820⟩,⟨⟨(R u21 Z1056 21),Z5393,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u112 Z2067 112),Z6616,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3026,Z4824⟩⟩,⟨⟨⟨Z264,Z4999,Z264,Z264⟩,⟨(R Z1409 u89 89),Z5662,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2333,Z7103,Z2333,Z2333⟩,Z3333⟩,⟨⟨(R Z538 u3 3),Z5143,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u32 Z1581 32),Z5872,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3575⟩,⟨⟨Z883,Z5271,Z883,Z883⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6348 u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2833,(R (R Z7763 u34 34) u98 98),Z2833,Z2833⟩,Z3857⟩,⟨⟨(R Z1142 u85 85),Z5453,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2139,Z6775,Z2139,Z2139⟩,(R u116 Z3087 116),Z4900⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4932,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1201,Z5539,Z1201,Z1201⟩,⟨Z2214,(R (R Z6891 u34 34) u98 98),Z2214,Z2214⟩,Z3155⟩,⟨⟨(R Z322 u3 3),Z5042,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1452 96),Z5712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),Z7155,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3434⟩,⟨⟨Z632,Z5184,Z632,Z632⟩,⟨(R u32 Z1639 32),Z6070,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2614 113),Z7563,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3670⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5334,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1999,(R Z6520 u89 89),Z1999,Z1999⟩,(R u50 Z2957 50),Z3881⟩⟩,⟨⟨⟨Z160,Z4948,Z160,Z160⟩,⟨(R u96 Z1247 96),Z5570,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2253 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3236⟩,⟨⟨Z404,Z5069,Z404,Z404⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5784,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2408 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3488⟩,⟨⟨Z695,Z5202,Z695,Z695⟩,⟨(R u96 Z1657 96),Z6140,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3716⟩,⟨⟨Z1018,Z5365,Z1018,Z1018⟩,⟨Z2030,(R (R Z6566 u34 34) u98 98),Z2030,Z2030⟩,(R Z2996 u114 114),Z4768⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4978,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1368,Z5610,Z1368,Z1368⟩,⟨Z2301,Z7059,Z2301,Z2301⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5108,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1557 96),Z5841,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2460 48),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3530⟩,⟨⟨(R Z773 u77 77),Z5249,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6300 u77 77),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7738 u34 34) u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3825⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5397,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,Z3041,Z4854⟩⟩,⟨⟨⟨Z270,Z5004,Z270,Z270⟩,⟨Z1413,Z5679,Z1413,Z1413⟩,⟨(R Z2343 u77 77),(R Z7124 u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3341⟩,⟨⟨(R u67 Z546 67),Z5147,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1601 96),Z5960,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R Z7472 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3616⟩,⟨⟨Z897,Z5280,Z897,Z897⟩,⟨(R Z1948 u54 54),(R (R Z6410 u34 34) u98 98),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2837,(R (R Z7767 u34 34) u98 98),Z2837,Z2837⟩,Z3862⟩,⟨⟨(R u21 Z1160 21),Z5505,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2161 u10 10) u34 34),Z6809,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,Z3108,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4936,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1215 32),Z5543,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2229,(R (R Z6922 u34 34) u98 98),Z2229,Z2229⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z350 u69 69),Z5053,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1466,Z5730,Z1466,Z1466⟩,⟨(R u112 Z2385 112),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3445⟩,⟨⟨Z638,Z5189,Z638,Z638⟩,⟨(R u96 Z1644 96),(R Z6112 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2659 116),(R (R Z7589 u34 34) u98 98),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3680⟩,⟨⟨(R u67 Z968 67),Z5342,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z2006,(R (R Z6534 u34 34) u98 98),Z2006,Z2006⟩,Z2962,Z3885⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4952,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5576,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R (R Z6998 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3255⟩,⟨⟨(R u1 Z421 1),Z5076,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1522 32),Z5795,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R (R Z7359 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨(R Z721 u77 77),Z5206,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6164,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R Z7695 u34 34) u89 89) u98 98),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3756⟩,⟨⟨(R u116 Z1025 116),Z5375,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2039 48),Z6572,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3005,Z4778⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4985,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1377,Z5642,Z1377,Z1377⟩,⟨Z2313,(R Z7075 u77 77),Z2313,Z2313⟩,Z3322⟩,⟨⟨Z519,Z5114,Z519,Z519⟩,⟨Z1572,Z5858,Z1572,Z1572⟩,⟨(R u48 Z2465 48),(R Z7421 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5263,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6316 u77 77),Z1871,Z1871⟩,⟨Z2795,(R (R Z7744 u34 34) u98 98),Z2795,Z2795⟩,Z3829⟩,⟨⟨(R u21 Z1101 21),Z5403,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6708,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3049,Z4866⟩⟩,⟨⟨⟨Z293,Z5014,Z293,Z293⟩,⟨(R u32 Z1420 32),Z5687,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2347 u77 77),(R (R Z7130 u34 34) u98 98),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3388⟩,⟨⟨(R Z561 u73 73),Z5156,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1605 96),Z6020,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R Z7514 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R u50 Z902 50),Z5296,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u118 Z1958 118),Z6418,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2865 u52 52),Z7792,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3869⟩,⟨⟨Z1167,Z5521,Z1167,Z1167⟩,⟨(R u74 Z2172 74),(R (R Z6841 u34 34) u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R (R Z3127 u53 53) u57 57),Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4925,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1194,Z5528,Z1194,Z1194⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,Z3139⟩,⟨⟨(R Z299 u66 66),Z5029,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5701,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),Z7138,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨Z616,Z5168,Z616,Z616⟩,⟨(R u32 Z1628 32),Z6032,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7527 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3651⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5308,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1981,Z6440,Z1981,Z1981⟩,⟨(R u113 Z2924 113),Z7828,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4941,Z141,Z141⟩,⟨(R u96 Z1229 96),Z5548,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2237,(R Z6938 u77 77),Z2237,Z2237⟩,(R u118 Z3189 118)⟩,⟨⟨Z359,Z5061,Z359,Z359⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨Z2401,Z7316,Z2401,Z2401⟩,Z3454⟩,⟨⟨Z671,Z5195,Z671,Z671⟩,⟨(R u96 Z1650 96),(R (R Z6129 u34 34) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2671 116),(R (R Z7596 u34 34) u98 98),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3706⟩,⟨⟨Z989,Z5356,Z989,Z989⟩,⟨Z2018,(R (R Z6544 u34 34) u98 98),Z2018,Z2018⟩,Z2973,Z4756⟩⟩,⟨⟨⟨Z187,Z4970,Z187,Z187⟩,⟨(R Z1330 u10 10),Z5582,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2279 112),Z7006,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z498 74),Z5086,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1533 32),Z5816,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2433 112),Z7393,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3515⟩,⟨⟨Z741,Z5223,Z741,Z741⟩,⟨(R u67 Z1800 67),(R (R Z6254 u34 34) u98 98),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u118 Z2770 118),(R Z7704 u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3762⟩,⟨⟨Z1036,Z5380,Z1036,Z1036⟩,⟨(R u112 Z2058 112),Z6600,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3021 u51 51) u57 57),Z4802⟩⟩,⟨⟨⟨Z261,Z4995,Z261,Z261⟩,⟨Z1406,Z5658,Z1406,Z1406⟩,⟨Z2326,Z7093,Z2326,Z2326⟩,Z3327⟩,⟨⟨(R Z533 u3 3),Z5136,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨(R u32 Z1578 32),Z5867,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5268,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1900,(R Z6340 u77 77),Z1900,Z1900⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7751 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3854⟩,⟨⟨(R u118 Z1139 118),Z5413,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6739,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3077 u52 52),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4929,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z5536,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,Z3151⟩,⟨⟨Z310,Z5034,Z310,Z310⟩,⟨(R u96 Z1446 96),Z5706,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),Z7144,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3428⟩,⟨⟨Z628,Z5177,Z628,Z628⟩,⟨(R u32 Z1635 32),(R (R Z6062 u34 34) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7544,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3665⟩,⟨⟨Z936,Z5328,Z936,Z936⟩,⟨Z1993,(R (R (R Z6496 u34 34) u89 89) u98 98),Z1993,Z1993⟩,(R u113 Z2936 113),Z3878⟩⟩,⟨⟨⟨Z156,Z4945,Z156,Z156⟩,⟨(R u96 Z1241 96),Z5563,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2243 48),(R (R Z6961 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3223⟩,⟨⟨Z378,Z5066,Z378,Z378⟩,⟨(R (R Z1515 u77 77) u89 89),Z5771,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2405 48),Z7324,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨(R Z692 u10 10),Z5199,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),Z6134,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7611,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3712⟩,⟨⟨(R Z1015 u52 52),Z5361,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2025,(R (R Z6561 u34 34) u98 98),Z2025,Z2025⟩,Z2991,Z4763⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4974,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u74 Z1353 74),Z5588,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2286 112),Z7054,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5097,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5836,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R Z7404 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3524⟩,⟨⟨Z749,Z5237,Z749,Z749⟩,⟨Z1825,Z6284,Z1825,Z1825⟩,⟨(R u118 Z2780 118),(R (R Z7733 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3821⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5394,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u112 Z2071 112),Z6624,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3030,Z4839⟩⟩,⟨⟨⟨Z265,Z5000,Z265,Z265⟩,⟨(R Z1410 u89 89),Z5665,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2335,(R (R (R Z7118 u34 34) u89 89) u98 98),Z2335,Z2335⟩,Z3335⟩,⟨⟨(R u67 Z543 67),Z5144,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1582 32),Z5942,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨Z894,Z5273,Z894,Z894⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6362 u34 34) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2834,(R (R Z7764 u34 34) u98 98),Z2834,Z2834⟩,Z3859⟩,⟨⟨Z1148,Z5455,Z1148,Z1148⟩,⟨Z2142,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2142,Z2142⟩,(R u116 Z3092 116),Z4902⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4933,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1206 32),Z5540,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2218,Z6892,Z2218,Z2218⟩,Z3156⟩,⟨⟨(R Z323 u3 3),Z5044,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1456 96),Z5720,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),Z7168,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3436⟩,⟨⟨Z633,Z5185,Z633,Z633⟩,⟨(R u32 Z1640 32),Z6086,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2615 113),(R (R (R Z7578 u34 34) u89 89) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5338,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2001,(R Z6524 u89 89),Z2001,Z2001⟩,Z2958,Z3882⟩⟩,⟨⟨⟨Z161,Z4949,Z161,Z161⟩,⟨Z1255,Z5571,Z1255,Z1255⟩,⟨(R u48 Z2254 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3248⟩,⟨⟨Z405,Z5070,Z405,Z405⟩,⟨Z1519,Z5785,Z1519,Z1519⟩,⟨(R u48 Z2409 48),(R (R Z7354 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩,⟨⟨(R Z697 u10 10),Z5203,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z6154,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R Z7690 u34 34) u89 89) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3733⟩,⟨⟨(R u116 Z1019 116),Z5368,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2032 48),(R (R Z6567 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2997 u114 114),Z4772⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4979,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,Z5611,Z1374,Z1374⟩,⟨Z2305,Z7067,Z2305,Z2305⟩,Z3319⟩,⟨⟨Z512,Z5109,Z512,Z512⟩,⟨(R u96 Z1558 96),Z5848,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R Z7414 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3531⟩,⟨⟨(R Z774 u77 77),Z5251,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u116 Z1852 116),(R (R Z6308 u77 77) u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7739 u34 34) u98 98),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3826⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5399,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2084,Z6696,Z2084,Z2084⟩,Z3046,Z4861⟩⟩,⟨⟨⟨Z287,Z5006,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5680,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2344 u77 77),(R Z7126 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3375⟩,⟨⟨(R u67 Z547 67),Z5151,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1602 96),(R (R Z5990 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7488 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨(R u50 Z898 50),Z5291,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6411 u34 34) u98 98),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2838,(R (R Z7768 u34 34) u98 98),Z2838,Z2838⟩,Z3863⟩,⟨⟨(R u21 Z1161 21),Z5507,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R (R Z6829 u34 34) u89 89) u98 98),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3109,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4937,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1216 32),Z5544,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2230,Z6923,Z2230,Z2230⟩,(R Z3180 u54 54)⟩,⟨⟨Z353,Z5055,Z353,Z353⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨(R u112 Z2387 112),(R Z7298 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3446⟩,⟨⟨Z639,Z5191,Z639,Z639⟩,⟨(R u96 Z1645 96),Z6116,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2660 116),(R (R Z7590 u34 34) u98 98),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3699⟩,⟨⟨(R u67 Z970 67),Z5344,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z2007,(R (R Z6536 u34 34) u98 98),Z2007,Z2007⟩,(R u50 Z2963 50),Z3886⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4966,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5577,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R (R Z6999 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3260⟩,⟨⟨(R u1 Z423 1),Z5078,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1523 32),Z5801,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R (R Z7360 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6168,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2718 113),(R (R (R Z7696 u34 34) u89 89) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩,⟨⟨(R u116 Z1028 116),Z5376,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2045 48),Z6586,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3006,Z4779⟩⟩,⟨⟨⟨Z247,Z4991,Z247,Z247⟩,⟨Z1379,Z5649,Z1379,Z1379⟩,⟨Z2314,Z7082,Z2314,Z2314⟩,Z3323⟩,⟨⟨Z522,Z5122,Z522,Z522⟩,⟨(R u32 Z1573 32),Z5859,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2469 48),(R Z7422 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3557⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5264,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6318 u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2796,(R (R Z7745 u34 34) u98 98),Z2796,Z2796⟩,Z3830⟩,⟨⟨(R Z1121 u54 54),Z5404,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2110,Z6712,Z2110,Z2110⟩,Z3050,Z4875⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5018,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z5689,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2348,(R (R Z7133 u34 34) u98 98),Z2348,Z2348⟩,Z3390⟩,⟨⟨(R Z588 u10 10),Z5160,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),Z6022,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2511 113),(R Z7520 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨(R u50 Z903 50),Z5303,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u118 Z1960 118),Z6420,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7794,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3870⟩,⟨⟨Z1181,Z5522,Z1181,Z1181⟩,⟨(R Z2183 u98 98),(R (R Z6844 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R Z3130 u53 53) u57 57),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z4926,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R Z1195 u85 85),Z5529,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2202,Z6849,Z2202,Z2202⟩,Z3143⟩,⟨⟨Z300,Z5030,Z300,Z300⟩,⟨(R u96 Z1440 96),Z5703,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),Z7141,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3424⟩,⟨⟨Z620,Z5172,Z620,Z620⟩,⟨(R u32 Z1629 32),Z6040,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7529 u34 34) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3658⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5309,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1984,Z6444,Z1984,Z1984⟩,⟨(R u113 Z2927 113),Z7830,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3875⟩⟩,⟨⟨⟨Z152,Z4942,Z152,Z152⟩,⟨(R u96 Z1232 96),Z5549,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2238,(R Z6945 u77 77),Z2238,Z2238⟩,Z3207⟩,⟨⟨Z360,Z5062,Z360,Z360⟩,⟨(R u21 Z1486 21),Z5746,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2402 48),Z7318,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨Z679,Z5196,Z679,Z679⟩,⟨(R u96 Z1651 96),(R (R Z6130 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2672 116),Z7598,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3707⟩,⟨⟨Z991,Z5358,Z991,Z991⟩,⟨Z2019,(R (R Z6556 u34 34) u98 98),Z2019,Z2019⟩,Z2982,Z4757⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4971,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1333 u10 10),Z5583,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2280 112),Z7007,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z501 74),Z5087,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),Z5819,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R (R Z7400 u77 77) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3519⟩,⟨⟨Z742,Z5224,Z742,Z742⟩,⟨(R u67 Z1809 67),Z6262,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u118 Z2774 118),(R Z7708 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3763⟩,⟨⟨(R u21 Z1044 21),Z5390,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2061 112),Z6604,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3023 u51 51) u57 57),Z4818⟩⟩,⟨⟨⟨Z262,Z4996,Z262,Z262⟩,⟨(R Z1407 u89 89),Z5659,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2327,Z7094,Z2327,Z2327⟩,Z3328⟩,⟨⟨(R Z534 u3 3),Z5137,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u32 Z1579 32),Z5870,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5269,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6344 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2829,(R (R Z7752 u34 34) u98 98),Z2829,Z2829⟩,Z3855⟩,⟨⟨(R u118 Z1140 118),Z5414,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6769 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3078 u52 52),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4930,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1199,Z5537,Z1199,Z1199⟩,⟨Z2208,Z6861,Z2208,Z2208⟩,Z3152⟩,⟨⟨Z315,Z5035,Z315,Z315⟩,⟨(R u96 Z1450 96),Z5707,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),Z7145,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3430⟩,⟨⟨Z630,Z5178,Z630,Z630⟩,⟨(R u32 Z1636 32),(R (R Z6064 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2612 113),Z7545,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3666⟩,⟨⟨Z941,Z5330,Z941,Z941⟩,⟨Z1995,(R Z6500 u89 89),Z1995,Z1995⟩,(R Z2942 u89 89),Z3879⟩⟩,⟨⟨⟨Z158,Z4946,Z158,Z158⟩,⟨(R u96 Z1244 96),Z5564,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2247 48),Z6962,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3234⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨(R (R Z1516 u77 77) u85 85),Z5772,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2406 48),Z7331,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3465⟩,⟨⟨(R Z693 u10 10),Z5200,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z6136,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7617,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3713⟩,⟨⟨Z1016,Z5362,Z1016,Z1016⟩,⟨Z2027,(R (R Z6563 u34 34) u98 98),Z2027,Z2027⟩,(R Z2993 u114 114),Z4764⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4976,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1355 u89 89),Z5597,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2287 112),(R Z7057 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5100,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),Z5837,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2456 48),(R Z7409 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩,⟨⟨(R Z771 u77 77),Z5242,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1827,Z6288,Z1827,Z1827⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7734 u34 34) u98 98),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3823⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5395,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2073 112),Z6628,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3032,Z4847⟩⟩,⟨⟨⟨Z266,Z5001,Z266,Z266⟩,⟨Z1411,Z5669,Z1411,Z1411⟩,⟨Z2338,(R Z7119 u89 89),Z2338,Z2338⟩,Z3337⟩,⟨⟨Z544,Z5145,Z544,Z544⟩,⟨(R u96 Z1599 96),Z5954,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨Z895,Z5274,Z895,Z895⟩,⟨Z1924,(R (R Z6364 u34 34) u98 98),Z1924,Z1924⟩,⟨Z2835,(R (R Z7765 u34 34) u98 98),Z2835,Z2835⟩,Z3860⟩,⟨⟨(R u21 Z1149 21),Z5459,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6796 u34 34) u98 98),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3101,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4934,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1209 32),Z5541,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2227,Z6893,Z2227,Z2227⟩,Z3157⟩,⟨⟨(R Z326 u3 3),Z5046,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1457 96),Z5724,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2377 112),Z7169,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3437⟩,⟨⟨Z634,Z5186,Z634,Z634⟩,⟨(R u32 Z1642 32),Z6092,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),(R Z7579 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5339,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2002,(R Z6528 u89 89),Z2002,Z2002⟩,Z2959,Z3883⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4950,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1275 u17 17),Z5574,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2255 48),(R (R Z6994 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3252⟩,⟨⟨(R u1 Z417 1),Z5071,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1520 32),Z5787,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨(R u74 Z714 74),Z5204,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R Z7693 u34 34) u89 89) u98 98),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3735⟩,⟨⟨(R u116 Z1022 116),Z5373,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2035 48),(R (R Z6568 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2998 u114 114),Z4773⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4981,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1375,Z5616,Z1375,Z1375⟩,⟨Z2311,(R (R Z7071 u77 77) u89 89),Z2311,Z2311⟩,Z3320⟩,⟨⟨Z513,Z5111,Z513,Z513⟩,⟨(R u96 Z1559 96),Z5849,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),(R Z7415 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3533⟩,⟨⟨Z775,Z5258,Z775,Z775⟩,⟨(R u116 Z1854 116),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7740 u34 34) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3827⟩,⟨⟨Z1095,Z5401,Z1095,Z1095⟩,⟨(R (R Z2107 u33 33) u57 57),Z6700,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3047,Z4863⟩⟩,⟨⟨⟨Z288,Z5007,Z288,Z288⟩,⟨(R u32 Z1418 32),Z5685,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2345 u77 77),(R (R Z7128 u34 34) u98 98),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3384⟩,⟨⟨Z548,Z5153,Z548,Z548⟩,⟨(R u96 Z1603 96),Z5998,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R (R Z7491 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3618⟩,⟨⟨(R u50 Z899 50),Z5292,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u118 Z1953 118),(R (R Z6412 u34 34) u98 98),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2839,Z7775,Z2839,Z2839⟩,Z3866⟩,⟨⟨(R u21 Z1162 21),Z5511,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u74 Z2166 74),(R (R Z6839 u34 34) u98 98),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3115,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4938,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1218 32),Z5545,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2231,Z6928,Z2231,Z2231⟩,Z3181⟩,⟨⟨Z354,Z5056,Z354,Z354⟩,⟨(R u21 Z1477 21),Z5733,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2388 112),(R Z7300 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3447⟩,⟨⟨Z640,Z5192,Z640,Z640⟩,⟨(R u96 Z1646 96),Z6118,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2662 116),(R (R Z7593 u34 34) u98 98),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3701⟩,⟨⟨(R u67 Z972 67),Z5346,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z2013,(R (R Z6538 u34 34) u98 98),Z2013,Z2013⟩,(R u50 Z2964 50),Z4744⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4967,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1307,Z5578,Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R (R Z7000 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3261⟩,⟨⟨(R u1 Z424 1),Z5080,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1530 32),Z5810,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),(R (R Z7361 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨Z735,Z5212,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6236 u77 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R Z7697 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨Z1029,Z5377,Z1029,Z1029⟩,⟨(R u48 Z2047 48),Z6588,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3009,Z4789⟩⟩,⟨⟨⟨Z249,Z4992,Z249,Z249⟩,⟨Z1380,Z5651,Z1380,Z1380⟩,⟨Z2315,(R Z7084 u89 89),Z2315,Z2315⟩,Z3324⟩,⟨⟨Z524,Z5128,Z524,Z524⟩,⟨(R u32 Z1575 32),Z5861,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3559⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5265,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6320 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2797,(R (R Z7746 u34 34) u98 98),Z2797,Z2797⟩,Z3831⟩,⟨⟨(R u118 Z1134 118),Z5405,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2112,(R (R Z6721 u34 34) u98 98),Z2112,Z2112⟩,Z3051,Z4881⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5019,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5691,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),(R (R Z7134 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3394⟩,⟨⟨Z590,Z5164,Z590,Z590⟩,⟨(R u96 Z1607 96),Z6024,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2512 113),(R (R Z7522 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨(R Z904 u17 17),Z5304,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u118 Z1970 118),Z6424,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7812,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3871⟩,⟨⟨Z1184,Z5524,Z1184,Z1184⟩,⟨Z2189,(R (R Z6845 u34 34) u98 98),Z2189,Z2189⟩,(R (R Z3131 u53 53) u57 57),Z4922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24110 ok24110)
