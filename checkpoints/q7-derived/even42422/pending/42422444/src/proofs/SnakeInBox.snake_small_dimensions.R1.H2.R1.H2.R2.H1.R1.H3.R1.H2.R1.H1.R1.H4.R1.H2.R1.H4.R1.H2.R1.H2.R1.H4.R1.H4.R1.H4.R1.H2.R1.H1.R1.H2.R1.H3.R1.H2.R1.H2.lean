import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38444 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3318163) (lf 882803388063301674) (lf 1171593)) (node (lf 11342749833) (lf 9298077833243826683932) (lf 11342749833) (lf 11342749833)) (node (lf 12101460473106039095364) (lf 1107974028146950152) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114587295) (lf 9224011624975863758860) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198828687) (lf 3359031) (lf 1108015258624950342) (lf 113811198828687)) (node (lf 133602945179827) (lf 7600842279266732589100) (lf 133602945179827) (lf 133602945179827)) (node (lf 122059751022794) (lf 1125988427461771284) (lf 122059751022794) (lf 122059751022794)) (node (lf 16846266603) (lf 9076491716680959082510) (lf 16846266603) (lf 16846266603))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 9372062977818008420398) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1157559255793827878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 9224480000436622770190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870927) (lf 8043483061248158040088) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 9372026955618059157562) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 1157559258746617938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140467) (lf 945840589646643226) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13490135177) (lf 3326229) (lf 134148203790378) (lf 13490135177)) (node (lf 130304007577765) (lf 6862963501421172195358) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314784459) (lf 882782501436162060) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105567) (lf 882782497342308364) (lf 2105567) (lf 2105567))) (node (node (lf 79724190736521) (lf 3293509) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 9371765739143089799212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 1098966829831716886) (lf 7583965201) (lf 7583965201)) (node (lf 139104127639725) (lf 945833992576647182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 7822347327737772490804) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 10805428266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618513076) (lf 882786895523250196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191075032088930599054) (lf 8043618169236979400728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 8043744299713359953998) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 5239505895649074839560) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 90167335796772) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 614443) (lf 3408159) (lf 137447141654570) (lf 614443)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 88520215838734) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941733) (lf 9076707888363561631756) (lf 1941733) (lf 1941733))) (node (node (lf 1243039678521868309) (lf 3539279) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 6936804533563976614036) (lf 9371873825534146887724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410953392339) (lf 945844442769276954) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298240007367613317292) (lf 7748515294555805351950) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9297996782744185028662) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 1157560356110778418) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 7748380190965030502422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 160532187676709) (lf 7379409283991684235292) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 9372062999808240975958) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 9224011622776840503304) (lf 6241755165) (lf 6241755165)) (node (lf 139104127525053) (lf 91266847424550) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 112161730035853) (lf 3391789) (lf 107759522070596) (lf 112161730035853)) (node (lf 11879702701) (lf 9150566932148176764958) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 1157562552718147598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712081637) (lf 675618012249899022) (lf 16712081637) (lf 16712081637))) (node (node (lf 47832447049751) (lf 3375457) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 9371765740242601426990) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 1157560355171254308) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011597390000) (lf 9002920913168100835342) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 85837127663781805736280076) (lf 9297933711458680799248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 8855355991966666555450) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 115459526115398) (lf 14564368537) (lf 14564368537)) (node (lf 13872528070710125068344) (lf 7453232287984164061210) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 178126521434181) (lf 1157502079175065608) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 1098953083654062088) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889919) (lf 1107976775717666854) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1368207) (lf 3482023) (lf 97863917256746) (lf 1368207)) (node (lf 1342104577880981547) (lf 9371909845535072895004) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399365) (lf 1157503178955145228) (lf 14027399365) (lf 14027399365)) (node (lf 778321) (lf 9224038646573628030988) (lf 778321) (lf 778321))) (node (node (lf 26939175854093) (lf 3522875) (lf 137447141654598) (lf 26939175854093)) (node (lf 1089973376620331187) (lf 6715425585324827770924) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122059751022734) (lf 1157516373765963798) (lf 122059751022734) (lf 122059751022734)) (node (lf 1941613) (lf 7453223274187839537166) (lf 1941613) (lf 1941613))) (node (node (lf 84626873552489231146975240) (lf 3195253) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639541) (lf 7896026217641687826484) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 97867339808810) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 747678906701889556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52228882882575) (lf 7822131139562495524888) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 9372026963314640552008) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1157559260491448428) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163867) (lf 1107970178647900186) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 110512261177481) (lf 3424537) (lf 1062960569982205994) (lf 110512261177481)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656686547147) (lf 1157536164304470028) (lf 128656686547147) (lf 128656686547147)) (node (lf 2105565) (lf 76973196263436) (lf 2105565) (lf 2105565))) (node (node (lf 114908697043081) (lf 3342663) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 8855274919476792344620) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448465) (lf 1157515274522755098) (lf 14027448465) (lf 14027448465)) (node (lf 139104396091597) (lf 1107963581577904142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080612379) (lf 3244411) (lf 2080612379) (lf 2080612379)) (node (lf 34638576115755) (lf 9298113875234985246772) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441748119) (lf 135250735710250) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 909808493555925012) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 9298113859841822457880) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9371927887421373104206) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 5534662808028219293704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 882795691616272420) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 3020136461) (lf 3522847) (lf 882803388197666866) (lf 3020136461)) (node (lf 104465417232526) (lf 8855274911780210950174) (lf 104465417232526) (lf 104465417232526)) (node (lf 112713566560397) (lf 88520216068110) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443613413) (lf 6567707501054132387854) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3277139) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 9298122878036193493036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119861130461395) (lf 1157559254988521498) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826572574799) (lf 9076680867865308987406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119857371906203) (lf 5829855753602429288464) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001260109979) (lf 7896134305132256542774) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385289) (lf 909834887673495620) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 82468070047766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 98967590600869) (lf 7895918118056491204636) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 9372063002007264231514) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 693629112224530440) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 801731997835083814) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 43432789811215) (lf 3359023) (lf 945866977925742662) (lf 43432789811215)) (node (lf 11879686313) (lf 9372026940224896368670) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 1157516373631746068) (lf 1695823) (lf 1695823)) (node (lf 16711983273) (lf 7453160223793056235534) (lf 16711983273) (lf 16711983273))) (node (node (lf 10671562903) (lf 3490145) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841239) (lf 9297996778346138517550) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206611) (lf 141298384584742) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 9002956941965119864846) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572230805) (lf 9371765723749927010320) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 8855364999165921312826) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 134151224066118) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 9224119719063502241818) (lf 16712130745) (lf 16712130745))) (node (node (lf 10920724719606218129416) (lf 9371765730346996776988) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1026937276964864197) (lf 725164211529007112) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604047) (lf 74774173237256) (lf 8523604047) (lf 8523604047)) (node (lf 1153061709118423230) (lf 9002920926362240368678) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 22541666230281) (lf 3408145) (lf 909834881834975274) (lf 22541666230281)) (node (lf 59926403964965) (lf 9371927859933582409756) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 725164211797442572) (lf 13490495625) (lf 13490495625)) (node (lf 1056861) (lf 693631311247785996) (lf 1056861) (lf 1056861))) (node (node (lf 26939175837705) (lf 3440961) (lf 945866979804856394) (lf 26939175837705)) (node (lf 1482805) (lf 7600869300864496861228) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 88520752939030) (lf 5436465225) (lf 5436465225)) (node (lf 68726792233005) (lf 9002749776382260445198) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84122774184073) (lf 3342709) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 9297996781644673400884) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 10805100586) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 882786895388819476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798350) (lf 9371720692151699734552) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9371900864724097204300) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 141303619682414) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 9224480007033692536858) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 221197) (lf 3244315) (lf 1126010965704917034) (lf 221197)) (node (lf 1062946280693858444) (lf 7379508364282998194206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710789) (lf 141296640311308) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777825) (lf 9002812825677532119052) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252850316) (lf 3457353) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 7600977387255553949740) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 1157522971104264218) (lf 16174948553) (lf 16174948553)) (node (lf 139104127590573) (lf 7453286324582622838798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6107144219) (lf 3416479) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 9298239976024551850036) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068439) (lf 137447611514922) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 1098959680724058132) (lf 8121147447) (lf 8121147447))) (node (node (lf 270353) (lf 9372062965723380514840) (lf 270353) (lf 270353)) (node (lf 466993) (lf 9372081009808703979598) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 6567680476157833232392) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 9224281854147646013476) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 42334217805837) (lf 3309861) (lf 97863917420594) (lf 42334217805837)) (node (lf 7583703087) (lf 8043681222930297585694) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 945844441963970574) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547813) (lf 7748299121773691174926) (lf 16443547813) (lf 16443547813))) (node (node (lf 116558702772373) (lf 3424597) (lf 116558702772373) (lf 116558702772373)) (node (lf 34638307680295) (lf 9298239971626505338924) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 141298250367012) (lf 1744981) (lf 1744981)) (node (lf 69826438094895) (lf 1062927584633339918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261210) (lf 9371909859828724056118) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 107762944950340) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 909809593067552790) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 125356406571173) (lf 9297870667660967264284) (lf 125356406571173) (lf 125356406571173)) (node (lf 1450145) (lf 9372081032898448162936) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 747672312316477448) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728991) (lf 8707745999584586399782) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11745239183) (lf 3227955) (lf 1107996566926999622) (lf 11745239183)) (node (lf 16174686377) (lf 6641602578033813061672) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 1157522970701611028) (lf 61028197556239) (lf 61028197556239)) (node (lf 16174882985) (lf 9002686725987477143566) (lf 16174882985) (lf 16174882985))) (node (node (lf 14429659287) (lf 3244397) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418967) (lf 8855364992568851546158) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 141298384814118) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315731) (lf 9003074035555431710734) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506572181645) (lf 9371864802941729341456) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091067) (lf 9298113878533520130106) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 141304022384710) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 84669777657882) (lf 2056315) (lf 2056315))) (node (node (lf 11342766245) (lf 7896044218846057807900) (lf 11342766245) (lf 11342766245)) (node (lf 125358554316997) (lf 74775448076296) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967070927) (lf 639588115719241740) (lf 14967070927) (lf 14967070927)) (node (lf 1056893) (lf 945847188595556390) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 10268844169) (lf 3522833) (lf 111055641034794) (lf 10268844169)) (node (lf 90673421238059478307651596) (lf 8043537107742221467678) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 1157516373094875148) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 7453232280287582666764) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907356971112272592904) (lf 3547567) (lf 1108000964973805650) (lf 82209907356971112272592904)) (node (lf 64324987412517) (lf 8855247897879028072492) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 1062938032812687382) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091627) (lf 801718802353307662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307280490633) (lf 3424633) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622761) (lf 9150485879449511854132) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 115459526115370) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 81371242774548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122606218076311) (lf 7822230218754297856024) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 9371927886321861476428) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356763) (lf 1157560360539963508) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034554964132026) (lf 801730896981213220) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 352271) (lf 3473693) (lf 1099008059235991594) (lf 352271)) (node (lf 26941189349415) (lf 6863008537417445982238) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 725160913396727822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925349) (lf 76973196492812) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 3457357) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 9298077842039919706156) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033618231379) (lf 141297579507738) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298240007368016167084) (lf 9002812826777043746830) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 7896044233139708969014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068054) (lf 1157540564901183538) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204444672243) (lf 693636808805924886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1319057) (lf 6420178592157042720796) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 8707502788712033533960) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245757) (lf 91264163069990) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 112711552966797) (lf 3162411) (lf 1062947375977168946) (lf 112711552966797)) (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 1098966829294845966) (lf 130305886822541) (lf 130305886822541)) (node (lf 909351) (lf 9076464695083194810382) (lf 909351) (lf 909351))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 9372080991117006307372) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 1157540563961659428) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323012656) (lf 1125977980356050958) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 33537051025421) (lf 9371657637358869921808) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124085) (lf 9372062982216054931510) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 1157560357318737988) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259515480) (lf 1107967979624972310) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11745435815) (lf 6641602571436743295004) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 141300800765985) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 909801896485928968) (lf 1826911) (lf 1826911)) (node (lf 69826975227999) (lf 945847186716409894) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 113811198713999) (lf 3375413) (lf 1108000964973576262) (lf 113811198713999)) (node (lf 168228903354419) (lf 9371864816135868874792) (lf 168228903354419) (lf 168228903354419)) (node (lf 100948774286038799349235726) (lf 1157554856539291668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131956697792680) (lf 693632412638461966) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 118209782210711) (lf 3375473) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 9371927869829187059758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 1157554857747251238) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1107963581578461198) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9298140900131284402234) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157559258209747018) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243499579) (lf 801725403449671706) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97318121808009) (lf 9297996768450533867548) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762757857351) (lf 1157554855733985288) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 8707502790911056789516) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 9003074048749571244070) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 1237129) (lf 3350935) (lf 97861232902186) (lf 1237129)) (node (lf 6789194545579406164104) (lf 9371864809538799108124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 1157560353292206088) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9371950412022486253726) (lf 666609713483513868) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 927837191354318991) (lf 3506487) (lf 1126029657402867782) (lf 927837191354318991)) (node (lf 133603213615283) (lf 8855220876281263800364) (lf 133603213615283) (lf 133603213615283)) (node (lf 999913480378728590) (lf 1157509776696098838) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 15906726091) (lf 9224065669270903930894) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 3506545) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 9372080992216517935150) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 1107976778603741222) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675407239156768820) (lf 6124994653782087483412) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52228882915343) (lf 6420178589958019465240) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 9298276008120105762874) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 1157560358258262098) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 1062934181703106586) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 13490266249) (lf 3211543) (lf 135247849635882) (lf 13490266249)) (node (lf 130304007577741) (lf 7600833264370896437278) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314800843) (lf 88520081850380) (lf 129207314800843) (lf 129207314800843)) (node (lf 1826977) (lf 76970511908876) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015053) (lf 3342661) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593222676) (lf 7527109346167288709164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 1157559254720086038) (lf 14027448525) (lf 14027448525)) (node (lf 130307900154029) (lf 1062927584633110542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969822190145161576584) (lf 3162491) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 9371873829932193398836) (lf 1531963) (lf 1531963)) (node (lf 103366625961301253300994070) (lf 17247879210) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298276040563618382004) (lf 882786898207604756) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843104918) (lf 9298077831044803428376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 1098968476816850980) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1155085) (lf 3440927) (lf 1108019656671526954) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 7822257243650597011486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 141296773971982) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 945832894944395276) (lf 2007269) (lf 2007269))) (node (node (lf 1243039680132481045) (lf 3162451) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9002857885867424759972) (lf 8855392013067104190508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361361107) (lf 1157554856941944858) (lf 133605361361107) (lf 133605361361107)) (node (lf 8523751535) (lf 8707745986390446866446) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 9371783759039157452854) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401673) (lf 1125997774183022642) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 747680008897871894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517413531813) (lf 7526983236581629083676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 9372081014206750490710) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 6124985639985762959368) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 1098969576328478758) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 918828892453732493) (lf 3457325) (lf 1098986069003124804) (lf 918828892453732493)) (node (lf 11879702697) (lf 9298140884738121613342) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 1157507577538592788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175112393) (lf 6567716508253387145230) (lf 16175112393) (lf 16175112393))) (node (node (lf 1252047977422454807) (lf 3408225) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135802102669491) (lf 7600896323561772761134) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 1125990077601628196) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 9076707889463073259534) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736230924) (lf 9371720687753653223440) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 9298077849736501100602) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 141303082745926) (lf 16711885001) (lf 16711885001)) (node (lf 16712130805) (lf 7748380193164053757978) (lf 16712130805) (lf 16712130805))) (node (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 178126521466949) (lf 1157503178686709768) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 1125974681820938248) (lf 6376054863) (lf 6376054863)) (node (lf 140204310257855) (lf 1125991174495584294) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1368215) (lf 3514795) (lf 1098976173398310954) (lf 1368215)) (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 725160913262510092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1056863) (lf 6124994649384040972300) (lf 1056863) (lf 1056863))) (node (node (lf 44531361898509) (lf 3350935) (lf 1108019656671526982) (lf 44531361898509)) (node (lf 133053122248883) (lf 6862999537914772619308) (lf 133053122248883) (lf 133053122248883)) (node (lf 122059683872910) (lf 88520752709654) (lf 122059683872910) (lf 122059683872910)) (node (lf 68727060930637) (lf 7748371179367729233934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252200188107210772) (lf 3228021) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 9371765743541136310324) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834291348) (lf 141299189956650) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641320629) (lf 7748380189865518874644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 52231030431767) (lf 8043492068447412797464) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341879) (lf 8855365009061525962828) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 1157560360003092588) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578791611) (lf 1125984577425817626) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 110512261243017) (lf 3473689) (lf 111058056986666) (lf 110512261243017)) (node (lf 130304812884109) (lf 9297942726354516951070) (lf 130304812884109) (lf 130304812884109)) (node (lf 128657491853515) (lf 945844441829752844) (lf 128657491853515) (lf 128657491853515)) (node (lf 1810593) (lf 1098955282677317644) (lf 1810593) (lf 1810593))) (node (node (lf 114910844559501) (lf 3375433) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996995749) (lf 9150422824656682041388) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 747686059164614682) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091565) (lf 1125977980355821582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437673631771) (lf 3342715) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450035) (lf 9371900851529957670964) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068499) (lf 141303753916458) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523817079) (lf 945837291111759892) (lf 8523817079) (lf 8523817079))) (node (node (lf 270367) (lf 9371900836136794882072) (lf 270367) (lf 270367)) (node (lf 516145) (lf 9298239990318203011150) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 5682236760618164142088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329235005) (lf 90167336026148) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 24740957921293) (lf 3178789) (lf 882803390882021426) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9150422816960100646942) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629963) (lf 141296774201358) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906676933) (lf 7231790287708884205582) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 3293523) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 8855419034664868462636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133055269994707) (lf 1157560354500165658) (lf 133055269994707) (lf 133055269994707)) (node (lf 69826572574767) (lf 9224254820455253835790) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981886983952629915) (lf 6420151563962208682000) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855787295844221082) (lf 9150512902146787754038) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901717) (lf 1157536168062566468) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822294) (lf 909809593067323414) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1026919682631073957) (lf 8043492070646436053020) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515697) (lf 9298276037806919712880) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 738665108498317320) (lf 14832853149) (lf 14832853149)) (node (lf 9445872510601273245884) (lf 8707664934791293583398) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 43433863553039) (lf 3326257) (lf 1062960569982206022) (lf 43433863553039)) (node (lf 11879686289) (lf 9298275992726942973982) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 88520618491924) (lf 61028197556295) (lf 61028197556295)) (node (lf 15369576617) (lf 7748308128972945932302) (lf 15369576617) (lf 15369576617))) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322675) (lf 9371783754641110941742) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330785941) (lf 1157522971909570598) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846348531) (lf 9076743918260092289038) (lf 16846348531) (lf 16846348531))) (node (node (lf 103914386186381) (lf 8043618164838932889616) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 141303619682374) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775325369) (lf 801725399423074330) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 97318121824421) (lf 7379535384781250838556) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 747686057956655112) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 5534662810227242549260) (lf 6375989279) (lf 6375989279)) (node (lf 1153061708849987774) (lf 9076707902657212792870) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 40133852274697) (lf 3440913) (lf 1062957271447273514) (lf 40133852274697)) (node (lf 59926403964941) (lf 9372026939125384740892) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399305) (lf 1157509776025010188) (lf 14027399305) (lf 14027399305)) (node (lf 729169) (lf 693631313126834188) (lf 729169) (lf 729169))) (node (node (lf 44531361882121) (lf 3473729) (lf 9076743951245441122378) (lf 44531361882121)) (node (lf 64325255864371) (lf 7822230229749414133804) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965263) (lf 141297311072278) (lf 7583965263) (lf 7583965263)) (node (lf 1639378441600868428) (lf 747675606287958030) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639145) (lf 9371783757939645825076) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587159) (lf 17247551530) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 81368558419988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550765582) (lf 7600842268271616311320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9371909871923351961676) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 141303753916526) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501134042) (lf 747687700915863588) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 352269) (lf 3375389) (lf 1062964968028782634) (lf 352269)) (node (lf 1062952877965025420) (lf 7822230222052832739358) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 42336231399437) (lf 1157559254048997388) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105553) (lf 882782500161093644) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850312) (lf 3539273) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702322573461) (lf 8043699245025388494892) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 882794047985975322) (lf 14027399313) (lf 14027399313)) (node (lf 130307497500845) (lf 7748434229762512535566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949035) (lf 9372026952319524274228) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568621101266) (lf 141304022384682) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440148023) (lf 1107966880113016852) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 401441) (lf 9371909876321398472788) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 639585918575034376) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672121417788) (lf 1107975676206366756) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 95118293082253) (lf 3326245) (lf 1107983372787433522) (lf 95118293082253)) (node (lf 3288703017) (lf 8043699237328807100446) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 1157554856136638478) (lf 114912724033677) (lf 114912724033677)) (node (lf 15369543845) (lf 8707529813608332689422) (lf 15369543845) (lf 15369543845))) (node (node (lf 116560313385109) (lf 3539285) (lf 116560313385109) (lf 116560313385109)) (node (lf 34638307680279) (lf 9372026947921477763116) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135158341) (lf 141298250596388) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 78072708120590) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 8043483056850111528976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450842) (lf 9371927874227233570870) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901657) (lf 141300398407748) (lf 8120901657) (lf 8120901657)) (node (lf 1144050111280234678) (lf 1062931982679851030) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 88520082333708) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 801715503818424328) (lf 16980353229) (lf 16980353229)) (node (lf 69827243728959) (lf 882796793812254758) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13892722831) (lf 3277107) (lf 1126010965704917062) (lf 13892722831)) (node (lf 16174686353) (lf 9371729708147047514152) (lf 16174686353) (lf 16174686353)) (node (lf 61029271330887) (lf 141297176854548) (lf 61029271330887) (lf 61029271330887)) (node (lf 16711753897) (lf 9076473702282449567758) (lf 16711753897) (lf 16711753897))) (node (node (lf 118209782161559) (lf 3309933) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 9298086850338686091310) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 909818394999078950) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 9076861011850404134926) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414157133615939732) (lf 9371873810140984098832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 9371900854828492554298) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1157540566511796298) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979483) (lf 1098962979258712090) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 11879653543) (lf 8043618171436002656284) (lf 11879653543) (lf 11879653543)) (node (lf 47834058006599) (lf 141296371548168) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587355) (lf 7231763265011608305676) (lf 17114587355) (lf 17114587355)) (node (lf 1056889) (lf 9076743931454231822374) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 11342585993) (lf 3178773) (lf 115454224416810) (lf 11342585993)) (node (lf 90673421238057828838834188) (lf 9371702681051725103134) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 88520081621004) (lf 5302231115) (lf 5302231115)) (node (lf 1827037) (lf 7748380185467472363532) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849072140) (lf 3178821) (lf 1126015363751723090) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 9150395803058917769260) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 1157554856673509398) (lf 5436448785) (lf 5436448785)) (node (lf 132507057873101) (lf 882783596853936142) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 141301337702442) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 1098959680723828756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014032031887) (lf 7896017195049270280216) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9372026965513663807564) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 1157562559563251828) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 90164651442212) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 614415) (lf 3490077) (lf 1108015258624950314) (lf 614415)) (node (lf 25841409253391) (lf 8043600158137004769310) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1157506477624295438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990885) (lf 1098955282677547020) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3490125) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823237144659) (lf 909815645750247450) (lf 185823237144659) (lf 185823237144659)) (node (lf 8855504637150434525356) (lf 9076599803072016171022) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6107389979) (lf 3359103) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 8043618185729653817398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568621101206) (lf 1157554858552557618) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775538391) (lf 738672806958759958) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 9372062998708729348180) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 639585921259388936) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 909818389160345638) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 94568470151309) (lf 3309867) (lf 1107983372787761202) (lf 94568470151309)) (node (lf 7583703081) (lf 9371900839435329765406) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 1157559254183215118) (lf 130306960629901) (lf 130306960629901)) (node (lf 974919) (lf 9224038647673139658766) (lf 974919) (lf 974919))) (node (node (lf 30238650343447) (lf 3391835) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 7379508373079091216430) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 1157554857613033508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132188794928) (lf 7748542316153569624078) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 51129237069837) (lf 9371702673355143708688) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124077) (lf 9372080996614564446262) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1157562556342026308) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259515448) (lf 747682203357724698) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282306727) (lf 8043555121041219354652) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 141303082745889) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 945830694041763848) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186634616894) (lf 1062940778772873254) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11745353871) (lf 3391797) (lf 1126015363751493702) (lf 11745353871)) (node (lf 168229171789875) (lf 9372026945722454507560) (lf 168229171789875) (lf 168229171789875)) (node (lf 100949364644900102929465358) (lf 88520619048980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136354744303784) (lf 7748326143371455447054) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14429905047) (lf 3408241) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 9298239972726016966702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 91270270533670) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 1125977980356378638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17044242358287) (lf 9372080975723843518480) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 9371927876426256826426) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 1157560357721391178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1702429936701104186) (lf 882790194058133530) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 11879653541) (lf 9371783744745506291740) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 88519813742600) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 639588120282644492) (lf 14967038111) (lf 14967038111)) (node (lf 2105593) (lf 1098969576329035814) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 1368201) (lf 3416479) (lf 909824986230177834) (lf 1368201)) (node (lf 32438747504683) (lf 8043735265026314502172) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101460473106039095304) (lf 1125988426656464904) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778333) (lf 7231790286609372577804) (lf 778333) (lf 778333))) (node (node (lf 1187857) (lf 3522871) (lf 134148204118086) (lf 1187857)) (node (lf 133603213631667) (lf 9297942734051098345516) (lf 133603213631667) (lf 133603213631667)) (node (lf 114363102478478) (lf 1157515274254319638) (lf 114363102478478) (lf 114363102478478)) (node (lf 16846250187) (lf 738668407033200654) (lf 16846250187) (lf 16846250187))) (node (node (lf 48929945329673) (lf 3539313) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639543) (lf 7379517383576880857140) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 1157560355305472038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675405039931916340) (lf 693635711173345300) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 9372062984415078187066) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 1157562557281550418) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140443) (lf 84669777887258) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 92919001391241) (lf 3326231) (lf 137447141326890) (lf 92919001391241)) (node (lf 103915460010125) (lf 8043555122140730982430) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 141296639983628) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1810649) (lf 909804095509184524) (lf 1810649) (lf 1810649))) (node (node (lf 114908697059469) (lf 3162439) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 7600896322462261133356) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 1157560354231730198) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091621) (lf 78072707891214) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33539064487963) (lf 7896161325630509187124) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215052822) (lf 134151224066090) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150688575524852891828) (lf 9076680871163843870740) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843104910) (lf 9371864807339775852568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9371909873022863589454) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 630578719320277000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 1125990074983727140) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1946296333) (lf 3473695) (lf 1126034055449444394) (lf 1946296333)) (node (lf 855780697969049742) (lf 7896044219945569435678) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849541) (lf 882794047180668942) (lf 121509793849541) (lf 121509793849541)) (node (lf 1876165) (lf 5534689832924518449166) (lf 1876165) (lf 1876165))) (node (node (lf 1243039680132513813) (lf 3195219) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9002857885867424759956) (lf 9298113870836938735660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133605361377491) (lf 88521021702170) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211023) (lf 882783599672721422) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610995) (lf 9371846809433940754486) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901719) (lf 1157562555134066738) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421719) (lf 9076545764274534137878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905692598437) (lf 7600770212876601507868) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 9298239996915272777818) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 675614713715015688) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131196) (lf 1107976775717437478) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1171471) (lf 3506477) (lf 1126007667170000964) (lf 1171471)) (node (lf 11879702673) (lf 9371927861033094037534) (lf 11879702673) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 1157509776561881108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175112361) (lf 7231799294908138962958) (lf 16175112361) (lf 16175112361))) (node (node (lf 1252047979033067543) (lf 3440993) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135802102669479) (lf 8043618181331607306286) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1157562554194542628) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846332147) (lf 8707809036785230168078) (lf 16846332147) (lf 16846332147))) (node (node (lf 86322065875085) (lf 7822230214356251344912) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 9371864826031473524794) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 10805428294) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554777) (lf 8707610884998695272474) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10920724715757726105608) (lf 6863008536317934354460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 117111747322053) (lf 666607520298729480) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 909801896486158344) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118619870) (lf 7748542329347709157414) (lf 1153061709118619870) (lf 1153061709118619870))))) (node (node (node (node (lf 91269532598408) (lf 3547567) (lf 1107983372787269674) (lf 91269532598408)) (node (lf 59926672416811) (lf 9150566931048665137180) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270277) (lf 1157506477490077708) (lf 14564270277) (lf 14564270277)) (node (lf 761945) (lf 675616912738271244) (lf 761945) (lf 761945))) (node (node (lf 26939175854089) (lf 3375425) (lf 1126034055449444422) (lf 26939175854089)) (node (lf 133053390684339) (lf 7379508371979579588652) (lf 133053390684339) (lf 133053390684339)) (node (lf 1712209) (lf 141297310842902) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 8707601871202370748430) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107210760) (lf 3277173) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 7822257255745224917044) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 107762944606250) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 747678909386244116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664234464075638292494) (lf 6641602569237720039448) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9298086866831360507980) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 1126029660020228204) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578660539) (lf 909811794506760218) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 900812294652559497) (lf 3490073) (lf 1098989367538040874) (lf 900812294652559497)) (node (lf 846773498580074636) (lf 9371729702649489375262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491869899) (lf 1157540562351046668) (lf 128657491869899) (lf 128657491869899)) (node (lf 1777873) (lf 1107962482066276364) (lf 1777873) (lf 1777873))) (node (node (lf 6493974569610265067656) (lf 3408201) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996995733) (lf 9297996777246626889772) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948557) (lf 88521021145114) (lf 16174948557) (lf 16174948557)) (node (lf 132507057627309) (lf 7231925395697705566222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50029859676187) (lf 3375485) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 9371909858729212428340) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 137447141097505) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827109511255) (lf 1062930883168223252) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270365) (lf 9372026936926361485336) (lf 270365) (lf 270365)) (node (lf 499769) (lf 9372026966613175435342) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 6051171642093026263048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 1125990074983956516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 42333143965709) (lf 3227941) (lf 909824986230341682) (lf 42333143965709)) (node (lf 3288719401) (lf 9297996769550045495326) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849485) (lf 909815644944941070) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676901) (lf 666610814874189838) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3342675) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 133055538430163) (lf 1157562553523453978) (lf 133055538430163) (lf 133055538430163)) (node (lf 62129856700463) (lf 909805195021041678) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119859250954395) (lf 7600743184681767469072) (lf 119859250954395) (lf 119859250954395)) (node (lf 1126004373065261234) (lf 9371873831031705026614) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385241) (lf 1157540566109143108) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371822262) (lf 82470754402326) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125355869667493) (lf 8855148809891132719132) (lf 125355869667493) (lf 125355869667493)) (node (lf 1515681) (lf 9372063014101892137072) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 747672307753074696) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 801732000519438374) (lf 2089087) (lf 2089087)))) (node (node (node (lf 43433863667727) (lf 3162419) (lf 111058056986694) (lf 43433863667727)) (node (lf 16174686381) (lf 9372062969021915398174) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 141297176625172) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712081609) (lf 8707538820807587446798) (lf 16712081609) (lf 16712081609))) (node (node (lf 118208171548823) (lf 3539297) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 9298077843139431333934) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 1157532867514368038) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 9224317870850037137422) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572230797) (lf 9297996761853464100880) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 9371873833230728282170) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 135250735710278) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712114393) (lf 84667093303322) (lf 16712114393) (lf 16712114393))) (node (node (lf 101716168335525) (lf 7527109337371195686940) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358017413317) (lf 1157516372826439688) (lf 125358017413317) (lf 125358017413317)) (node (lf 8523603999) (lf 5682236762817187397644) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 9224281855247157641254) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 40134926016521) (lf 3457297) (lf 107759522054186) (lf 40134926016521)) (node (lf 59926403915789) (lf 9372062967922403770396) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211803272) (lf 1157515273583230988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056857) (lf 747674506776330252) (lf 1056857) (lf 1056857))) (node (node (lf 44533509398537) (lf 3506497) (lf 1107996566927294538) (lf 44533509398537)) (node (lf 64325524299827) (lf 7896017206044386557996) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465169) (lf 909815645481811990) (lf 5436465169) (lf 5436465169)) (node (lf 1639378441600868396) (lf 747675608167006222) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 119307280507029) (lf 3375481) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 7600959377255090946100) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 111061479538730) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641074869) (lf 945837291111530516) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421577519247) (lf 9297942723055982067736) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 8855419052257054507084) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 137449758998638) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 747687702794911780) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 614413) (lf 3391773) (lf 115456103563306) (lf 614413)) (node (lf 1062952877763625100) (lf 8043591150937750011934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 1107974028415385612) (lf 59928551661581) (lf 59928551661581)) (node (lf 1712289) (lf 909804095509413900) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252833928) (lf 3375437) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973625493) (lf 8855355984270085161004) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 88521021374490) (lf 16174948497) (lf 16174948497)) (node (lf 139104127393965) (lf 8707664921597154050062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3959676955) (lf 3473789) (lf 3959676955) (lf 3959676955)) (node (lf 67623924949019) (lf 9298276004821570879540) (lf 67623924949019) (lf 67623924949019)) (node (lf 999917878962176150) (lf 141299190120498) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800631) (lf 1125981278890934292) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 1056817) (lf 9371927890719907987540) (lf 1056817) (lf 1056817)) (node (lf 8389369947) (lf 7453124191697502322696) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 801731996492840998) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 112710479126669) (lf 3424553) (lf 1125997771565350962) (lf 112710479126669)) (node (lf 3288702993) (lf 9371864810638310735902) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 88520216395790) (lf 130306155323533) (lf 130306155323533)) (node (lf 974959) (lf 666610817558544398) (lf 974959) (lf 974959))) (node (node (lf 116560313417877) (lf 3359063) (lf 116560313417877) (lf 116560313417877)) (node (lf 30239992635415) (lf 9298276000423524368428) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 909817295487451172) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242064) (lf 1098956382189174798) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 33537051025429) (lf 6862900443329807499280) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004372998078618) (lf 9372026953419035902006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 1157559257807093828) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 82470754631702) (lf 2039929) (lf 2039929))) (node (node (lf 3691323431) (lf 6862945485923151052828) (lf 3691323431) (lf 3691323431)) (node (lf 2105505) (lf 88520619204628) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 882780298319052808) (lf 14832738461) (lf 14832738461)) (node (lf 69827243663455) (lf 9224254833649393369126) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 96217938927759) (lf 3309875) (lf 1062964968028782662) (lf 96217938927759)) (node (lf 1466419) (lf 9371765736944066543656) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 909815645347594260) (lf 61028197523471) (lf 61028197523471)) (node (lf 136355549839560) (lf 693632410759413774) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 12282224791) (lf 3342701) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 8855419035764380090414) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307415701) (lf 945847192018108454) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 9224434964440348983310) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939724) (lf 9371900831738748370960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 8855419042361449857082) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1157554860163170378) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979451) (lf 1107970178647670810) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12416524455) (lf 8855274910680699322396) (lf 12416524455) (lf 12416524455)) (node (lf 5302198343) (lf 909815644542287880) (lf 5302198343) (lf 5302198343)) (node (lf 14967070879) (lf 639588117598289932) (lf 14967070879) (lf 14967070879)) (node (lf 1056881) (lf 9224317884044176670758) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 13490069641) (lf 3277077) (lf 129749620408362) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 6420241643651337650206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 141296639754252) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 8707610877302113878028) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072136) (lf 3227973) (lf 9224480052113669275756) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 88520753266710) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873069) (lf 78070023536654) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 141303082745898) (lf 65427317907479) (lf 65427317907479)) (node (lf 134705544077493) (lf 1107966880112787476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 122606218076303) (lf 9371765728147973521432) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9372062994310682837068) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 1126035157578367094) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372076526007534436538) (lf 909817289648717860) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 352283) (lf 3522845) (lf 134148204118058) (lf 352283)) (node (lf 61026049810471) (lf 9371765731446508404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 1157507577135939598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990891) (lf 1107962482066505740) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3539277) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 8855364991469339918380) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505580115) (lf 909811795781828634) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298240007368015970476) (lf 9224173755661961019406) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10404369013426501156891) (lf 3383707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399648923) (lf 8855274924974350483510) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568553951382) (lf 141299190448178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 747680004334469142) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 160531650773029) (lf 6715326497336932417564) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564849) (lf 9372026971011221946454) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 9002650693891923230728) (lf 6241820701) (lf 6241820701)) (node (lf 139105067049149) (lf 945847186716180518) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 112160656195725) (lf 3326251) (lf 909834881834991684) (lf 112160656195725)) (node (lf 7583703057) (lf 8043744273325080887326) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 1107974028549603342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974887) (lf 5682272792713718054926) (lf 974887) (lf 974887))) (node (node (lf 47830836387863) (lf 3490139) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 9371756733043346669614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 141298250924068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 8707773007988211138574) (lf 16175177937) (lf 16175177937))) (node (node (lf 85835946946058649289785356) (lf 6641602564839673528336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8043681238323460374586) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 111061479538758) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950812216) (lf 6567788572444494970906) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282355879) (lf 9297933718055750565916) (lf 12282355879) (lf 12282355879)) (node (lf 1459212463857270853) (lf 17247879201) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 1062924286098227208) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186097745982) (lf 91266847653926) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13892837519) (lf 3424565) (lf 129749754937414) (lf 13892837519)) (node (lf 168229171806259) (lf 6641611587432091074604) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858300559) (lf 141297177182228) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355549610152) (lf 693632415322816526) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 963870386419859607) (lf 3441009) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076653869361651925142) (lf 9372026949020989390894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 141298385141798) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 34636696870935) (lf 5829873772398985314328) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 9150666026733141884986) (lf 16980091037) (lf 16980091037)) (node (lf 104575551798932480008470554) (lf 1157554860700041298) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1702428837122097210) (lf 882790196742488090) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 101716168319113) (lf 8043681221830785957916) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 141296371875848) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587343) (lf 9002650696090946486284) (lf 17114587343) (lf 17114587343)) (node (lf 2105585) (lf 1107976775717994534) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 1237135) (lf 3449251) (lf 945853783786012714) (lf 1237135)) (node (lf 3959791659) (lf 9371900838335818137628) (lf 3959791659) (lf 3959791659)) (node (lf 12101460473106039078920) (lf 725157614727577612) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778329) (lf 666609715362562060) (lf 778329) (lf 778329))) (node (node (lf 9346855575561) (lf 3359035) (lf 135247849963590) (lf 9346855575561)) (node (lf 102266796671155) (lf 9371729710346070769708) (lf 102266796671155) (lf 102266796671155)) (node (lf 999913480378728590) (lf 747686058896179222) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 137454793089226) (lf 738668408912248846) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 48932092846101) (lf 3178869) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 7822239241346715402292) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 1157562554328760358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675407238955171892) (lf 747678904822841364) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 34636696838159) (lf 7600770210677578252312) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 9371864833728054919240) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 141303082762348) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 1098962979258941466) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 110511187435657) (lf 3408153) (lf 945866977925742634) (lf 110511187435657)) (node (lf 130304812884133) (lf 9297933719155262193694) (lf 130304812884133) (lf 130304812884133)) (node (lf 119860593524939) (lf 909815644810723340) (lf 119860593524939) (lf 119860593524939)) (node (lf 1810641) (lf 945832893065019404) (lf 1810641) (lf 1810641))) (node (node (lf 97316510998665) (lf 3211591) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973740181) (lf 8043618180232095678508) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948559) (lf 1125988427595989014) (lf 16174948559) (lf 16174948559)) (node (lf 132507057823917) (lf 1098956382188945422) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 67624059232299) (lf 8855392017465150701620) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415315) (lf 141303619682346) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 9224254823753788719124) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843072142) (lf 8043735262827291246616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516157) (lf 9298140911126400680014) (lf 516157) (lf 516157)) (node (lf 9224371956933029675162) (lf 5460875831733246869512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 801730898323456036) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 5167521805) (lf 3490079) (lf 1126035154961088554) (lf 5167521805)) (node (lf 104465417232550) (lf 8043618172535514284062) (lf 104465417232550) (lf 104465417232550)) (node (lf 130305886871749) (lf 1157532865903755278) (lf 130305886871749) (lf 130305886871749)) (node (lf 1876133) (lf 6051198666989325418510) (lf 1876133) (lf 1876133))) (node (node (lf 99516339658901) (lf 3227987) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 9371900847131911159852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089990970954121427) (lf 141297579835418) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7584210991) (lf 9002893891570336563214) (lf 7584210991) (lf 7584210991))) (node (node (lf 102265185861787) (lf 3539327) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001528610971) (lf 9371864823832450269238) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 107762944622660) (lf 5973401625) (lf 5973401625)) (node (lf 135805995245751) (lf 801723200399818774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 7822131141761518780444) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 9372026973210245202010) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 6125012661583527231496) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 1125991174495354918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 25840603766799) (lf 3522861) (lf 909834884250943556) (lf 25840603766799)) (node (lf 16174686383) (lf 9298239963929923944478) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 747686058761961492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16711983305) (lf 675618014128947214) (lf 16711983305) (lf 16711983305))) (node (node (lf 1252047979033116695) (lf 3473761) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015642841255) (lf 8855274920576303972398) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785989) (lf 91270269976614) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 945833994456023054) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386186389) (lf 9371756716550672252944) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107757) (lf 8043708259921224646714) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 17247879238) (lf 16711884953) (lf 16711884953)) (node (lf 16712130777) (lf 747682207921127450) (lf 16712130777) (lf 16712130777))) (node (node (lf 10920724719606218145800) (lf 8043600157037493141532) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377247941) (lf 1157506477221642248) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 1062924286098456584) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 909818391576526886) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1122313) (lf 3383707) (lf 107756837699626) (lf 1122313)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 1157507577001721868) (lf 119310502109321) (lf 119310502109321)) (node (lf 761937) (lf 675616914617319436) (lf 761937) (lf 761937))) (node (node (lf 44531361898505) (lf 3408193) (lf 1126035154961088582) (lf 44531361898505)) (node (lf 133053390700723) (lf 7527082324569524437036) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465229) (lf 1157522970835828758) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 738668411596603406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107194376) (lf 3309941) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 8043618184630142189620) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587207) (lf 4697964577) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 801722100888190996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572614550798358) (lf 7822194189957278826520) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9371873843126332932172) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 1157562559026380908) (lf 122610245066955) (lf 122610245066955)) (node (lf 138005018534075) (lf 1125984577426145306) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 122893) (lf 3522841) (lf 1107996566926999594) (lf 122893)) (node (lf 1062952877965025444) (lf 6862999530218191224862) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 1157554856002420748) (lf 1679437) (lf 1679437)) (node (lf 2105561) (lf 801717706868277260) (lf 2105561) (lf 2105561))) (node (node (lf 7674566190327676371080) (lf 3424585) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 141297579278362) (lf 14027432081) (lf 14027432081)) (node (lf 139104127590605) (lf 801718803695550478) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3959660571) (lf 3391869) (lf 3959660571) (lf 3959660571)) (node (lf 67624193450011) (lf 9371927873127721943092) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 137449758998570) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511223) (lf 81371243003924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270361) (lf 9298275989428408090648) (lf 270361) (lf 270361)) (node (lf 499761) (lf 9372062995410194464846) (lf 499761) (lf 499761)) (node (lf 1810525) (lf 639585916695986184) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 9002920925262728740900) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 42334217707533) (lf 3260709) (lf 945853783786176562) (lf 42334217707533)) (node (lf 3288719377) (lf 9371783745845017919518) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871693) (lf 1157536164438687758) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443547845) (lf 7453151216593801478158) (lf 16443547845) (lf 16443547845))) (node (node (lf 98966516727957) (lf 3391829) (lf 98966516727957) (lf 98966516727957)) (node (lf 31339772796951) (lf 9371927868729675431980) (lf 31339772796951) (lf 31339772796951)) (node (lf 133055538446547) (lf 1157516374705487908) (lf 133055538446547) (lf 133055538446547)) (node (lf 8523735087) (lf 945833992576876558) (lf 8523735087) (lf 8523735087))) (node (node (lf 119859250970779) (lf 5829873768000938803216) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 9371900852629469298742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 1157554859760517188) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516011702) (lf 1107967979624415254) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125356406538405) (lf 9150296715071022415900) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105529) (lf 9372081028500401651824) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 747672309632122888) (lf 16980353237) (lf 16980353237)) (node (lf 69827243729007) (lf 882796791127900198) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 10671497359) (lf 3195187) (lf 1098989367538040902) (lf 10671497359)) (node (lf 11879653521) (lf 9372080983420424912926) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534031) (lf 801729254290505748) (lf 52232104534031) (lf 52232104534031)) (node (lf 16712081577) (lf 675618016813301774) (lf 16712081577) (lf 16712081577))) (node (node (lf 12282175639) (lf 3178861) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 9371864819434403758126) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 91270270205990) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 1062927584767868942) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 8043681215233716191248) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 141303753916486) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812229816) (lf 945840589646413850) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554284229) (lf 88519813185544) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070935) (lf 6051171644292049518604) (lf 14967070935) (lf 14967070935)) (node (lf 1056895) (lf 8707809049979369701414) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 40134926082057) (lf 3490065) (lf 1107993268392067114) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 6862945487022662680606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 747686058225090572) (lf 1663051) (lf 1663051)) (node (lf 729121) (lf 747674508655378444) (lf 729121) (lf 729121))) (node (node (lf 82208726765350394861289480) (lf 3522881) (lf 9224471026222716846154) (lf 82208726765350394861289480)) (node (lf 29140480991253) (lf 8043591158634331406380) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 1157536164975558678) (lf 5436448841) (lf 5436448841)) (node (lf 1639378441399271468) (lf 747675610851360782) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 8855337974269622157364) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 141300800765994) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 1062930883167993876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014032031895) (lf 7379508360984463310872) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 9298140910026889052236) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 141304022384750) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501002938) (lf 747687705479266340) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 221199) (lf 3440925) (lf 1108000964973576234) (lf 221199)) (node (lf 8707709976289488437388) (lf 9371756724247253647390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 1125988426924900364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9445732885817342951584) (lf 1062926485121712140) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9150503889449974857772) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 84671052955674) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 801718806379905038) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6107160603) (lf 3506557) (lf 6107160603) (lf 6107160603)) (node (lf 67623924883483) (lf 9372062981116543303732) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061571222) (lf 909824992068845618) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 6125012669280108625942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 9298239993616737894484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 7748272096877392019464) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245805) (lf 882796790993469478) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 112711552868493) (lf 3522857) (lf 909824988646293554) (lf 112711552868493)) (node (lf 7583703085) (lf 8043708244528061857822) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 141296774529038) (lf 121509793800333) (lf 121509793800333)) (node (lf 909383) (lf 9002677718788222386190) (lf 909383) (lf 909383))) (node (node (lf 954862087519273109) (lf 3424599) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 65424633258023) (lf 9372062976718496792620) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1157536165915082788) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991998988336) (lf 1107963581578133518) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 51129237069845) (lf 8043492064049366286352) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 9298276005921082507318) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1107993271278157892) (lf 14564384969) (lf 14564384969)) (node (lf 66528305946681) (lf 1107967979624644630) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 17247551521) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 74771488653320) (lf 16980353181) (lf 16980353181)) (node (lf 69827243663423) (lf 909818389160575014) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 113810124972175) (lf 3326259) (lf 115456103563334) (lf 113810124972175)) (node (lf 32439284441139) (lf 8043618178033072422952) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330831) (lf 1157540562887917588) (lf 61029271330831) (lf 61029271330831)) (node (lf 136355549839528) (lf 6567734522651896659982) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 135801968320663) (lf 9298140893534214635566) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 1157540564095877158) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 1098956382189502478) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414157133615890572) (lf 9372026932528314974224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091061) (lf 9150566947541339553850) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 141300801060938) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727731871803) (lf 801725400765317146) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11342766217) (lf 9150422815860589019164) (lf 11342766217) (lf 11342766217)) (node (lf 5839069255) (lf 1157540562082611208) (lf 5839069255) (lf 5839069255)) (node (lf 14967038159) (lf 7453124193896525578252) (lf 14967038159) (lf 14967038159)) (node (lf 2105599) (lf 1062940778907402278) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 11342651529) (lf 3293461) (lf 7382548522) (lf 11342651529)) (node (lf 97318390243469) (lf 6641602572536254922782) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 882794047046451212) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827025) (lf 747674511339733004) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849055752) (lf 3260741) (lf 1126034055449444462) (lf 82209907429036952849055752)) (node (lf 93091568025198314593337380) (lf 9371756731943835041836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 141297311399958) (lf 5436416017) (lf 5436416017)) (node (lf 139104127639757) (lf 909805195020812302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416524441) (lf 9371864822732938641460) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 7382319137) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 1125981278890704916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7010483411371519295630) (lf 7822257240352062128152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 1157562559697469558) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 1062939679261016100) (lf 2072701) (lf 2072701)))) (node (node (node (lf 614427) (lf 3359007) (lf 135247849963562) (lf 614427)) (node (lf 61026049810447) (lf 7379535385880762466334) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 725164211931660302) (lf 114912724082885) (lf 114912724082885)) (node (lf 16242262244) (lf 1125976880844423180) (lf 16242262244) (lf 16242262244))) (node (node (lf 46732801187861) (lf 3359055) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 9298086849239174463532) (lf 134702322458773) (lf 134702322458773)) (node (lf 185823505596499) (lf 1157536165243994138) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298226494919463764140) (lf 882783596988366862) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393267) (lf 9150422830154240180278) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 1157559256599134258) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 747680006213517334) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 160532187643941) (lf 6862900449926877265948) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 9298276023513268551766) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 9076437670186895654920) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 1062940778772643878) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 112161729937549) (lf 3375405) (lf 1062957271447289924) (lf 112161729937549)) (node (lf 91882494582086001678942224) (lf 8855419026968287068190) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 1125988427059118094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 581671) (lf 6051207674188580175886) (lf 581671) (lf 581671))) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 6863008546213539004462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 1157559255659610148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16174948529) (lf 909805197436993550) (lf 16174948529) (lf 16174948529))) (node (node (lf 85837127663781805736280084) (lf 6862963493724590800912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 8043699252721969889338) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 141300800766022) (lf 16711885013) (lf 16711885013)) (node (lf 13872528070710259286072) (lf 747682205236772890) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100067236446375) (lf 6862972507520915324956) (lf 100067236446375) (lf 100067236446375)) (node (lf 178125984563269) (lf 137449759055994) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 74774173007880) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711701987074490430) (lf 1098969576328708134) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13892968591) (lf 3506485) (lf 1099008059235991622) (lf 13892968591)) (node (lf 102816619602099) (lf 6862972516317008347180) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439694991) (lf 1157559254585868308) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117024664285675688) (lf 9002704740385986658318) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9298276001523035996206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1098969579348983846) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 9224470993237368012814) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52228882915351) (lf 6862891440528599253016) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 9298239979323086733370) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 141301337931858) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1702429936633724986) (lf 909811792090808346) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12416524453) (lf 8043699236229295472668) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 1157559253780561928) (lf 40136939708425) (lf 40136939708425)) (node (lf 14966972575) (lf 9076437672385918910476) (lf 14966972575) (lf 14966972575)) (node (lf 3187075) (lf 1125991174495911974) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p38444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c314862107920f0406580cd133a27a48d983510b522d0c5a981330eee33328dfc6810c7a18e43fb87fb16b21fe45ad83cf07920f0437d86fd169e2c2c06580cd05860a3c4ce8351236246ce3fb87fb16b2154c18780b7035e1fe45ad89e90b860da4093815f106a2014413810f001e238c3fe8b550fda18cc1ea83d323661a8c5a3805d093202cc30c807300de2d342f58a3ca36718e48d951b9a37202dc340863900861a243fb87fb16b21ff45aa87f916b60f241e081bb04522a840e8825706ce08741578863069a20245a1883923761bec5a780cb019a26744f481af237b170c0b151bb9b36349c1998d3ea37318f431c80430d121fdc3fd8b590ffa2d543fc8b5b0fda18bc31491b7037608a455086c104ae0d9c10e845910c6142c4048b4f126a1bec2dd87b4a36f1fdc3fd8b590ff22d6c1e783c905962c2c37e8cdf18fe0a5c1458d3ea32f1fdc3fe8b5509321fe45ad85bf00861fec5ac87ed0c520f541e783c90e42465c16091b713d2014c0b98969036209741478143027e469c5a98a3d133a17842a9861911ce202440a88ff01361b5c03291aca36f16fc3f683c9078206b41b487b5126e202c41d8161024e0d4414751978ff61fe4390871f0fee2d645ad87ed0c5e18a431080b7216a032c06685a3133a27a45a981af0aa60da48cb853316a146ce8d88043016e1fdc3fd8b590ff22d6c3fe87ed15421ae436083670c7a19dc33a874d236646d438f8721019603344ce89e9035e0c3c2a985c30ec2058c87a8916a36b366432a8d90a3671fdc3fd8b590ff22d6c31786fb0dfa2d3c58580cd00b600a489151b18fee1fec5ac87f916b61ff4319862907a60f2411686b90d8218f4341867508be0f9438f8b4f0df646928d7cd1d185e083c66d51ad8fee1ff45aa86330c420f4c1e08249090e2b843668b4ca35730cc0198d26a3531bd414751a78c5e0f541e78121000604928d2cd2718661fdc1e983c919be08b41078aa0a3471bcc1a4828ea34318ec14750ab8ca21ba4855519f8692051a8cec3d30782002c0038244a3370a740e051998fee17f431b51978b6e176c8a4519584d2070c10151938fe615142ed8618a3230edc3af914b1121448e2559122a29345240b1518f8c4212228c6c3c10c4206928c5c64507e14626377828ea30f1fbc2d88779230318648c087daa30b1b248c1c61921f2460649d88e0a2e706d42e59172a2ff21ec151517d8bee12228bdc1b506de0e4c1eb50c38736430a8afd15f0b4945e632981cea2ef191c0e7498380d601a44c1517584c208ca8b9c5f10c6d45c62ae8504a2c712942f8899322c618dc20e916f8aba0fc28b6c6210c460f5a8b5c6eb05f945a61f285cd08bd264e2e285c707e1261e4c380671325459e44783b6a2cb08940e85163894a120a8b0c41d0905457e26484cb0de216a28aec1d90495456e3a8874d0dda14d28acc1c300bd455e343863ea2ab0be417f91538dde0a32861d0c3051a1bbc0ed82fea2a30ccc13e514f8a8a45228a6c80d11d9430e0eb82f89047430c411514b900e24628a4c619106a24c4471513f8b6244fa8a3d11502b945164988860a27f176c89f51438bfa12228a0c1b50baa01640ba513f8a8212e430c84db11c644f649888ce91d3202c474861890cb16fc348821d087a219445dc8eb117544ee1db90f9111a24ee49e893a924f249c4114831922620c289cc64507dd44de27f82c2a26b0d1417386f3051d44ce34086baa263194c0e8512f84d20dcc0e1822ca25b0db41464ce399c633941eb512b836e440431783d6a253058c1518837224f246c43e51258dd618fa891c3e5082944860e1911f86e60b0a883c681220d4476340911b8c8218fa88cc64d0ca6117208ec1b70239445e340863ea22b20ec1db880b1129444e6738ce907ad444620f863ea21f0ad40f681cea21b01940065109819e442406a50d9a1b2208a885c31f221315848804c6d855e033a635cc6b18da0f5a883c64b0c7d4416379863ea20706dc2b28122a20306dc091419f83660e5c0cf50ff8cb238ba87bc36921ed221e49e8886a1fb1ff435684ad04da1b8287dc41908711f7e3f785e90fbd43e63f787dea1ef1fc42e183b702c6223c87ac931106943ce3fa86d921e30edc47f8901112543be27784cca1db1bb426750eb926223ea874c8c71253244c49450e7885e0172872c6510c7d438e377863ea1c31bbc14548d5927a235286fc8f9117f24f445f48cb897a200646587071002243a477c92511dd437615f81d095db1ff43fc87f717621b2c5d54a858ff22a1457650c187a60f04123485d8dda4302401c80310b9436e378863ea1b3249c46248539006214a865c7fd0ff2432a86bc44907e1435685788c29037249440d50d38dfa1bec868c27b218e12f2867c8df119543360278c2e919323dc46450cb888e1ada864c4bf04fa431e46588df10e943166cc84d31ab1430e493886ea1831fec3fb83cf07821d2c3a6852f05f142fe0a980c4a17b0b5465250bb90da42e6492884aa16f0a6413d50b58ff61fe4278871e90e723dc43950b3803a02ca858c733175d42ae3fd87f905621c82542c7fd0ff242ac54250af924a226a856c3e508b942ae3fe87f90d1e1a4457d4a85950a1a2c54150a984223372453c927114d429e3a582f10a69429634786911789428e32f86591acd428664f823d1919) (ReplayFast.packedGroup 6 0x2d54250825d03621fec5ac87ed07aa28f28eac7f90fee2d6c1b485c30ffa2d54250825d03621fec5ac87ed07aa1bec2a58a3d8ec2245c48c8805100e20d440988e502c2026c30c8127030601948c68a3ca3a71fdc3fe8b550ff22d6c3468aa123c246ac00787fb16b21fb4317862907aa0f3c1e483d907ca2d3c37d854b0b761d8448b8805119e137c05b8125133a02ec8ea418b81b21fe43fb8b5b0fda18841ea83c10b860da430c8161076e062c09381a3147946ae5a187f70ff62d643fe8b550ff22d6c319862f0c520f541e791d90d1a1a2c5508b4723c247748e984670086015c02c896913d206c412e85c306d22d4c4088805106a05840b180b72356154c4ce91b123c7000c09051e18fee1ff45aa87f916b61a3455087fb16b218bc1e7830d061e0c248f08a75133a2c2c8efd195001644028eec7f70ff62d645a7854b0ff22d6c37d87fd16aa47643458b470d1a2a845a187ed07a60f243b08919100e204c8ee91c917fe25a4321825d0e4e2d4c8e18236a3bb1fdc3fd8b59169e152c3fc8b5b0df61fb43b08919100e204c3fe8b5523b21a2c5a3868d15422d0c319862923ba2d4c208846696a7010c02b896903622d4a8eccb430fee1fec5ac87fd16aa1fe45ad87ed17f210448ee91df11fa201c48c91e123b22d3c37d854b0ec147663fb87fb16b22d0c5fc91e108221ff45aa91dd23be23f440388551ac647642a9899d005629d432f81e6a3c30c341878a75005626728eccb4317f210443fb87fd16aa47748ef88fd100e24644148bdb0ff62d643fc8b5b0fda18bc31487610ebe1be437e91d90a162c2c08680cb1339477e5a187f70ffa2d543f686330c52188436d8499092612845a38b4d12d2119c0508488a3bb096c12e8a75005225a28ecc0d90e522d0c3fb862f0c42358c29d851f16a1474e5a187f70ffa2d543fc8b5b07ca2d1c345841117f146ae0938b430fee1fec5ac87fd16aa1fe45ad87ed0c6618bc31483d5079202dc28581730df227a43b091cf02a62464346868b100e2a845a3881308ce015c4b4825d16a7128404f4b438c822d0c34487f70ff62d643fe8b550ff22d6c3f6862f0c52188435c86b723562d4c30686130a8a152c2a7855316a22d3c5a2899d07ca140428186f90192032c4f4872106d21b8c3da8537125e044440291c911f625a48e8c25d0db52d4e8d587fd0ff22d0c35b86890fee1fec5ac8b5b0fda18bc314862123a202dc8e986f90df61bf45a78b0b0a02032c06683d9088e0f944ce89e9168a06bc2e1836923b2201441a892f02be1ecc09385a516a635ce2bb85791ae547663fb87fd16aa12743fd8b59061e06bc3f6862f0c42209c4568917021610043af80d90a3e1ca429b8b50a3a7474405b86890fee1fec5ac87fd16aa1fe45ad87ed0c660f541e991d313d206b42e18369239e1ed41d8830d061e24bc49b8a75133a201440588fb10761b6c0b1849d0942010c5a28969005602d28e9d1d1016e1ff43fc8b430d6e1ae434487f70ff62d645aa87ed23a61d8448b8919123e2014403880b125e23f441691d9133a06bc087800f239225a48edc25d09421b6a8ecc7f90fee2d6c3f680c9018e2d3c58585bb23af0d8c3da51d3861e0c244ce80c7161547468d587fd0ff22d0c35b86b90fee18a41ea83c923a2474c8eac9e900b205da8e9c6890fee1fec5ac87fd16aa1fe45ad87ed0c5e0f541e785c306d21ed48e7892f07620c34187880514ea267447d81250db600ac24e8b44a3a31fdc3fd8b590ff22d6c31786290df21bec2828b4ea39f0da42e187610f6a473648b91cb926224ba8e4c63307aa0f4c02b80b4a38f1bec2a585bb0ec2471626e913d122d46ae8d591b8a37f46dc1f151b98ff61ff433b43dd87ba46de45191b390a607028d6c8511143237c45051ab8ffa1fe45a186b90fee1fec5ac8b5b079e0f241e091a50c7e1bd4378912116161bf48dd91aca34b1b9c31f5197923624ca417c80d105d2d0e8d591a5168618e43fd863d0ff21a048db871f0df21fdc3a686830d121ff431786290cee19d48d9850308b21b048cb8b46a36713b401191b18c6618bc20a51ab8c7246c48d2c7f70ff62d643fc8b5b234a46ac37c86fb23722d3c34186390ffa1fec3fc86330cee19d40e191690d8146ae8d581bb0d121fdc3fe8b550ff22d6c3f6804304522a8412b8367043a21844318805101223ec49a87b50c1e1b6a8d5d1a516861a0c31e86390d121fdc3fd87fd16aa1fe45ad87ed0c6618a41ea83c902ee27a42e183690f6a24bc40288fb23561c7c8df91690d822d1c0e1849914ea096c36d51a58c7a18e43fb87fb16b21fe45ad8b0b0e421bf48dc91aa968718e434487f70ff62d643fc8b5b0fda02dc8d281bb16862c2c0e886fd06c60c2435182a3168e21f42df880712661ed25a1d1a5236646e434086830c721fdc3fd8b590ffa1fe45ad863307920f04157834d168646ec37d8b4f237e45a436091c3838619da8dfc7fb0ffa19d28d9c63d0c721fec3fc82bf0e4146b61a68b42a34b1fdc3fd8b590ff22d6c8d291ad16161bf431c863d0e421d348da51a58d0618f431c87fd0ff61fe4319862907a60f2411686c108be469427f871ea34b46fc8d251ad8d021a0c31e86390ff61fe431783cf07920f048d9871f237e0b0c6c8828f235a0d44000816501a247060039100a3671a0434187f90fee)) (q (ReplayFast.packedGroup 6 0x2e7437d8b91079e1ff435e822907921be416580cd0c660f541e9919500ba1b0600480b28d7b1b0431c86bc8cff0544105868d0096018c617418b8cfe062a393c90111611c8e393863b0e4519fe1fd91d28317036405080db1096037c05b862107aa0f040c5867f0f4a069a33fc3fb016e1ff43fd87f90fee0f3c1e48a6f14da296c37d80bd1b122ffc51b86410cfe080416547a5814202dc3fd87f7079e0f243d282c5000200245f682db180622ae377874c8f4b028405b80d901b6037c425818b11560c0c3fd87f70f4a2eec05e8b368f4b0fec06c80b70fee1fb4317862112b61e9436d88fd100e22bc48c84070ebe1364394853b1765256e3fe87fb1b122566320867491571ff43fd87f90fee2f3c5e68bb90df600045ff484b8ffa1fdc31083d50782127424f849114d225dc5d68077034d062e31786290a16141418187fd0fee18cc31083d507a60f040c5884b034e29a412d825d1436256400d80b290971ff43fb884b14d2094412e8a2d00e22562425c62f0c52142c1ec87fd0ff61fdc20388b1101224744258bcd04a20974580807512f1212e31786210ffa1fdc3f687610ebe1ca43d2853b17791e963fc87f704a2095c12d825d0f4a1bf44bd807516051e963fb83cf07921e9403a896712c647644ad47a58fee0f3c1e48add150e4764539418b87b218841ea83c10f4a062c0d347a58ffa1fdc3f68a69080e1b6c457891b11f9062e03284b707b20c0c0d787fd0ff61fe43fb87ed0c420f541e081a3024e101c45588af1162203c403880911b2204c47e891d013a1b6c4bb8bcf179a2ef40c580770ec213043d287ab175a2f1c2ee857e8317019418181af0ffa1fdc3f68813112202741db8977070e01d457e40a18ffa1fec3fc87f70fda18bc3148b5b16aa2d644258b45093a153c5a691d5147a26740d7830f01422a8412b868d0db623f44038829115e062c087917f080d062e0c580430fee28f44ce884b168a18cc1ea83d3001e004c05a896883171fdc3fe8b5510962d1424e87fb16b21fe45ad80a115421a343f682570db623fc40488e7112623f4403882911f62014430883523aa2d0c6c486fd16160d9c51e899d061e06bc5a6854f079e0f2410e81bb059602dc066810b031627a2050c7f7147a26748ea8b4d0ff62d644258b4516861fe45ad863307aa0f4c1e783c9169e1bf45858b53168e2b841658237019a028402e800f002e02cc53a800923292b863fe87fb038e070c33f40a196861fdc3fe8b550ff22d6c3458bf90ff62d644258b450b7e28f44ce830f23aa2d342a7849d0fda0f4c1e0804323be1b6c128825b04ba2b8453a896903ee028412551df835e18bc31488fb11fa201440388b7105210f4087917f87b202dc2854b538fee1fec5ac8a3d133a0c3c0d7884b168a153c3fe8b55093a45fc8ef804300b2015c4f4896904ba2d4c4088813102a20144038809106a20a444988e7031604328efd17f0fee1fec5ac87f916b62d3c37e8b0b147a267418787fd16aa212c5a2854f093a2d0c319862907a60f24233823707b206ec0e1840714ea22cc12d81e910af203442b4b4f8fee1fec5ac8a3d133a0c3c8ea87fd16aa212c5a2854f093a2d0c3fc8b5b0fda18cc3148d890ec21a2c48e8b47101222c48bf8407169e0f64233517f8fee28f44ce884b168a003c00991c912d128f65a687f70ff62d644258b450a9e2d0c3fc8b5b0fda0f4c1e491df23ca469c05b80cb01922c2c4f4836306121d8451e8917046e20140dd917ea3cb2d343fb87fb16b21fe45ad86fd1616478606591a6a3bf47545a687f70ffa2d543fd8b5916861fe45ad862f0c520f541e783c915421a346c486fd1616032c28582cb024a19148eec201039947563fe87fb10962d425a7c0430fee1ff45aa87fb16b2212c5a2854f093a1fb418787611232201c51e81af102627a4029896904ba027a51ec0430fee1ff45aa87fb16b2212c5a2854f0ff22d6c3f691cf147a1a2c4b48057168d2d3642591390ff21fdc5ad87fb16b22d3c37d87fd16aa212c5a28b430c6618bc31483cf169a2d1c233804323a636243468aa100ae01644b489e923aa0c34187830914ea2674585801f23bd474e3fe87fb16a3190c33a4b4d8d160f6c6a7484b96861fdc3fd8b590ffa2d543fc8b5b16a22d1c3458b4d169e1bec6c491ab1a9e190c33b87270e3e078414886e70dd235f469d84d504f231e443682bf0ffe336c42581bea357193c1f84b4d8fee1ff45aa8b51168e12643fc8b5b0d1616fc5a187fb16b21fb431483d50792474c1ec8b4d12d2097436d88fb100a22dc21e8043009a27a40bb80cd09fe2c2c37e8d88969b1fdc3fe8b550ff22d6c5a88b470d1646ac0078b430c660f541e980b300e201cc5708b4d0d9a361a8ecc1c30595474e8d5800f23612d468d5800f0c5e448c3fb87fd16aa1fec5ac91d314ea0c348d5800f0ff22d6c3f686330c5e0f541e78b4f0df6152c2dd8761122e20144678b510d1a2a848e489690022267409280b709be0f6420a4b518ff21fdc5ad87fb16b22d3c37d8b431b12190c5a851d3a3a62d0c8ec8d890cd647745a8cb430fee1fec3fc862f0c421c7c37186e71b1635f46b185330a2e2d428eed1ab001e18bc89151d9a356003c3fb87fb16b21fe45ad862f0df6448c5a751d3a356003c319862f23a6105251ec7f90fee2d6c1b485c30ffa) (q (ReplayFast.packedGroup 6 0x18cc317889b882a19d20c6c4ff235506260c687a50fee1ff45cd87f9173e06243468abb07920f4c11746c18c660f541e983cf00361b04101485d8dfa0d8c15087ff8ec221ec49889168f57217429d4189831a1e943fd87f7173a1fe45cf83cf079206243d582c3145a36223d5c7ff03c21eaa3ffc7a5031a336c3fb87fb173a1fe45cf87ff17221bec6c487232356474c1488d4f07f625a41ef47ff8f4a062469d818d19b61fdc3fd8b9d0ff22e7c2688a751a9e0f8c4b8889b05221bf414b87ff1b1231e443688c30c861c8427886e30dca35f46c58d8f097612f4399877704f929d63d281891a76063466d87fb0fee2e743fc8b9f14aa2c7c37e82971b1213fc63c4a55879e0f2489b82c0934b10441f6497187c625a68d681be8f57190c8dc41f78ffa1fec0fb8676831325a43d5800b001206223d5c7a517f2063466d87f707a60f3c53a41898ffa1fdc5cd863307a60f54059897104ba1fb425086db11fe2024473889311fa201c48c87a518a62f6c3fd8b9d0ff22e7c31083cf07920f0464d912b034e269452a8553061e06240c387610c321eac1db496994f2010c0c687a50fee1fec3fc862f0c420f541e0800f000600044b48c9b18a6069c6c48a550c861ba40bd87210e3e330c15991a7134a036c06e80a1172609fc29a84c1029d29e60c687a50fee1fe45cf87fd17360f4c1e4823715761a348d74a75840633e40f18a78940734ec1e783c1000a000c67c82f91936218e16a80a090bf0f4c31983d5103302d433fc001016108764068818831b063410e864703990b461e983c1053f091c12bc009049108763fd821d038e1ff40c68676843b45dc0c6c2d1008606ec3fb87fb0ff22e7c3fe8b9b0fda06345c3849d043a2aec0e28674843b095c3468367043a1b6c8758860831b0b4402181bb0fee1fe45cf87fd17360634007802912e206c412e84a1013e20444028861053e2c7c0e18abb0d1a0d9c10e429f8fee063401589a5005225c43fd8b9d0ff22e7c37e829e831b0b443d287f70ff62e743fc8b9f0ffa2e6c319862f07aa0f4c1e7818d0dfa1bec58f8b9103862aec3468bf900c203340928c79134a040402f8c9b000e02ca0c6c2d1008606ec3fd87f7173a1fe45cf862f07aa0f3c33f8971031a280c03085c306d2070c58f830910be02dc05c8a7490bf06b4894418d8c660f4c1ea80b300ca0b4402181bb0f4a1fdc3fc8b9f0ffa2e6c3f6862f0c520f3c1e480531576095c346836717b636245fc821d0ca2217c43181d1101e202415f883f126a049463c81730f6a269408081270c0a326c0c6819514a919fe168808522b21ff43fb8b9b094209740d882d1008606ec3fd8b9d0ff22e7c3f6862f07aa0f3c58f836306120a7c4d28125016e0a8c43d887d100a201c408888f106e026c1db867f237a280a33fc0650ff61fe43fb83d502ca03248c6872314aa0604664429f8ff61fdc5ce83090ff22e7c1b187fd173609740d881bb0fda18a41ea83c90aa619fc05b80b9140605cc585880510f624bc14f8aef076e224440389190ec12bbe13a87f70ff22e7c3f68aef14aa04fc0a08b6517320cac2da87b095df1fdc1e783c1071a0e2457780a103b2467417c4b0b8ff61fdc5ce830915bb1fb4550c9170ec119fe3fd87f7173a154c18487f9173e0d8c3fe8b9b094209740d882d1008606ec3f6862107aa0f04151887b100a2044413888f0136042c1db806501b2061c0d38a5485a31e943fd87f7173a1fe45cf87fd173618a41ea83c905a22c7c5508add038619fc55d8a030d1a05dc6c480cd0df62e4256ec64723712a863fb82d1163e191c3fd87fd0c520f541e482bf02ee280c33f867694eb04944d2467f8fee0b4458f87a50ff22e7c3fe8b9b0c660f541e981c304022aec05a867f12e129ce32387fd0ff607c433b4a3d94e633e2168c7fb0fee2e7418487f9173e0d8c14886470ffa2e6c31983d507a60f3c1e08a3d21561c843718677040207c405a82fb12e202840d8825d09421cc46a08d050cb20b448794a3d8fee1fe45cf87fb173a1bf451e4a7385f60b5c0504a3d8c8e1ff43fd867703e228de68086591b2128b637e8b1e8f4b28b43d287f90ffa1af43fd8a1b0386071c33b4a2d8f4a1fe43fb87fb173a2e7c31983d507a62c7c4ad86fd1866286c32681cf145a07bc05a8bff12e2021c0048c5a945b364469387f707a60f041238d01047a2bba50dc7f90ffa1af41e983c9045927a61ef899da35a06f24adc7fd0ff61fe432487210c7a1ada3d2c0430ff21ff435e82290f4a003c4ad89698ff61fdc5ce87f9173e0f3c1e486f90dfa1bec58f8b91059602dc06680cb140626940d685c306d2058c2a9830f021e258e41a8931104d1e963fd87f7173a1fe45cf895b0dfa1e9458f495b8ff21ff435e80430d121fdc5cd87ed0c6618841e983c10c821adc340868312b6280c02989710362097425086db1206202c40b809b00ca09242438aef00d62e3a4adc7f70ff22e7c3f686290c420f241e081ad0b860da43da8937101620ec0b0812706a216a45b28133173122c640488fe8f4b1fe43fe86bd0452010c34487f70ff62e745cf8b9b0fda18cc1ea83d3079e0f2437c86fb05962e4405b80cd0196280c4d281ad0b860da40b18553061e20d4402882711f6043c3d28a7904b6004436d8971092602cc0398b8e8f4b1fdc3fc8b9f0ff6) (ReplayFast.packedGroup 6 0x25ce1b48162876718cc31084810ffa1fdc3f683b317ae2f645ee86db08d62eb23adc4b91576131432583d90ffa1fec3fc86330c5e18a431083d507a61d6c89184ef03121af435b85bf0d021a0c24086770b462e4c591880511c623ec4b980b504521b024b9c5450ffa1fdc3f689730bc618640d883b30db625da4b9cba912e606c45a64b23972616fc3fb87ed116e24bc5cc8b2f087a10dc0218419225e2c8a5c9c7fd0fee12642478bac965f1ff43fb8bc7165e1264897804308791d6e28680b70ffa1fe43fb87ed0c6618a431083d507a62ee45c8844708b202d44ba81b10942097436d88fb11fe2014404883511ce2d345da84cb0b4616943408795024e050c50385c306d2057a262c64b0ffa1fec3fc87f70fda18bc1e7863d0cee1adc35c90cb224647245dc89750362128412e86db11f623f447f8805100e2024497891911ce13145d98b4d17262ed43b886f30f1e44845b98b2b06b21bf43d744c58fee1fb43178621079e131429987290dde1d1c89080a116560c1437e875a898b1fdc3f683cf098a1bd45da91210b6a2cac5ccc6fd23ad2e4e3fb87ed0c5218841e78545169a2ed42d186f522422cac37e83090ec12d362da9192957712e43fe87fb0ff21fdc3f686330c5e18a431083d507a6226c3248b4d09fe111c22c8bb917761c7c05a86e30dca1b9c4ba85330b4606c4250825d0db62ecc5da88ff0b6a2024473919290c734fc68083cf0782218c65144b98ffa1fec25c8641157619d2431c2f910c512e625c862f0c6610543fe87fb12b12bbe2b788e095af18cc8c74a159052246c47249b1901220524bcc62f0c420f541e783c101d24404380c001034d184e3fd87fd0042007c33e44b995de13443fd87f70c660f541e9864b08b20fbc5c984b9035e06c44d88979004e02d225cc7fb0fee2e4c268864b07de2bbc22c862f079e12e430386130a8215345e089b1142a049c3808021220129b641f81908e031fdc3fd87fd179a1fb431983d507a6036408880f301da02d40508a6d12f20e243804a158fee2e4c3fd84b90a822f042a689b10c26181c268864b15de116422386290c420f541e48175142a2b5c2d285a9098a445a56bc7fb0fee18bc3108bc915ae14ec29a8b378dda133256bc7f70ff61ff45e687ed0c660f541e980d9022203cc07680b5014229b44bc8389025a1c0612e86db031e23e42b7c93d107d12e63fd87f717261ff45e68aef088e0f642dd80b70fda18cc3108ad7097215bc5cc86188adf02dc57783d9088e2e4c56b84d10c960fbc22c862907aa0f24304856f02ea1c022b7c7fb0fee18cc3108b3717922e7453685eb0add2e7631783cf028203445cdc02101d2440259bc7fb0fee18cc31085dd0bc22ebc536807d09051c062dd80b70ff61fdc3f686290c421c045e485a50b5212dc3b884db0f66465c468470189a202dc3fd87f70fda18841ea83c1227e17845e08a6d034603b4068456f89022eba25cc5bb016e1fec3fb87ed0c5e18a431088e111c623944078805100e20fc41a88cf125e20a426f84db0f661c0425b8771166e168c5e487770aee15cc25c856f170a057c65f8bc1142a04fc29a80c714da03644d8818f0752042a56bc7fb0fee16ec3f6862f0c420f241d3836906be0d9c50a8b8515ae45040938143027e2f2453685e11736186489f88e111c62f044078805107e233c0c784db01b212dc29a4b9b8fee1fec3fe8bcd0c6618845ccc49309422ebc4bc807309052e4e1ec85bb016e1fb437d854b09be233c4688805100e245c49987b5075a1d82577c4d1172219045774b918c960fc25c7c10f12c6058a5c3c4bb218e09e253ac6510e4128b63fe87f90fee28b453a8bce96cb1fec3fc86e905661c825acd1ad07c12d5631e871e947b34ec6c583cf078228f25a9c0b512ed2b6632881ce94071fec3fc80c9018e1c8a44dc18d169a06243fd87f70c5e18841e783c1000a000c44d863b0c922d4c17c80a10e9a280c58f853b1689280e50187fd0ff61fdc56c868b17992d4e3fd87f90fee18bc31083cf07820acc145872305fe13c45a7c5350e952b6600180050ffa1fec3fb862f0c420f3c1e082f9140602843a6868b163e14ec5a7489b8006001444d81890ffa1fec3fc87f70c5e18841e783c115b218f437186e70dd21adc29982ff1406028458f8b450d162f345a7c73317792d163fd87f90fee2f443998bc295b31fec3fc8721019a1c7a44dc643113646e253ac68f15b1226e44d87fd0ff6008c5a8495b857e1944067801f039d226e4ad818d0ffa1fec319862f14ea194444d4a7583122d1402e8a1b14e92d163fd87fd0c6618bc3608b4294eb1fe43fb87fd179e18cc1ea83d3079202d411b897b15b2013c3478c2e92b70634319862f12b6034406a82bf056629d420a91d294eb06241e983c90032017450d8a03046e28b24adc18d03121fec3fb862f0c420f4c1e783c9078213c45a2895b019e2d1c5a68003003e006429a805d14ea18ec3288237145a1d2c50182ff051528b63fe87f7145929d63fe87fb0ff21fdc1e983c90e42073c3748a74969b1ff43fd86330c5e10545a84b4787a60f3c1e483c1000a002c8954b45831a1c74577caef12d12d0e20a867c95df1ff43fd8aef0ce92c7e6a090bd1a092c2e3fe87fb0cf92bbe3fe87fb1577008c33b4a75940608dc516c68b0d222b4a4b4c7fd0ff6)))) (q (q (ReplayFast.packedGroup 6 0xf3c1e987f70ffa004453d83af040606ec3fd8bcd061e154c3fc8bcf0fda01548ca8b330dfa1ffc15143af8ffa1fdc31083d50782002400581d91876069c57e806714d101563fc87f70ffa2f3c31483d5079e0f241b4836306be284c5998b8102e6465409f800903b229a461d806715f9014e3fb87fb0ffa2f3404a89ad061e154c02187f9179e0f2405b8055075e0da41b1836714262ccc5698165019a4504029818912ee126c52d800f002600445c48a7b231619ac4b44055816e1fdc3fd87fd179a02544d6830f0aa6010c3fc8bcf0fda0f5425c860f0b8616ec2df8a13177206240b280cd00b201545998ad312ee1bf412a885d231a29a40c3876094b706bc087809f140f20a448d8812830f06bc48c891f100e202c4098891105a026c1db8187021521763fc87f70ffa2f3c3fd8bcd019a2ccc37e89ad0c5e00048918b8923a6004c5ff44b98fee1fec3fe8bcd012a26b418785530fda281c25c800910ba1d7c3b087290df2282455d485d816e1fdc3fd87fd179a02544d6830f0aa606bc02187f9179e1fb4317862107aa0f3c1e08917123e20144058835105a25cc0858a1302ca068c53480dd01b62ef4050853505f212dc13a91c710ba28de5dc80cd166528263fe87f70c5e18841e783c10a760bfc47fcbbd01be028225cca07016e1fdc3fd87fd179a02544d68553035e010c3f686330c5e18a431083d50782069c5348a0911fe28dc06e8bbd090614d429d8bad0dda1ca458084b914b613042778bc708ba062420c8b931aea313c8a48a2d00d2284c029897694b702543fc87f70ffa2f3c3fd8bcd1772034437d8165199205ec62d44b9816e1fdc3fd87fd179a02544d6830f0aa606bc02187f9179e1fb434480c70972003c52d8bb8960318cc314889b216a1924327845c946f02dc3fb87fb0ffa2f3404a89ad061e154c0d780430ff22f3c3f686290c42325c0858abb104e1be44028835125e25cc3d88a130ee205942d48c830af22f1a47fc7f70ffa188450383c107aa069c53480b70ff62f3404a89ad061e154c0d787f9179e1fb45808449146e2ef406e8c3d02162aec41388290df2201440388ff1122284c0b2805900aa320c5698977030209541db4a378fee1ff431080b70ff62f3404a89ad061e154c3f6862f0a6a14ec25b8729146e1be4278875d238a2ee251bc6210fee1ff41e083d5034e29a4580844f0c6628dc8c78b2294b7043c3ab88270dfa296a591c7f90fee1ff45e783d307822eb4216868504922bf40368c5b18a61e846304b018fee1ff431083c107aa069c5348095135a226c55d80dd177a2b5c51b8426957702dc3fb87fb0ffa2f3404a89ad061e154c0d780430ff22f3c651810b0df61bf44138bb914b72ccc40280cd106a25cc5094a378fee1ff431083c107aa069c53487f9179e1fec5e6862f0a6a13042ce8bb90df6332462d817b194528263fb87fd0c420f041ea81a714d21fe45e787fb179a18cc31785e10bd6179c5e38bad177a14d424184c10b3a10745dc889b0df633240c18c5a940f02dc3fb87fb0ffa2f3404a89ad061e154c0d780430ff22f3c3f686330c5e18841ea83d3079e03640058003000e042c4138829100a201c41a88b711ca25cc5098165231a29a430986190bc217ac5e38bad0906107420b818908720f6420a8b0b1357080c32386748c271fdc3fe863307a60f5405989770c5e188424a849f09362eb45c481890906112420a409580861fe43fb87fd179e1fec5e687ed0c660f541e98613234e25e400180ef01e2001c4b380b714d202843a88bbd0166284c0d58305071215142f3873312ee170c1b490f72292025460149758ff21fdc3fe8bcf0ff62f3437d86fd1772032c599488592420b7c4068884847f08fc67e4881927a22024b3c7f90fee1ff45e787fb179a469c0648a0317721bec4b3461387a60f3c1e483c10c2644aa4b3c7f70ff61ff45e680ef01e202843a88bbd0e6636624acc5a70ee21ec247fc7ed0c6618a441a892f12e61ed402188fd8d12119a3d2cd6b19461ff43fb862f0c42360429a875b8a322ef23abc30f0eba043c48f84c591d620b21d9c2510db5031e3fe87fb0c6618bc063841512b1031e32587fd0ff619d432584b90ffa1fec3fc87f70c6618bc314862107a60f040638bcd1776448c27781890d6e1a0434184810b462ebc5e484191abe35dc23a86cd189e2c041d6c009048d031e55d84b90ffa1fdc3f686330c5e0f541e983cf098a1d6c1d987a508b2448c05a8bb9176625d40d884a104ba1b6c47d88fd11fe20144038809125e20a448c889312ce2cac1d68757018e0c3c18289ab014203cc88040c7816e1fdc3f6862f0c421d7c394853b01b2042c06389aa8eaf1fdc3f6862f079e154c3ab89ab2202031e06380ed01e6281c52d80a106d20e241db43ad8fee1fb44b38b2b146e1ed41d683690ec2281c2a98a08946f1fdc3f6860d0b861d84503830f1413031c4d549678dfa0c245cc860d0ec10ece32583d915761ff43fd87f90c6618a431083d507a60f2421786bd23161adc27786810d06120433b85a317262c8c40288fb0766282405a822d225e29cc4b386fd146d259e3fe87f70fda259c8e88b3294131fe43fe842f0d7a16fc05b87fb0fee1fb4317862107a60f3c0218229087a080c45c8809107224d45cc8973141214d429982f70e99282659680cd1411) (ReplayFast.packedGroup 6 0x70c0258ad289731dc43fb87fd0c660f4c1ea8023016a25dc3fc8bcf06d2170c0d686290c4225cc0af804d024e29e423383e5171212e427f84ef0b4e36042bb8bc689731fdc3fe863307a60f5401180b512ee18bc1e7812517ce004c4d641118fee1ff431983d307aa008c05a8977125e233c41a87f9179e0da42e181ad0ff62f343f686290df6152c3da8689022225cc26f804d07b2119c53c41118ffa1fdc31783d5079e02dc05d811088e71fdc3fe863307a60f5401180b512ee1fe45e783690b8606b431783cf02c62f8405b8013022304944d6408d94e61fdc3fe863307a60f5401180b512ee46c41f28189009a428c60c408b8ff21fdc3fe8bcf06d206b401187fb179a1fb4319862f0c520f541e98827122e0234599808b135a154c187810d0216003c05b80bb016a2ee44bb8011002629ec5c484730376070c569804b0972044428544b984aa0f641f2818909362192239c7ed079e0f2416581118df21d82045c7f70ffa023459989170ff62f3431783d507a60f3c1e483c10116048489580cb1772152c088830d003e29ea088c3d5079e18bc09089750fee1fec3fe8bcd011f1fb43b0408b80461fdc3fd87fd0c660f541e9808b12ee02d401280270cf9022e3fb87fb0ffa2f340788bbd0a8a238c42087f9179e170c0d680230fda11cc1d483050142469c075811114d2179c30c8193011e022c5f04473922e1fdc3fe87fb179a03c45de85450fda469c4ba875d0e6603bc050408d911e210441387f90fee1ff45e78369035a008c3fd8bcd0fda18cc1ea83d3061211cc4d684b90c0e15142a78bbd171216fc07680f314d202841c483b70326019405889770b7602322dfc3d3079e0f241e08021225516ee3fe87f70c5e0f3c1d58259011229ec0c9802b14d203b4880408d8fee1ff43fd8bcd0972153c5c48545177a181c4138473135a0c2444788410ff22f3c1b481ad00461fb460780ed01e629a40508389076e064c12c808d14f600ac5f044b98fee1fec3fe8bcd06121fe45e786fd15b911d65de8733014111ce18481ad0aa602e408543af835e170c05c8972870f1fec3fb82ef11550d9e0d78b8e86531fe43fb87fd179e170c2dd8a13019a2ee2127c7fb0ff213b4373871e848b0edc0868891030f246c414409591220eda03fc777178d01c63fe87f707a60f04032823b00a7091457e40238fee1ff40118055000e00240388afd00a6428464440538fee1ff40118095135a01540378a6900e62eb42f5807115fa0e34004800700ca014c3fd8bcd061e154c0d780430ff22f3c3f6862907aa0f3c1e483c11412036c39480a10ebe0be448a8917101e201441f88350322049c0b98a130b8604ac4b98b81017209fc59940558ff61ff431983d507a602cc00e801b0cf9008e02987f70ffa02544d687fb0c5e18a41e783c900aa0ca403f8023040219d43218645030d01fe19487f70ffa25dc04a89ad00fe2e24009824f17c62fcc3fe87f70c6618842448bfd08ea2eb2127c7fd0ff60f4c1e78009135501fe19480550fee1ff44bb80530ff62f3404a89ad061e154c0d787f9179e1fb431483d5079e0f241d78065000e002403f8bad092a093c57e807b14d217ac1b383ab04aa2b4c8ca8b330dfa02e43b08a13122a05cc407812714d90d9e3fb87fb0ffa2f3404a89ad061e154c0d780430fda0f3c1e0809b10260d9c403838908e5093e3fb87fb0ffa2f3404a89ad061e154c0d780430fda0f3c1e0824f0136204c1b38807070e11ce48c80a10ebe1ca417f407f875e002403283290fee1ff404a89ad12ee01543fd8bcd061e154c0d780430ff22f3c3f6862f00fa01fc5348afd071a093c1b3809b012e182424d81010312064c891883f1772203c37d89150ec10d9e3fb87fb0ffa2f341878553035e1fe45e787ed079e204c40a8807101224644498761076e1bf41b38b33232a2b4a1d7c62f0c661054309918f06521fdc3fe89770ff62f3404a89ad0aa606bc02187f9179e1fb45d683af15fa01ac1278c571896026c239846b102a313c404844911ce06242df8618875f0f4c1e0915c86531fdc3fe8977012a26b40d7804314f6004412c8329075e201c409809f012e019430943af84b200443fb87fb0ffa2f341878553035e1fb441488551232043406c81e70ebe074c3948a0886531fdc3fe897714f6096404a89ad0022015402987fb179a0c3c2a981af00861fb40008003000a0ebc04f8813100e20a448c832902190ebe3fb87fd012a26b43fd86330c5e18a431083cf0792126c24a8189175a120c22486770c86191c0c3c2cb0a162ccc05e8bb880ab1fdc3fe897700a61fec5e68095135a0c3c2a981af0fda01540c3849b092a127c0c48bad171212e453d8011021e2f9c4168003000a0eba25cc6330c5e188401184150892120202ac0530fee1fec3fe8bcd012a26b41878553035e1fb4127825904aa2bf453d8ad303b201540878be7105a000c1d7c80b18c6247c194ca090e521d7a0c3c7f70ffa25dc02987fb179a02544d6830f0aa6010c3fc8bcf0c5e18a41e983cf14b6003c0098011171229ec1d7820300aa2b4c02f805b030e1be437d8bb907ca142a0c3c3c90c520f540b987f90fee1ff45e7836703761fec5e68095135a0c3c2a981af00861fb463f87612156245c48c818718e220144038a6910c2224409f8217076e0ca45c04055801e)) (q (ReplayFast.packedGroup 6 0x57c419880f11b215f425b87ff0c7a205631080d907820f540d387fd0ff61fdc3178979001226b429a874b14111ffe310805101b20f041ea807102a205240d3807d08591d1e1e483c106991cce03e81a6818f1a24063408d80a2036401187fd0fee18bc1ea83cf0242303404689ac8c2715a40388127082e014406c87f90fee1ff45e783690b8606b4317862107aa0f3c1e0877106921a142c0879311b21bac378880f05fa14dc41980a1177a057c06f80b700ff04844d64071882e014406c80230ffa1fe43fb862107aa0f3c1e081a314d201c45e3812d0bc2304c03f89ad01b6028404680b91666184c66686850f321e4c13f916a8c271fe43fb87fd179e0f241e087710eee2e0413f834e811b1fdc3fd87fd179a0c3c2a987f9179e0da42e181ad00461fb431983d507a6057c41a8805104e238c0878619001e024c5a9407f8fee1ff41e0862100a203641ea81a314d2178409687f9179e0da42e181ad00461fb4319862f0c520f3c1e48121016e25d40af8cc9106620ec44d880f1016236449b85810f6a1dc43bb86891702119c1a7864f16c901c602880d90ff21fdc3fe8bcf06d2170c0d680230fda18cc317862907aa0f3c03f808d135a048405b897502be332441d889b101624dc3da807111f9023603f87f70ffa0f04310805101b20f540d18a690ff22f3c3fd8bcd0c5e18a406e80db177a0284309808d177213042d385370d0a1d1c3ca408d861e154c1b485c3035a1fec3fc87ed079e0f0426886fb017633240af8c650e460acc41a808d05f9184e02887f70ffa0f0431080d907aa068c53480db01ba1fec5e6855300fe15a43fc8bcf06d2170c0d68323011611cc5dc86fb017633240af8c650e460acc41b8cb1100e432446884dc88e71fdc3fe83c10c42014406c83d5034629a43fc8bcf0ff62f343f6862f0c52154c18780dd01b62ef405084c10a6e169c39487470ee218fc23986f90dfa1404599865304fe2952239c3690b861ec48e6875c811b201439489170eb9022e1e483c10d0a0d4203fc7f70ffa0f04310805101b20f540d1812914d101c61b485c30fda18a431086f90c9e093c4ac40518ff21fdc3fe8bcf06d2170c0d687fb179a1fb43178629079e0f240458805106a24bc0388051011a1a245cc87b50f662ccc37c86fb05962ee405b897502be26b42a9830f021620a440388e500fe2b4c35186b308e6432c2808613083a13045d68bbd0bc6186424a849112ee2e2400e80c68c2701443fc87f70ffa2f3c1b4808b100a24bc2e187ed011a1a243d983cf00e21fec5e68b9916660f243da86f905961bec5dc81ad106a02dc0af8473024e01fc56986a307aa2f1c216812d14d201f48c64473824e1dc401187fd0fee18cc314862108be16a42778d73178d01fe3fc87f70ffa2f3c2e181ad0116201441a83cf00e21fb43fd8bcd125e02343448b9916660f241b487b50df20b2c05b8973004618cc1ea83d3009601fa046c0510116201441a80230ffa1fdc319862908ce02346078003022211cc5dc83e51711023630987f70ffa008c1e483d300e208dc569863307aa012c10a8977011a3212309c7f70ffa008c1e483d300e208dc569863307aa326c617804b12ee023600180b480a301c401187fd0fee0f4c1e48189011a08dc5698a2d00a230ba046c0710046286a03fc81912ed01c60458805125e22dc41a87f90fee1ff45e783690b861fec5e687ed0c6618bc3148621011a01c439986890c9a2e643da87b316661be437d8bb90ffe062435b868300fe142c1ec84811726184c21e407f8ee21fe43fb87fd179e0da42e181ad0c5218841e483c1016e0abc0af834d024e2e042d4807e8fff1ff43fb87f9179e1fec5e683690116201449785c30fda1ccc34487b50df62ee43d987710df22e645998071011a20d40d6862f0c520f241e083e50a1602dc157834d02be2e04001833719191cce038808d0116201446787f90fee1ff45e785c300461fec5e686330c5e18a41ea83cf0e66119c1ec83e517721bec2a584df016e02ec8f189ac8e6702340388189004619fc0018c0e8cff1ff43fb8613809a00744bb45e78ca60fc2038c08b100a24bc3fc87f70ffa2f3c1b485c300461fec5e687ed0c6618a45c4807117721bec3da8689042e119c0c483db145a35545708722842f194c1f741ef88c628b40c440718fee1ff42f380b7161601c459980b9234e26b2038c08d0376022c40288610fee1ff40e181ef15a600043fc87f70ffa2f3c1b480230c660f541e980b112ee012c12a8c19042e01c460445e7811a06ec045880510f620d43fc87f70ffa2f3c1b485c3035a008c3fd8bcd0c660f541e989730b762ccc25cc4b90b7f19fc4bb44b98ffa1fdc042804b09722b4a2ddc6fd06120a8a25cc1c323c200b2046c08b100a20d43fc87f70ffa2f3c2e181ad00461fec5e6863307aa0f4c05a897709721be437e8b330b7625cc0258ad303862c2c3fb87fd01162014088808d177116ee3fe87f702222ee431983d307aa008c05a8977116e20d43fc8bcf0b8618bc31483cf016e16ec092850b135a0f641f28189009a126c2df843c89731ff43fb808b100a04445dc892f106a1fe45e783690b861fb43d887b50d1212e404685ba8b7f28b45f081c3002229ea2ddc7f70ffa0f541e7862f016e04944d680b9166618cc1e98023016a25dc5c48b0b08e6) (q (ReplayFast.packedGroup 6 0x144509807f135a004453d807102ee0f3c004885d000e218c10182af01a501fe3fb87fd00a2284c31783cf00fd01c63fb87fd0c660f4c1ea8023016a25dc04686290792014450981770c5e0f3c44d8bff00e229ec00889ad00ff259c88040718792008c31483d50fee1ff40288a1302ee226c0468c330c660f4c05a897717fe021c62d80710ff22f3c063807e811b0f24011862907aa1fdc3fe8051142605dc3fc8bcf0ff62f3437d86fd146d01fe314802307920f543fb87fd00a2284c0bb889b186606241e98d89046e10d40e28d5507e213bc00387a480e3062401187fd0ff21fdc56986bd145a4332028c0230ff21fdc3fe8bcf0ff62f3431983d507a60f3c1e483c100a2036403f80b5225625dc4d68071031201345f081010022303453d889b18661bf4599912f0d7a28b461740718fee1fec3fe8bcd07a60f041e483cf00a2036403f912b135a0c3c2a9863307aa008c05a897700e21fe45e783690b86023c08886fb0dfa2ee4599808d22d22e24585801317c207bc02580b723b22b4a088c633004601c431484630d121fdc3fd87fd179a0f4c1e083c9079e014406c807f225626b418785530ff22f3c3f691ce811f18cc01180710c52117c231864b0d121fdc3fd87fd179a0f4c1e083c9079e014406c807f225626b4187855307aa02d44bb87f9179e0da42e181ad0fda18bc31086f9049e1ed4497880511c6245c3ae87290a6e2ef428d851d185a2fdc049861880ff01c402880d90ff21fdc3fe8bcf06d2170c01187fb179a1fb43198629079e0f04007807f1772023408889ad0aa60c3c0f784330df2023c53c916908c62e24344818b0f6a24bc40289170eba1ca400282fe811f06b43fc87f70ffa2f3c2e18369001e01fc5dc808d011e0584011863307aa0f4c02685be886706b43fc87f70ffa2f3c2e18369001e01fc5dc808d011e058408889ad0ff62f342a9830f03de02e459980b70c5e18a41e783c90a160b2c3298433031219fc1f644338ff21fdc3fe8bcf0b860da4007807f1772023408889ad0ff62f342a9830f03de02dc317862901722ccc1e783c90a160b2c0d6808f02c2008c31983d507a60f9425c408f8fee1ff4007807f177204444d687f9179e170c1b4808d0ff62f342a9830f03de02e459980b700e2014406c80230fda18cc3178629079e0f2441a883b100a202c4568937011e1be4282850b058a0f642198a7907ca118c5c4868903161ecc13f8b810eee2f1c2608bbd01ba212c20344338ff21fdc3fe8bcf0b860da4007807f1772023408889ad0ff62f342a9830f03de02dc3178629011e1be405c8b33079e0f24165850b0ca60f6441c8809117201c421783ed086619fc3198621087a12045c944338792008c1e98689046628b2047c835100a245c3fb87fd001e01fc5dc8111135a1fec5e68553061e023a0f7c1ad0c250446046807100a203643fc87f70ffa2f3c1b485c3035a008c3fd8bcd0fda18cc317862907aa0f4c1e783c9024225d406580b71666057c41b883b100e202c43e89370b761ed40dd8689046e07ba046c07100a2036401187fd0fee18cc31786290c420f541e783c1024e068c534812b025a2e045e385a90b4a1e443c78473135a04844ba8b0109de30cc6aa8d7908be10cc0c4407f80e2014406c87f90fee1ff45e783690b861fec5e687ed0c5e18a431083d5079e0f0437d854b011a049c0d18a69025a2f1c2d485a50ee212dc3d88933100e234426e80b7017601fa046c7f70ff61ff45e6854b0ff22f3c37d807100a203641b485c3035a008c3f686330c5e18a41ea83cf0e6626b409080b702be20dc41d88071016234449b84df0f6a0f6422f8189113610d4619407180a203643fc87f70ffa2f3c1b485c30ff62f3431783d5079e01c40938111001e02345dc8733135a15f409047338a9606b418780bb0c27043c4b1815e8afb1fdc3fd87fd179a02345dc854b0ff22f3c37d811100e2049c1b485c3035a05443f680b702be034441a801f100a29ec48b830d0ec1023608880710ffa1fdc0468bc70b3a049c02887f9179e0da42e181ad00461fb4319862f0c5215f42818501016e1be444d815f08ce20ec344880b126e1ed22bec0d90ffa1fdc317862107aa0f3c1e08001034e14d45348bbd01ba26b4090897509fe1e92088c7fd0fee01c4028808d178e16742be87fd0fee04445dc86130ffa1fdc03881270e661fec5e683d307820f241e7805101b244ac4d6830f0aa602345e3859d0b421fe45e783690b8606b43f6862f0c4204040af8835100a245c3b0875f0df21bf43948b330dee14dc14088fe82231fdc3fd87fd179a0f4c1e083c9079e014406c912b135a0c3c2a987f9179e1fb437d81110e8f201455047338fee1ff41e983c107920f3c02880d9225626b4038808d178e167431786210a6a20545de80dd14d1184e3fb87fd0c660f4c1ea8023016a25dc3178be1009a448c53c457d8fee1ff41e983c107920f3c06c912b135a18cc1ea8023016a25dc31786211712004c5fb85350eb62fca046c05101b21fdc3fe862107aa0f0404685dd0bc22eb43998a68811b15a40388151029a01c4093805101b21ff43fb862f07aa0f3c30987470afa048404689ad01722ccc13f82830142037c5de87fb0fee18bc310874d0a7515f62b4807102a20524093841700a21fe43fb87fd179e0da42e181ad016e) (ReplayFast.packedGroup 6 0x63e0d5818e832306ac0c8409d836202720c9c1ab032528463428a10904f17ec413482d8be220b2091c7f70245205e3fc8816906b1fe441a483f837220fa40cc1b910310f560db83d48cff06c433f47ff8b6e1ffa53cc7f523b529be2ae912294db0c648ca4a69863244824b4c6d115d902d60dc80b4815f06e405740ad837202b2059c1b9016505ce0da8172816306e40584175836a05d20d3c1b3034d068e0d981a28dc31ff43704125836e049208fc1b7023d04860db812091231a0c86547cb8ff21f2a3f5c7f70fd51dbe3fd876e834306cc0d041a5836606923f4c7f70fd11f9e3fb87e68fcb1fdc3f247c98ff21f223e3c7f90f8d1f163fc87c48f871fe43e1483b837220ea0f3c1e7076e224442ac91b10a9225e1db8619229a225a446c88d076d122e1db8899112d1216245861f090907de0fb896892eb190432189751ac50b5e16b8cfc90d324f44344a5583ae19da51bc65919e128b632a8d6e9437196c6c949fb8cbe33f24d6c74d05ee2d3a48cc7fb0fee18bc31089fa915726b43fd87f7123114763fc87f70a39226e44d88b71155285632b8d9691571fe43fb88aa85af34f416b8d92942715a42154a118ff21fdc2d086eb0f25282607d82f894071ff43fd86330c5e0f4c1e78203168527ee37790a70e99274e8548d2293670f041e782fb0ff618bc31082db0a76028459c872d167d26b63fd87f7135a42c405049ad8e5a1cdc5a549ab9af6010469549a58b3a10b24cec7f90fee166c3c9491992322e924bdc9671b2525e63658d92848316843c9423f8ffa1fe4578868d15e508ee11f823b0482348a11fc23f19d125de3d0805492eb1e846b549679ace145c6bf49638aee2dea46ec7fd0ff2008c5e2877516e915ee2bd87db11ba23ac4a249599afe146464f492f83c219f248ccb490e5e2e8a16dc2db19122c7c16c8cea91ff1dfc87484be91fb1b443fe87f716d21b2c5b642db963e0b5c16d8c8e919f2b9c3ba8afa916f1de43bb80549157226c5d48775174d226e3fc87f716ce2db43b98b6a911f2a0c3648a8090fb30c41098d8690f72a9c3ba8acc8da31b44366802290cb331c19b8d9690c70abc06a4861972e2e543468ab290bb06243fe87f91716212e3648ab10d1a2e32424c1ad01760c2c087470d8e1a1c5c31f483f84d602c2091c5f30fd5007e00f8122907712d413980b2906b0df43e4482d89464582414c4ab0b8e18da36cc7f50db1209e0db80ed034d206625980b0902f1c6c2e787c6902b1fe418e87130edd05de0da8176901f1bbc267480d86d21eca405c6451349202632583ec900f155c2fb84a50c6d10f61ed84970879201630c8aef03251ffe0d6835d0266057a380c62b0c360e5c38047ab8d6a2e423d2c54701ba042a3c8c1b1009a17040b147478dce13c42664613861e154c30c8a1502150f562ad812080ab0f5402a87fd0ff618cc31783d3079e00040048415135619f228ec6eb0f290f5628e87f70ff20f541e78055000e18bc00081231366002430987470cbe32240808bec8e8f324c0808bf28c2731a432f8c728a3b0f541e78055000e18bc0008123001219143fe87fb0c420f4c1e080b70e8e147417f86ef0cee184c1018535055e13bc069451d8fee1fe41ea83cf00aa001c3178001024626cc3fd8b5b0a3a1fec3fb862f0c4214d429d86f50e991d1e3fb87f907aa0f3c02a80070c5e000409189b300121fec5e8862107820be45ad874701be2f0c3d585348e8f154c18781af0fda042c6478c89105a0b5c475891f0ebd092e4ce83e08317112402e406b817616f41b340558ff21fdc31083c10316001431983d300aa25ec244824b00d5062e3fb87f90c660f4c1ea80b312f6062c3fe87fb0c420f0433e848922ba01ae3fc87f71762008c58186cd00d5062e56b87f70ff21d1c4bd83d307822ec40c587910016092c035c7f90fee2ec4581806b18ad1e463fc87f71762062c3a3897b07aa18841e081a714de01a462b475b92061d5e47588168e8f0f5431983d32165062e3fc87f700461fec317862107a60f043668b0304962d1c0ee800b13662d6c8ad818a8cff0974250809a8c271fec3fb874a831714ec0c545bf8b6643ea2ddc59d085515f627f83ee8a3b1d440c544b98dc611d6321863e88e7194486e424f8c9e093a0c5c7f90fee2d140c58bc2886723ac41d43298dc618fa0c5c0df19490446374863e818f193c31f405380a628444fd813913a5014e0298a4f025a2dea047c3e508cd021e043808f066a0cdc685408f9a660cc46a2408d901a2122043ccaf199a0ccc658407f8c921ae2038d0f10db5014e099812b14c9014619a90c880471fdc3fd87fd179a0f24011862907aa01445098177016e02340298a03135a06bc038800f0fda154c3ab87290c5e18841e783c1000a000c17f853b08e9014e038808d00460f543fb87fd0c6618841e983c10002001400180b118b6069c4bb8a6900ce014a038c08d004601c403f8c3280e301c401187f70ffa014450983c90c520f540bb87f9179e1fec31980870e4613fc0638466810f1ff43fb83c9004618a41ea8051142605dc0668bb906521fec5e68a03135a0c3c2a98071011a02dc3fc8bcf0fda18cc063846707b2137c3a388ce80ff1fdc3fe863307a60f5401180b512ee02345ff808718b61fdc3fe863307a60f5401180b512ee02345ff86290792))))) (q (q (q (ReplayFast.packedGroup 6 0x26744d28b3d14fe1ff43fd86471406076c33e4a7f90ca08b41e983c9078229fa59ec865045a18cc31783d307920f0420a8a7f8c8e00041178249111e307419b8cc3042232a216dc2db05a222aa4bbcd3315ce25dc69342db8c72269447e40a18c7226741e983c9078202844d2835105b6021c0038249115623f6691803d198d22ae47e88aa85b7028416d495f9442223c53f895f00ce315a16dc00705b52a961e483d3045a08bc1e083510ffa1fec3fc87f7079e021c1618aa5155e2aa45558aad15161b245fc4979889210a2050c9790a5e028256fc6571ac526ce347868d16c525e631d87fb0fee1d2c050c6330142463a16dc639133a0f041e489a506a2468431d828d045a18cc317862907a6000c07d84290166132c1f3871d08ce142c06682af045e016a050c639133a18ec3fe862f0c420f3c1e483c10012001c86082ff0a76133c2ce835123420b6c04389b301422cf44bc8ade847f18cc1e983c1049218842438c710d8e08fa638c633045a0f4c1e082490c42121c1e783c9111e08bc0208a7318d326ac6894c1d845a0f4c1e783c90782363c67182111a6530568d78c1d19a2084c60a4c1d8422085460e4915922a24ec3ed4c658f9e3642631c18f011a1862630c29d037d316e32d86551acd313e32b8d6e9897075c1234ae795ce348a508d0af07c114761e483c10a3a28441a5499d8de22672623c50b0995311614c8970987b1964680422d85a208b261dc6490c7d30ce69c838719ed30be32c8a731a0d30b6326863e919f1ff43fc88ce9857472c44a475b94f21d6c33f4c258cb2444a60cc6c315f51b3e3648afa8d8f1b3c3638022982719546cc4c0f8cb2341a606c41d0b452b8e26984d918ed22ae57187fd0fee22ac5754c098caa360a601cd830f9e3612573cd330f9e34aa51bc6551b3d22ae3648ae68d7323e449d90f8845b08b435c8d770082348a116c6b90c66188424083d3079222ac51b8a73045a223c32b8d1319a6083c6124a378cae28da4d5c65f222522ae32c88ab0cae33c2455cc030ff61ff432086770d721fe40fb84590d6e18f445580411a2522ae319862109021fec3fb862f08d6076c005874d0a7622ac4d54c038d722b0632b8d5e911f1ff43fb888e950f22c44a1488f957a223c5434abd8da21ff43fb8abd0d962b02448c683089e10a235cc8910d061ff43fd87f90c6618bc1e983c90c8219d435c86b70cee1054227820104592246325889097ff27ec6b34bf98dfa36425fbc68308510ec60d888e311c226c40c3809d0762043a5f9c5c50b512fb61bc823297cf099c3704be380560c7c0924be1988a311c31b4bdb8de2167c2664bd9a19e12fa5ebc7b12396459a5e8c51b09752f3e3398724979b191c31f4bc98b3e2e525e3c0b300bd2f0e1b9826107ad2f066168c2b07ad2ef686f86d89777134c3834b2f8de60aac5974bb98ac204825dac26d0dc12ece75683ff1b612ec63d485b5112d2ebe158828a856f07fc15b8ad8975b13442b484bc907f12bc41f4ba788620f8a5d2c79d0f260dc43e54ba386ee1f2a18bc3170edd2e765ce805c973f0b6413e4b9d86f208ba5ccc64f07d92e5e27684ca972b1bc42674b938146016a4c3c165120e052406880d506820d1c0d98986971f0d244834b8b894e1b825c4cf2109ae418a5c0c149036a05b431b4b7b8ede19f25b6c4d709752da6372847496cf104489c4b5b80163d525a7c65d169d1e6618788968f2f1e6431e879696a7078c0de4b4f8cb619547ee4b4d80de03a40d34b4b924e039a5a4c847076d2d1e322913907da15542e68636968b15643b74b438c8a18fa59fc29904f12ce610881c0966709e443b88f4965f0cfc1464b1f86822c7a596c2b703da2b62595c29b04f12c8e25780b2963f0d1c1eb4b0b8ace034a581c2bb03a12c063c0863e95fb23944364af188ae0fc2577c87704f12bb61ce81a695c310c426a83e295bb433c4284ad786f61f2a569c29715052aee26b829b170d2ac626a891295430a64541c27914f742ec0e0498786360f5a4c1c8e70d2d031e37280c692e70db4119493d89a612ea498c8e912892496158891b8de60d241464913897643541f1490d8dca4392483c1650299208e13c882301c924060b280d491ef22c447148f1835a4522475c1ad228d237e1c291868c2706bc30948998626430a035c54d00d51cce2de87329093260c4c347a58a9a212200fc31f003d16e60d787a4887b16e421e480d8fe220321d9c7f50765222e0d689728ec31fcc3b0475f8fe61d7a3acc7f30eb105860d6816082bf06b40af415d835a05720b1c1ad02c51f6e3f787da8fbb1fbc3ee40978362025a04cc1b101311d763f9875c8f5f1fc43d7409f8362027a04dc1b101351b563fa86d48db71fd436d410f835e043a085c1af021504260d78108821b06bc08647b18fe21ec23dac7f10f691eb63f887ac8f671fc43d946d78fea1b5a444c8991111219e44c8866907b226441e484791d6211a12fc88b04bd21de4458876904b222c41248219116208240fc8df103d22e648088b891af246c46b48d192362342457c91b115d236e49888da91b324f446c48ed91ee243240ec8f71039239e48988f091cb2494483461991da1862471c8e70c3123864728618912b238c30c489391c218621dbc895076d21ae44983b684bf21ac12f457b8fe2177c3b985b50af5) (ReplayFast.packedGroup 6 0x283a0e2c7fd0ff22182043c241045a0f4c1e48087038a08ba043c647010e08b4319862912ea021c42582410c8a1a3c6a546c1958235da347cd77045a35d4360805f0d1e10d4614484b84820784043822d0c6618a431083d307920f0432286430c8e11744d6822f10961b0402f8481182a223c0ec824690970f241e9822d045e1fec3fc8d9119ba354c691843104222ae44ce8ab68d1f06243fe87f90c661884240885d10961a3c4bd88f2935b08b40208d1c933b1bf437d897092f7084455a42d1a2962382120c08704820b445608087008223ce68b846b1a251a3e66b846b19a50b4632383c907a608b411780870c66188424088f30ffa1fe431482d1157e2eac347897517190b4632383c907a608b411780870c66188424088f3048218a4168869110ba25d6322845c85a3191c1e483d3045a08bc04386330c42120412082d1111d23f63fe87f900aa1b2456848f3845a2b7c120487390e609e235cc16500c1090632287fd0ff619f4319862f1ace105432f800519f9021e1208d670482021c31d88f30d7227ea479c24114351c763fc862f0c4214cc4bd8ac88d731fec3fb862f0c4226b234acd8b04223382349c6b90db1090604388fd04821c7451480550d86090438e80870c8636043b880551806267434a820b11fa18e43fe87f90c5e18a431083d3079e0f241e08693085e346c109821117823364329842b00c214046a685a702ca2b8c5db471d84821a5447e86430c8e1c743d08cdf0422349a38ec6290c8618bc04386450a02191c12087fd0ff201543e786570cb21b0c5db90c51ad61fe43fd87fd17960f3c1e486ff09a62cc4676838705851b3e02a87fd0ff21b3c579469584821a5402a865712e901462bb80508d2b1c7412088fd010e23cc4ce86c30d2a28a632187a11b01280e1488900933b021c47a88770ff61fdc31d874d059a196461986430c8e09e46c0829919b123ce38e824111fa267447988b70ee61a5c47a88030cae1b1c1048d1291e7280c32c87fb0fee18ec3a5850d11e61a5c3d08a2894070e1c5014a298c863402479cbd911e5280e31d87f70ff61d2c28684bf118e239c34b87fb0fee18ec3a682cd0e9614343d087752192190c69f499d845a0f4c1e48a4f04821dc4043871d11fa1ff41e483c1133a1a2c3ba8aa912320d324cec7fd0ff21b0c568471d848223f404387710e3a1e4c60187cf0ffa1fe431786290c8636643d086451ab2140426986c3176d1e4e011868b00a91c7632a8d830e3a190c6cc471d8f421a5c47988a10c8a356426983e28483090411683d307921c74322822f0fee1fe431d863904821e4c043871d183a190c6ad8d850ffa1fdc31786291b3614042698ac70d862b0a38ec7f70ff218ec31c8793185d090638e82410e3a1954665803d1a5509061208a368e3b15a4043863b0ff61fdc3a5874d0a1a0b3438e8d85133a351425f88cd10ee09e46178ce50c860a646cd499d870e303a38ec7fb0fee18ec3a580870c5e188429a863b0c721c7428e48fd845a2b7a38ec7fb0fee0bc43a642418c7618e43fc87f7048115ee3e788fe82eb33e41c3895e810f08b40438adf11f9021e31c863b045a18cc3178629145205e451588fd010e1b0c31c899d010e15ec38e83c107920d44514817902ea08b43fb83d300aa1a2c34687a103122abc20e822f04660164328805319911c765018ccc8af718e44ce857b11f9028685c81c0810f28a40bc88fd02ea18e44ce83c9078229141a88087083a02842bdca7f0af60cdc32b8cb88af718e44ce8d710cae23f2050c22d0ffa1fe41e983c916fe2d843488a4f1551021e0bc8a4500460e4431d84cd099e18e44ce83c107920d440ba80a1096e105c11686330c5e18a431083d3091214ec394842b07ce119c2bd8087051a1c7428582af019a08bc039805a8af7008c3fe87f916fe15ec5ba4a458c7218ec11686330c5e18a4515c59d0b76052426683e708ce0594321850a945305d40508621078229145148a2b167a23f431c899d0ffa1fe45338bf90b3a297c3b98aa497f31ff43fc8a6707920f041a88ccd0eea2922515ca450c72267411687f907a60f245fc8a2b199a32bc3218647199208bc65487a10422289a515ca2911fa1b2c5fc80a10c72267431d822d0ff218cc31786290c420f241e0859d0b7605240a784cf099a0d3429d83e7070e119c860805914561a3450e4bf982ea028431083c1167928a60ba80a10c420f045148b3d80fa069a514c02300aa1a3411687f707a60f245148a4f8c8e08ba522c0a10c72267431d822d0fee18841e983c90782049c0d18351167a008c02a8a4f0d1a021c5148a4505192cf631c899d07820f240938351014218840d188fd0ffa1fe43618a6714921dd4552c6571ae129160e3822e940700f4699495f8caa362a47ec63912be16ec47e495f82ea028431c899d0c7618bc310841d11fa133c4af853b00fa359c1e483c1029e0d341c389fa92bf18cc8c7817490bf291451c80df13090b6e3b98a4e82eb18e44ce83c9078226941a880a107820f241e983cf0c5218e44d282db12f205d432786530c7626741168237182a2a9414682cb09de034489586210346001442f80012182257c447886514fd0b6e31c89a5133a0b6c5018a7f87a60f3c1e483c1010e29fc1c38c6894ff08b468e864312ed280e16d8639134a267404391a10c72)) (q (ReplayFast.packedGroup 6 0x1fe41e983cf16fe1264539824705f62ba45a086cb05ad12661e483c10116081437a834d071e1bb457389ff045a1fe41e9822f155a084434a87cf19b908161c789ff045a022c1e483c11a3635f46bf82050dc61bbc6c0834d1a720ccc510438f811627fc1168055071e1b8c3768d810f4235f21c7c38f181235fa1c7c055011627fc11687fb0fee0f3c1e483c10dce1bd41a6838f1a3a34ec6c48a3d066629cc5c282c30dfa2c4a1c7c08b0dce01544ff87a123690a7e3d08d90841b1f3c6a04205980635fa0fbc24114c5071609689f883130cd45884175845a330c4ff87f70c5218846be85a712c5022e0ba8189045a022c6c38d1d13fe0f4c1e483c11a760d34199829f11550626116808b1b0e0f241e081751a760d34363823f010e18fc211822d011634744ff83330ff21fdc0e28cc3029e00e4629808103122ba20e2c22d011600f468e418995d61dcc5724175811608b46c3822d0cb205d2045c9ff010e1fec3fc81c503ee348c04587a11b221c7c39090ab16ca134414889d319ba31f40e08851103e00e40618c5700022ff40808007193d022e0c481c5047e021c0fb863f1a4608b41e983c9071e08bc4e9808b085e107c106408b847e1fe4556808b024e27fc24c84270ad205143be8923125623bc401820489331fe455c80870c520f2424c896100be30c421a804d1aa627741f8817709de246438e44998c66188423dc07309110e3e0e28a7317fd0e1e1f182939142243a106c0550ffa1fec3fc8ad515a21a5c55f88f50926200c104872b071e094410687de840b015411f84170ffa1fe4568869704122afc5138499071e00e42f4847b032202344604189838a021c0fb863f1a4627fc11687fd0ff60f4c1e48323051a062412b8323047e021c31f8865051e27fc45b87f90526274c10281cd03b6430457b842115090a4e02a828d047e021c31f89ff0ff218bc314887b084216746bf829321560abc6c8850518fa135c5624293852233741498d911196021c26884d307e2354a14ad0cf121d0a4e04387fb0ff21c7c26881c104772b7425e4189916e08fc11687f707a60f243d087751b22008c0c490ab142907de043863f13fe07141e483c1069a07dc043822d0ffa1fec3fc83d31a7a348c199823b0f423644390829304ae2aa2149c1c5047e27fc11d87a11b22348c69e833307920f041a681f70fee1a2c1498aaf15461dcc2108aa685271fec04387f90e4208b43fe83d30792095e8e1822e8477071411f8d2313fe34f419983c907820d340fb822d0ffa1fe41e98b7f155a08bc119823b16f2108c5b5849304ad08ee3fc89ff06662ab43fe8b7f04762d8c24c82578ff21ff45bf805517ba021c3fd867714e6070c8608cfd0e422c4457482391b220a4c14a838f21e508ee02a85df0ad21fe455687fb17061ff45bf823f13fe10bc20f8057113625b4249825d0d2e23d440182090e560e3c349420d950e1b620fbc23f0ffa1fe40fb89d31a7a348c199820d04ae2dfc4d9841f0842226c5bc85dd14e61fe43fe8b7f092608fc20b90c115d208ec5de847a84af08fc3fe868d0d22008c5b08773084223720fbc0870c7d0716043863f13fe07142b4823f07920f040fb87730046062420f8257069a1b1444d425793fe071445b81f70f421dcc011868d047e062420f8257070e282212bc22d07a60f241e08247111e22ac117834d215630f20fbc0550ffa1fe41e983c10d8e07dc1238c1883ef1b1c4ff81c50ad20f4c1e081f704ae1a3a0fbc6c300a9071611f80870ffa1fe41e983c103ee18fc3688859070e091c0e290ab119e1b3c2118af70d962f12367c9690d9d233e4ff87a1187907161e983c103ee21641c38247010e18fc467822d079208bc0e2888f04221964667485993fe07dc043863f0da21f3c467822d0ff61fe41e983c912ee33841178695038a2af447e87a10eea3664104872110b20a4405048fd8ff223f455f497793fe1b443e7823f0ffa1fe41e983c1215636643d08a29178a108c4b489770d9d28a611f87f907a60f0436586c914e6091c579842315ed1b4611f822d0fee0f4c1e483c1004601540c4868d083e10845d48acf0da208bc57c897794e6091a467c087047e07dc31f822d0fee0f4c1e488cf12ee2b9c855802300aa062450ac22f0d1a2852467c1f707a60f3c1e483c1070e30920fbc9ff010e1ff43fd87f707a60f3c1e483c1069a07dc3d0805514522b9c3a686590d8e1b0c8898a55119d28a64ff81f707920f041a68a210666289632b8d3494431e8402a87fd0ff2286e3618b7e83ef1fec3fb81f70e96282250ac421159d07de0fb8a098cae28b20fbc1f7049f195c6b541f78ff61fdc3a683c1079e28243fd87f70e9a0bdc043862f0c4214d412781f6838b08fc20f8423038927fe50a8d7093f7112440549b78dea133a4d6c5ed072246024cec7fd0ff61fe45c1868d16f9244e269891292f727fc529812b16bd25d62cf814891e726dc5128133144121760b087938cfe26c441c41898f2606220e2c7fd0ff207145598acd0d162b2a0e2c20b0ffa1fe485281c48d830c3c2a9875f0db222c448e446d8dea0a3211fc6c1045a0f4c1e783c9078221744798d131a3a444c0048c4308da08fc69148f390ba197c689486185aa09e234ac22d0d29217602086c0909722841f0468f8ffa1fe40118afb0ee62bd2120cb790256) (q (ReplayFast.packedGroup 6 0x309a514cc1b006a3452368c0090da226ae1e683c707a20efc4d58d108da301043684a2780721674628800919ea197c6b04a25837206cc0da8083083a0172510c0390082313469b80072192325416a800919e5286e0af818f0ade20ca50ac1870129284e32187630cf52846374828a94130e041db484b909621d2452ca111149281e32f8c2284cb12a413249ff845207424eec2af22ed1c2e079833d05f908d633b86790ac60c74385876f0dde0b12118c231078a08d24e9c25d09421b6229ec30f0aa60434503809c8a7314f430e8538936718040d3419f8dea274c147819f072e069429689b293a71bd41ce87ed034a26ce2fa84ce935f15dc25e499d844e08840794987843e08940794977897625b686a83e092d30e7c2fc87490fd5205e1bb88168f2b1edc3ca49678d0a44923d5c7ab0e45258e28c84ba92bf030c41088a2815f07c4002883b015e12cc33c495983e200140e6883b043e19e425980b2924712a448cc5f1091123f6227822900bd23d62e487c891df0e7c3f448dd83e2191c18e81ce88cb191c232426584ca01e405848cf89a61cd2460c3a30ff522de3cb879d0dca1f2a455c8ab0851085e2f781750aae155410b48ab8ca6179c21583ed0aba17c42e284a502e908e62f78238913730ac3d8488f8baa05da441c5d102ed21f60e88319039921960fe81ce90b3155429d477b8f421dea414c5cd02e9201e0e68373039d11960f881cc88c311943138460900717f43f447fd87fe0f7a3fdc5fd0fd51fe62f885f7099d08e62ab82388fef0c4c3eb47ed873a03e42fd81a68faf09a41b680f28fa713641f047d183e219ea3aec1b5036e31b239ac6ff07c51c7628084730a051bfe86a84bc8dfb0d340a346fb8dea132a368cd5d0cbe33ca367c5fb03411b1e2aa86c58bee05d234ac6f305191a4e1cb85f5028a068a347c37902e5198e342842a8c6f1d0c18b45378aaa130429b46178c1a185430b8775070a2f5a319c52f0dda132a317c5c3239643d48a287b302c20cdc10c462981d60482184c3090dfa1d72310c5f9073e1d243f3451d888e2fda24cc37b0d6a1f221ebc27301690f4e2b38120879f198c31f83c98d3a1b821e0cb690f9505be0b780ce871f0484092880b0a0e142c29786ed0b8a133a1aac64703950d4e2cd842a864f11641f642fb8c4e189430d80090a7614d437682df05ae172c2e884cc85bf171c2e684cc85af018402e826b016505c63128171059313ac163c0d501a20c6c880402380462f0a14fc023130d0a160118b46849f008c5c0423f80462c7a11cc023105108b60118806841b008c8b14205804645ca0c9c02322f505d6011863681e7008c1eb408b86a60ee41aa408785920f0c163402398b608fc0118685010e14745048d92810f08fc0118685010e441202ac42f1425008e04589ff045a1fdc1e983c9078203cc011805502ea1b8c374834d0326361c6918d931a7a1a34199865d050a2aba0c9c3c90782022c0ba86e9069a1b8c0798055004627fc11687f707a6196432a8d2b1b163504682868d066629cc1178aae82eb03cc02a89ff045a022c1e483c1040a05d41a686ef03261e844af419387820f240ba808b069a1bbc4ff80f300aa304c102417593fe03cc02a8205011605d40c991bb0dde304a0c9c9ff01e601541028175045a022c3d08d1d0666064a102c22d053e361a0bac0f300aa008c11687f707a60f241e081751b12349c3468aaf045e29cc1238d01047a2baa0bac7fb0fee03cc5c28055040a12dc4ff822d011618bc31487a10df61bf40ba8b7316261414066814d0ad243440c9cd3b0dde2822079c9ff045a022c3fe87f907920f0407986ef069a08340c98d1d1a760ccc50d822d032634744ff808b01e61bbc69d8333040a1b8c6c4820d07920f041a687fd0ff61dcc86986c316f9064e04580f3041a1b8c4ff81930f42093a0c9c08b01e61bbc0c9820d13fe195c51283331a25064e4ff820d0fae1f541e483c1011603cc377834d040a12dc04387fd0ff61fe41e98b7f0d961b245748b6b048e09240e980650102293452a87f90ff62e0c39487f70c5e18843a88b410a6a0c1406c82df0326211c441420d87920f0404580f30dde0d343718205096e27fc11680870ffa1fec3fb8d871a46364469e87a1066619dc11c820d0a1a1d446b389590cbe0bdc67e42398ff21fec5c18d91047e021c11684d109a61bfc6a98b1121ae29a443e8aac841b021c3fe87fb0ff2348c4ff808b01e61bbc69e833307920f041a6822d1b0e1b8c6c887a1040a19d425b863d047e18bc3148b710976140446383e51252284c3be40f3841a364c39580f3041a364c1168d8701161fec1e983c9078208e46c886e9069a2674555865d050b08bc5398cfc847303cc1068d93045a361c10284b713fe022c3fd87f90df21e8437b8b83050a08e2079c9ff041a364c3e887d315ce1fec3fc8775064e0cdc1998d3d0e5603cc11cc73516ad03ce6c98205096e022c3fd87f905022cd40798967177d03ce5ee87fb0ff21fb4317862107a60f0429b80f901e603641768a6b135e091c67e818f060e2bfc11c8b48841b27fc3e78c4e840b022c4ff822d071e081437386ed05ae08346c387cf1b150b5e6328d98841b0e3c04582050dda2b9c4ff86f5041a0ccc3d082d6841b083469e42d787920f0404582050dea0d34376838f0ffa) (ReplayFast.packedGroup 6 0x2d0453b80110f4a2dbc59a87cb048219b42e1880d03d22dd40dd84a10d1a027c5538043046d2d060978b4713ce28545a04b478366291c0da83910712014c3a08b3a93cf06d409789f30366291c1e3862b06c20da458789e704812d060db89a1036a27cc0dc896b03520edc16e867316b90b7626287570aa20b7259ac6f90e2209042e187b0942b06e44b5825904ba29dc3378b74941f06cc18586731431254e31883cd0366251c49c87db0e521dbc37c871112a5283631183bf0e7e1faa502c1b3036a0dfc1c28a3b13fb1d0402942578616096400883b712421d5c12b49e78e261f2a3ecc1b3036a04ac3a080530372255c250835d0c6206a440a83171302298c3cb86f91b3a1ec449a8937116223a43ec89d28e83188c1df87410fd5276e0eb83d1077e091a4a9c7b114c50b76009849f021e095e0a9809e825f04bc48281b9036606a40da83c70c5606dc4e5895307060b7450787cb04ae1c4c38889e301ae28141ac8307017a15345ea892113ae19bc505825d012a061c08780130ce627f2490c01104b228540874257836a0b745078905141a0c3c2a982568e571cac3ed4257836a28343f9862b078e1f2c37c81b313960e0c0dc8953035218d41e886430ec21b844908a0b04ba122c1ad835913b6095c4f147a78c460efc3c184b90fd50b760d981b513960e0c0dc8953120a18d41af82dd141a0c3c2a987a713ce1e7c3cb8553061e1fc431181a9077e122c490875f0e521faa3d3c1b5036621ec31183bf1b1a2cd43f38053036606d44e585ed0fe206e44a981a9167a282c12e84a10916225c49087a70ec12cf631a83d10dc12cd63f881b50372254c0d486350e521d7c490848b13cf095412e89db176a282a407c6ef051e1d2440742dd8f3e241416e879710f606d40dc89530366272c4408c05002600444fe867313ad2206000800318be05ec65342dd8c460efc3f5835f0fe206cc0da89cb070606e44a98905035218d41e881b70e521d0439f89e701fa036c18186e11416322c12e8331111a220416e487b8c460efc3b887e910f52cc60dc81b312aa097452449f7836606d4525812d13ed07160d981b5038925fe0d981b5036e25fc096898494c319fc0a9810a931728340958a60930304ac2e18a62920b06cc0da81b7131604ac4c042d18fe60c3c2a982d10ebd21ee31583c70ee21f240dc81b3036a18d40298b1f0ee625ac598890504aa097443d8bb516e924160da89f30c560f1c3b887c916f2170c1b481b3148e17b41c881b7134206e44b587ef03522cd4245894721f224145ba872b16ee19b45ae849f0aa2225a482c1a9091624140dc89d312d52cd60d98a470bda06dc4d081b912d61fbc0d4830b061e29dc5bb866f16ea128433986d916ba240c2a888e8966306cc0da80530c560f1c3b887c9163e1dcc31a83d10dc21b0c5ba4b1f836606d43bc877503ed1dce0d981b50ee607160e28a4c9627172c0b94aff8b961a3a57dc33d05192be62f7853495ef06bc0d5851901c52bd618d80cb0ac20492579c0f90bf6068a575c5430bc61862574c059111d2b9e13580b495cb15842804ae389e613e40ba4adf888e10aa56ec21114552b5637586810f39229645283f895a310ac251842c959f1a0437287b70f352b36413855b01da0eec0904acb934a1674564c63d099d2b1e2248426958b1a145d247f7872607443fb8ad88d8f128c37882df0de22e5436384cc9587138489c4a6b89aa12f2294c4e50a5213221a2c34505d60a3a40ec81d109d289e25e90e90ef9288628e85f108551bf62b4862b0c46289c25b86fd0b4a168c53581b50366467c51080411a1206d40038c8b0366051c191800919ce2aa46884a219a6e345413a8a20958307c433c4a21800e32540da81b3028e0c8c51085191ab92ab631a862b08ba2952535ca6b0dfb1bf45568abf8cbe195c0048cfa8dfb18d431184890df92ab65228abf00122ab255fc6fd083a29522bdc51b0af52abe557802f157b00dc6084aaf980e00c461f46fd955e1bf255ac32304f52abe0dc81b508420eb402e8aae875b06e40d983d1077e0eb40414aaf955e306c01c8c068dfb2ad43118a27096e190c3158b690c7e169c37486fc956f146c8644ab5956a2adc55e8009157e196c5564abf986a00bc62e8009157b2af46b6865d19dd2af632f865b1a052ade55a8429085e289c0dc81b50ad2062c55b8009157a355c32d8d46957b233c6b4865f19fd2ad62148ab50c7e2a94323864115730f1c1e8822f15452ade55b88cf1a4a00e462c4ab78c62188c31a862b17c200e46864ab5944e1bbc3158623096e1bac37e85a695671e8446546fd836a06cc1e383bf0df92abe019802f18812ab6611802f18912aae32c8d649553146416a90c8954b18d43158b430c7e19042334a07980e00245034a858f42136414e870694ff197c32b8cfa94e7351c32b8d50948b359432c8cee944f1b4453f8a73150a00f40048a45144e3302522c03d0b3a2912542ca7f150a29ca551c1b9036a016a542c009135529fe3688037007232b42ce8d1894e71b446288c410b3a00f461f46d18da229ae535804100763102535cd1514cf00e46264a55837206d402e4a2b94f609ea514ca2b1451293e14b827a948b32ac32f8cb4947b28f468a803d197528f601f8041195928de3b18720945b1bb431f4a07940e305a515c0410066)))) (q (q (ReplayFast.packedGroup 6 0xe460d981b5137e0e442f081b912a225fc0db81c50ee616d43d6892d126a24ec45887db0e5229e44fa866f0cda14f44ea468b812a2b3c37c82890d1206e40d981b5036e04cc09c894f12fa08dc02987790bbe0e1434589d106be1ebc4968935127622c43ed872914f22734337866d0a7a26d2345c1b3036e06d44be87110e26035c4e389bb017a320230bc1b3036a282c0958a5e898b06cc0da82890c460efc3f38053120a06e40db866f0cda00b430b84c50022005c4b74617836606d44eb812b143114f60168011098b301460087cf17f50e36144838d16ed07de14481b3036a07da231c3850fb50f0609589e2871b06cc0da898a87130a240d981b5167628e409689e486c30a6440084ba86b31a043578b00862f1e6c3cb86eb0ff50a260d981b502960a2465643098dde446a16dc5530f310a260198095036606d40a58c11147a09de3418241889e10aa11bc623077e1fa20f4c0db1435061618589208307190c3b186748303190c3b18676812b06d40d9814b012a05f666286571969056618785532321055e3f4815582aa1ddc3ba8a6482ab0b6c523412f816e057a04ac155036a02540978139037206cc099894f167a2734250825d0fea06dc4be887b0c620f341e386350c56055c3e589d10b6a0d7c0ac80530f2e0e146c68d950d161b244e189c502fa15342a385510aa6271c4e489c1139e0f943b786670e76444422e417d836606dc0da897d0c6206a4449889712760c0c18787db137a273c394831682b306d404a812f027206cc0998159137618ac1e387cb13a20d7c2da81550372253c59e89cd094209743fa81b712fa21ec31181a90c6a0f441df87eb0fd205f4375879b112a238c34291cb13621ecc345868d138623cc231822f0086070c04f80111369056609781b3012a04e409981b50c560f1c3e589d106be16d40aa81b9129e2cf44e684a104ba1fd40db897d0c4606a41df830702b21fac394817d11c2225c8a5837f061226f43a089ce82fb06d40d981b712fa151c2a989c9141a273a0acc095025e04e40d981b5026618ac1e387cb167a273443d80530f2e1b0c6ca415782aa06d404a812f027206e40d98133129e2cf44e684a104ba1fd40db897d10f606a437c815713a216d41af87b1126e23a42a685470aa6271c4e489cf0e2a28344dd8053060e185a0abc6f902aa06d404a812f027206e40d98133129e2cf44e684a10fea06dc4be81a902ae1c4c38d89cf138e0c3c2a985b111c2452c3b041578c560f1c3e48155036a02540978139037206cc099894f167a273412e87f5036e25f443d81a90c6a0f441df89bb06b20c1c0ab8053116e0e1434283b709161d5c4a387dd0d9626e412480650cfe010c23182331386013c4794157836a06cc31583c70f921b940dc894f094206dc4be862303520efc3f587830e5218fc386870f138e273c2d882d082ab02540978139036a06cc09981b712fa188c1e3862b077e176c2ef85dd1392014c4e287eb0fd21d243a28155137a1a1431f879b0f961c5c38c89c71376035c14480bd04ee31ba0aac6230c6a1202097c095036606d40978131137d04be04a897f037206cc0d481b5078e18ac0db812d0bc225440aa80530fde2cf44fa84a1025e1f243e588b70df21a140ab89f70e221c4c4f789e101ae16c42a680bd112a31d489e857509b9055e0da8095025a2cf42f081b302aa014c3f7862b078e04bc3e586f90f9222dc342897f061e154c31c8755037206d44a889f5094206a431a862b0cea1d8448f88e90b6616c44f690ad13dd04be0dc81b5012a04b44a88b3d13ea128412e81b302aa014c3f7812f0bc225fc43d81a9038a1e5c2da8d8d02ae27dc1878553112e23a43d4891f0ec1055e0dc81b512a222046028013002227ac33989d482ab06d404a812d0c6a0f440aa86e113e905560978095025a188c0da83bf0fd61fa4394815713ee05642da89f90f0605520acc09512fe06e40da812d12a212842f081a905a1055e31183bf0fd606e40da812d12a2128412e87f50bc225fc0d981a9078e18ac0db8741141a279407e89f101b60c0c64c85470ec61f2c6508bb1038905560da83c70c5616d42d889f913de1c343e5412f837206d404a812d12a225fc0d983ab072206040be838d0712014c4ef89e5167a1d044fa89f7094214f400889db13a90256097863507a202543708b74812b06dc09789a1012a2ddc2a9830f03d206d44f981b912d606cc52381a9078e18ac1e8825d0942061412087c90f96060c0ab836106ca05540ac8b0f154e296c0088a77038608ba0c1c1b3148e06d41c887a700a5055e0c184a104ba225c1db815702b61d5c262867f02f6042a0c1c25d0305061612e8553061e0da411b8183830a060c0bf83b70eae1314530423786d2170c250825d0aa60c3c44b8619030205f410e867f02a6184a04ac1e9025e06dc4d081b513e606e44b581b3148e21ec31883cd03520f1c31589e7012a0c2c181830714ee2cec587866f0e822dd402984a10bda08dc3e5876f0ce609043948b5d0b8615444d64237836e26840da89f30366291c0d486f90e2a1c4c5b782410b7a153444d41e9825e06cc523887b036a0f1c31587ef0fe22f7c02982410f060f0204ac12f168e279c50a81b7134206d44f981b912d606cc523887b03520f1c31583d1076e459c04a8757098a0b748e5885516ba) (ReplayFast.packedGroup 6 0xe9c0ad810913a21ecc49b88e90936128424a89c3139a271434d83170fd1042604a804b0fe60a2404b80bd026604e40d981b7036a25f42a98129074e01c4029815b02aa219c19683ab0372253c34481a90212238c45881531386071447986ab14f227320e2c04f0431054e34481b3036a1aa40a989cc82b706cc0da83c70c5616d42d985b113a2270c4e3869f06b21c343e34153836a06e40d98a79129d04a60d981b5051201c4029804b012e02f409981b7027225f42a987f3012a188c1df812902a623cc1ad81550b6a16cc4e889c306b21fa20aac9390d1206cc0d481b50c321ecc08489d082a706d40dc81b3129e06a40a98619093612844e186ad1399054e0d981b502a504a60258289012e02f409981b3036e06d409c897d061e06e44a787f3012a06a409888f30252054e2da85b313a21ad44e14129851206d40d98097017a04e40d4804b0fe604cc0dc894f036e25f4187813111e601c402980950c460efc09489d10d421ac458087e882630d6c12a848a8253012c1448097017a04cc0d981b7036a04e44be830f0aa606e44a787f3012a1a240d4835f0f66122c49b825d04aa23a44e688f309361ab44e1407180960a2404b80bd026606cc0db81b5027225f418785530372253c3f980950d1206a43bc85df070a01c44e885b506be1ecc49b893911d2122c24d84a104aa270c4e686ad11e501c605e8385012e012c1448133036606dc0da813912fa0c3c0dc894f0fe6025434481a9025216cc4e186a90d6a2734479835b00e104a604a8289012e02f4099813902120e142ef8779009606cc0db81b512fa154c3f981a9112624ec3954109836a06e40d9894f093612844e186a9139902f604b828902620a240a980968097025c14480950d1206e40d981a9036a06dc094812d0b6e04cc4aa89851496012c339866f147e056c5248b310aa21fd453c890305ba23a418185df13fa0e22025c097051204a409681b30266292c0db8985037225542db80950d120f340d481b5077e285c18582590022012c37c8acf046e02f402981c50fde1dcc1b487b5180a24cc49c8187224e122c3d2838b14860e2438a8a2f01720a84084827501b2001417c404b8512025c0948133036e06cc0968985037225540088259149602543448631079a06d43b7815b03ee027c021804b009a23cc52086b50d462a940e287390e7a1cec375815510be03f465341f7836606e44aa863102b606dc4c2801104b20c2c31588130eae061c45789030f4a1b6c5218a490cda28fc2a8840722fe043a0adc4a1093e29243368a3e82af1de423141298512025c0948153836606d409b89be8253025c09d82888137154c1878244812f06d404b89f3051206cc09a89ca812f0a2404a8689037206cc09489050256255c0ad830702ae0ea41978a05071a154c04d81f7130220344998935030e26c41ae810f02a600dc04b435d851204a409581b30372255c482815b060e055c1d480950d120cbc04d898103ee203449b82dd14a224d44588011143219c453c861681370a2409489050256056c1838157140a0e342a981b3036a0cb40dc895706ba02543448623035218d41d78617094211dc47986b514a601342e084c512061d5c45d88e9013610ec2378065082e121c52b44c5837206cc4ab84a10db511de250804b0432451447d86da875f06cc0dc8957036a1aa43558a5300c6013460d4307837206cc14481290256255c04a81b50fea1fc430b8a630d521aac5298063009a2f4a0adc1b903660a24094812b12ae025431181b5077e095412e88f30c2e1a74355815b0fd21fac12bc6eb0f35056e0dc81b3051204a4095895704ba185c04a81b504aa23cc3568a53009a1aac4c081f70d4e1a741ae89050d120f341e3879702aa203461b8937045210cc6978791075e0cc431f80b7146a350c37482ca82af06cc144812902560d7448281a9036a0f1c31581570c0e18342a3854d0aa6154452e8a59071a29445068a0f00a6122c4a98771163e1c443e3415783660a24094812b120a025434481b502ae0c0c187830714760e3451a874100a6056c0fb89810f2e2c7c4068937125a24ec12b85e514ba1d0c26287d90c2d095e0dc81b3051204a40958957035223a425087db0c2e1ca4262415b812a18c41e3862b102a1c4c56a87c682af06e40d98289025204ac4ab835d120a025434481a9036a21ac8b383b711620b7426e825702ae056c44b89810b8225ec35480710c2d056e1448129025606cc50c8a51012a1a240ad86d70ce2185a0adc06503660a24094812b0c4618d423b848914ad055e0d4812906ba459c26e848b127221ac4d881b903660a240958957012a1a2431181b5077e056c04d860500960134479897b0d6a07dc3d9877102ad13760dc81b3051204a4095895706ba025434481b5093612844bd86170d521ab40fb88f3009618ba0adc86b112e26c40ad809a87231bac88e4129851206cc0948a4680e3097425080708483128447b8a78817b06cc0da8289012a2b3c34580bd025a08dc02985df0fde06e44aa85b712fe1be40d481b70e221c4c06b8a43145e153405d8307048102f6144868b12fe025456786f90d1206e40d981a9036a06dc4a889bf046e178402987ef07221c4438980d713de27842d8854d060e02f4120cc810af215dc63a84dd0d060904469913d181620bc44a8093021d)) (q (ReplayFast.packedGroup 6 0x3be23d7c6571ddd1e9e38c8189085e0f8c451889f10a623b438387a70f42396a0c4c639085616ec2c1808b0f861ebc0c48add06660cc474141899d5639d43d081888f5f022c73b8ebd1d321e8419b8b108f5b0cfc04a842f07c6228c44f885311da1e9e3d3919a8f533b4432d8ef28f4f2a141088eaa8f33393432d8e588eeb317432d8c488ee73a1c3a2c6571d1d1d063e6874c8e330a6414e8e488dff1bfc1f0448387fe36e2081c10307eb3b3c1afc6571dcd0bb657e870682071abc38c810307ea18ec32082ed1daa3b347688ba71146227c43b88c9001612f425d85690aea1d1473c871302ca05347578323216d0bb632082ed1dc23bc45d3889f1192258c24142ed8c76190432d82ed0016196c320835f0ee60a643858875121e09e438282cd0eaa1d0431d874f0e9a15543ba47738b6a398c3a483e286bf196c32089010e16214443a890f0ee60a6485b81bf03821c145dd827906be094c3aa87f3059a0dfc0ac89990f1a1d06779874106c11e3631d874f0e9a156c3bac5f90a691dce758803f1ced0bb6389828b1de63b8c1768ba71ce61d2644f88c912c50fd638c863b0c820fd476a8ed10e923abc38987619dae1954769474985321cae05083e30c27228c42981c104223a72050c639085e10ac2b484bd1196230c34880a086c30a6425d8361118642e485781c10d220f8a1fac00b0eae196c32b800b07b218ec31c83f50d1a14042aa85610abe184c75b82990e16214443a890f037e070413c827b0e0a2eec12982cd06fe0d7c3f9874f02b21d044cd470b9142433c38546138c761c4c77c43f58cb6195c00583f50a3239ba1fac00b1202074c31c84bb1186233485c90af10ee0f8c1f0842f07fe10ac21485f10342184c1fa829906c209e413d81bf038228cc3f8837f06be0c0412981ab03cd184e31d8713000a36fa1fac3d9000a2eca081c6af0e320f6428381030c820fd47278e4d1ca62e9c44f88c912c6002c72243f58c820fd47708ed51de210c455885190907002c73843f580160a74320863b07ea3b347688e6708622b843098ab1114621b43a288210e26030c75780df04f10fd614e86410e1e214c8cd820b07ea1cac3a443f58e1e208406281510186196c55884bb085e17044618063215e23941f0870507ea125c1688b210bb212a424141038d5e1c6400581031c9a391428c84bb118642bc1f083ff000a369a081c3d90a0e040c76a87579ce2146425d88c3215e0f841ff80051b79040e320863b053a040c28687450e921cac73387131d5e184c4368279059a037c3a782551331184e857861307c51d2676885191cd91d163a08e670a363b5a3a0c65b0a3239ca395c70f0a32214c8cd82111cc1040e14e8641082e18e455884bb164a10bc46185390856206c85788e50c261ca457c80c501860f843828ed11cda14fc2e0810307fa1d7c21d88b912391c6674386d79d161b5c44f88c90976002c28c8e5e8e2f1e84513471385de0a2a387c8cd11461c2e25d83f707c11b5e1f083ff000a36b2363ce9109a63a2a35acef709a63b9a23bc63b0c7211dc2cd842d15a2450a358c74b11de1d3a357c6a70d351aae2b080ce8d4f197c350c6591da51a6e74b86571d291a362e285cd085515f62688c5909b215f2345c4d10c763b5426984d91d9e393426580d3099a156c078858f0a7519b62f7853a8c6f134431d8efd1dd6136472c84cb01a613342f7855b01e214ea317c59b065a18a6363842c8c2f22841f1450985322182283c5090c4a141a309c29d217223948cd8691177518260e085d78e0e16fe476884e8b6b3ac42188eb48b6339a42188e6c8b5b3b647688e9d0b570ccc56e449989323a822bec1b7036a035c61c4571866242da29ed0bb16a514de226817489bb0a642624295852a1c12262c3350aee434224cc2111dc9121e72884d91dd102561e2836d06de18e42158429012a018a23bc59b065a09dc2268ac488df3a74231c03d1cf10f5e26984d51cad0b6e0d782da84831fd4120409b835e026a0acc1af02b106160d8818487a70e4c38543cf84ce0f3a1c7c561071d0f262ef88de85a306bc16843af89222baa1d5c6510fed02be4ac80ae87531fcc30941538946054a1d3c6e7172d0e362238a2085f7002c17d438b891e16fa027c553009d0e263418ade86f3193c2be4369881a2b0a1a2c6ed06890d7618a862886b317bc29b435384c20f22197c6470fa10cb63428352803f06dc00f43278b86222a04bc64d012d01c61cc8070862f0e74579430786f22ba2181c64d13fd0b761d289b28543156431b4289896a0f5a12bc64b064d095619083d2848b174c24c42378aca2f8a10cc65307d907de2eb8834838b1ba45d741a986f6056e2e787c882ab0dac16541538c4e18b425283ed07d6193c28241318b5a186c2d541298dde0bc414541098a9e1d7a05ec5c90f8d025e11481cc812b12a4058882d00c101c63c680538be61fa2027c30f0ebd012e31181b3036a0efc04a828900e2014c02587e90fd61a0412b404b836606d4144807100a6025c05e81390266025409481090ae21824302804b036e25f418781b9129e1fcc34481a9046e1a043c083590c7e270c35888f300c6013c21d88bd18360cb409841298ee208da084c1b3036a0a2403880530096025c05e8133036e04e44be85530372253c3f980950d12188c0d483bf0252) (q (ReplayFast.packedGroup 6 0x2e9a30bc0a105221d14005835f0c2e3b847788e710e922e9a30bc6571cde195c4b1870b1186214448790af03821c1c1f186911ddd036e2b98ab2814319040508ee91daa002c3ab40a181423b3c7688e8705221caa050c6d70142002c32b80db0d163bba06dc65701b6468c304cea5093300f473e40db8cb60bbc13f861701b600f42d08e8081431b5c148800b000a02847728e6d0cd636e2050c0a11dda12641eec7a10c11028605087a10e0e243c45090cf07c2258c1ff8da881433aac6e0821107fe02841ee468b8cae3adc7738e6f0a320d82335c96307fe25b2332c7a10ef918de0e0869711ce21322d6ced91da21e843838e9d122208448d9457da18e12ea1e0c65f1dad036e31d863908561e6c2268ba2812b1abc04a864109a218ec06d83c109961334069855b0bde002c002801f0a7644041dd83cb05ca09240ef45398cae39f21e0c6c709a2036c48083c10c6e134c73d803f1db50f0626880d3090e002c00285ad07821d6c26982990a720b342be8aa08a7339ac33285391dd60b6428f8b088ccb1e343b38769220116b6243863b0e2616b231bcee1007e39fa2bec57d093208442698ea68b5b18dc32d84d31df915f677284d31de1121e76a84d31d9d0f0675984d31d71076e1988adc81b71dd41e0813907b215f4268863b099613340ed80db065a196c20dced509b23932196cefd09b239620f9c45d05ad036e09c84d10c76132c17d868b09a218ec09c84cb0a5e149c3948171099a17bc2be8175091a07cc0028bdb090e047c2d683ff08360cb424280db0e7e1fa41d181df0cca19ac3608adb162e1b3458a40db8c761d343308667132e28c458d8b05162e2c5406d86c91cdd1b0633581d9132e2c6456d8b1704a21b0220dc50d059a09e443788750cae229c45083f907be106c76f41f388de195c3cc41db8c7611b4005828b05c21c4c0ed82a10c4a18b42ab81f28e33050c38c47b380c212bc02d47a9872603ca29bc4430a6d1e6677b84d91ca91dd609c84d10c7613342c1859d099617bc1eb857d0c6e18e42938175088610a4254805d0d1f1a3c02f468b9d72136472446378c6e196c34544879b4e13646de43c19d221364723413987ae121a096c12d027226ec0998a34827304e41e0412d93c22c3c0968a2e8e330dbc0b946c5866209ea336c42d15a21b12314c27901be030a2d8c61b0c3a142a241c6270c5a142a23bc5f503410f4e18a81208207132c08184ce83e711741e983c503e619f45da827300c6050c0b943d3872603cc1e9833f0fa10bee00282fa865b18ec0d382dd07421d3433481de83b718ec00587130cda1ed20c4c1b7036a033a0b8c7191cae0a5c75c41038b8a142a04ac6410f5a1abc0818773012a00140b887a9105a0a640c4882f174e228c42981c10422185a0c4c095105a0a643d48617031208448db417188ee040c357877307b200140058171012a18ec19681db0b622ab424188a3113e214c47681c1037e1c1410581e10eaa077c3a7874d0a56149c2dac62902ea12cc255805e8907025400281db0b6216d41ec8aad001618ec1f083fb10961c143aa874f0e9a149c31481df03e607d400f816f01e61f8424185ac8c5307641d1867d04cf099c12445b1853220320edc005059a076c2d887f68b6b0f6475785b51d6a3a645d9821107b916c614c8eb100823a62196c773000a002c0b880950c7618e4196880d05322ae40c488a3113e214c47681bf0e0a07843aa81df0e9e1d341d1852b0a4e05d456884430b36200c21444838cae0ffc6dd432d800a0254166880d0532204c0c4c29907c60f84217832d0b5a062424140958c761c4c3d48617012a010441740958c721dd430b8211012a10bc1f1889d11ce1a5c3d085b10b3618a230bce9d0cb63aa22d8cf010cb63b6223bc7ad0c8211dc35781030ee60f6400580050f661c642d887990f5220b442587070e0a185c3988ee31b7e39cc5d3810112bd20d641080c28c2f09e454188750d22185a2d8c3d90f661c64002863b106a203442587050eaa1d3c2d882fb085e11744b884ab095a24ba425c90f122222844298877038209ec1038e9f174e3a8a2d8c005001618ec3a785b10a4e047a2d8c00500160f6431d874f0e9a149c17d82dd0a162c744cc8a33160e036c2d8483587b21ecc38c8005059a076c3fbc7f70e0a1d544068279150621d410588a107c60f8421783fb00be20ec33e47b3800a002c31d846d05160b8438987b50726076c3ba884b0f66246c19f858501e605cc41a484b85be117431684ab095a2dea3d9c3930f660f141a88143106b0184135805c905f3b3432d8ee2905b3abc32d8eba902b06fc439884e90272bbc451480d9d5e200632b8eb68fef243c48888a110ee1fda3fdc5c90f851fde1f182790b691f660a385a88fa316a430e85ef188d1ed64db84cd0aaa142c30d853a8f670f4c0c980f306da018c05986270c3e16a223bc4770f5b3b543adc6571ded11de35781030ee60f6431c84770d12113c44882770b76160c04a87190eb6001416b8173078a08ac5e3475b8c5a12a4253850b164e1d6c4b247a78456088c0794095865a18e42dd863b08da0a2c04a82e706a111de3b980050f5a11dc3d38ed11d6a3bd47518db906660ffc42590b68f5b18ec31c846d05161c4c17387990f521eb423b8351134a16742dd84a322fa26da3d8c6570cb6) (ReplayFast.packedGroup 6 0xd8c28680df01c21d4412a89a7133e1a4c4c44363898a0a442bb8335144e1e7c4f5813d0cb20a6c4e383631f5e15c47f44363898a0a442bb8335144e1e7c4f5803d06c6254c2b8c1f1142d0d8e32c8fc2827b15c41b1813d03c90d8e1b185708a2b19647f143638cb20d8a289c03d1f710d8e7f1813d8a2a144c2bb8335135e131451388c7118623343f88363106242bc43b827d01c200c409e85c307c60f8424b88f08ae327dc50c857103e2285c83945718ae218f425d88c7125241cc2bb833500a21dfc3a08a208ae312ec4668877097228bc7d890310ae2425a517c03d098a3e7414c902c9443002401b8ee109ba3a2250cc95303e2079450bc4c5142b0a440e7495381b212dc50b863d0d06254c35883fb12ed1ac63b181830cf609c4370861f0c5a14d435849538d0628544a98fad0aee00f45138f9f0f423e8a50ac683142a42341b09082942f12e450b803d1f35285e50a803d2049285601e84dd204127de01e8a0c93d71b8c51b492b8cb64032482c51712ed23fe32d902e8d7f1e7c10586be91771a14495482d8d0a20b245ac6571fcd21fe32b902a8fc3146416c8135027604dc3f08b9e826b146409a84be90f319547f048698cb24212433c2910fa1215e2aa874e8f47073c0e881ed130d1bfe01a8e228c5319644f5448b89aa0a6c55d86291656145443a886d103e228447280c501860f8438285c1092e0b4221dc90510e90ff633d82710dc10c9e2b482768547195c7ff425f8cb242220f2c03700123b620bfc3350aee146425f88cd10ee09ec01888c7125220c402882d3059e27dc47f877d06c60794151887910fe24ec2198327027a05fc32b90f883cb195c0f242438d0612e210dc6571f8107962bb8519097e231c49483350efa1e8c33288cd10ee09ec1b188ff0fde23144938af700a20b4c1678aa90dfe234c01f80370e8a0ff4018843b116a22f445d886910ae0874433848b1206090c0f2809904361b5412f4a0f8cae3fea506d01f0cb23ee2505c659203d281637187630e3d27fe32c8f5493f327e484249fd865227d24fcc6591fbd27de16c8ab693eb2d3c4f78fe093e7195483e49f18caa414a4f7c6590cba421a4f6c6830dc127ae84284b9210d279e7ab86551ea927968118655203d278e83686591fad278676b86571df1277e2bb907293b708a423949d784de02ca4eac5f90fc9274632e9036939f19647d949cd85b2146c5c349cb805e3832486c6851219039608080e4939300cc6fb44dd89a613724e3c29709aa13124e2c65921351bfe2bb86fe938715d47f649c1853613124dfc659212126f62fc87e892af255c4ddc6590cba42524abc9571fcd26e64d989b58cb2197481f49b39f8219547e249ad9f76268632c902a9337197432c90989333196478c49978cb240d2401c8030e95262e3b181830cf609c45c549858b9a174416b47418ec60b343a0457d8a3615f45cf4981808200ec749462989aa18a24bfc6e312dd25f62b4897b885e109a4b7c7630e4925b60b682d692d7197481749658dc61d8c3a54629853618a20d4c76303a21c940d4872092c714dc0ba858b084d257e342910492b3073c40382c492af19547f54955873e0be24a9c331066a3e924a8c68521b5253e320901c92730dac16249378c3e117222dc45508b5222e320888a926b19043218ef092671904321907e925f168413b4095812a37f2496c3bd045d24ae2d0842a9243196471c491d8cb2415a489c65920a118a655883e31146208443b8628920b2284867805587c6015425e48fba22a1e4247bc335204923ce321908490071d3c1cf880291df135c25e48df872e068a469c519122522de30e81a6913b1f8413e489b8c82226a103c20704f5226e3218ff89117190c81c488189a6258a43dc215233521ce40d886c90d742ec13d486189ae258a42fcfbf042a385242acad108cd212e26a870e8d8b0a6c362482f8cbe3d6a416c5a10859207632f8f9690270a5c0df480d852e16aa3fbc29716710d961b281608fc32d2c43741fd83fa0ad40e447d18f422eea07fc0ff01c91ed632f86571fa50d8626983608dff134c37f4135918a432449380e7826a039a3d9c4d5052e25c23cccfab0cb23e523abc29d09ae1d5a3c6c29b01851dd632d8ec88ee721dc495475781862074630474987fe1f4a3a2c3ff09a61c2a395c3ff09aa1c2e3a483e08daf0bbc3a746cd89a6135479846c7885a10a42b4842f0e691b062aa85028d23186c31285348d17016c02f85d502e5184e079916d0c6214d222dc45b02e9106e0b280d087bb189c2e682d6865b016c591806081430dcc1174095812a1abc32080a10c760f7426884cb065a002c00285b501a2059420d846e8b6b0c6c2da441b8cae106c34545b58ab6440220dc0a10c760f7426884cd0b3a1822196c0a10c760f7426884cb099a106c2da865b065916d604385ef0c76149c17791a906d60b2c1e583cd03ea0c7411781df0e9a0bec2da43dd8c820a441ee86910c251ad61b591a88d230f7432b868b9d4a010476f45ad86ea0dcc3d9868a85270a4c54243dd81420a4431c877307ba3b54624862f0b590f7632b8ef70142195c3b982910c722ae43178ea51df63bbc10883dc8d170f141ba83730166016a30bc5550a15121e21584290be2169a050c0a1090e195c35a40a18c82028414886170c273a1c7668ed10c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297e2f989b694bb26dc4fb85550bee14ea452c3ff114916163e287cb0b0a173c4fb4a5b8a76040a52cc7c511ea28bc3e441238fd6048c2fc89b694af0c6c4cf4a538ab6158426549fd8ac227f2389c6ef0e25294632391dc949715542e7817493bf17a43f7825d0d9244ea34ac5031732141219fc33f0d2915e62bc8f7f13be41a22bcca4b20f615e47c04a4b8aea15cc7c545b3883216cc44a88db0b01292636486d9150e1f721d5c0010755291e1c982fe9487194c0e64a418006069a51fc6410cf50eae25a83aa947b07e40e64a3b84d22fb251cc26b039928de2e88504946b09fc4fb80cd029928ce1ba817694630dd44414a2f89d207723d4c3110f5128860f88ad89383135c4e04a1985c60a9c1454a178dd20a32502c645081219e24fec0cb024127e630b89f69387270c7fa8f630af23f924e1c9c30aee15cc7b049c393863da24fbc6f50999254e346895293df171c20e85a893d70a94171899e83970ac432881ca8c6718cc29782f10252000c57a80fc938f1bbc1778752934f051c1ce828e933f1bd414549898ba205ca1d5c27301610e8e37482b105160eac14642678dce132c327882883bb1b9c26641d98ec61b8c00481dd03b21d340c083a304cd25f60f8917686a707c4232835303bd25be02e84a900e60b5a4aac10101851f1e35d86b706f6173c3e349538aaa19b2479c5c50aaa17bc0ba482990520fba463cb0b0e4922a67e086571f7122761cb834c90db0d34418c397029108e611c8445045a10b2414c3f104721332412c4d312ed1fc606680608fc30fbc1f6855510511dfe22483ec8223190c088474184022772385c33321a11b1e191817e8917134c02a4325857e2b62120c65f14160c9434186850c72090416a805101b2197432c86c709a6122c7c2908920fa3cbc19987a104fa21b401988e51c721c1c148870a8d8f196450583250d061a1431e863904820b540e980391da642244fa908500020ccc0d48de904fa0a4415f88750d8e3cba385c165039e24040678561003d1b1e26a86b18202207c06143259416090416a805103a60c94269865d0cb227d42458f2f1f0a191c4b386c721120ca41998ed304fa01cc43a8033114238e41f1816521cd1aae03e814e8d432b442ea84668c53059419643258cba18a2120c1d30cbe0c920d8c1b1048108d631d8234879f12c41e7462f8d0a18ba057c647015d170e32189ea8ae3197c4f7453d8c86281228ac6ed0e250e36341838c8a1306dc0da80d118cd137618c8202864b0c943cc44bf82ca1aac480443b805e3a9a192c2d5064a10ec34286830cb2422483e901f0666084429e827c88770b540f188150532196484288f313f90c961928dcf06c7000474a836180723ee2192c325000219646f443298072407a192c6a10072282a169c165028d0b3e18d82c283cb1964752417f8b42241a09dc6e50d0230ea09bc26906f608ca09ac467084d039e2588bb4812b44040694051812a01443f080e7007a00dc0048ea8812b00fc0738095007a00dc0048e9e812b039c02880950c8e00140f88967026e04d43b184b903020cbc34184b1176a073209bc4d30e8a00f450b8de2826b06ec09d872b007a05fc822409581ce014428c81370c86190409a80950e8a00f46ee83611b9502560188009012904ee01e8de0826f039c02880d9096e0f644b38135026e1b8c25c86830d620fec38584d1140a25bc1bb87c90c4a189c20a4137826e04ec3a2803d1b9504ee01e8fa2826f04ec3a284dd026d04ee00481e4826f197c28c8881119a04dc01e8fa4826f00f414c8d2d1a6204da09ac00501cf039c028865f0fc200f47e240e780a200fc09a80e7007a3eea073c051026a0ca437186430a320f6401e813b1b9a0ffc3958f070e1613444b78291057e3e4c07388a9119a228c1fc84bf07be11a44be40e78ec61b8c321882510a621dc0df80e703c20b340c0867b0e9e12c42ab84148277014401e8135006e0d8a09bc82510a621dc0df81c101ce09ec12982cf05a60c940f341358a320b5409a813b026e2272194c0510a320ca428488810e8a00f446288cd08763732284c65f141d0ca619480508877249c43b82d501cd0ca61948519110200f446288cd006e249c43b80e705aa0d8e0008e9281cf039c13e43298002079601e80371d4d025601b809480a300dc028803d03b7002474e413d8d0a2da2028c9f5007e014409e89e3001200dc766413d8d0a2da44b3864706c61a1409e89f880ab23344518054827b134c28987990876142206fc20122ed01460289089027a014602881db0c860ca406f84d32109076e02886430c8e076c00481e509ba00dc74341db8cb23e5426e8fde80a30144844805103b60ca601b80091da5076e19a857701be134426985152109037e19a89af119a21dc13e82d51fb9014606f84d109aa134c02890731e6a4234371832912de1a0c14882bf204a420c0ed8fac80a3014406f45158dc625bc50282910f3e09ec3b9877c80a301441b1c009006e00f474e41e5806e3b52028c65909a2036413a80510a1a0794371876312de1d3c3a5831112a907962698fde80a30cd42bb84d3097e014446388cd05aa24a443b877d04f61e7c14889eb1fbd037e06f813d83ca145206fc13d016e036425b83d90aee0cd44d784c5144e231c46682910f3e24a443b877f04fa1f3416689eb0a0e) (ReplayFast.packedGroup 6 0x4cc50f8a970bea0692012c357108243d40b08043011a15bc1bd8377017e134405d80b707860f140128125004e2a342a481ab0c321fd41d58a9883570dec1bb848d092e12745478a990113174c3548b6708cd009631685670aca156c05a8a9b151a2a5401287f314e20ebc1868a91111a09941268a7c80cf2a2c1c1812b03560f0c1ab83c5031e064406c80650242047412a83d50c5a14fc2b28a9b152a2a343f980e11512019c4ae8025016229c4021830d02c220dc219883d22960edc1d7875f049a2a44394872d14fa230454f40678fe62a2c1c1812b03560d5c033849f14fa225487a81610112225c186889914e129ce24b889521ea0584021804d131f02c44ae40bb931e263405d8a92931f02fc05c898e900b06ac24a80690bd62012533c63916a929861908567220129761cb81a6804300848814a5581d20b72525c5cd095605d20d9c4af036520a62b383210edd1cde39b87da835f06bc2a988e88e7f1cfc2fc87ea89431284414410d81ba0432514c6ed0a56133a511c36b072a03ca50ec51d0c960e2410486b2941313840ba4a07a1ae188c56349e988920a12133c4ed04cd26ae7fd82991f99145e79f8f450a2e3d024cec66d07dd261e5ac81c08b1316242154963841e38724a9c5dd091e16ca479c8f300ee01e450e48f3944601d454048ab84a22822414c25d01391f861e283cb05891f6618d811c8faf13bc1d147a98b3e468c51a891a8f4f18cc29781b5028a26da3d1c14906de0d323aec0410066386239ec5f50bf626da37ec40907d908fe32283ed08a608fa378c0cf01a20a442688b8687471bc4265404b80960e8a378c04b10511b4602587e08cdb012c55246358096292a317c04b12a518ae025866c84cf012c1334623809623ca309c04b0f5108e602582388af7012c530457580961e8a22dc04b08b514de0258962883b012c31743d1809614da1e6c04b0f4d0f1e0258ae2877f012c4c343ad809626721a5c04b0fad085e0258216850b012c45540238096008a11fc04b050908b6025823e841b012c1164209809608320dcc04b233105d6025817481e7012c07941b585e246220d9c05715cd0626521864704321ab433c417d8d024492025ca6702fa06cc02586d10b3627dc331818907ce257a0bec17d155206240dc81b50696062c104434b8c4618ac2d2834b007a34521a5c6230c6a12041d68ab30aea00dc39e83cd078e0f441df8c550c26107462485191741012e1e383bf0dfa0d4402541b7888e1a0c35b41b3878e0efc1a587d8831306cc0da8a5d036e29cc0c48aa304130824557434f8de244720dbc34f036e15ec45d8ab88af70d3c6a48a55006a307a1a7c34f036e1b4445d857b006632b22bdc031069f06dc3688aad140e22ec55e41b7869e06dc52a8c1a869f010c51481b713d20d3c0d981b515761d740a485691a5e3464559873d0c460f341e383d1077e1fa4690857b1a5226ac30989c6957708240218aae9573295460f8031196506de0198039140e1bf40db434f94ce0efc1e3834f0fb12ade26c8b0c8d471a8c25e4ab38e7a327439e865719212ab65568a549563005c1f04aad83122a8a555c7a10c6d1d762ce875c94ff166c223866294cf06cc0da8a5d8dfa0522522c4d512ed1cf6005873d1489289626080fc8f1f1fa43a5475d836606d40a4473d801629fa359c44710111a8e2b481488c63168c0a4450983e2077a235c6f108bf1a04616441d88d611c46244281852213444b842098012082455f8cee8413197c5554189831218ac31a83d908be0f1c1e882330d461acc0d981b5077e082420e804b02920d444af834a84131bf421641898312000428441898f1e0a041ec8229155a1cf4105842f0c6206cc0da83c70c560efc10481890dfa10b402581b70de225d41a589f7136e142c32882b10516449407d8a5c836f012c318862303660f1c31a83bf14cd0626217820b0f1e08a41ec8aad0e7a0a0410481b5036e1d740c480d11566071c42dc4c30c7d082610485098a121bf43188623036618d4127803d007230fa284c6310c4606cc31a8c410dfa00dc1278cac84130f6455686310c4606cc31a862b07a20efc1238007144a012c1278ab306461d742818aa910b62ac4104823d19de14245f5872b190d2ac66b28bfb18f61cac64e485b879a0f1c1e883bf1a222fbc645872b18d50826104885b114200f45f487fd19692aa668c803d19810a06004828107a20efc12442818f1e0f641148aad0e7a191c14049e986461f6637e804a8e7b18c431181b3078e18d41df84210d0a2aa2140c63507b218c43c78005082a0f341df81f1065e18fc0e781df00161cf414082fc8f1f1e3c21783c707a208bc22786b30d5a27a23c7c3d90c6a18ac20b845d08be1a8c359863f082e2ac431181b3036a0f1c31583bf15661e3c378834d0fb11e3e31181b3036a18ac2d285a30f1e051a559c6310c4606cc1e38635077e012c127834a956318c431181b3078e18d431583bf0de61bd42d18aa98096299e127835093d3082c68a89e90002299a4f4ccd517ea0f643188635082a35741ff89e903c219e2553c11509ee0342552c4f509f605d2442c8850ebd2a861cc8350950f17342824a7983da0a9453bca77039d29863238a6094ef18ec1454a659036255251cc64703f628e2531ca53024129868bb87d703a11ad617786b50a29)) (q (ReplayFast.packedGroup 6 0x1140b0410b951627640ba82370bb220cc49d856f11b2024c05f8a1f070601a40c78a91041a06e42f88a95153e2a5c3bc87db0a3615fa05fc5d90bea18042ff8a97153e2a441c28264812720cc46c856f127620f454589d9046e17640d6812d152a069450f85f50c0217fc54b8a9f15221fbc1c287790fb612542bf85110c3100461bb837b004e2574015837d13b20dc454583570772187429f85630aae15941d58a9b152a2634187809300ca00441b3810f008601344158a8f1362128454c86a9081a119a049c09102be20dc0c3810b0b7203640d38a1e8123049c05f401186ee0dec2b2898d0ac62a6c18787f30aae2a541be89d9075614fc30e81ad06e22a2c1ab83b900ca0044026809101262a3c0b1815f0ffe049c0958a97143e068c06c83a90bc617945488a9f0f0a27ba0b1c837086643d40c383b7112a16e41c085e30137287c53e8081152100462b2898d002229c41d58163107226c433f86711531009e1be837b06ee27640d6837115160d5c1e283b9004e26340f4861d0a7e158c2ab83ab15362a543f9830f0136003c05a80b30086058c41b8433030e16e450f807514fa0e0445583b7153209343388a7081370c3c3f981ef06ce049c0958043017e287c05a8075034600a453e80d914e20e04126809a846f04ac0998a1f0bea2a5a0f4c3c503d202d4000881883d3007401581750bb20ddc1bd8027131a0df44ec837115160f0c1ab83c5077202cc003800900de01848aa8a1f14de2a240958383017607a2096c5d9151617ec2f78a1f025a06961c18190804f0f0c1e280272206001c059402b86fa0dec1bb89d906e22a2c1e18357078a0ee430d86250ba61ef42e785c9151e2a5c0998089106e20e40c389b1005606940138236834b2764549898d034a018405a41a5801e00a43d28a708057276454781a515162a5c031895d009a126c01580d71c121de4186c7e9153d00ae015823781aa0492015c00f0056027c12c8a70834b02dc05d8125046e003c0138a7112ba013424d8259013d02260b0815f009a02dc05d895d004e0492012c10d06f60ddc070808915220dc4545838306fa276409581ad06ae210442390f5128a05840af830d034a2a341d581750ba6173c5478a93009a00944ae43ab8aba159405d41a5821a0dec1bb837d13b2023407087f3035a0f142a78619092e12740ae8a8e821b0dec1bb80e101122a441b88a8b07060df44ec812b078a16bc30685bd0b6e2a4c54b85f10c4605d454a85610aba263454680dd061e063c4218187021a003c009895d00e602ca070c37b06e20ddc545838306fa276409583b90c3e03842e085b7151e2a5c25784ad0946257454c8a9100d2064442288b113a61b2454f812f8f0a1fa2070c48d06f60dc41bb8a8b06fa276409587f3035a0f0c1ab80e1025e21042b790f51126057c2a785450aa602dc5468a95131a12ac1ea81a5151d04be246862715160e0c09587f3035a064409790f5112a153c2a28a8d152a08342598a9100d22572097ca8b070604ac0c88357005e0582070ca8b02561fcc0d683571526152c44a861921ea02340af80b700ce02ea044c37b06e20ddc545838306fa276409587f3035a0d5c1e28089152a0384097883321ea24ec2b788d903220194034895d0166003c1d58a930a961ccc44a898d0922009c54643ab86f60dc41bb8a8b07060df44ec812b0c4618d454b85f9153e09963bc87dd08e21602070c37706f6022454a837d13b216f40708555152504be1bb837b01122a541b88a8b07060df44ec812b0fe606b41e1835702be02dc0978a930176152c1ea806701b20094402895c825f0ddc1bd8089152a0dc4545838306fa276409587f307860d5c2e786230aaa18d454b85f9153e04bc2a9898d07aa03642968264825f0dec1b8837715161de41c1837d13b204ac0d68357078a04bc4a987dd151e1b240aeca99011f1aa4370408986f60dc41bb8a8b07060df44ec812b0fe606b41e18357078a15140ae88410ade023487a83ab02c20ebc4498043151a1254249848f12ba2a6454780b501121aa42e9808e87570f141ab83c306ee0dec1be89d906e22a2c095838302ba210c46b8545077216f42db8a93152e038430e85610aba263454680dd07e61494394872d153e1e143f340e186f60ddc1be89d90b6e2a5c2d780e102e905762a287f3035a06440c7806500d2036406e895d131a02c40598043001e009c546849107e61014456872721ea238c0ae85bd016e2ee4549412f835a24fc4a290f5108e23a40b08191092a010c032898e81c30dec1b8837715160e0c1be89d902560d5c1e285ef0be62a5454f85450e5a04bc3ef893f128a43d44238191031e019403480d901c203744ae8a89131a02c41e98043016e0572097c37b06e20ddc545837d13b204ac3f981ad06ae0f143648a990dc21aa454785c1091e224c44a82d10ade43d44c6812f00cd0c362ec85fd0be217dc54f8a97152a1de439687da84cb063c42090f50ade1fcc0d68a1b02c202dc28182651126153c2a98a8d131a0f940928a8f004e01344ae42658922123c54683e5151d0956388876e834b03641bd837106ee2a2c1c1818f108243d4046856f0c5a1234313837d13b206b41ab85c11436058405b804d12ba12d425984a915322a3454887f5075e224c54a854f0aa22a6c4c68711105214bc28240bf8256) (q (ReplayFast.packedGroup 6 0x14fc0d685590ace2a5405d85e511d2186447881b1120620f4021895d0daa0ecc0af80b10d9204ac479402b86f60ddc0088a8d004e2a6424e8025008a0df44ec81ad06e22a2c1ab83b900562a6c0358a9f070a01dc0ba853f0eda15642b3855f0f862a5405d87710bca23a430c8945107a1f740af86c90d9604ac04d809080ef0094022837b06ee0044546837d13b20dc45458357078a174c2e785c9151e2a4c54b8549011901ae1dc87e90fd61ef43b3817480570dec1bb8011151a009c54c849d004a01141be89d9035a0dc454583570772153c0358a9f00561fa43f58a970f7a1e043c18729026605d45a1807708ce010c0b0883721ea452c44a804f0bb626342ad8a9480ef2a2c54b813307721fa43b8854f035a2a3c4a98a910cc61202035c37b06ee0044546854f004a01141be89d906e22a2c1ab83c500d605d42e985c9151e023454b406b86f60ddc0358a9306e22a2c1c28011151a153c0138a99093a0094022837d13b206b41ab83c5077218940498a950ab6263405d809d0bd217b45488a1f00ee2a243978159009e0974128891712ba29f487a80790122057a04ec30f035a238416d88f1030e0974021810f12ba003c05a40938bca1cb44748945123e1f6c3ac87710df21f0a035c37b06ee004454680271532127401285cf0c6a05d454a85610bca1cb4168898c805717243c287e703061f0a013c02506f60ddc013802b153d01a607683d480570f141dc87e90f761b82013c37b06ee0f14013808f151d009e012806b02ea01a41bd8377004e2a6c0088a8d06fa27641ab842f005617b42f485e5143e2a4454a86350ab62a4c4c680bb01ae0f6c03b8a890e5e3c9432283e880ef1fb418b8077024e25740098732805702741be837b06ee27640d68025008a004454680271536153c24b8893127610bc035817506e22a2c1c283c50dc21a9404990f90e5a00aa049c37b06ee1dc41be89d9035a00940228011151a153c24b88e1115e10bc3e782d10126263454a856115260f6c1fb8400813b0df41bd837713b206b4012804500222a340138a9b0a9e125c449893b085e01ac0ba837115160e141e287db0e5a2a5437086350ab61eec3528a930176035c1f483db1e4d023624b81ad02661de44a985df14e62a4430c8065107a02340d28161143e013403b895c80d70f143e086e080d30dec1bb8011151a009c54d854f004a0df44ec81ad06e22a2c394806b02ea174c2e785c900d101ae312872906f60dc41bb8a8b070a004454680271536153c012804506fa27640d683c50dc21a243dd86a90d4a1a64547863f092e1bb40358093152a179444988e305a224ec45c898d0fb615843bc8a93152e0f6c2d18417086d024e1bd837700222a345478497004a0df44ec86350ab62a4c1f4898d0176035c1ed82d10faa3c9a035c37b06ee00445468a8f092e0dc45458385004a01141be89d9035a460c2f2802b952a18d42ad8a9307d202ec06b83db1e45009e1e28661004e18fc34c86e0804f0dec1bb8025004e2a7c3378a71008a0044546837d13b206b41b88a8b0e1200ac39487670e7605d454a85d30b9e17242a18069951e2a4c54b8497079100ae1bd837106ee2a2c1c2837d13b206b41e18357168a1dbc4148a950a7e157c4c680bb0bca2a4c00b830b030a01ac087895d0086061c14481ab11c1009e33083b90056009a022c37706f60ee43fa87ef0fe62a6454f8a9b004e1984015c7670fce1e043c1863e804f0ee40ba87bd0fd100961bd837700222a341be89d906e22a2c1ab83c50c36187411b8025151e00ac01387f50fde2a6454f8601037217cc5488a970296106465e89ed084900ae30e861b06f60ddc1e185490a9e150c2a88a9315362a544c6871104aa14c4295910110161402013c497046e17640d68a730c32019404681a5143e17d430085ff152e2a7c54887790b6500961bb837b06e22a2c1be89d9046e17640088a8d035a0d5c1e2802512ba009c50f83830056251c02280690c3212740ae406986ee0dec1b88a8b06fa276411b861d0c362a343f78a9f037217cc2fc8a9102962a541f98cb6808b18742ec837b06e20ddc54583c30a92153c2a18a9315362a5412a85ef0bf21ca454b8a9f0ef21f6a015c357078a20f40468161034a010c03280b0804f08dc0d685f50c0217fc2fd8a97153e2a4454a87790fde0e141d78889107a0cec0198160804b0ddc1bd837115160df44ec82370bb2004454681ad07860d5c24f8027004a26342a8802b143e18042ff85fb153e2a4454a87ef07e623844578404805718742ec861b070600ac0348a91037217dc54f8a950fde0374631402b832221142b789b111260ed404e402586ae0df41bd837713b20dc4545823700222a34015815f016e0f0c013849f0bb206b40498a1f00ce0114422802513622a6c250809d153209643378a70812718742ec85f50c0217ec1ae8a97153e2a5454487790fde0e142a189310e6d011624f861d0bb2186c0d6806900ce2a442b781b90bee2a7c54a87ef0a86224a015c49f1516276411b861d0bb2186c0d68833107a024c49d88d9017e287c0348a91037217dc54f8a950fde150c30c40279516276411b861d0bb2003c009898d2202049406c80b702be20cc049893b0ade236405f8a1f0706063a008c35706ee0dec1b88a8b06fa2764015802712ba00440ba82370216) (ReplayFast.packedGroup 6 0x2a442588a8d0c5a1234313837115160f0c1ab83b900ea01ac45e807711660f64201838b07e62a5c54a84c10d2901de1dc835706ee0dec1b88a8b06fa2764008848d00562a6425a895d095a2a3c02685c1078618b42588a8d00ea01ac2538a910c4e06b424185030e222a6c3f98619075e177454a84c1152d01ae41e821d02c20264022c065012100ae008862d091a0df41bd837713b206b41b88a8b07861fd40158a970b6e011425784ab094625745468a910bba01ac54a83af0a860fcc41e88e10ffe22bc05b840500eb003c0098125131901ae1bd837700562a5c008804509462a442ee84ab151a12bc4ae837115160df44ec81330b6e1fd4316861f091a189c0d683b900ea1ffc05b80771536153c4748893120623644e986c9153e1fa43b887b900d615fa03bc37b06e20ddc545837d13b200ac54b80750ffe02dc008804509462a442ee84af12ba16dc3fa862d091a189c0d683c306ae0ee438882550e7e1414394873b153e14bc1c286c914c6277c8c18107131901d61bd837700562a5c008804509462a442ee84ab151a0df44ec85b70fea18b424681ad06e22a2c1e183b9106643d449d88950a9e2a6c12a873f0e52055c54f404586f60dc41bb8a8b06fa27640158a97026616dc008848d06ae0ee454780450bb617742f08a951522287c25484a512ba2a34026825d02c2217441c80651362209c04f8013131901161bd8377151e0dc4545837d13b200ac54b81330b6e1fd4008862d091a06b41e1835700ea2a6c0708a1f00ee01144ae804d00f205848a78a94808b0ee41bb837b06e22a2c1be89d90022187c3fa802b152e011454f8133035a12cc2548a8d1522153c4a987710fd101e63fa81ad009a058442e90f500ca22545668553131901de2db81ad016e1ffc87a88950a9e154c5468b9b131901d61bd8377151e011454f837115160df44ec802b152e16dc3fa80110c5a123431381ad07860ee438882550e7e1ce454a8075016e1ffc87a88950a862a3420484cf0a0101d63168627099e1412022c37b06e20ddc545837d13b200ac54b81330b6e0044316862707860e143bc85df008a2a6c38882550e521f6c49f90f511b61ffc2bf80b700d712dc28240458bbe0dec1b8837715161de41c2837d13b216dc3fa8011091a06b41e183570772038450f8045016e01ac4a288e9035e15144c68069152901ae3ed87dd0e5a1cbc36486cb152a2a245488a7d01021fb2022c5df0ef20e1409985b7091a06b43ff8077106643d43ed8887112a1ca439783390aa62a2413a898d01d60bf2015c7f5002218b4313837d06f60ddc4ec8371151600ac54d80450ee21eec3dc8785153e0e1403a8a8f0b8201ac54a84c10a02141405b80790bd22a44252864507d901e61bd837106ee2a2c1c2801106fa27641ab80e1143e01dc3ed87290e5e0d6407c8a8880ef170424681ad127e251487a88e90f22153c4ae84b3151901d624684af09462574548825d0bd22922022c37b06ee00ac54d80110c3e123431383b9008a12bc25584a312ba2a34548825d0a9e01d43e1868908821b6c2d188f9096e130446a8a9507e6178c29087290e5a1f9c54f407586f6004402284af0c3e189c1be87bf00ea168c276805b08c101d602284210e1901161bd837700562a6c008862d0c3e189c1be89d907860ee454785c1008a01d426085a30fd22a7c03b86070a9e154c0708a8d131a2e6c50f407789820044316861f0a660dec1b8837715160e141be89d9151e17043fa8011091a06b4394870d08462a442f4918480eb1efc1bd83771536004430f83b9152a0c34035c5450fea0044246862706fa0dec1bb89d9035a0dc45458385012501161be837b06ee276454785c100562a6c3fa86d30022187c2468627035a0dc454583c507721f0c02287e7153e0e1432086bb0d06168c2608a950a8a1cb42f280e12306287c36486cb152229f40408248808b1b4c316861f0c4e01143e3863b0c961404260878e808b187c313863d0d061fa42d184c10e9500ae3fa86d3002218b430f848d0c4e0ddc1bd837d13b20dc454583c306ae0f141dc871104aa1ca401587c30c82011435d863d0d061fa42d185a9153e13040938385152a1d4c2f2806b21f21b243658a9114fa129412381d70cf101ae54785c1035a24fc4a290f511d2057c2a380b7071e2632022c61f0c4e110434f885b0b4500ae1e180110c5a09543948711091a189c1be837b06ee27640d6837115161dc43c287890f0e449454f8b430cce0e142808a8d096e130454a85430bca1f6c4a0894511ae23a429085c107e62a3c013c4a3152100461bb837b06fa27641b88a8b07860f1400885af0c0a183c2de85c10b6e2a4c5478a97004e2a7c1c2802b1536157c388817504aa17c43948a91011e2a6436490f9128622c436a86d90d12096c3fd8a710f1219a4892402b86f60dc41bb8a8b004e2a7c1c2837d13b200442db8a970b7a2a4c3118a950b822a3c30886050b5e0d5c1e283b9021a1cb450f85f502ea15844c68045153200ac3b88915009d011654a872d15160e140ac825d04a2257453e8075049100ae35487fb0e1a0f1c4f6845c804f0dec1bb837d13b200442db8a97077217cc0974025825e2a5a008c37b06ee0044546802715321274012804506fa27641b88a8b06ae0f141dc802b0d121eec32087c10fd205d454f86750abe)))) (q (q (ReplayFast.packedGroup 6 0x10fc0ba41838ec618e40c1867b04e2080a16dc58f0c3e186c4d284270d06119a09ac58f0c3e186c03589b70d0617dc09a42d1871a0f1c23e851c85431d3c3a6839913790a2632287d6819f0594067426589ce05d212ec4d7053a232a12dc653055e0424145417b8f4205ea12cc05d15fe017a12ac2ef234509460628151156a0532126c6390c7a1c92123c3bb07860a9c1a642398c4e261211bc47d085108762fd8a5c83df435c22481e98c7210a20ebc63b099506e62c98a288363343c32b8d1e835f01dc21441ad852245e20d5c44908550696159812883470acc508419f855e454a0c8c5730e15063e159871281ff21bc378892701fd061e32b8dba82f705ec526418587260e740a3416394460e840a341619b6e36a46d880511b55057e0f682e503bd057632b8dde82b327ac1df415781e60efc0a9c1fb039904ce17e83b9058904be32b8ede825b41c432a906c8257196c81b412585c229e2090c36b0c25043e2f884a302e904362b1876e82171d8c371897f0b9e1c82084c39303a2073c189834a820f157c42b40c78d0a031a076c27910e62552070ca630ac20f4c52b40dd8dda133426585830a4e05d205dc4ef21de18f431d842b01760fba05fc59d089210fc22284ef09c205d405f80d78bf617fc56540bf829e05241b7888e81770f9426684c90c7a08e205ac6e90c9e1c941bc80d305160c840778020816309dc44885f1089e1acc3258153172215744c98174813f0b9417983be813b10d410a86368137052452e814c813313445ed4093878a0f2c16140858c76167404284ce812316fc0e0408f82ca0236052805c811316d406840858c7618e42ce862f099901e62ad80d080ef05944b740758996160c106406b936e18bc4fb40698f4e067c319406781d6069a032c6850b11018e259801d0165013607a8aec808b001c530402b89ce0fc427380278c761332012c3930695005637384f10995004e206913880230dec1bb837106fa0f0c1ab83b9151627640d68011091a18b400a8a930b7a00ac009895d096a12cc25484af15322a345488a8f0fea0f6c01280b7017604840928077001e238c3938406804b0dec1bb8011002625742598a8d002a2a4c2578a8f07b612d454c87f509520ee41ab83c306e22a2c1be89d9005616f430f848d0c4e06b4012861911c220f4468815f0ffe136c0938a97096e16942d38789085100961bd83770022004c4ae84a91522187c1dc802480270054008837706f60df44ec837115160f0c1ab83b900ce004c3058027151a12ac25284b1151e2a4454c804d0f2217a42f185dd04ba20e454f8a95152e26c43c2873f0cfe188454d806515120c14048837f11d5009e1dc835707860df41bb837b06e22a2c008801500ce004c4ec802b152616f42468627004e02440af88371072452c46888b91162011454c825d00c62a442518a8f009a0f6c21e84db09be10e434486f90ada1f0c54b8785153e1b0c36c40638022187c1bb837b077217a42f185dd0bd62a7c54a8a97143e1e1439f87ed0fce2a6c5448729060a0422022c35706fa0dec1bb89d9002a2a4c2de83710022019c1dc8a8b004e02440af8839117220dc46883c3002600ac25384ad15222a3c2f485dd009a0f6c54f8a97087a137c3c286890df21fea013c3b906ae0f0c1be837706f60dc45458011002a019c009861f13b2019401380251521009e25184a7151e2a6402687930f21004e4ec802b152616f430f848d0c4e06b400980d7008a2a643fa88f11126186402688bf107a2a3c0af87ff0956049c0958091152e2a3450f8065034603b48af8a95082e009c1f98478808b02144ec8a930b7a123425884ad151a2a3c03183db009a23c41f58c20802727640158a930b7a18b40228125131a01a43fa8be51532004c2588a8c80d318b424681ad11e21864026883d151e057c2558091151a019403a83b0808b276454985bd091a06b4007806915321fd44718619136220f4250804502bd01a60428a9313b212c42568a8d07d62a3c03183db009a3812033c08507720d5c1e18a8b13b200ac54985bd0c5a12340d680b701760484092800f00ce2a6425884a7095a2a341f58a91151e018c1ed8077009a3084035861880cf02ec1e1862d016e0494007812101b20ee41ab8a8b00562a4c2de848d035a1fd4034804d151e12ac2518a8d152201dc44988e30ade23543938067143e03b454a83f30806135429140778bc617ac54a80ed143d01a612e87f5152616f430f848d0c4e06b4035809f0c32204487a8161024e04ac0998091143e2a5c0768a9522be178c23e8a9080572a4c2de862d0a92152c2a68541151a2a6c4c68a950956129425984b10e7e2a3c548895d15322a7c364802b01121e4409580b700d2287a015c8391162274a00ac0110c5a0df41bd837713b206b41b88a8b07860d5c0158a99096212d42568a8d12ba2a3c00a86150a9e150c2a88a9b152a26343888255054219bc1c78a8914e202dc1bf8259060223ea00ac37d06f60ddc4ec801100562a642568a8f0b82129c54884b512ba187c24681ad06ae0ee403b80b70f2220e441e89b1002a1864012c5e90bba009454f401586fa0dec1bb89d9002200ac54c84ad151e12d44ae804d09622a3424687f3076a2a6c04f866f002a29c203bc37d06f60ddc4ec801100562a642568a8f0b8212d44ae804d094e) (ReplayFast.packedGroup 6 0x400c34cc0391d5d0b4612e82d08d2b01a4811460f8c8a1b8c3b1860e8d2310bc4b8467f801239e233acf7d0cae3dea338c3d50ce2002433f86570ce911d637384748cff00ec73c4675807639f2338c623076519be22c8b90861f1bb425a8765061d19a64068f04867312e40c684ff08660ce429e46678dde0a8414746638532134c8684661852e09e22a0c6ed0a5e1502319c1b505e20a821c2c52f0709188e32f86218cb23e1230cc643224a13c43a387890a791856494890a8c271b7c33a4611857e11cc27f87aa839704941d681ca8a07299446143178ec61b8c177800b0dae109418b850301a9183e3a7842500160c5c28186d0833f1bbc12d819e8c1b0f0c884460b8872056c2e1454787fe151a303c6ed0ca618fc2b181f1079e45e4403826705891816157846c870b0e144db460187fe0f822fcc00503e2099c24645ed8a120ebc23243d587aa3dfa2f5c55b23521d343c58aa08bd316c45f945e583c60b5440a446d933e0424236440f856a2192205c40f0815178e26086c08bc3197c83e45df8be61d4a2eec7a3029d0f161de83c5069916961b5834c89e7195c6e844b79ee2195c7b644a78dda133431790ec823f294c08f43eb8c9e13cc86b43a78b4a16ea06ec6ed01ba163c2664371959216ea0adc37102b50c36253851c83af193c27683a7041a0fa20dbc1d709de08341f540bd8c961a0c0db8389017a1aea0f4c4e7061a13bc25b837704b212cc25481e907d912de27084e7136e18ac563820d0b9d0c362ce8085136e0c34563407587d60fc4252807488fb11f425b437b8d761adc05ec37b0179075e27781d707e1155e2ae85570df5141630d861d0a09176e14d84928057160c01545d9892642222e7c63907d917262e68a088b8326dc37d859314110dde270839e848b09143e48377226116f67968f350f423cc22d4c5a9200623dc7b645a98b7a16a419b90548b7b3ddc1998f8a8b731f842dbc373046516ce31e842c8b5f44c443e89388b530cd419890248b4b18f426642658aaa09922c4d08920fa1e84842458584d225ca2c0c691089225e4215820d07ee0faa2bfc20d0efd15d60ba86450ae9009e27380270aeb139c578440b881605d2008c0110f9509c622282708adf135c14d88ca8adb0b741e945638dda1f5a072c0e521b22db22adc28f06d60a2a1cfc58f073d112e225844102e9085601c803d1cf5054e0a980f2841f083c6f882151d0915660f581ed01e5154e0f581ed0ca215d41b7c2bd01e50b46223836f07120fc44c982d10a09154621886968a9f1dcc13e454d8566285a2a5c3ef150e0fb203ac63b0c721534240854b00ea13322a6c63b0ff1152e346855d02e90a562698295127915262af86fa8a8f134c482454580e2271a2a1c0cd1105150602984ce8a7f1bcc14789690f2d0cfe2c28377067d02d615980b48a670ab457d452593ee46a4236814d146a28c2103c85310ee081c0e04523853216aa1bfc705060b0dfc18288848a4324cc2908523001224d2291c0391115148632f889a8757156c1d5451f80ae20fa28bc019062a4402189c3130632267a288c63d0c72002c0fa87690e9e109433d85038aae14d21e7c1f50c721da433b863d08ca057c1e7832e89bf18ec18a831b0515136e32891a4827f020c00388df027e0172263c63b0c722e9225bc47f02e912d62718527098d128600887c4893f00f40198e12893b1ac4428449b808200e47584497889222ea24ac29710d6204a1fec65315ea1f6415a910307dd03561fe86748113022406a439f8b0605d2029c76312ca1d3c1cf805289270ccc3d082ec89230a3408490e0891f191c012c2af033e2774870802503a112363b18643030219ec258841488f313bc89c4163877a058a238c4f7118d04ce188813281c31bd407044618c86262a202c405226102d627f80b4887b0d0c4d344198ca6106219dc33b021d0e762ce80ba80cf0e74033410b8c86042a0dbc64b036d10e6321897e804b0c4c012410f8b8e043a21bc55d149510ce3b186e30c861c7c1bb897e83b307640ef44258e9e17e43a6441984ae11641148097060619c48998404880f08c41348b9c805312cc01489d6880b290c5c88219102e19c435e440381e60efc0fd8a428803195c80a43f7862e188a1f9cf7905aa3d9a1edc6571ee10f5632b8f8c87a71d4c3a68691062e17ec2ac81748793195c76242138cbe403a107c213041e08446fc4215841e08547514173878a05ca03cc55500f10ede3db8720876b145c1da8fe10a323fca1dac51b0a3e3f621d9cf670cae3d7a1d8c59902e90ebe1ca80228757171c2f7817480db21244a6894900da252a176c2ed04f50ea627786f507450e6e14c8215071f29ec85b438b8b2605d21c2c2f1036a14bc03883838dea1d4a1c0c5ef0a7618942d4437d8b0e13ac264416782ce0cf40a340898112132a091c59f17b6246c1a491a30e361e5c1cf880f0245084e6f782131d190dbe223864b22de1aca12ec64b088e14741c6836e8477097435f823a86df0fc41f684a50cd908ee11d919a86cf00b40fcc31b13f9072607983bf03f207221aec431119d098e131839b18950bf617e80f304da06021acc597158d0d5e0b2805a869712ac2b1841480ff1edc03f433b8c3a189460643398ba61a7c3e443178c3e18b429a430f8f12299a186c20d07d90c2e410891084e3)) (q (ReplayFast.packedGroup 6 0x1a1410488b1805e388a44dc02f1c4d225644d88951c46001445848b380764062458ce9d007640642e788af806e3db2456c0370ce1225644a889b201e3a7480d8e2300163d240288f6d02ca00ec80c88ab8b4220b40a485ff0135226e0178e9c913304f476a48978016399a44ac895083a406244ac03b1d39224e3588faa911b1a0c3738c3a908b23fc80c412d908a04b21dbc2b9076d1a5e108869691170ffc4c348898cae40f2443c6550cb6407a442c65b1ee921ce42089e490df0b34307486b8cae38a2432ce390caa38f242ec6571c65216e32d9016905720ac32b89f090b306742d14857869a0dac306482b90564142424c6572011211e32b903e908b196c32b90949087195c7a648418cae196c81f48338cae20ca334cf8b0cd23e0a41fc657206920f61fb80529073203483e45bf8b7e466a41bd0790caa41da419c65b1eb11eae3d586788bc71b8c2f1482b8cb6416a40ed00f20ca16ac82f45e38bc6014a40cc4d10cd5205e32b8655102b408c829908f1e662034840476d8c861db2408d04f20f6406c795880d20e9203e3168767081a03520c9c14f03260522402c98913ed1e3626b878c8fff193c578853d08661f223b9c7730ff71ac43cccf9b00723a1a3b9c0090dfb1ac43cc45758ee6454211bc443046d08fe37683a309c208fc87685930aea099622986fc847f14ac132823e894f167425343e987120e3422385830896138420683e8861b189430e85a2817b02f418684888fd71d9c3a846b18cae3e8435886570fd51fe64fb8859136d0b6e2ce84cd099e155429d85f705b518be31784ce8feb16740b285290292035c07b83d106e11fce51483d08fdf187404d43098d060c223f6c0f3085e028c02e4265881209923f5c0091039170629585c08fcf14bc87645fb87ee14ec2fd814888f30d5c03782d28163097405840bb88f20da4204839f01751db63b680d48fcb0bdc30747df8ad20e22381d0e10e06199a3eec645089227ec360877f0b9e01dc204853708ff11fc1ac47db8ec60a820aac5d3025206d43b4876302a9173e224816500ee062c16b89790966173a0ebc4470056075a381c2910eaa1c0a154c2e305511f6627280dc83af075c28e41ef8b3a27dc4db855509ce02fc3ea4075889207a403a81ee88971a0c23e844b08511f5623e842688af115c4b647cb88a619b23dfc7bf205e010401a8e2c8f8f010401a8e148ebb1d747dd42a985520a2a3e0c19b029d1efe02080331c811ef62a187a28f7700bc01c8e108f730ad407947b78cb241023d9c9d514be1f92035c59d00d516fe2df8a84813b0a643d0809c8f57043433b414b851e1fb40a547a584de0cb22f4c9b70bd21bea3d1c1cf147607423cec2b522ed1e4e32e89ce8f23088c03145518f4215423c7c09706060aac2ac478b806a00ec0208df08a7f14fc091445f8dea048c5e4845f067d18ce165828c8c2f059430b453f97920cfe492859f06920cfc29f40958c8e1b9c15f82b709e211c404a45af8ca616ba0d4c6e303510b2630d82c882d318940b445d38dde18ca05ec44701791446172851089231bbc24841638776058a168c64b05a10c3e271830e848b174c12245e38b8a178a1b8c59d06e100ae222802a896b1bb425a451781de145a03fc68100fd0fde26083f68f0f15945cd46ab8c8e2b0207ac6ab01e9150e1ba85428e33172c38c47858dde28623c1c1bb0e6d08ee26b823a8353191c0d442c98b0e1e0c4fb416982d20b223c1c5d101351e062c38a2e83e7187c0f947798c3605b42c3809a8ebf0ae401047598cbe244a39fca1301ce060239cc0410d851cde14087338d860104397c65f14151cb621e83cd0e4f2e4c07947258cbe41a4020901a8e4316640ce81488e3713445014711a24a15c2386c03f0ce11c2e1fd8986871f0a641c74709807a19c2378c25708b2102416b421d82ca167c5e48975120e03dc10e46df92022eb448346db89ee12322f0c6590bc11b6632c865f20c11b5e48080cf08b22b9236ac65d0cb2416a091cbc90b3e048c48d91a306921ea429f831105961eec19f46d3852e1792368c65f0da11b0e32f86c28da3196479746cb8cb2419a1f4c64b07d11b2637591068d8719648364281883a0a02360c645081a1dfa140c2810d4b197c2fec65920ed0a0632f82810d7e17f445d84490d4a1aac0038fa91f4e090479d46a585021a9432c86b180723a3a352cf9b0503197c35f85fd1176112414086b1000e1aac489824113fd0a0635f85fd1176112414086a50d8203d434f82410d5300e473346a58d7e17f445d844904260a042fe80f50d510a0635f85fd000603d445d8449085e168414086a50d8300e475f46a58d0a2da436081e30d3e1a942698c448d8300e46d942818006403c6eb900303c61ecc7898165029203a4067828108351afe32f86bf12411aae2d0882d06921aaa354cf490482400a2fec6a90c45119e233861b091103d62d0882d0d0a03d42fe46bf8066282a35ec03321fd17f637983490d7a17f43ce46bda3460d24576814e8d7700cc01c8df481eb16848d1834901ea053a2cac0331bd901963428065085210b42ca83d080cb11fc23e83d100c91ade2248979085601cc12c417385ae05cc05946a98cbe1aa2359c031007a00dc6f846b18cb24182354c03d1415082622489790856191410483ec8d4b408401c8ed48d3f) (q (ReplayFast.packedGroup 6 0x224402a8077027106c604388bb085e1a140d88299037e079c6db83ff040e228c1ef41e78532122a0dfc6850b422b4445d882d006637cc497844d04621dd20d8c8bb0d0a1684568882d006637f4497844d0cb608c477e408783a63a846d78ea7041e3a6a023c039008e021c076837f03a620fc269820f0362378c5f8870f0532214c43b81c1037e42dc59f825306b60cac18081e686ff03b40088400841f0ffc14c853509a61d142a388251146227c287887711da42dc1bf8b3e825700bc42e4087802210940768047007216843428ad1117620b4043812b125e113481990131bba08c42a3903a825722ec217812b005e389c469800b1c1904ae0178e20810f22ec217882d0b421a145688689010e1134118820f0256216c469854700163d3a118c685224a450c263420f9baa376c469800b1b89021e34485a10d0a2b4445d84671059011e0768039111100462128011083a0e740138a1d010e08c40238171041e128454e80ad073618dc0198df88c6f148c0198e0087373a8c3d08eaa815b3a9c77885ab1dfd011e212801101da00e40138662802302b402380ed084a004450e839b053200cc31b85ab0d8237e231bc6c11c010e6e7788eff0b5600cc0b885cf1bf9004634285a111760e242228449041e0e6c14c838f00660044191879b0cb61bac6ff439b8c8a259c32d8efc815b00e4023c66901da28743d780ed084a0e6c50e86690eb60a6475587a10d8208c46f8820f094218dc54e8047012602b44b04669884a1b0433180ec87371a142d088bb0712111422486691d4e3a8c6f8820f05320e6c00883230f36196c3758ea88cd322ec22486638cae0c9a317cdb90a46370229cc0331b4105ce0b9868f05ad109607684250a721094076803d0b4d172e32d8eea8b4f195c752457f80163d3229ac4d30c01109607683db806e00e41ed4327805e38a2190c6390c7a1f5a167c65701db03b43cc411b9062241a076c0ed0d3d03fe20d82cf120103b608d80ed1d3a03fc45e80331bea002c01e8e790b3a232a08dc83501da3b6474e83331c9a0a5c0198df5101a3b4407f88bd0c82393441a868304ee287423a863f0b3a3afc76a80870986022c55b40ff800a03b474e88bd106a03b476c8e9d06663b3c2bf8e4d0066118c6fa81650016399c190811b1dae03fc38d857c8237002c08d432181da20d474e8ed91d9e15fc7268463006637d42e78ebf06663b5433183270fa5046e0b282430dc63b442d58291019e442418a83210236109429a874e8aff3a7440680331da237d43418277143a15a43348ebe892b13fc1bc89010ebe106a076c0ed0581123637384f1011100a6014805e858300ec11dc039203106060e081bf041607840c08356802f135414b881f1142433c06180c507c229ac0a880170ad20534191849481db001411d80ed058215fc3a3859d061700e445742c1847603b44468835117e08ec07688c10616167423080b703ea2054160880d13e50b062d3901e83eb077427187e71452123404d81f503ee05ac16085c28b4f02dc40b430b816e00dc18544ed8dce18bc0ee44618c9e13b486b40ed800a08ec45f883501da1184408844f112209dc2f8857f00ee169c2e5896e902315fc46d800b0072204401b863d1eda059440e81651e9203fc8118839064605341698597009a15b241cca2b04161ae41ab844313ae060641d818090233d2401b8f6d02ca204440ec29122120f2c1e1822f0c51204607f84b9204503fe16c851b01fe09e2230c4610d0609dc2b488c1097a236c334c29709aa29ac02a90d1118620844298333215e030c4098ab11bad12f601c900e88c30a5c05b88111182207426a8461104221dc0618a4f00160ccc7a481011bad118626a80b7119a228c25e83e107c615a41fd842f084e118441c901e88c3118440b40ed8892193c1f884ff01da15fe01c8f1281db02c4327844907e213fc460881109a20a5c00580ed1ea620347a440ed807227346eb902310de03b2185c6691ed908ee41a88bf006e08ec1858683089e16ec46c430b918200142bf88c70532236440e859d06161fd4465c1650b7b052406b809a86170a642de83230666053480e8f1302a21364542830b018916f614c85bd09b23cb456e8f128aff287401388cb1f0d009e224859d010a0dc4013857f158d08ee0028835117e00dc46888c111ae1a24341844f112209dc2b488c711b201dc46d88df06663c4c4a7823a91bf0a6433190d109ae3c8246dc0392035236601c8f6c91af20d445f803711a2230446388cb0fa720d43e9816500162354314860d845e028430648d58796024c88447d38532207440880870a0e134c2de83230666407478987a10ade2ca42b481f7029916f614c90b705da21d42de87a1103e228424a87d30186005c6f348d1800a02c446088c711961b062e786c10c8a152c86b840908ae45c2465cf6d0a463e0a463c0392041230601c9024917f00e445848b98082272244cc041209920d641a88b91d5d20d644c8835117222f60208ecc8de3095c22c86f1081a2e440b28a36913320d445c8e8711321a1414c80331bea107476788bd1d7e122e103848a917b112445d8462917300e441a4895888e22ea350c6850b4222ec350814c906b400c7cd883511663a7241ac8950d0a3c4c14b88b9201e002c002841d1e92375c80d810109aa20d402a48b99d3a) (ReplayFast.packedGroup 6 0x19cc122872284bf197c12f42a18c5a1db20f9c6e5076d014e371805281a307cc06842958c4e115a144c7c70eb907a622481e884af063c2bd42539066279a11dc0391171081e37182a883e700dc3dd418f83fe1e72057c0af00d100460dd801082bb002403441438c3607ca09ec25708b2059402e87910d710366336801302e902ee2b48664812328a404d40698ee60046008809101b20bbc8d48515000a1ad403486f5058202ec09182a1063a0a2414a84c10286022411d40bb817604f41298462827b02ec75286571d39036605d87b10ec103463598e74817700e4008809101b201a4068884301750366068815d0175034601c80d90022024409e85150d6a0bbc00291a9031e0b042da820707b200dc3388123052a199c0a184c1063a034411dc7630595081e09e820704750b0617791a90a8a26da103c0110122145417781230cce0c7437a86b50176195c80a8267040d08ee456818f8022024409e80d90176063c32b80371ee1063e28a841d0dea16741648a29052a026c8778075146504f609e8847017504f632d80ba81db010480f40bb8076004404880bb058200e434a8f48817708ec0c780d9027a02ec1ec809100220c2c2ce80ed052b26dc4fb855505921454177866714521c5404d850b02ca150a09ec0110122048c20e88ac8177004404886f5027a063c05d905d20e2145435a82ef0cce0a26133831d040f0a2416540bb8022024401c900f2046145435a82ef0cce099c18e80bb0595063e01c8886827b107411d4091812204f47738657052906060538356820f195c737409181220a5409e8206812304f40838181052a04f4048810700220b7477180051b6a1cac3a28e4f031e3b8216ec65b052b0a54083813d11790a5674e813d807600e4083887f007222cc083c10707ea041c09e8039107d04f646d8107812200440838295007204f400580050cae39bc6dd872b0e8a39540c78ef6859f00e43d84295820e024400882950016001432b8f4d1bbe1cac3a28f19031e40f214ac841020d094e32b849882e300f472e413d820e094c3d8410781220f64008813d0dde002c177800521c2156c2b68171059e199c530831d052a00cc6fa803d1cf21d8c165841b02ca041c0a4858b0a010b3e07a846e82e30bbc0b8866700720a563aa9025052a1d8c810429585de1bbc147832321c20a4426982950e0a143448589c7061224a43e6877b203904f609e8760858319545ad42938d0641f20b8c03901ea22ba048c09102e20f240b8809100721002106c6ef1685024600281710022083437782ef01220a4c2d38b430582183c34387090de222e2160c2550e110a4e04880390cae00ec815409180220bbc14985a70c8a0c244b3831721c20a4432b8eef1df63bdc10887a101210a4e01c80110c8a0c2418b8657006e00bc25b86c11c5108360b8820d13c2094e01c8840849b00e40178e2c841b196c0b8c1711d7e0834118cecd00823a72106c7610022083474e8ed905de183c1848ed51da243843d08211052202460488702841b095423741f58bea069a0b8c1710581079e0198e38830f00ec0964171802204f425e82ef0dde2d0c307851121c2156c165803700723db43ee88b0827b0ca432a80ed8072408a008c0ed0d620014008412f807200dc7b540178072226a008c0ed0022005c400408785ba0b4a00bc03901da2124008c0ed002e081c0088087084a005c076812f0dce1074042859d0c7e1d1c34185a70cae3bec72a880d1ddd021e0438017002203b40b8813d025d06060058e68827b0d7c09e81870cae079c341818083cf196c0c08ec51df63bbc77c85ab0ec6079c14888190499060632d84b91df105c6043801701da04bc008801701da0b3c09e865b1df200cc1068dfa810f05c400bc03b0072004400b80ed04ce06041188469010e03b432b84250b3a26943a388410d0607d4193423181da109400880170cae099c1188086847f1d8c373871f08662962118c6e70b3a07742678ddf202a134428688a48303107443f415d801620ca00bc039007603b4118887f00221094076883f005e057442086e304861d8c32b8e29041a40541ff801710a208fc4bb8a45030108fe28685190e9e0bdc7a640178ec612e445080170c021ff478c84d1085e299c219807711ea109a106c7630c86090c37187ff0efe08fc27c820d100508fe12186e30fca1ffc41e8ac683033c642688a03030108c6076887f027a0042107c26f06ad081e02085a6837f191411f40ad85261d22008c0ed002202b40978041037d079e0058e6e837f02b40b8c5a701d902b601c803b0022021e43f80ec808f00bc7124011884a03b40088047083a167404381710eb60a640df827703ce02b431741e79d96148c76141bf853206c429c80ad815a081c45141b1806637ca0b8c0870b4d04ae32d8e72810f00e404340ad87fe167430083df09a210bc1d340878b3a2224056866302ba04ac0b8863d099a133c42087e71452021a0b8c3ff0b3a09dc2dd84a7085e0f7c451889f10ee23b485b865b064640ec4838a851e3904ae20e8657208102b62ce812b0cb6405c37687e7145243b426680878ef2185c04d4047802210940768047010e06c40e980ad07920d7c269820f1b820ccc85b88770e1d02b66de8ee91d8e00cc6fe80ad052205c448084d1001619ac73840ad9dd202b41038683089e))))) (q (q (q (ReplayFast.packedGroup 6 0x25632f86590c8e025407680250d060e6c31f4095804a084c2228169000e0d6c24c80950cbe197416e80410cbe41cc8378f5120d60ccc16a803d04fa0f54438850f125202ea16ec499204640640c7825b007e0f247b641698cbe19641098025088a05a424c839305ba407a0b4c025000e197c32c80b5203e05a416e43938b3a143a0b4c1690b3a0e4c42a842a8793143c0b285932212059400381690c7a02242728175014a0d5c02e8a69095612b433c43938c7a001c0c786830b3a0b6c51490ed099a149c23e8175084e12b4255867903f6119c15d80cd01e6066c0a4437d8a5a066407e42dd807a3e1212dc6ed17990906376852f0ea5084e32c865f076e407a09bc4f1057e005407880d282370df42ea80f702910096012848f0ae100963528459004a111408d82bf026e084c36a41378482111415f825b08e6197c32e81370452095c7ab800704bf00e476b4137888a0afc12d865f0cba00e412f8007026e3d5a12fc2131dad096e0e982131371046e32c865f20a2196432f802504823d5401280b5088a1cbc12d865f000e08ec01c8ed51db23b442698493007a0a4408d8e7884b7090432c865f1eaa197c00386ba84af0afc0d4413788e60c9415f8243026d084e12181a8804b111401282bf0426197412b847306b608a40d480412125095e4cb8213804a0d6c32e8659042611142398229057e06a432f865d0791084e222847304520afc05a81a9208240bc80b903b0ae610c439a803f09a224047ba41c98cb200d471440ef855e18ec145828d0726059429980cf01de137c0e491088237240406785610a0217142e6850f044a1ae2012c64706b6084c08d80251336009426382570cba197c8454257855e0c0c01282570ae60d7412f42578cba0abc1818445213a0d7401f85691f22095c483411b84b601044df825b0082084c12d811b06b6142c16e830305221114269891d09320ccc01e851921a1142e32f906f0cbe413410984d304b6046c1ad8499088a02d4199803d07aa143c2b490d1144e0a443d0803903a2142c76e411b823611144e2411b84b6084c1ad84450a22196484f822910fa025c24c803d1f1e059435c8357085e09bc46780f30ad2046a288c35b04261444222865f211a126432f8445210611141ae85690a1e197c2bc4511888a197c839425b84261444012825b13a20d6c157830312d615cc32e903b06ba410a12dc25b0a23265c288821306b6268429a822906060a4432c903d201215cc26988cf098a10bc35c8f708a6b15cc32f902106ba407228cc3d50ad2143a288c4450f6d143e0b2886d120d126615d91648427126402080b50425142e48080cf02ca063c06f83bf0336442408a85010b8a0522263c0251375096e012844504b508ee11d889100e623f209bc1370b8512f6323860481db03b4361445788ae3b4a253c0f3045a05c60cd82d2806f00dc01c8170806f398401b8f3889433d2c01c8e68893302d4365448b891600e40198dea8917272c73041b1891600e40d8448b9c4200bc74d446f877e073211dc89111fa248c13b40478476011a233c201031e191c8859109019e1e8a231c24108ad116605a86d8888b191c39986850e2102d605a8737088a15c222bc0071ea9111605a87330ca6259a21fc68513d110ce337845904521fc41814425800e059439083fd000219b419043fd88a602321fac21f077e08b40cb82d287bf1b9432984ff06f20c9415f8bce8603194c1804153875a054a190c41b07fa24020dbc02b064211240db897887371bb42b840b5816a19142b1857085a3074c00640b5816a1ccc1688a1c831b19640f340b5816a06ec0c685e0816b1cbc05a86590cbe0e6c0f343b780723b4a1cdc7dd067300f4311430b80023b4205ac30b016a0e6c19c841116ce0de4268865f203a409480d90192006408414c80da867302d41cd830b0cbe26d480c8dd720060ce481082990076179474e80071e910e6e05a830b0cba197c1db839b06720f2602090708737010482690730a4641ba05ac0b50e5e0e6c1e0c65f074f01040198e348737197c1cd800106fd0e6e32f865d06160e6c1d383b7808241aa1d3c21100823794838907320de2d4c37787850f4200f4426867111ce0594299843d0fda1a5a1cdc65f06ff010401c8ecc86bf0a2c523828c86b71ce432f8e23006a406218bc45108122022160c379064a19cc308425f8cba197c840425b8cba411a023c78b008e3a7a0c6c2c106161a240c683170d4e1a94344818d0cbe196412f8869031e001c000868904b6414480f800706663d5416a915110e224a401986650aee3e143ee8e3884b7194c15791090f461124142863d04b60a32195c1d122f21e8c2c2814c862f1c94195835b06fe197c18b8e9d2042400c80c8f490f4215cc16a835f0b52153c3be435f86be1bfa18bc32b06b60dfc32f8231073615e42d48041209a41bc18b8f50873701048268f5105aa00cc1af8e3486ff197c839804120490d7e000818f02ca442414882bb07fa09e4201841b10ea066c26890cf0d450d6e0c786530d12067c157874122121e8c0b2865d0cbe26d401e8f888657197c0038230865319741e04257855e0d0c12b431785aa15d4332430b83a61bf2180c30104320fc427d840a8603111421f840b13390bde0178e3885bb197c83742c180721cba0c6c4ff06f20c940c682bf0553) (ReplayFast.packedGroup 6 0xef4399823b03a612e40b482510d0a06a40e18013065a07dc29e85d1004a1c742ae82a0804b12e434285410019004e014873303ce194401286bf047608f41ec816909721a141de81a904c609440e180d50026197c32c873308c641da06ac4b90d0a1d8c1dc82df0d16029406a84150c4a1f2413842df8b3a1f02014c57103ce1afc11e83b90e6608ec32880250972094434281a903861b6416e844900521dfa16ec44921ae0fac13284f900c211f41e3835913110b6e17a875285a31e042ce827d096a1f5213ec59d096a1fca138c6e30eca138c38f42638dc604843ed42518ca21cfc0e6423d856e19441df846f03a207ec1b742138f42260c48540bf8b3a02fc26441ff853613641f188cf114615a4410887704a1079e397865f0cb21ccc0ff823b03cd07fe32380250da207fc32f80130cb21ccc2b8907d20ee42144b384d7053617620ffc0130e6600940ff86470da2254432f8659211242142c48333042508ce3d082138536136417641ff8cbe196439980250c8e08340ff9060841b197c0c641ff889200ac01381ff040307a486b41ff84ca202c0b941e989c2009c015844908fa2b1c1bb80a504b1004e32f8659002506d600d805a8027004c828415985361364249410d80720432009c733002604d6379811d8d0a2f32048c64703f6073413687aa80271cbc025811d00261ccc01281350da208ec04880250cb2197c36c8571211237a483e86cd210a191c24882910fa2243c40f803912aa115a009c04b0026047600080818cb2197c1db403fa2aa0a1a009c647002612442b840138c8e1ccc00983090ae1004e15587c500260a9409a803f0cb2197c17b8ed2807f0094003811d0da2009401f85070cb2197c36c89ff0b1237a426a81011351004e39980950ae202041558733007e00940e9820d101e052c2a5840902b206d42e98673148608cc1de83510026141454381e882b30b44040c5710e66001c01282ab010200fc0e9820d0296056432f849e82b31bbc21e8013029a0524282827f0fd20f4a0a5c421132605061f6917107e1024601f80250ca6435c3bf850522e2189c4c985d1158e11ec0c540138c8e02441f8801304e2165c0a4819d0332003209bc647054a07fc0e741358cbe00fc2fe40f989ae140c43040df8006000409b40918ca61e8c1ba80819106223c1f8403f807e037c04083490b3e1492040c6f501be040c01f80250cbe052c0a0806b0b3a1a0c4db89f7026a149452c8883029203e452e82db012205640408a0a82b31bd40ac408193ee038437a834505be109c04080331c76381c71f8e371c72383c6d287a1047a04044ca41418402037c0a0857081231bd4081888300020242100c6470425052e37a80df020600fc01286530746220c100859d03de26dc0a581490e7a03dc52e420185ba037c2b8865308da0a9437a83a309ce10441d6840508a217042e440f98b3a27dc4db86f5000e03e40e2834509060b7c0f4c489084d05660e282b10e8629d20a0c6470dea040c4f5841102a5040e1558afa81bf0ce425b83390cbe00fc0188e22807f00fc06f84190a7e009c19540df807e09f406f84131369037e13e803f01be1e9c4da40df807e09f401281d3001a037c4da83030556025c1898229047610440ac835b06ce03cc2c9826308aa028c5c984810281037e13e89b503a600fc006802513d610441df815906ce16742c3845d014a016c0b58156807f00fc01280df04fa00fc01281d3086226d201fc27d0cbe406401f8f6c81bf000c0f4804b0dea191c1008a51043e037c1c9858f14b618b42ab843b0c7d037e06f82ab02ae0e6c528821f0402191c00081e900961bd45e682eb0bd61d9c081852b07a201740548063087727b433c41e98dea194c0f483a28863107437a864708da0aac1c2839b02ae0034175828f0cce2a843b383830a560f444b7805d084e02941cf441393d610441df8a5088231bd41e4c2eb04b5055e323846d054a055a1cdcb1310090e061c983810bd10e4e4fb85b10ff10d9e030805f02d6028c079435b8dea0a3c2ad87190e4d0566003804b0dea27dc1a285b105be17443fc815900c10d164fc89b682830504041432b88320b763298212850b03cc1df8a3c84fb191c13e828508da0a941558571068a100a142c64704fa1bd41d1863f03d21064343427d8c8e11b4148865f0cb2012c012873912be08ec36c85711e5e42142c4838509b23d54383890f103e00e44aa825f9da600046f4425b86860a3a109c6f522ad05a6100873f14a104de1008a5101be10444058b670a3e0d9a086c03d0b2903b6015859d065616e451985af029902ee21d8e2a812b1a0c2238284804b009425e80b50db2191c32f865920a202542228025003e02ec000810d01da080452880df012e082c14881370426080404b81688427197c32e825e82d31a1c12d41378cbe406481290211e92407416a8b330aa1043624c8445004a0254000865f07261cbc069c03d007239e205dc0950002011c04a8445004a03b406f8201100e103c32f8659003e034c05d810d204a00f47c540bb804a1a0c05d410d81be0a445288201046609b433b8679021a104c06e84d1203e41f4249908481a702d41cd80d281db000c04a401f8ca204dc00f40d38b3a0b6c26680cd0121007e27882bf064a1b9c238801f01a5025632f8659012a414205dc25b0ae1)) (q (ReplayFast.packedGroup 6 0x3f7a1bbc85f0422258a154c64707be0aa2182c0070d350a663d08b788187136414c87491146227c410887711da2554061810584f609e4382810506090bbe00082b180721a6a0fac6ef079103be0b282af01de073c06781d1063e0efc1a18185050d051e0a681f5028d04ae45a8fd6823b047415887130b96047409582b1000a01a402580690f5a07c48bc865b1b7e1d1476442b180d2049415882ab06ee0b9c1778379812203ca1bbc069056204941b3836f00d207c432384650a121eac5f380e7046318b43b7832e825704ac0e5c36700d104ae005812b023b072c76c82310de6047403441cb9d9e0ddc034864703950dde00283791d7e36cc1b78ed100d20a4415882af0f5a0f5c72683770fa10de60028db306de3b44034865300961eb43d081cb05220abc72684d70e0e0dde487881f12aa225a0e5c06903e2073a0e2c1c503e20b9c0e5436f80d20dbc1bac22908c90dbe1b786571bf600cc752436f80d207c404b835286cf049417786ef21c217b414742d99d9e36cc7268eaf1cce3b5c080851b05b10786326910f075a07840e643539bea00cc74e42a9864a0afc27f83f105520de21a4c1651202033c2b085010c36189c2c5824f01d2026a085c6e30b86042c57d891b0f910ca618486430a9a0acc4af860a83cb0794357834900d107960f28005065107960f2832986521a6a0f2c6f500d204940f281f1179a191c3d58361065e155c258841506a6290c17383ad17690d865a285490edd07961ad869b04ea00a40f2435b809601a21acc3490c0d0b6616c882281db1674133839d0712009c07643518932143a1a4c12505de14542f691a8821b004c3c187fa81a30434068432b807226047dd41e18c9a0782189c31b063e073a126c24d1d51057e3288b2d0aa611ba099c12503da2cb40af910f03be04cc0e742719c8600bc7734237885e0e1a0f0c559075a2c0a0e9c15d1f25070613a802881bb2b5c5d191308113195c7a1406580ca022404ccfb90072074a044c0890435023e32b83128113195c00380391d2d0196032808901323ee47ed8f09101a00f47f1808f1ebd026610d808900ca195c7fb8f431e1a08dc4068ad3007a3ffc1f98041092e3f9a044c06501123ee47ed803d1ebe12547ef85231fc6023e02084971fad022610d80650cae00f47b387dd00823f9a032c33900ca02240478fb91fb63c244068fe3008210747eb408f8436022432b8ff71e863f4c6e88f0d046e20341ff829715a600f47ff898701320fca044c0891f723f6c7e78f091e7e3f646e782970fee135424e40898cae3fc47a18fd31ba21cac786406586720194376910d0d3602247dc8041007a3f5c7af8271011e0372044c21b037a06040b2808909a2195c7e98dd1046e26ac44541bd8cae00f47b340658672443434d83491f723f6c7ec832b1e7e3f3c0288f5f1f7208440328851038206f4148829903c2240436d8fde80cb3cfc0288f5f1f7208448678065052216ac51586c71fc50d2632b8ff11e863f4c6e8866b00a21d142688f671ff610e420d82b92202440c150406582ca240406791090dbe15841dd806510ad0ce600082ed85da1a6a195c0411fad0c4e7f380411f810c2e27886430c3208fa17ac69b05ea0bde7dc804113c50bd632b803b1fcd0bb61b082df8cae00e47e040dd81ba1f64275824b02e90a4e215891908510a0601e8fc084e3110c3ec824b07a1097e32b87b51e8601447b3424b873e28a211bcff704223f0202fc40700bd08360dd815c840b195c7e641f79f9a195c7e441d78f6a3f3a0e9c0071d2902f628e838d14fe075c1f480bc82d305547ee865b1ff9055632b89f480d7010401c8eda80531d6409f865f00521ce4035818d02aa00e42b88243040e19643c1801303a63b4c83e84b90ec6000410881830ba637a41fd910303c600f4125862309a2135420d86d082ab00e40c681550cb21e0c0e9825f001e27d484290891da60c243c2800720fa084401e8b530c46213c0b288ed10ce44220aac0390cb21e0c00981d302d2078c4fa8f2f210a05543ab81011ea905a60e9820503ed01ae39c813f0cbe00a40c6806b0d4a1ba432c878303a608dc1088039007a097c2b8800f16a608344288ed3114205a211bc6f90cb21484149863e80d71a9432c81d3007200f412f800f0ae201ac106c385001a01ec7c2406b8cb208147c2829300d5081610886590f061b4484285bf211107de0f4830913e907a61858de683cf00e401e8e76837f05943fa859d0b7906060b28001000e12320b4c64307b20c2411f84d109c613a42f1847d12f60f8a0a5c08102ca1ae402e80a70295045e03780a507160522040c169054e045c0674029805202020b4c53302ca10f407983cd030100a63ac80290db1052e11780a1225900a62b880b50052004c39c8281041a001c0a5864f07d6435c27c847d158e0fdc029414b8892001c00086ef029618e435b8581046e25e4215896f100605ac38c82050ed618ca0a5c44921ae438c0a0814b0ba225bc5634029805215c209fc0130ee501ee3c286ed0b3a10442998165136e241c51480f30292149c051807b00fa0f4409f40d58d0601aa014c0290db202d406a820103d218e411b80dc81ab1af40f7833880531b641e081bf0e11009611d800108c208f41de865104a210740d4826303860352009c57100520f640f386bf047a) (q (ReplayFast.packedGroup 6 0x18a203dc00b000a01a410e801509e2139427584ef007e05940a18175008a089402683bb030a44245348080808b0d5c25786b8802b240420d831b17b600fc0b2804506ae1ae41d88213095e0b4c0a483ab0b4a0dac2658015077a1bb407f832d002600240958073808226ca022c90108360c6c01f807300f600240c08007008a29b40e380210cf501ee480841b0636059403d806903860efc0c2808182c6077a03dc073007e24041b9841b001a03c400a806701fd01ce5ed803f12020dcc28785930836059400280010006006408c805d08b601341de822f00cf004c17a404d869a051a01fc275079202ac01f812b0052268201fc03f0b3a01ec4fb403f81560f24077827502ca00fc026806705220a9c15682b300e604ac1278029087a02047ce9011204e40b40798dd909a606940f1869080e700fc0b286831122113c02e807309520a4a033c03f02ca033c0338683089e017400c81ae80cf0f24055814b0255013605a825d025500fe1e4804d01d60ee41e182ad02ce0cf40b780e9007d013605583c901de09d40b2804d0256093c0148533087a3e748149011204e1e0c0a5903105220a9c15980f3205a06943e884d3046d013613a83df01ea019c1e480ef02ca0134169816702920c8c1a1859703461fec34d83c704b60d241c58291054e03cc0d2842f07e609a47e888cf1fdd09a61088fbd1f8e3edc33286150fa1096e0b282b312020a2c27b83d100b9068e0b281490b1603d4000800704b6033c8848145062a068a12dc2d3068605940a48167054e03cc0d28b9301460cec1d78082828b240457280ce809b05940268901019e15840a283490a0201bc226805c828b0594374854d05160514141805a809b0a9c15682b305fe106c13483570d7201bc22685010c3a157c2ae804d04de03cc314825b003618ec33d426f84d20d5c17f841b05661ae422685010aba157c13782730cf909a617f841b05660ab4077822f05060694134826d0b1617d4146850085ff03bc15682a702ca03a43c38213045e0a0c1de826904da1a4c0a38001008a19f2109c0e902ca0d5c1d8806f065a44041de88b680cf05942b4890702920cf41a180eb00ce0d5c35c8213089a01bc1e3828b054e0acc07980a704de09cc17f841b01d21fbc88042ff8a02157c2ae867c85172404067828b0ac2145a146c4370abe19f2109c06706ae1ae42578569120e0cf4075834302ca052422e861b0c4a173420d828d04d5019e2b48907067a03ac0b28149171e02ac1e480ef04ea082c11781a5085e0bfc095824f0052019c81490312022409c14882b3042640b217fc56904ea0f7c141c907067a03bc117826d04d20f2c1a1816502922e3c17f8001032a01f40ce9109085a1fa4159828304fe18e41e987aa85ff241c19e80ef045e069421783cb041603ac1a1816502922e3c1e4869b078e0bfc14882b307160fce01c8fbd1f8e3efc1098fb685ff0f240678349051603a44138a5512ca0bfa1e3c6e905060d22075c0ab079203bc0b280b50256112420240ab81560f241f486ef02d102ae07580ab019e0594299843d05160c5407940eb879602ac0b283f30002001c88440ab882e059415382ad078e03ac21e80f301560692075c6f305060f5a055c3bd078e02ac20b816501d6187408a85650ace10440d38b9304d209b433e44118c3a18948cf863081d702ac065816501d605242088001032a0b1a208c2a70156032c20b80eb02ca052420880e902ca052448382c701361c04040893688231e1c89c40eb8156032c0758b67082e02ac06583c907d20594163800705e903ae20b80ab078e03ac30f85c7077a0f241f482a702ca11741e68b9305e903ae2e381750b46116c22980eb23450f1e05580cb078d02ae15682a702ca106c20886f509ca10f407981a50156116c39e8593029102ae15682a702ca104437a843d01e60694217841b09d613bc3d484d107920fa4159838b0522105c077845d0156016c105841300823e4a209d1bf1fa22aac7ea44118836105c20882ad054e03bc0b284fb0b9a093c35c81a5087a0f34117441188360ab4153841702ca0fcc209824f0e5a1042209c2ad054e059427a83fd02ea1c840ce83d702920d0c2f880f301462e4c130808288230acc15682a702ca093c280843d0c5a03cc203c45d0349101603081a5045d036e06d8fc687e70f244c083e984ea0f7e014872e851b0594074814884d709ac0d340eb8196059413f890705a6171c2fa80eb08ba2bb4316826b80020b1a0d2c1650349052e0b280b5049e10f4299828b019e0c54079814b034b017413586b88297059405a824f00ce052448d89010b8a168c30f80cf0ac21404145831504ea00a422e8081220206944da40678516033c18a89010ac20a3407780eb22020004380814b010224dc033424f82ca1bcc37483d705060d0c48080cf0ac2140430d86270b8a17341278b4d00b90f5e0b2890705a617d42d186250b8a171c20d805d01d2006416343c792021bec07885b500020f1a1e4c0ef02b901ee27281650b3a06fc3fa89b700f617ea1e3c03b03c90606480841b0636060407f911f07830dac23c43518c8e0d421dbc0070fea0bd2109c2130fa10ec600c835685f305940c282f9062a0c44067439f93260ec21cec653055e1e8c43140bf817e0dc21cdc6571c3d0e36386812a86270c4c880438b941e) (ReplayFast.packedGroup 6 0xf3409d831d01fe15740a580798d5a19f2031c04d007e059403d80a1092a101a010c19d002a013401f805b06e600040b2850f0b4601bc03e805d11220f4403d80a109ee0ae4136841b0042159c5a8405b8002013401f81651202033c25f805b09fa001c8848a6107960f0c117864903e60d3416980ef033a112a02dc0070002013400a803f02ca01ec115805b00ce1b5a02dc901007e059402e80a500b619b40378721069a0b4a02dc16500ba240400a84bf0a0217140378148809b005401f8165009a000402d89070292066c0ca8857084a018c10f83bf053e0ad406784bf22162b64280806f0b9a0172031c05b120e059402681490336000401f819510ae0d0421280150d722e4c239806701e60ad40a2405b80f201340008013002a0594031805b0c3618742cc808d0d7211cc88c81d105220024003812b07160b1c0a184d10866021a046c05b0bea0b4c2cc861d00f201340008013002a00fc0b28229044a0d341dd8009000e04ac163910909a20a4415f838b010f01047de80db1f7d016e026800102ca016c31285c5000e0b1a02dc0870d72013402d80a300c601e400a85a302ea12fc15a822d02e20efa043c04d00b6028c0318079000200542e391190366168c24c887d094d016e0318079009a00040b2805b00ba08a42e3818708b9018e0268001002a0594313862d07fa029402e800709460b1c0318501019e442c1924079809a0594043859700f2110c0464079810e162c03c8175057612fa043c04d007e05940a48351010301f44164079809a002401f800705f2000400981650b1605d403c84bf056a020402e86b9035e01bc1df863d05a60e643a98168810301340048013097e168401f8015056a059403c800705f20cec03180a300de03cc16983990fd605a2031c16500b6013415a83bf0336058c041404d802a00fc0b2816f0136021c02d805d0452089428785c701021174026859712b60f440a281190386018c20d40818b8e187c22185a2809b0594043805d007e026c02d82250a1e171c10f822902de11742cb83d100f2013408a80ab019e0b4c09080fc809b0594043805b007e026c112800d009a0eec0c2910903860202043c0a7010e026c01f83510b8e147c257816f002a0c3422e871d012e106c1d889d68287019c38e82c6814f021c28f8473095e026c0b78015007e05941a482bb014e002c002804d077a02ca053c087095e029c0018a390165029e043851f14a20032043c09b0026005401f86b9034a08a4112850f010e02cc41d86270c3e18b425984a90b460604214800b0c72029c12b8168814f05bc00a8145038619e2043c03f01361ae4112850f034a05bc00a8165000600144ad80a90032007400d804d05f2106c06781170a02157c1fb81c7061a029c3a88399010d029e37b80a7087610a2053c4230c7d026e0b281430136017400d81968137050c0018165014e186c2e3809a814f029c10f814302ca256c00980050d3605bc00a8145056a08b40bf832a832f029c0a1800302ca256c0b780150032007420d80cf022e14042af81c70cf5029e0a1800302ca0d5c35c8045076207f400d80a708360734116811702fe44620a1c16f02ca050c0d186250c5a0b5c0cb809b0b42117411480970f4a0d5a0cbc165034618b416b86250286065c1fa835713ae073488c84891059068e0a181650302065c1fa86b9008a05d42e685c70836084c0a4419782260ad4067418182de00540b282c70136171428082bf064a033c18f9108828705bc00a81650c3618742cc8149033217fc163882d0a02276c0a1416f82ca194c24c816f03020a540c3861d0b32241c0a4834703320c4c06782b5077e03cc107846e830f05940c3866d02ea106c08a8320830f114c02e84b3043106063298499081e0a141a389070b1a166420583ef0f960fb20b7c653093200fc287816f0b9e165c180416f807e194c24c801507ae0d340b28395030a004c28482f4829701bc02e41178c36171404d40ef802a241c16985c510b1019e31285cd058d018e28f84370059005601f8165002a10742ce81bf0fea241c0a48001072e215a00ac03f02ca005427584e509e2018c0008007022e016c02e80670336067422d80ee821f01047db40ef80f6063c1df407b91aa1832033c165002a13ac2728063022e01740038001007e0b4c4ba8149021e020c1ca885680c7005427284eb007e059410e806301de019c02e80190152033c0ba83730b26143a033c0ef00ce018c001821d002a139403d821d007e052c0b3c36d1139052e0b28907028e164c1dc83bd08b608ba03dc4e5007e059416981490b26116c03d40ef80ce018c001801509e21394275803f02ca0d5c1d88045036a007406781750b2628a448385fb06d6133c161863b00d30c7433d406780d2019a031c069001a018c00983b6815703a40cb87b9019d018e00a84e509d613bc0b2806900c6050c0ba8045001a0874278803f0156033c88f8311077603ac07b831d0fd21d442b881870d3503ae5128148815700fc07482d300f70db4496834c80c7003410e84f109ca00fc0b2807b045208ac111850f0b26130c260845b00ba20ec03180ab0776065c0c2820305a603f41cc8753105219f2055c223045600fc0798113019e29a418e867c80f7087401f86b90c52116c1de859303321772034c069000a01ec0f08229077a)))) (q (q (ReplayFast.packedGroup 6 0x10d47ed40ed8006370a074ce1b00063c2a06dc08501d9033e37187da819706dc10040bd85820aa2058c645101d02ae19f8122814f004c09540a583ca0472051c0090395028686b84490d1a121a04dc2a31fc5024e26b85da809301241b2408d89ae1c5a043c65f0255020e0198fb881030c2400a407f80fe02c417b407f817a0bda033c06705ed01ce1c2801480cf3ee4013c0671f2a08ec7ed803d00723d7c74a80030b3a107401380071e123f8c7e78073071605647e486f502060e4c0fa815680e73f74168887880cf3ee401e80391ebe3a54001859d083a009c003806700023c2413b8fe31f9e3cfc31e8dcf1fb63f744068101099a133c08f82111f9215542df8fdf09d20b4423e8fe10f6617ec21387cf060e2642033c0030b3a16ec20e80271e1209dc276842f1fc63f3c7ed838b09b20e1c542406380c61a0432091250029018e03186410d0205741ba8067224a196c3df406380e6018a03ec80700ed019e32081f1000a019c45d80790d5a073203dc01300523e62039c7830026190434091250f2501be0f581cc80c701bc031815d00e608a403d88bb074e406203dc0730d5a057400280670c9a01e60f886ab069619da031c07302ba08a403140778012073c12483bb058901ce232815c80df3f741c8815480d305747ca406780ce0574364801480cf11ac0338013112a106414440678c9605f420c91070dca002423281f100160c5c110822722f20624206839f00ce0fc43568235221e1eaa033c3e50a86045c0a68141221e08b2031c0410dfd01761d685590399016e00180578066385a026c1a91fc1011601a812a807f01047dc402386d21bb45a1865305560e8c079815309ce07ec0e6826d140a05d41258a290b221a1a010c6571e19007646e8676803700a47e440199f723edc6e68f3d0cd63ef200ac57102d1000e01f800306ae011401080150032033c02b83b105a60f14059801b077601da00dc0190006033c1d8835702ca015c022803f00420b4c1e280b3000e215a00cc0150042000c02286b906ae00fc03185c702ea17d416982470b4a0ef400c83b100ee02ca00cc021007e018c0018045002a1ae42e381750bea0b4c2d283bd009a091c1b582c30b2e057420d84ff0e2a117400c800114de080c51f4019807e00840018357002a1ae403180450b8e05d42fa82d30b4a0134123836b0586106c38a859709fe11741de8629003a006c51f40158042000c35c804d002a00fc312861d097e018c186844900b60064169805d083613dc0498023148218a202ec01905a6000c02e84be8033016c0108003097e0d5c026803f048e0dac2d282c3077a13dc31480190835016e0108003097e018c026803f00b611e420d824706d613dc1614063804200fc483836b0a1d016e2b284bf01960054026803f0006008435c830d089e11e41b582a101fd0086026815d0006011435c80210b8e16640ba84bf00b600040b28b9309ba1684031845d00ce10dc2af8a3e80cf013401f8003008a1ae401085c70b3205d42d0806308ba04ec02d84bf078203fa031c05b004216640018045009a00fc003866d08f212541a080fe80b701340ae805b004305940a48057120e0d04001802100c6013400186b900ae00fc27f83e707ca0b0c18c806880af000c02286b906ae240406784bf0b9a0ec40ba819d033202cc1e59100804305940a480030042015c031c41b00bb0c6c1094057920e0d1c1a081650292000c02286b906ae013401f85cd00ae03cc161827309ee01fc0ba845d0bfe20b202bc0030d72173400a83cb057218a4280861d148100860b28149000601bc1ab4003807e000c1dc8021120e0d1c2874021809a057401080630bea0b4c02e8003072a17c402b80830e660bd202ec00300c617bc2f9861d0c3e00840268165030a0eec01f805d00ce01cc067807700320b5a03bc001238101ce0ae911f0e2a1d444ab807702ba01ca03bc0411369019e0b2806680c7059403186250c4e17142e380678836017400c8165058e001c16b40638042013400183b9077a08bc03383470d020b4c0cd83a5027a008c372879480470eec1dc804d002a00fc16181448043013400183b9077a08bc1dd803f02ca09dc22788910b16165c02e8077095200640ba841b019e13dc88f4003807e05940108003028e0db41a688ab004201340ae803f02ca000c0a3836d00460d32001c0210006018c03c85ad00f501e6001804d004200540ae816500fa29b404083cb02260c7415c822f083604f41ee85010c5a157403c82d68103013403e8063004200fc0b282c301e62a9c0d2819907a2000c0b2808102ea0f74074841a810301340ae86270046019e00a803f00cd01f6031807b81d2033a033c5a30a1d018e026815d004200fc0b282d302920db41a6805b8b42008e08682f48043001c02d83730002013401f816500420b4c42b872100460ff424a866d01fd008e0b280210292000401f82d310ae163400a805b00c6000431680a5058e017428084a30572008c041406382ca00840a48001007e0b4c42b858d0e421684026815d00b629b41b9817500c60f3409d831d01fe157451f4021800205940108067029500860ce804d02ba016c148820b02ca0084040807b04d605d426883fd014a017421787730f0646fc087812a80f70084040804d02ba00fc000805b14da0dcc0b2862d00c6) (q (ReplayFast.packedGroup 6 0x14e0e08066808b00e40a040318e523f04041800b003e4022008c0110d350096019805300ba00c432b8045006a00942ce8f70804b009480240458cbe00c47ad859d00890176029805d0b3a197c01a8845014604aa02ec0310109014e018805300ba021632d8f75014620ba02ec05300623dac00f87e71109014e02989f7166e017432d8043000e093202ec01f1255014e01a80530cb6017405580b3205e4034042841d003e0324823809d0d6102ce3f3801f109102ae32d86570cbe020a02ec65b0086017400387e70499017621a84d107c6227c47688a310a6014c1ec801f10921be42d88483136e1fe41a286350b9a174426880270156028c070805d0f421c1c4d18a010cbe02e4783405d9f8e3c7c009887b0ee5014e0198889006a0174278803300620f6405984c100a6166c2ce85e31109014e1ea859f0cb6014c81740b380ba00cc018804310fe009c03286571ee2402420e852502b6196c81f85c304fe033a02ec03300ba02cc01981dd004e190c420823f0f1212e2059c03300ba14f4420405d80623dcc02e89f700ca402a02ec59d006a40b2013c05d004e02cc069c00906b50176013805d038203ac44680b3804e02cc051805d0382034c184812a81a7010402e40b3804e1bd400a864102ba0494069408381663f0202ec08301aa3f0432b805c81ab017401380a31081034e0f88bcd08ca1a743d540b3814640fa02ec05d01070fa4013405d804e019c051805d010602cc09640838106019a02ec06700ba009c05186f5082e035c3268605038a1e3c20c80d30016035202ec06700ba020e0418417004e028c37a8641001618fc06b81250c0a07140f880d50f561a7452140d782ba019a06ac027069e0e0202ec05d02b9034e1a1812080bb009c37a81030c9a1814092800900160b240bb843d00b902ce06a80268107009c0419019014b002401c80a481071a0c1068009004e1fec37a8bcc80cf020c0338e16814f00e40f2407b807a3d7a013c02700f6283402080a700f60052053c64100f6009c516868313c501ee0ae802700f6027e012900280f700944158027004a041c44c402780f6009403d809f01661ac4053802700262602059c0270ff6004c341865b0cae30b43768ffc80f7027c03d820502ba0dd44248657006638ba04fc65f0376057403c40898cbe01e603281f680db0b2c1af4065804e197c01282ec807700e41824027800e007a012c00b003f09d4012801f02ba009c01d864703e21194403821f013e14240ec807700060f6c00f802504ea05740138009007607c4232809f0a12191c403821f03b201dc00186570c11016632390fd00f100ee00f865b004a007c00487b1003e00e44234027804e009400f8033005e195c0048ea4804f009c435801e804f009400f80390012195c6fd401f804a0024013801f1bea009c00f80391c45007e01d8065004a022413a823b0012107408d80590006007c2d4808b0f8601b4069901d1d3a40947b6817b204101b608c81a108ee044a02cc27500ca00ec01280050012036c07e859d00b216ec1b884270c7a17dc26684890906138c2fc853a80b300ec07e802500ca002408d8275000a036c20e823b0112110c0a3900f1bae407474e90251e26040402c8323078a02cc0368233204101b600286e702be136c08f8395072e107c036405988861674042814d029e01640b580d710fa07440ba82c509c607720a3c03901fa09d4032803b004a001400480db083a08ec75f8ed11db239340ac87ad04fa1d8207ec025001203f208dc0050b060bec11c84c881fb034c4578e9c81b7036c22481b7005608640b984b3094a0964563403b80760092065c26706b2021a01dc03b018700241bf4087803a1192032c15d004900ee80c803b03b5009e0198025005e076a012c0250e5e02240438025004e04fc0c6803d0c421674001827700ca0a5c368406580720b542f28a83042207a2013c65f004b00947e08657004d0096012802700660e6a012c02500021a6c16f8026804b021c013814b00ca00340a3802507161ed420e809b0476086c32b8f0d02b23fda012c0250029019600680270d62052c08d8087004e019404386450195019632d865704ea3c343da8015018603f4032414b804e086c00181bc828f194c065411b89e6009e7dc8087004e0422089c5ff0b65042602b8fb8820f1a0c3268a2c810f041c0758107010e0224084813f007a19c4001837f000201046f286d31e5104260838087074d041e0438a0c81d701040954087810e010432f821a811303ac04481070072210c0754089801203ac32f808901d73d540758f4900121aa207dc41d013503de0898f3681e31ca412940eb8cb23cfa064c41d0b3a14a407585bb15a203c431581750992035c0a78149078a0424064837c81e3167408d40eb8006167431e8683099a133c07d80f101ee1ef4075414583e219442fc823f0aba284a0a1c01b200505060f28eae827b0b8c3b4866682430b9c147407180e20e644de84ce8213048408440e7865e039c33b413b8e3e09142f34123945214ac2ef411d89621b8208cc6cf08ee133a00ec01d0c8e07c43d580e704622ed208bc62d0edd0076323801d11ba039c19741159c3e000c78640ed81da368a089cf030006382a087c48f0df90436120801481ff110436e837b15a100760f6801c81fb090c1c540ef9c2e) (ReplayFast.packedGroup 6 0x9e443a90cf091609c402e888100721d6a01ac15d0c8e14242f69175006a016434180ff052500be13a8036805b002401783528057007c00c800d001206c200bc00d002e00ac32b802d209500ae00c815d001a00ac8244017802e00b400c8045a00600c60048698805b00b400c401780320574015801900a6002400c815d12fa0afc00f848b002e00c405d80331c61005e00080171d6500c602187450062374a00fc01f003205744be82af057e00240058003008601440228037800200dc02f8f6f1b921d147b9405f800200dc01c821502c21d143d640518006007c0068674803f003401e801f0802403a00fc019003e000c005800900be014401b405f800200f441f901a803f00640ae800912fa0abc001801e80a7002c00c4045805e39e2021c005003100be01c802f00a63db2013c65f0cb20054108804120fa090c4f14019804e003436c80270cbe196400c9051004e197c32c901f004e197c32c804300720104769846313c5010e00086a5004f009c021865700663f02013c0430cae3f0400c80270002010c32b8ff10086195c70f80430006003401d825e806b018c35040198032011409580b7001a010401a40458032003405b865f0382011480c4019802a0fa400c80439f72016c03d4019891e017c1f4800d00ce01b4032830906520e2c26980190066074a00cc04306ee00640198dcc803300041ff8987052200cc094801880db00340eb406787d200340eb810f00ca0fa402f806d00ce00f41848e1d00063d92036c65707d23f02033c0b700ce03b401e8dc680cf084405b83ff007a0ca41c5874509a6261c148812901ed019600083e9016e3ef401980e9007a3d8a02fc3e90671014e0018e22801b014c004800d00ba1aec32b800d00a6002402e805f006637ea02fc00d00a6002401c805d80ba195c1938ea480bb22c474e4053801a02d4029839b1c2d014e05a80331151009e7e6865700350036006815d000602d41d9800d02ba02d4012c5130cae0a0200ec4f31b9d00360018653093209940c784190806017c30d800d001225f423280af057e2b5c012801d03e2186c32982f30fc614242f683a101ce121401386eb0f2e085c3a9402780021a1c0988bcd0e76180a012d0d7019a062a006c0010ca6017c30e861b031e1264201841904ca000c05a80b7017a0e2c06f80dd00ba026c00a819f0fc600943bf80a121ae0ecc31e84d100a6003423e8a070e961d54339917905221c1448790cf135e00f4013405f84ca03643368af080bb10fc00180b50719014e29882da804b0004045812b0262270c01280411eb63efc19a8298804b00044e181311f6a022c0128b790f423f2a022c035008a266400181c8806b00d4788802d1f6d00d6029804500ba3c1c0ae80d31e36017c78f8573006a0d7470183751e2d017e069815d024a44d412a8b2f06f1017602e815d11510176157897d1151014e0008f1500a600b47de40538002265a022c0450e1a26b2022c02d1e32195c789402d82ba00ae157897c804f000478a80b51f79009619983371eb9008e32381f1179a0f3c4ac401f825e079c74c4001804600ac8d4899f0106007c32f801f011e007c32f802b0046009c0378ff7005a0e2c07d87710f420054381801f00de008c01591a90dea03ec3b88071004e3fdc016838b021a00541c1850d0e9a1d9c0918fc10646267c484890b114e24a401986651c3e15a403a83d113ee3f4c21381f908d20fe41fd83ff1ba2000424484830152123c012402d804600ac8d4841d019e0052015c01f00ca017401581bb02ba0812015c01f00ca20ac00f805d00ca00ac00482048057007c3588647005a259c0158065093500c601c8db0805b00ac02e8023003e0194013865710563f340ae80cb0c8e07c42848465028a014c130807d007a000c7bc402b803e019442440238046007c02280888047017400f80450046086a012c05f0059008e0538001003e0114279801f00da00ac01186b1008a009c0188657002a3fdc0338025083a026c01e83b3022a02b41c5803905a21a6a036c02b003e01143da405d8cbe007a018c01f0cbe007c022821b008a03aa015c6f5003e008c02282670c8a0ea4018865f005500c61dc83bb05d20bac036402b808a00ac04d841d0256117c386402b808a1914013877100ba01cc51686870056007c32b83b3007a00c2015c02b004e02c43228a2d05c606e404e80bf0b3a05d40d38743032610243094073808a005202ec04500e5008e022864700ba01e409b846d010a008c00a4085808a021402e40798c8e0174022807908da0aac0ab808585d6005203cc0450026019c037c657003d019e00f80271fee3f4c0128e1e80bb004c0228079003d0116022801f02ba009c02e806f06b20b940f8864705e611bc32b8053803e0194013905900a6412a02ec15d004e11d402e85f9061e051202ec01f00ca01144154053804a38ba022c0a300b9007e02980670016007c004804480df05740f88647003a01bc1aa83110f56021408b86e080bb0b8402e815c813b009c0f7845f0d0d02163d5811d0cf501760138647000a07c402587ab06c200741978a4309620172033c05300ce2792041c15d054a17b2033c0a3013d01762ab841480a72834013805320fa3f74009802911261e0c8448523101a19748428f2f0616421a029c0530286007c00386590561))) (q (ReplayFast.packedGroup 6 0x42c0c182910e15000e000800b02ba00247dc8fd900d204ac03f8fdb042200f47af80031e1200441c5829d09ae1e842eb919a8023193c1f590d7007213e4008847d08fe099429b400b802e002c0098019018604aa00cc041002f004c7dc80070046400a005c00b002e012c00c4017800e002c00b804b0061005e003800b0096006a005c0010016004c7ec8007003d002e00b800b000e011200bc0170017004c09a80210016191c0128fe10dde07d4081813d01e607ec23780130211009605180a52045002e394864700161344012812503e227743668b8903e2191c04a90d722f2290c04885b6804b1344009838b09a6135c7e78f09012a435c1ce400b80021ca401081350026002c1c5809b004e3cfc1da8bd1118a230c493881b005200947844029802600146e78fb901ca04044aa82cd01c603040198291050e05e40a88e170646052411d8569011a3f6a013c00b00260262012c01300b63ee2005c005001603c40f8851b17a2230c40d8027005200940529020805307c44ee80a51e25009e0528dd6804b03944aa82cd052229da010c02100263db47af80390cfd008601e802100263ee4011c0a310e5008601e8018802f004c00b401fa09e028c41b401d800e00a200cc0072005005e0038fc8800b00141b1800987be001e000800702ba00140f8864704ea003c00680170016002440381cf02660a44162801d003e21ca00bc00702ba07c400c8097002e21cc019800f10c9006600b8001000e057413a801910e60014007800d001228840058291003f00e416c4019810e057200bc00704ea003400e815d03e2191c232880704c201da003c00d000e1b4400380190f06003c32c8297002e207c867801f12224224010872f210a0ccc0138a2a803f00640038853003d005e00c800710a221d400b40218042006414b80070cba135c4e088ef0f1a031438287070ad6013c3bb8917071e43d4024402180021a94003401f90ee005e00b8812803304fc003401783aa1982003c001002e003c0068f091fb23ee47e784d5004a3d7c00380631fb600fc095868511760154217885303fe1fdc1c5890d1f29001e000800f001a3c247ec80171f9e13547dc809b000e064400f812a800f003c04d80191f2a003478482910536001c1c5401f8002003c0128f5f01363ee4199800d1e123f6400b8fcf09aa09d413d90d110ea21dc2b4881f1142015406283e30d06054421780ef029a05240b38060803300040078fb9066600347848fd9002e3f3c26a82971456084401990d103223f6c70b856904ee04aa003c00f1f72003478480171f9e015c0008fb901360ccc7ec84d5060600e434d80071e7e15f402640178002003c006801707163c247ec8fb90536135c00c812b003e15a40108f5f098a1b1404d88750d0a207c85f81ab1c2d0086000801f0ad20064095800f1fb2005c1c5800d1e123ee41c48fdb0126026c24b8056803f000400c812b001e3f6400b838b001a3c2426b829b1f7223bc2b790d1118623343cf832306660cc4472887701363d7c3828b2b0d0a1684398879b0dd63f8200cc00f007d005e007800d1e1222a400b809b018e03aa00bc8a9001e005c7ca880d00663f6c03f8e16802f000400a86e30ec6003c7ec88a906661dc43278041056e04ac12181a90276094401c8291057a13440fd869b098a434407982631ebe15a43e0400f8cbe195c00c8fc10032197c0758001003e006400b800f0cbe195c32d800d1f823ff47f88f0d00420e2c321824312ce3fdc04d880d066600cc3b98e1f047a0ee412881a9007229b4148869b04f60b7443b884b0f69008600086570cbe003400c8f0d003e3fc432d8ffd1f820a6c26b80211fa619144b3809b0666124c86887df1fed008600b801f053603e426b865b0cbe212c3a4882110ee227c3c688ed0209007e00c865f0cae3f3400c80150032197c32b8fc1003e19148718019002e003c32b865f008204ac34180b1007200f4019869b1ece387c23f8265089205d429b816d12dd007e00c865f0cae003478680010032197c32b8ff10032197c32b8fd3003e005c00c865f07fe13541f0889f119223b425d850d0076006432f89b31f6a0bc409486ef05221d3c3aa87630e0a0e2a00fc0190cbe195c7a180010032197c32b8ff1003e006432f80170e56075a00fc0190cbe003401040198002006401c800d002e057400f836703e2002c00e800906de01043d68647142a00ac5219179004616e431e8209094201ac07c8e4e80570004006815d03e2191c00c8017003e0d9c005801d001200e43d68a1500563b0472580f91cc900ae000801707fe00340ae801f06ce07c400e8019001200e409c83e1113e23b41b787ad0c8e1c143aa80e708c9007e00c8009059d006632b865b207e000400c815d03e2005c00683670016007478790071e8e402c39580f9035a400200cc2750cae196c00c903f003b05740f8800b03b20b94179897d057a0bf423240198002195c81a8657001a3c6400c8657002e4054395857e803309d40ae864703e200348bc80090016201c3f082c50776092409940178cbe195c00b8fc1002e197c00e80170cbe0bba00bc0050cae377c0028657007200246dd400d801a0064093801f00120342006c001002e00640ae897d05220034021801f08ca063c15d82bf001200ac005802d0cae00bc0238035059a) (q (ReplayFast.packedGroup 2 0x2c004815d0212000400e872f0003002c0ae8fb900820024005815d0256000404d800b02ba3ee4003801b01ea01ea000c009001605740958fb9000e006c00080811fb50006005815d0012000c7e78fb9000e006c0028001001605747dc806904221a247ec800d1e1213542df803d07163d7c0888015040e) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38444 : (runProg 6 (evenMask 217) (s38444,get4 s38444 0) p38444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h85 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s38444 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3326,(R Z7633 u85 85),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u116 Z1031 116),Z5163,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1839 u52 52),Z6022,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2437 112),Z6900,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z346,Z3572,(R Z7789 u99 99),Z346⟩,⟨Z1284,Z5423,Z1284,Z1284⟩,⟨(R (R Z2024 u99 99) u119 119),Z6230,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u113 Z2712 113),Z7080,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨(R u32 Z1418 32),Z5585,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2183,Z6440,Z2183,Z2183⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨Z738,Z4916,Z738,Z738⟩,⟨(R u32 Z1574 32),Z5749,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,Z6644,Z2319,Z2319⟩,⟨Z3132,(R Z7454 u99 99),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3420,(R (R Z7657 u85 85) u99 99),(R u67 Z176 67)⟩,⟨Z1134,Z5211,Z1134,Z1134⟩,⟨Z1905,Z6063,Z1905,Z1905⟩,⟨(R u112 Z2475 112),(R Z6972 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z380,Z3639,Z380,Z380⟩,⟨Z1330,Z5453,Z1330,Z1330⟩,⟨(R u48 Z2050 48),Z6282,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2769,(R Z7111 u85 85),Z2769,Z2769⟩⟩,⟨⟨Z614,Z3864,Z614,Z614⟩,⟨(R u96 Z1458 96),Z5625,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2210,(R (R Z6478 u85 85) u119 119),Z2210,Z2210⟩,⟨Z2994,(R Z7248 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z772,Z5007,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5823,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,Z6713,Z2341,Z2341⟩,⟨Z3163,(R (R Z7508 u85 85) u119 119),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3462,(R (R Z7684 u85 85) u119 119),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z1953,(R Z6122 u85 85),Z1953,Z1953⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7014,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3688,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1354,Z5487,Z1354,Z1354⟩,⟨Z2110,Z6322,Z2110,Z2110⟩,⟨Z2786,Z7130,Z2786,Z2786⟩⟩,⟨⟨Z648,Z3883,Z648,Z648⟩,⟨Z1502,Z5661,Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z6528,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,Z7325,Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5063,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5861,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6747,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3204,(R (R Z7574 u85 85) u119 119),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3528,(R (R Z7737 u99 99) u119 119),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5304,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1973,Z6168,Z1973,Z1973⟩,⟨(R u116 Z2665 116),(R Z7056 u85 85),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z531,Z3758,Z531,Z531⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨Z2164,Z6396,Z2164,Z2164⟩,⟨(R Z2890 u119 119),Z7149,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z695,Z4811,Z695,Z695⟩,⟨(R u32 Z1531 32),Z5721,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6574 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3078 u52 52),Z7415,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5956,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6826 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3250,(R Z7603 u99 99),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3335,(R (R Z7639 u85 85) u119 119),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5182,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u116 Z1856 116),Z6032,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2458 48),Z6916,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z356,Z3596,(R (R Z7793 u99 99) u119 119),Z356⟩,⟨(R Z1302 u81 81),Z5431,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6244,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2734,Z7087,Z2734,Z2734⟩⟩,⟨⟨Z586,Z3843,Z586,Z586⟩,⟨(R u32 Z1426 32),Z5592,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2187,(R Z6450 u85 85),Z2187,Z2187⟩,⟨Z2973,(R Z7218 u99 99),Z2973,Z2973⟩⟩,⟨⟨Z742,Z4930,Z742,Z742⟩,⟨(R u32 Z1578 32),Z5785,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3139,(R Z7459 u99 99),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z186,Z3434,(R Z7662 u85 85),Z186⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨(R (R Z1920 u69 69) u97 97),Z6072,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6978 u85 85) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z392,Z3651,Z392,Z392⟩,⟨Z1337,Z5460,Z1337,Z1337⟩,⟨(R u112 Z2065 112),Z6296,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2774,(R Z7116 u85 85),Z2774,Z2774⟩⟩,⟨⟨(R u5 Z620 5),Z3869,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z1477,Z5636,Z1477,Z1477⟩,⟨Z2219,(R Z6486 u85 85),Z2219,Z2219⟩,⟨Z2999,(R Z7257 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5831,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,Z6732,Z2345,Z2345⟩,⟨Z3176,(R Z7522 u99 99),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3467,(R Z7688 u99 99),(R u5 Z255 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5264,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1957,(R Z6134 u99 99),Z1957,Z1957⟩,⟨(R u113 Z2553 113),Z7042,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3703,Z498,Z498⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R (R Z2131 u73 73) u97 97),Z6340,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2795,Z7135,Z2795,Z2795⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4734,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1511,Z5681,Z1511,Z1511⟩,⟨(R u48 Z2253 48),Z6538,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,(R (R Z7334 u85 85) u99 99),Z3044,Z3044⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5067,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5867,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),(R Z6781 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3208,(R Z7579 u99 99),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z309,Z3536,(R Z7769 u99 99),Z309⟩,⟨(R u96 Z1238 96),Z5309,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u116 Z2669 116),Z7060,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u67 Z543 67),Z3762,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1398,Z5540,Z1398,Z1398⟩,⟨Z2168,(R Z6404 u85 85),Z2168,Z2168⟩,⟨(R u113 Z2928 113),Z7155,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z704,Z4848,Z704,Z704⟩,⟨(R u32 Z1535 32),Z5728,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R Z6590 u99 99),Z2295,Z2295⟩,⟨(R u116 Z3087 116),Z7422,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z1015 u52 52),Z5137,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1759 u97 97),Z5970,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2409 48),(R (R Z6852 u99 99) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3261 u119 119),Z7609,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3393,(R Z7644 u85 85),Z158⟩,⟨Z1102,Z5186,Z1102,Z1102⟩,⟨(R u116 Z1860 116),Z6042,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2463 48),(R Z6934 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z365,Z3616,(R Z7799 u119 119),Z365⟩,⟨Z1307,Z5435,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R Z6258 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2754,Z7092,Z2754,Z2754⟩⟩,⟨⟨Z593,Z3849,Z593,Z593⟩,⟨(R u96 Z1440 96),Z5606,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2192,(R (R Z6458 u85 85) u99 99),Z2192,Z2192⟩,⟨Z2984,(R Z7228 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z748,Z4965,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5801,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,(R Z6692 u119 119),Z2333,Z2333⟩,⟨Z3151,Z7488,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3445,(R Z7666 u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z1144 u85 85),Z5237,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1930,(R Z6088 u119 119),Z1930,Z1930⟩,⟨(R u112 Z2483 112),Z6989,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z403,Z3656,Z403,Z403⟩,⟨Z1342,Z5473,Z1342,Z1342⟩,⟨(R u112 Z2073 112),Z6308,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2778,Z7120,Z2778,Z2778⟩⟩,⟨⟨(R u5 Z627 5),Z3875,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨Z1483,Z5648,Z1483,Z1483⟩,⟨Z2234,(R Z6491 u85 85),Z2234,Z2234⟩,⟨(R u51 Z3008 51),(R Z7262 u99 99),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5055,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5837,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),Z6737,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,Z7545,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z267,Z3495,(R (R Z7701 u99 99) u119 119),Z267⟩,⟨(R u32 Z1210 32),Z5272,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1962,Z6142,Z1962,Z1962⟩,⟨(R u113 Z2557 113),Z7046,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3710,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1371,Z5504,Z1371,Z1371⟩,⟨Z2136,(R Z6356 u85 85),Z2136,Z2136⟩,⟨Z2807,(R Z7140 u99 99),Z2807,Z2807⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R Z1516 u85 85),Z5697,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),(R Z6554 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3050 u115 115),(R Z7362 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5071,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5872,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),(R Z6814 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3223,Z7592,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3557,(R Z7774 u99 99),(R u67 Z332 67)⟩,⟨(R u96 Z1245 96),Z5314,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1993,Z6192,Z1993,Z1993⟩,⟨(R u116 Z2673 116),Z7065,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u67 Z547 67),Z3813,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1402,Z5562,Z1402,Z1402⟩,⟨Z2172,(R Z6416 u99 99),Z2172,Z2172⟩,⟨(R u113 Z2936 113),Z7164,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z715,Z4875,Z715,Z715⟩,⟨(R u96 Z1549 96),Z5736,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,(R Z6600 u99 99),Z2310,Z2310⟩,⟨Z3105,(R (R Z7430 u85 85) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u116 Z1019 116),Z5142,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5983 u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6889 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7614 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3399,(R (R Z7652 u85 85) u99 99),(R u67 Z172 67)⟩,⟨Z1119,Z5203,Z1119,Z1119⟩,⟨Z1873,Z6052,Z1873,Z1873⟩,⟨(R u48 Z2471 48),Z6963,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z375,Z3620,(R Z7828 u119 119),Z375⟩,⟨Z1316,Z5439,Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z6274,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2762,(R Z7107 u85 85),Z2762,Z2762⟩⟩,⟨⟨Z606,Z3860,Z606,Z606⟩,⟨(R u96 Z1450 96),Z5614,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,(R Z6466 u85 85),Z2204,Z2204⟩,⟨Z2990,(R (R Z7234 u85 85) u119 119),Z2990,Z2990⟩⟩,⟨⟨Z763,Z4984,Z763,Z763⟩,⟨(R u96 Z1602 96),Z5810,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2337,Z6704,Z2337,Z2337⟩,⟨Z3155,(R Z7501 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3455,(R Z7679 u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1149,Z5247,Z1149,Z1149⟩,⟨Z1946,Z6102,Z1946,Z1946⟩,⟨(R u113 Z2507 113),(R (R Z7005 u99 99) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z3675,Z471,Z471⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨Z2084,(R Z6316 u99 99),Z2084,Z2084⟩,⟨Z2782,Z7125,Z2782,Z2782⟩⟩,⟨⟨Z634,Z3879,Z634,Z634⟩,⟨Z1489,Z5657,Z1489,Z1489⟩,⟨(R Z2239 u99 99),Z6508,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3026,(R Z7295 u85 85),Z3026,Z3026⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6743,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3191,(R (R Z7569 u85 85) u99 99),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z293,Z3517,(R Z7723 u119 119),Z293⟩,⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1969,Z6158,Z1969,Z1969⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7051,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1376,Z5508,Z1376,Z1376⟩,⟨Z2156,Z6376,Z2156,Z2156⟩,⟨(R Z2865 u52 52),(R Z7144 u99 99),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z679,Z4783,Z679,Z679⟩,⟨(R u32 Z1520 32),Z5706,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6564,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3073 u52 52),(R Z7393 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u67 Z968 67),Z5089,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1712,Z5922,Z1712,Z1712⟩,⟨Z2401,(R Z6821 u85 85),Z2401,Z2401⟩,⟨Z3228,(R Z7598 u99 99),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z336,Z3563,(R Z7780 u99 99),Z336⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5389,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1999,Z6216,Z1999,Z1999⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7073 u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z557,Z3826,Z557,Z557⟩,⟨Z1407,Z5580,Z1407,Z1407⟩,⟨Z2179,Z6432,Z2179,Z2179⟩,⟨Z2946,(R Z7168 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,⟨(R u96 Z1559 96),Z5745,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6620,Z2315,Z2315⟩,⟨Z3121,(R Z7440 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z1027,Z5146,Z1027,Z1027⟩,⟨(R (R Z1787 u3 3) u33 33),Z6012,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2433 112),Z6896,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7624,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3328,(R (R Z7634 u85 85) u99 99),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1036,Z5164,Z1036,Z1036⟩,⟨Z1840,Z6024,Z1840,Z1840⟩,⟨Z2453,(R Z6905 u85 85),Z2453,Z2453⟩⟩,⟨⟨(R Z350 u69 69),Z3578,(R Z7790 u99 99),(R Z350 u69 69)⟩,⟨Z1287,Z5427,Z1287,Z1287⟩,⟨(R Z2025 u99 99),Z6236,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2713 113),Z7081,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z3831,Z568,Z568⟩,⟨(R u32 Z1419 32),Z5586,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2184,Z6442,Z2184,Z2184⟩,⟨(R (R Z2968 u50 50) u57 57),Z7175,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4923,Z739,Z739⟩,⟨(R u32 Z1575 32),Z5750,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z6648,Z2326,Z2326⟩,⟨Z3133,(R Z7456 u99 99),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3424,(R (R Z7658 u85 85) u99 99),(R u67 Z177 67)⟩,⟨Z1137,Z5214,Z1137,Z1137⟩,⟨Z1911,(R Z6066 u99 99),Z1911,Z1911⟩,⟨(R u112 Z2476 112),(R (R Z6973 u85 85) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z382,Z3641,Z382,Z382⟩,⟨Z1333,Z5455,Z1333,Z1333⟩,⟨(R u112 Z2058 112),Z6284,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2770,(R Z7113 u85 85),Z2770,Z2770⟩⟩,⟨⟨Z616,Z3865,Z616,Z616⟩,⟨Z1466,Z5631,Z1466,Z1466⟩,⟨Z2211,(R (R Z6480 u85 85) u119 119),Z2211,Z2211⟩,⟨Z2995,(R Z7253 u119 119),Z2995,Z2995⟩⟩,⟨⟨Z773,Z5027,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z6718,Z2342,Z2342⟩,⟨Z3164,(R Z7509 u85 85),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z247,Z3463,(R Z7685 u85 85),Z247⟩,⟨Z1174,Z5261,Z1174,Z1174⟩,⟨Z1954,(R Z6124 u85 85),Z1954,Z1954⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7018 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3697,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1355,Z5490,Z1355,Z1355⟩,⟨Z2115,Z6332,Z2115,Z2115⟩,⟨(R u51 Z2792 51),Z7132,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z654,Z3884,Z654,Z654⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u48 Z2247 48),Z6530,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3035,(R Z7328 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z920,Z5064,Z920,Z920⟩,⟨(R u96 Z1648 96),Z5862,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6751,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3205,(R Z7575 u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3531,(R Z7738 u99 99),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z5305,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1974,Z6172,Z1974,Z1974⟩,⟨(R u116 Z2666 116),Z7057,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3759,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1390,Z5534,Z1390,Z1390⟩,⟨Z2165,Z6398,Z2165,Z2165⟩,⟨(R u113 Z2921 113),Z7150,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z697,Z4812,Z697,Z697⟩,⟨(R u32 Z1532 32),Z5723,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R Z6584 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u116 Z3080 116),Z7416,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z992,Z5122,Z992,Z992⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5960,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6828 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3256,(R Z7604 u99 99),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3337,(R Z7640 u85 85),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1095,Z5183,Z1095,Z1095⟩,⟨Z1857,Z6034,Z1857,Z1857⟩,⟨(R u48 Z2459 48),Z6919,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z357,Z3613,(R Z7794 u99 99),Z357⟩,⟨(R (R Z1304 u73 73) u81 81),Z5432,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6246 u85 85),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2748,Z7088,Z2748,Z2748⟩⟩,⟨⟨Z588,Z3845,Z588,Z588⟩,⟨(R u32 Z1430 32),Z5597,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2188,(R Z6452 u85 85),Z2188,Z2188⟩,⟨Z2976,Z7220,Z2976,Z2976⟩⟩,⟨⟨Z743,Z4932,Z743,Z743⟩,⟨(R u32 Z1579 32),Z5792,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,Z6684,Z2330,Z2330⟩,⟨Z3146,(R Z7460 u99 99),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z187,Z3436,(R (R Z7663 u85 85) u119 119),Z187⟩,⟨Z1141,Z5233,Z1141,Z1141⟩,⟨(R (R Z1922 u69 69) u97 97),Z6074,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6979 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z395,Z3652,Z395,Z395⟩,⟨Z1338,Z5461,Z1338,Z1338⟩,⟨(R u112 Z2067 112),Z6298,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2775,(R Z7117 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z621,Z3872,Z621,Z621⟩,⟨Z1479,Z5637,Z1479,Z1479⟩,⟨Z2227,(R Z6488 u85 85),Z2227,Z2227⟩,⟨(R u51 Z3004 51),(R Z7258 u99 99),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5041,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5833,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,Z6733,Z2346,Z2346⟩,⟨Z3177,(R (R Z7535 u99 99) u119 119),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z261,Z3488,(R Z7693 u119 119),Z261⟩,⟨(R Z1199 u119 119),Z5265,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1958,(R Z6136 u99 99),Z1958,Z1958⟩,⟨(R u113 Z2554 113),Z7043,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,Z3704,Z501,Z501⟩,⟨Z1359,Z5499,Z1359,Z1359⟩,⟨(R (R Z2133 u73 73) u97 97),Z6344,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2796,Z7136,Z2796,Z2796⟩⟩,⟨⟨(R Z668 u69 69),Z4737,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1513 u85 85),Z5684,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2254 48),Z6540,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3046 u115 115),(R Z7335 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z931 u81 81),Z5068,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),Z5869,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z6794 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3210,Z7583,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z310,Z3551,(R Z7771 u99 99),Z310⟩,⟨(R u96 Z1241 96),Z5310,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,(R Z6186 u85 85),Z1989,Z1989⟩,⟨(R u116 Z2670 116),Z7061,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z544,Z3763,Z544,Z544⟩,⟨Z1399,Z5541,Z1399,Z1399⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R u113 Z2930 113),Z7156,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨(R u96 Z1546 96),Z5730,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,(R Z6592 u99 99),Z2301,Z2301⟩,⟨Z3088,(R Z7423 u85 85),Z3088,Z3088⟩⟩,⟨⟨Z1016,Z5138,Z1016,Z1016⟩,⟨(R (R Z1760 u66 66) u97 97),Z5978,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),Z6885,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3262 u119 119),Z7610,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3394,(R Z7647 u85 85),Z159⟩,⟨Z1105,Z5189,Z1105,Z1105⟩,⟨(R u116 Z1863 116),Z6044,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2465 48),(R Z6937 u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z366,Z3617,Z7801,Z366⟩,⟨Z1311,Z5436,Z1311,Z1311⟩,⟨(R u48 Z2038 48),(R Z6260 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7095 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z594,Z3854,Z594,Z594⟩,⟨(R u96 Z1444 96),Z5607,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2193,(R (R Z6460 u85 85) u99 99),Z2193,Z2193⟩,⟨Z2985,(R (R Z7229 u85 85) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z749,Z4971,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5806,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2334,(R Z6696 u119 119),Z2334,Z2334⟩,⟨Z3152,(R Z7489 u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3451,(R Z7668 u85 85),(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1145 u85 85),Z5240,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨(R u112 Z2484 112),(R Z6997 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z404,Z3660,Z404,Z404⟩,⟨Z1343,Z5476,Z1343,Z1343⟩,⟨(R u112 Z2074 112),Z6310,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2779,Z7121,Z2779,Z2779⟩⟩,⟨⟨Z628,Z3876,Z628,Z628⟩,⟨Z1484,Z5649,Z1484,Z1484⟩,⟨(R Z2236 u99 99),(R Z6492 u85 85),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3009,(R Z7263 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1639 32),Z5842,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),(R Z6739 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3182,(R Z7562 u119 119),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z287,Z3496,(R Z7703 u99 99),Z287⟩,⟨(R u32 Z1212 32),Z5280,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R u113 Z2558 113),Z7048,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3715,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1372,Z5505,Z1372,Z1372⟩,⟨Z2144,(R Z6368 u99 99),Z2144,Z2144⟩,⟨Z2840,(R (R Z7141 u99 99) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z676,Z4763,Z676,Z676⟩,⟨(R Z1517 u85 85),Z5701,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2261 48),(R Z6556 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3051 u115 115),(R Z7365 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨(R u96 Z1656 96),Z5879,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),(R Z6818 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3224,(R Z7593 u119 119),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3559,(R Z7775 u99 99),(R u67 Z333 67)⟩,⟨(R u96 Z1247 96),Z5339,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1994,(R Z6200 u99 99),Z1994,Z1994⟩,⟨(R u116 Z2674 116),Z7066,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z548,Z3816,Z548,Z548⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2176,Z6418,Z2176,Z2176⟩,⟨(R u113 Z2937 113),Z7165,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z720,Z4882,Z720,Z720⟩,⟨(R u96 Z1556 96),Z5737,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6604,Z2312,Z2312⟩,⟨Z3108,(R Z7431 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u116 Z1022 116),Z5143,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1770,(R Z5996 u99 99),Z1770,Z1770⟩,⟨(R u112 Z2430 112),Z6891,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7616,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3412,(R (R Z7653 u85 85) u99 99),(R u67 Z173 67)⟩,⟨Z1120,Z5207,Z1120,Z1120⟩,⟨(R u5 Z1875 5),(R Z6054 u85 85),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u112 Z2472 112),Z6964,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z377,Z3632,(R Z7829 u119 119),Z377⟩,⟨Z1317,Z5440,Z1317,Z1317⟩,⟨(R u48 Z2045 48),Z6276,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2763,(R Z7108 u85 85),Z2763,Z2763⟩⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,⟨(R u96 Z1451 96),Z5616,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,(R Z6468 u85 85),Z2205,Z2205⟩,⟨Z2991,(R Z7235 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z764,Z4985,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5813,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,Z6708,Z2338,Z2338⟩,⟨Z3156,(R (R Z7503 u85 85) u99 99),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3456,(R Z7680 u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1160,Z5253,Z1160,Z1160⟩,⟨Z1948,Z6104,Z1948,Z1948⟩,⟨(R u113 Z2508 113),(R Z7006 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3677,Z472,Z472⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6318,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2783,Z7126,Z2783,Z2783⟩⟩,⟨⟨(R u5 Z638 5),Z3880,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z1490,Z5658,Z1490,Z1490⟩,⟨(R Z2240 u99 99),Z6516,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3028,(R Z7311 u99 99),Z3028,Z3028⟩⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5851,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z6744 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3193,(R Z7570 u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3524,(R Z7728 u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z5297,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1970,Z6160,Z1970,Z1970⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7052,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z518,Z3735,Z518,Z518⟩,⟨Z1380,Z5511,Z1380,Z1380⟩,⟨Z2158,Z6384,Z2158,Z2158⟩,⟨(R Z2866 u52 52),Z7145,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z680,Z4798,Z680,Z680⟩,⟨(R u32 Z1521 32),Z5707,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z6568,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3074 u52 52),(R Z7411 u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u67 Z970 67),Z5097,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1723,Z5934,Z1723,Z1723⟩,⟨(R u48 Z2402 48),(R Z6822 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3234,(R Z7600 u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3564,(R Z7781 u99 99),(R u67 Z343 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5414,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2001,(R Z6218 u119 119),Z2001,Z2001⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7075,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u67 Z558 67),Z3827,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1408,Z5582,Z1408,Z1408⟩,⟨Z2180,(R Z6434 u119 119),Z2180,Z2180⟩,⟨Z2958,(R Z7169 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z735,Z4903,Z735,Z735⟩,⟨(R u96 Z1560 96),Z5746,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2316,Z6624,Z2316,Z2316⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7444 u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u116 Z1028 116),Z5147,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,(R Z6014 u119 119),Z1818,Z1818⟩,⟨(R u112 Z2434 112),(R Z6897 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7627 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3331,(R Z7635 u85 85),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1044,Z5173,Z1044,Z1044⟩,⟨(R Z1843 u52 52),Z6026,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2456 48),Z6907,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z353,Z3579,(R (R Z7791 u99 99) u119 119),Z353⟩,⟨Z1293,Z5429,Z1293,Z1293⟩,⟨(R (R Z2026 u99 99) u119 119),Z6240,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u113 Z2724 113),(R Z7083 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z580,Z3832,Z580,Z580⟩,⟨(R u32 Z1420 32),Z5588,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2185,Z6444,Z2185,Z2185⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7193 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R u32 Z1576 32),Z5751,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6652,Z2327,Z2327⟩,⟨Z3134,(R (R Z7457 u99 99) u119 119),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z184,Z3430,(R (R Z7659 u85 85) u99 99),Z184⟩,⟨Z1138,Z5217,Z1138,Z1138⟩,⟨(R Z1918 u97 97),(R Z6068 u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2477 112),(R Z6974 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z383,Z3642,Z383,Z383⟩,⟨Z1335,Z5456,Z1335,Z1335⟩,⟨(R u112 Z2061 112),Z6288,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2771,(R (R Z7114 u85 85) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z617,Z3866,Z617,Z617⟩,⟨Z1472,Z5632,Z1472,Z1472⟩,⟨Z2214,(R Z6482 u85 85),Z2214,Z2214⟩,⟨Z2996,Z7255,Z2996,Z2996⟩⟩,⟨⟨Z774,Z5028,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5827,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R Z6722 u99 99),Z2343,Z2343⟩,⟨Z3165,(R Z7511 u85 85),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3464,(R Z7686 u85 85),(R u5 Z249 5)⟩,⟨(R Z1195 u85 85),Z5262,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1955,Z6130,Z1955,Z1955⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7037,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3699,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1356,Z5492,Z1356,Z1356⟩,⟨Z2121,(R Z6334 u119 119),Z2121,Z2121⟩,⟨(R u51 Z2793 51),(R Z7133 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z660,Z3885,Z660,Z660⟩,⟨Z1505,Z5671,Z1505,Z1505⟩,⟨(R u48 Z2248 48),Z6532,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3037,Z7330,Z3037,Z3037⟩⟩,⟨⟨Z922,Z5065,Z922,Z922⟩,⟨(R u96 Z1649 96),Z5864,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z6767 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3206,(R Z7576 u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z300,Z3533,(R Z7740 u99 99),Z300⟩,⟨(R u96 Z1235 96),Z5306,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1975,Z6176,Z1975,Z1975⟩,⟨(R u116 Z2667 116),Z7058,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3760,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨Z2166,Z6400,Z2166,Z2166⟩,⟨(R u113 Z2924 113),Z7153,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z702,Z4831,Z702,Z702⟩,⟨(R u32 Z1533 32),Z5724,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z6586 u99 99) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3081,Z7418,Z3081,Z3081⟩⟩,⟨⟨(R Z1013 u52 52),Z5127,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1749,Z5963,Z1749,Z1749⟩,⟨(R u48 Z2407 48),(R Z6848 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3258 u119 119),Z7605,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3339,(R Z7641 u85 85),(R (R u67 Z139 67) u99 99)⟩,⟨Z1099,Z5184,Z1099,Z1099⟩,⟨(R u116 Z1858 116),Z6036,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2461 48),(R Z6920 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z359,Z3614,(R Z7795 u99 99),Z359⟩,⟨(R (R Z1305 u73 73) u81 81),Z5433,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2030,(R Z6248 u85 85),Z2030,Z2030⟩,⟨Z2749,Z7090,Z2749,Z2749⟩⟩,⟨⟨Z590,Z3847,Z590,Z590⟩,⟨(R u32 Z1431 32),Z5601,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R Z6454 u85 85),Z2189,Z2189⟩,⟨Z2978,(R Z7223 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z746,Z4953,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5794,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,Z6686,Z2331,Z2331⟩,⟨Z3147,(R Z7464 u119 119),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3437,(R Z7664 u85 85),(R Z193 u66 66)⟩,⟨(R Z1142 u85 85),Z5234,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6076,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6980 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z400,Z3653,Z400,Z400⟩,⟨Z1339,Z5462,Z1339,Z1339⟩,⟨(R u112 Z2070 112),(R Z6302 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2776,Z7118,Z2776,Z2776⟩⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,⟨Z1480,Z5642,Z1480,Z1480⟩,⟨Z2228,(R Z6489 u85 85),Z2228,Z2228⟩,⟨Z3005,(R Z7260 u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5053,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5834,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,Z6734,Z2347,Z2347⟩,⟨Z3179,(R Z7538 u99 99),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z262,Z3491,(R Z7697 u99 99),Z262⟩,⟨(R u32 Z1206 32),Z5266,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1959,Z6138,Z1959,Z1959⟩,⟨(R u113 Z2555 113),(R Z7044 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3706,Z504,Z504⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),Z6348,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2797,(R Z7137 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4743,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1514 u85 85),Z5686,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2255 48),Z6544,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3047 u115 115),(R (R Z7339 u85 85) u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5069,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z5870,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R Z6806 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,(R Z7584 u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z320,Z3553,(R (R Z7772 u99 99) u119 119),Z320⟩,⟨(R u96 Z1242 96),Z5311,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1990,(R Z6188 u85 85),Z1990,Z1990⟩,⟨(R u116 Z2671 116),Z7063,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z545,Z3764,Z545,Z545⟩,⟨Z1400,Z5557,Z1400,Z1400⟩,⟨Z2170,Z6412,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z7157,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z706,Z4857,Z706,Z706⟩,⟨(R u96 Z1547 96),Z5731,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R Z6594 u99 99),Z2306,Z2306⟩,⟨(R u116 Z3092 116),(R (R Z7425 u85 85) u99 99),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z1017,Z5139,Z1017,Z1017⟩,⟨(R (R Z1761 u66 66) u97 97),Z5980,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),Z6886,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3264,Z7611,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3395,(R (R Z7648 u85 85) u119 119),Z160⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨(R Z1866 u99 99),Z6048,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2466 48),(R Z6959 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z372,Z3618,(R Z7813 u119 119),Z372⟩,⟨Z1314,Z5437,Z1314,Z1314⟩,⟨(R u48 Z2039 48),Z6262,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7098 u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z595,Z3858,Z595,Z595⟩,⟨(R u96 Z1445 96),Z5609,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,(R Z6462 u85 85),Z2202,Z2202⟩,⟨Z2988,(R Z7231 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z761,Z4977,Z761,Z761⟩,⟨(R u96 Z1600 96),Z5807,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,(R Z6698 u119 119),Z2335,Z2335⟩,⟨Z3153,(R Z7492 u99 99),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3452,(R (R Z7669 u85 85) u119 119),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1146 u85 85),Z5242,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨(R u112 Z2485 112),(R Z7001 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z405,Z3671,Z405,Z405⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨(R u112 Z2076 112),(R Z6314 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2780,Z7123,Z2780,Z2780⟩⟩,⟨⟨(R u5 Z632 5),Z3877,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1485,Z5650,Z1485,Z1485⟩,⟨(R Z2237 u99 99),(R Z6500 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u51 Z3017 51),(R Z7264 u99 99),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1640 32),Z5846,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2351 48),Z6740,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3184,(R Z7567 u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z288,Z3510,(R Z7704 u99 99),Z288⟩,⟨(R u32 Z1215 32),Z5284,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1966,(R Z6154 u119 119),Z1966,Z1966⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7049 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3716,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1374,Z5506,Z1374,Z1374⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,⟨(R Z2861 u52 52),(R Z7142 u99 99),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z677,Z4773,Z677,Z677⟩,⟨(R Z1518 u85 85),Z5704,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2269 112),Z6560,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3052,(R (R Z7366 u99 99) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u51 Z945 51),Z5077,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1657 96),Z5887,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),(R Z6819 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3225,Z7596,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z334,Z3560,(R Z7777 u99 99),Z334⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨Z1996,Z6202,Z1996,Z1996⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7070 u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u67 Z555 67),Z3817,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1405,Z5577,Z1405,Z1405⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨(R u113 Z2939 113),Z7166,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z721,Z4888,Z721,Z721⟩,⟨(R u96 Z1557 96),Z5743,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6612,Z2313,Z2313⟩,⟨Z3109,(R Z7432 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u116 Z1024 116),Z5144,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u51 Z1771 51),Z5998,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2431 112),(R Z6892 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7617,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3417,(R (R Z7655 u85 85) u99 99),(R u67 Z174 67)⟩,⟨Z1121,Z5208,Z1121,Z1121⟩,⟨Z1899,(R Z6056 u85 85),Z1899,Z1899⟩,⟨(R u112 Z2473 112),Z6966,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z378,Z3635,Z7848,Z378⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R Z6278 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2764,(R (R Z7109 u85 85) u99 99),Z2764,Z2764⟩⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,⟨(R u96 Z1452 96),Z5618,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,(R Z6476 u85 85),Z2208,Z2208⟩,⟨Z2992,(R Z7236 u85 85),Z2992,Z2992⟩⟩,⟨⟨Z765,Z5001,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5815,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2339,Z6710,Z2339,Z2339⟩,⟨Z3157,(R Z7504 u85 85),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3458,(R (R Z7682 u85 85) u119 119),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1161,Z5257,Z1161,Z1161⟩,⟨Z1950,Z6108,Z1950,Z1950⟩,⟨(R u113 Z2515 113),(R Z7007 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3679,Z475,Z475⟩,⟨Z1351,Z5484,Z1351,Z1351⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6319,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2784,Z7127,Z2784,Z2784⟩⟩,⟨⟨(R Z641 u9 9),Z3881,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1498,Z5659,Z1498,Z1498⟩,⟨(R Z2241 u99 99),(R Z6520 u119 119),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3029,(R Z7320 u85 85),Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5061,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5859,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6745,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3194,(R Z7571 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3525,(R Z7733 u99 99),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z5298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,Z6162,Z1971,Z1971⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7053,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z519,Z3739,Z519,Z519⟩,⟨Z1383,Z5520,Z1383,Z1383⟩,⟨Z2159,(R Z6388 u119 119),Z2159,Z2159⟩,⟨(R u116 Z2878 116),Z7147,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z692,Z4800,Z692,Z692⟩,⟨(R u32 Z1522 32),Z5712,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z6570 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3075,Z7412,Z3075,Z3075⟩⟩,⟨⟨(R u67 Z979 67),Z5100,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5938 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6824 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3235,(R (R Z7601 u99 99) u119 119),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3566,(R (R Z7787 u99 99) u119 119),(R u67 Z344 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5418,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2007,(R Z6220 u119 119),Z2007,Z2007⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7078 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z561 u73 73),Z3828,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1409,Z5583,Z1409,Z1409⟩,⟨Z2181,(R Z6436 u119 119),Z2181,Z2181⟩,⟨Z2959,Z7170,Z2959,Z2959⟩⟩,⟨⟨Z736,Z4904,Z736,Z736⟩,⟨(R u96 Z1561 96),Z5747,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2317,Z6636,Z2317,Z2317⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7449 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1029,Z5152,Z1029,Z1029⟩,⟨Z1819,(R Z6016 u119 119),Z1819,Z1819⟩,⟨(R u112 Z2435 112),Z6898,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7628 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3333,(R Z7636 u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u5 Z1050 5),Z5177,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R Z1844 u52 52),Z6030,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2457 48),(R Z6908 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z354,Z3589,(R (R Z7792 u99 99) u119 119),Z354⟩,⟨(R (R Z1301 u73 73) u81 81),Z5430,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2027 u119 119),Z6242,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7086 u99 99),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z581,Z3842,Z581,Z581⟩,⟨(R u32 Z1425 32),Z5591,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2186,Z6448,Z2186,Z2186⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7215 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z741,Z4929,Z741,Z741⟩,⟨(R u32 Z1577 32),Z5760,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R Z6676 u119 119),Z2328,Z2328⟩,⟨Z3137,(R Z7458 u99 99),Z3137,Z3137⟩⟩⟩,⟨⟨⟨Z185,Z3433,(R Z7660 u85 85),Z185⟩,⟨Z1139,Z5220,Z1139,Z1139⟩,⟨(R (R Z1919 u69 69) u97 97),Z6070,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6975 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z391,Z3644,Z391,Z391⟩,⟨Z1336,Z5459,Z1336,Z1336⟩,⟨(R u112 Z2064 112),Z6290,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2773,(R Z7115 u85 85),Z2773,Z2773⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1475,Z5634,Z1475,Z1475⟩,⟨Z2218,(R Z6484 u85 85),Z2218,Z2218⟩,⟨Z2998,Z7256,Z2998,Z2998⟩⟩,⟨⟨Z775,Z5037,Z775,Z775⟩,⟨(R u32 Z1627 32),Z5830,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2344,Z6731,Z2344,Z2344⟩,⟨Z3175,(R Z7513 u99 99),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3465,(R Z7687 u85 85),(R u5 Z251 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5263,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1956,Z6132,Z1956,Z1956⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7039,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z497,Z3701,Z497,Z497⟩,⟨Z1357,Z5493,Z1357,Z1357⟩,⟨(R Z2130 u97 97),(R Z6336 u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u51 Z2794 51),Z7134,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3886,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1508,Z5679,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6534 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3041,(R Z7332 u85 85),Z3041,Z3041⟩⟩,⟨⟨Z927,Z5066,Z927,Z927⟩,⟨(R u96 Z1650 96),Z5865,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6780,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3207,(R Z7577 u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z308,Z3534,(R Z7744 u119 119),Z308⟩,⟨(R u96 Z1236 96),Z5308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1976,Z6182,Z1976,Z1976⟩,⟨(R u116 Z2668 116),(R Z7059 u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3761,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1397,Z5538,Z1397,Z1397⟩,⟨Z2167,(R Z6402 u85 85),Z2167,Z2167⟩,⟨(R u113 Z2927 113),(R Z7154 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z703,Z4837,Z703,Z703⟩,⟨(R u32 Z1534 32),Z5727,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z6588 u99 99) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u116 Z3086 116),(R Z7419 u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z1014 u52 52),Z5133,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R u48 Z2408 48),(R Z6851 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3260,(R Z7608 u119 119),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3341,(R (R Z7643 u85 85) u99 99),Z141⟩,⟨Z1101,Z5185,Z1101,Z1101⟩,⟨Z1859,Z6040,Z1859,Z1859⟩,⟨(R u48 Z2462 48),(R Z6923 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z360,Z3615,(R Z7796 u99 99),Z360⟩,⟨(R (R Z1306 u73 73) u81 81),Z5434,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6252,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2750,(R Z7091 u119 119),Z2750,Z2750⟩⟩,⟨⟨Z591,Z3848,Z591,Z591⟩,⟨(R u32 Z1432 32),Z5603,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2191,(R (R Z6457 u85 85) u99 99),Z2191,Z2191⟩,⟨Z2983,(R Z7227 u85 85),Z2983,Z2983⟩⟩,⟨⟨Z747,Z4959,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5795,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z6688,Z2332,Z2332⟩,⟨Z3150,(R Z7485 u119 119),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3439,(R Z7665 u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1143 u85 85),Z5236,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨(R u112 Z2482 112),(R Z6988 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z401,Z3654,Z401,Z401⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R u112 Z2071 112),(R Z6304 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2777,(R Z7119 u99 99),Z2777,Z2777⟩⟩,⟨⟨(R u5 Z626 5),Z3874,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨Z1482,Z5646,Z1482,Z1482⟩,⟨Z2231,(R Z6490 u85 85),Z2231,Z2231⟩,⟨Z3006,(R (R Z7261 u99 99) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5054,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5836,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2348,(R Z6736 u85 85),Z2348,Z2348⟩,⟨Z3180,Z7543,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z263,Z3493,(R Z7698 u99 99),Z263⟩,⟨(R u32 Z1209 32),Z5267,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1960,Z6140,Z1960,Z1960⟩,⟨(R u113 Z2556 113),Z7045,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3708,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1363,Z5502,Z1363,Z1363⟩,⟨(R (R Z2135 u73 73) u97 97),Z6352,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u51 Z2805 51),(R Z7138 u99 99),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4751,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,Z5692,Z1515,Z1515⟩,⟨(R u48 Z2259 48),Z6552,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3049 u115 115),(R Z7341 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5070,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5871,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),(R Z6809 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3222,(R Z7588 u99 99),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3555,(R Z7773 u99 99),(R u67 Z331 67)⟩,⟨(R u96 Z1244 96),Z5312,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1992,Z6190,Z1992,Z1992⟩,⟨(R u116 Z2672 116),(R Z7064 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u67 Z546 67),Z3810,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1401,Z5558,Z1401,Z1401⟩,⟨Z2171,(R Z6414 u99 99),Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R Z7163 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4863,Z714,Z714⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,(R Z6596 u99 99),Z2307,Z2307⟩,⟨Z3101,(R Z7427 u85 85),Z3101,Z3101⟩⟩,⟨⟨Z1018,Z5141,Z1018,Z1018⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5982 u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),Z6887,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7613,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3397,(R Z7650 u85 85),Z161⟩,⟨Z1116,Z5197,Z1116,Z1116⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u48 Z2467 48),(R Z6962 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z374,Z3619,Z7816,Z374⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨(R u48 Z2041 48),Z6264,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7103 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z605,Z3859,Z605,Z605⟩,⟨(R u96 Z1446 96),Z5613,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R Z6464 u85 85),Z2203,Z2203⟩,⟨Z2989,(R Z7233 u85 85),Z2989,Z2989⟩⟩,⟨⟨Z762,Z4981,Z762,Z762⟩,⟨(R u96 Z1601 96),Z5809,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2336,(R Z6700 u119 119),Z2336,Z2336⟩,⟨Z3154,(R Z7497 u119 119),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3454,(R Z7671 u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1147,Z5246,Z1147,Z1147⟩,⟨Z1945,Z6098,Z1945,Z1945⟩,⟨(R u112 Z2487 112),(R Z7004 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨Z1348,Z5478,Z1348,Z1348⟩,⟨Z2083,(R Z6315 u99 99),Z2083,Z2083⟩,⟨Z2781,(R Z7124 u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u5 Z633 5),Z3878,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨Z1486,Z5651,Z1486,Z1486⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,⟨Z3018,Z7294,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5848,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6741,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3189,(R Z7568 u85 85),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z289,Z3515,(R Z7708 u119 119),Z289⟩,⟨(R u32 Z1216 32),Z5287,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,(R Z6156 u119 119),Z1968,Z1968⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7050,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R Z511 u66 66),Z3719,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1375,Z5507,Z1375,Z1375⟩,⟨Z2146,Z6372,Z2146,Z2146⟩,⟨Z2864,(R Z7143 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z678,Z4779,Z678,Z678⟩,⟨Z1519,Z5705,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z6562,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3068,(R Z7368 u99 99),Z3068,Z3068⟩⟩,⟨⟨Z967,Z5083,Z967,Z967⟩,⟨(R u96 Z1658 96),(R Z5918 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),(R (R Z6820 u85 85) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3226,(R Z7597 u99 99),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z335,Z3561,(R (R Z7778 u99 99) u119 119),Z335⟩,⟨Z1255,Z5368,Z1255,Z1255⟩,⟨Z1997,Z6208,Z1997,Z1997⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7071,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u67 Z556 67),Z3823,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1406,Z5579,Z1406,Z1406⟩,⟨Z2178,Z6424,Z2178,Z2178⟩,⟨Z2942,(R Z7167 u119 119),Z2942,Z2942⟩⟩,⟨⟨Z723,Z4900,Z723,Z723⟩,⟨(R u96 Z1558 96),Z5744,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6616 u119 119),Z2314,Z2314⟩,⟨Z3115,(R Z7435 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u116 Z1025 116),Z5145,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u51 Z1773 51),Z6004,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2432 112),Z6893,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7623 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z3418,(R (R (R Z7656 u85 85) u99 99) u119 119),(R u67 Z175 67)⟩,⟨Z1133,Z5209,Z1133,Z1133⟩,⟨Z1900,Z6062,Z1900,Z1900⟩,⟨(R u112 Z2474 112),(R Z6967 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z379,Z3637,(R Z7850 u119 119),Z379⟩,⟨Z1329,Z5442,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R Z6280 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2768,(R Z7110 u85 85),Z2768,Z2768⟩⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,⟨(R u96 Z1456 96),Z5624,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,(R (R Z6477 u85 85) u119 119),Z2209,Z2209⟩,⟨Z2993,(R Z7237 u85 85),Z2993,Z2993⟩⟩,⟨⟨Z771,Z5005,Z771,Z771⟩,⟨(R u96 Z1605 96),Z5816,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,Z6712,Z2340,Z2340⟩,⟨Z3158,(R Z7507 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3460,(R (R Z7683 u85 85) u119 119),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1164,Z5258,Z1164,Z1164⟩,⟨Z1951,Z6110,Z1951,Z1951⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7008 u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z478,Z3680,Z478,Z478⟩,⟨Z1353,Z5486,Z1353,Z1353⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6320,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2785,(R Z7128 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z647,Z3882,Z647,Z647⟩,⟨Z1499,Z5660,Z1499,Z1499⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3031,(R Z7323 u99 99),Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5062,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5860,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6746,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3202,(R Z7573 u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3527,(R Z7736 u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨Z1224,Z5303,Z1224,Z1224⟩,⟨Z1972,Z6166,Z1972,Z1972⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7054,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,⟨Z1385,Z5521,Z1385,Z1385⟩,⟨Z2162,Z6392,Z2162,Z2162⟩,⟨(R u116 Z2885 116),(R Z7148 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z694,Z4802,Z694,Z694⟩,⟨(R u32 Z1523 32),Z5720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z6572 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3077 u52 52),(R Z7414 u99 99),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5104,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5951,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6825 u85 85) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3236,(R Z7602 u99 99),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3569,(R Z7788 u99 99),(R u67 Z345 67)⟩,⟨Z1281,Z5420,Z1281,Z1281⟩,⟨Z2018,Z6224,Z2018,Z2018⟩,⟨(R u116 Z2680 116),Z7079,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨Z1411,Z5584,Z1411,Z1411⟩,⟨Z2182,Z6438,Z2182,Z2182⟩,⟨Z2962,Z7171,Z2962,Z2962⟩⟩,⟨⟨Z737,Z4910,Z737,Z737⟩,⟨(R u32 Z1573 32),Z5748,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,(R Z6640 u119 119),Z2318,Z2318⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7453 u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u116 Z1030 116),Z5160,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R u112 Z2436 112),Z6899,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3318,(R Z7629 u119 119),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38444 ok38444)
