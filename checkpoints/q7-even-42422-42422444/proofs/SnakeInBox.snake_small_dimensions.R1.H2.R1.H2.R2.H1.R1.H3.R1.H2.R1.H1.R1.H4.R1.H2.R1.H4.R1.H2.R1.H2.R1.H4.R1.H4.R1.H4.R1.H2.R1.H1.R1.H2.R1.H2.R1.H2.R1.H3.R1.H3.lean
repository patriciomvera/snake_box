import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309947) (lf 9224281872839343685702) (lf 57349)) (node (lf 12148121769) (lf 141296371531784) (lf 12148121769) (lf 12148121769)) (node (lf 48933166964805) (lf 747672311913824264) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868428) (lf 7305712375291212873748) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 42333143965709) (lf 8043492068447412797464) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 141297176838164) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966972619) (lf 666609715228344332) (lf 14966972619) (lf 14966972619)) (node (lf 1144052860663316666) (lf 7748434234160559046678) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7674638256168252850316) (lf 9371864816135868874792) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669463) (lf 1125993376136511530) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 945832895347048460) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 891803992664358950) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107194376) (lf 9372062982216054931510) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 135250735710312) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 9076599803072016171022) (lf 16980353243) (lf 16980353243)) (node (lf 3162443) (lf 891810587452407858) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543626759) (lf 8043465042451602014224) (lf 945866979402203210) (lf 1543626759)) (node (lf 10920940896786848227336) (lf 1157516373094875148) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1663051) (lf 801715507442368520) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 891794097059708948) (lf 16174948529) (lf 16174948529))) (node (node (lf 774704907479523466) (lf 7600770212876601507868) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702701) (lf 1157522970835828758) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 747674508521160716) (lf 16174948559) (lf 16174948559)) (node (lf 14093889002893577273406) (lf 891795196839772182) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 29138736029701) (lf 7527172396562072010796) (lf 29138736029701) (lf 29138736029701)) (node (lf 8120639513) (lf 108862456250436) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 6567707501054132387854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490077) (lf 91266713714726) (lf 3490077) (lf 3490077))) (node (node (lf 14698127499) (lf 9371864833728054919240) (lf 14698127499) (lf 14698127499)) (node (lf 12819292335) (lf 7453115184498247565320) (lf 12819292335) (lf 12819292335)) (node (lf 105785658223678075989245982) (lf 7748542316153569624078) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359063) (lf 909824988243640370) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110511187435657) (lf 6420241635954756255760) (lf 7785513064) (lf 110511187435657)) (node (lf 95669055742090) (lf 141296640294924) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928820162635) (lf 9076689871766028861448) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826975031351) (lf 81371109064724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43432789794823) (lf 7822338307344378200092) (lf 43432789794823) (lf 43432789794823)) (node (lf 100617462112403) (lf 91270270189606) (lf 100617462112403) (lf 100617462112403)) (node (lf 117661972979858) (lf 765688910251900940) (lf 117661972979858) (lf 117661972979858)) (node (lf 3187075) (lf 1125982378402840598) (lf 3187075) (lf 3187075))) (node (node (lf 954848893111279762) (lf 9298276000423524368428) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11585104751533025091634) (lf 945864784204152902) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885001) (lf 7748308128972945932302) (lf 16711885001) (lf 16711885001)) (node (lf 3195187) (lf 891806189405896746) (lf 3195187) (lf 3195187))) (node (node (lf 10478164998020239958036) (lf 9372026965513663807564) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105533) (lf 639585920856735752) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 1125977980356427790) (lf 1827025) (lf 1827025)) (node (lf 3178861) (lf 945864778902454340) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11476770955) (lf 7527172381168909221904) (lf 11476770955) (lf 11476770955)) (node (lf 12684992683) (lf 909815644944941070) (lf 12684992683) (lf 12684992683)) (node (lf 120960239378572) (lf 1107960283043627016) (lf 120960239378572) (lf 120960239378572)) (node (lf 113643749955258445145505848) (lf 747680009300525078) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 9371864810638310735902) (lf 1187857) (lf 1187857)) (node (lf 12148170901) (lf 801734202965245994) (lf 12148170901) (lf 12148170901)) (node (lf 990910679573217428) (lf 76973599129612) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326217) (lf 7453286337776762372134) (lf 3326217) (lf 3326217))) (node (node (lf 118208171548823) (lf 8855392017465150701620) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029098) (lf 111061479817290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356819) (lf 6567806580245934718990) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473729) (lf 909820590197129258) (lf 3473729) (lf 3473729))) (node (node (lf 10551960982613844549654) (lf 9298276025712291807322) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 47834058006599) (lf 6124994647185017716744) (lf 47834058006599) (lf 47834058006599)) (node (lf 974919) (lf 7748380189865518874644) (lf 974919) (lf 974919)) (node (lf 3342709) (lf 1126015363751493700) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 9076743949046417866822) (lf 1204363)) (node (lf 12081004712) (lf 88519813693448) (lf 12081004712) (lf 12081004712)) (node (lf 44535120437257) (lf 6567806576947399835656) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174932143) (lf 801722104780570644) (lf 16174932143) (lf 16174932143))) (node (node (lf 81000833945388945089052676) (lf 7822230218754297856024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1157540562887917588) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165199) (lf 666609717644263436) (lf 13893165199) (lf 13893165199)) (node (lf 68727732084845) (lf 9076599807470062682134) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220755) (lf 9298239969427482083368) (lf 1220755) (lf 1220755)) (node (lf 135801968418967) (lf 891810593559330866) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976631495) (lf 76973599424524) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 9224263840848648126502) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 9371864826031473524794) (lf 119307280490633) (lf 119307280490633)) (node (lf 9298010295745849426076) (lf 141303753916524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832803997) (lf 945833992576860174) (lf 14832803997) (lf 14832803997)) (node (lf 3293515) (lf 97863783186482) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 7379400270195359711248) (lf 111057923014730) (lf 4764917767)) (node (lf 97318121824393) (lf 88520081833996) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175256455500821782538) (lf 909801896486141960) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528305913909) (lf 9224263830953043476500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828892453732493) (lf 7379472334386467536924) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686313) (lf 945844442500841494) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 747674510937079820) (lf 14027432081) (lf 14027432081)) (node (lf 17114816703) (lf 7748542320551616135190) (lf 17114816703) (lf 17114816703))) (node (node (lf 46732801187861) (lf 8043699245025388494892) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 141301337702468) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 7748299121773691174926) (lf 5973401625) (lf 5973401625)) (node (lf 3457321) (lf 91267250618406) (lf 3457321) (lf 3457321))) (node (node (lf 12550660235) (lf 9298113886230101524552) (lf 12550660235) (lf 12550660235)) (node (lf 17114325167) (lf 630578722407284744) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 9076707889463073259534) (lf 14967038159) (lf 14967038159)) (node (lf 3391835) (lf 945853785262669874) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109961364504713) (lf 7822194185559232315408) (lf 137447141703784) (lf 109961364504713)) (node (lf 26941055131661) (lf 1125988426924900364) (lf 26941055131661) (lf 26941055131661)) (node (lf 59929625469003) (lf 909801898767892488) (lf 59929625469003) (lf 59929625469003)) (node (lf 140204310192311) (lf 81371645968404) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 81605370723237347941498886) (lf 9150666010240467468316) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 100067639189650) (lf 1157536166049300518) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327135158341) (lf 7305712370893166362636) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293443) (lf 6567806593440074252326) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 9371765740242601426990) (lf 1237015) (lf 1237015)) (node (lf 12685107371) (lf 108860309045318) (lf 12685107371) (lf 12685107371)) (node (lf 51133398278219) (lf 9076473702282449567758) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326259) (lf 93465736675370) (lf 3326259) (lf 3326259))) (node (node (lf 12684861589) (lf 9150666037728258162766) (lf 12684861589) (lf 12684861589)) (node (lf 1450145) (lf 5534689829625983565832) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 675621312529612820) (lf 1810641) (lf 1810641)) (node (lf 3285391) (lf 1107994367903711300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 9298077826646756917264) (lf 13624270987) (lf 13624270987)) (node (lf 12684992653) (lf 141296774479886) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534087) (lf 6272532573176966791180) (lf 52232104534087) (lf 52232104534087)) (node (lf 140754200232120) (lf 765694404588814358) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 26939175854089) (lf 9372026940224896368670) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 891806195512819754) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7748524300655548481548) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 9076599816266155704358) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 9150666023434607001652) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107771) (lf 1126010968322555978) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 7748398200965493506062) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178821) (lf 945849387216158762) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 9372063014101892137072) (lf 14966579351) (lf 14966579351)) (node (lf 4899528711) (lf 7305586267904576503816) (lf 4899528711) (lf 4899528711)) (node (lf 8121098345) (lf 9224119715764967358484) (lf 8121098345) (lf 8121098345)) (node (lf 3252619) (lf 137447141605444) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 1107994367903989830) (lf 4630585349)) (node (lf 3691307015) (lf 1157560353292206088) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485861384) (lf 7748398197666958622728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16107815086) (lf 945837291111743508) (lf 16107815086) (lf 16107815086))) (node (node (lf 95117487743115) (lf 9371864807339775852568) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 88520619098132) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 6124994649384040972300) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658288700) (lf 82470351962134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 7527055302971760164908) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 945853789087875122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1107962482066817036) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424537) (lf 909818391979180070) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161560200) (lf 9298239979323086733370) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341883) (lf 1157562559697469558) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1107963581578117134) (lf 6376087631) (lf 6376087631)) (node (lf 3162451) (lf 7453376416366379712562) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133852209159) (lf 9371648630159615164432) (lf 111058459918410) (lf 40133852209159)) (node (lf 828759099802173576) (lf 1157536164304470028) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 74774575874056) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675407238955171892) (lf 909808496374530068) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43431850270731) (lf 7600842270470639566876) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 88520753315862) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 9224119711366920847372) (lf 1728595) (lf 1728595)) (node (lf 1056893) (lf 9076707893861119770646) (lf 1056893) (lf 1056893))) (node (node (lf 10182981059645284720644) (lf 9150539918246993887276) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416524441) (lf 17247862852) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9076464695083194810382) (lf 8120901657) (lf 8120901657)) (node (lf 3244331) (lf 7305712387385840779306) (lf 3244331) (lf 3244331))) (node (node (lf 14698373259) (lf 8855392030659290234956) (lf 14698373259) (lf 14698373259)) (node (lf 96718788214909369626001440) (lf 5534662808028219293704) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 9076743918260092289038) (lf 14966972575) (lf 14966972575)) (node (lf 3408225) (lf 97864320352306) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006739467) (lf 8043564121643404345360) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 725162012908371982) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 945830695786921992) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050661371592886) (lf 6272640665065582018582) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 113810124955787) (lf 7895990176750040891422) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864371) (lf 91270270517286) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 801717706734059532) (lf 51132995510293) (lf 51132995510293)) (node (lf 3416479) (lf 7748398214159633039398) (lf 3416479) (lf 3416479))) (node (node (lf 30238247673863) (lf 9372026949020989390894) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819325107) (lf 141300532674630) (lf 12819325107) (lf 12819325107)) (node (lf 12765696389844770185298) (lf 7305658328797149446158) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183))) (node (node (lf 14832607389) (lf 9298239993616737894484) (lf 14832607389) (lf 14832607389)) (node (lf 46734412161093) (lf 666607516205088776) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 675621314945531924) (lf 2105561) (lf 2105561)) (node (lf 3457393) (lf 111057922768964) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155085) (lf 9298113855443775946768) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 1157560353694859278) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720590862) (lf 7748272099076415275020) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727731871803) (lf 765694407004733462) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849072140) (lf 8043618178033072422952) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 945849391041364010) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 9076689873965052117004) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326223) (lf 945847186716393510) (lf 3326223) (lf 3326223))) (node (node (lf 963870386017198226) (lf 9371783759039157452854) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 141301337882706) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 9076563774274997141518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293509) (lf 93465736970282) (lf 3293509) (lf 3293509))) (node (node (lf 270367) (lf 141304022384673) (lf 270367) (lf 270367)) (node (lf 12027664488512367419398) (lf 675614718144200712) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642313) (lf 7453250299084138692628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424633) (lf 135247850012740) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1006706695) (lf 5756068777307456864272) (lf 1126008766681940038) (lf 1006706695)) (node (lf 12215189671) (lf 1157506477490077708) (lf 12215189671) (lf 12215189671)) (node (lf 972891882211819656) (lf 801715505026449416) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129722695729) (lf 1107966880113000468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95118293082253) (lf 9372026936926361485336) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 747686058896179222) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 675616916899020812) (lf 5436416017) (lf 5436416017)) (node (lf 140754468946108) (lf 1125982378402545686) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14161436819) (lf 9297969755648862617644) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 141299190431794) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 9224479999337111142412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 945847188461338662) (lf 3375389) (lf 3375389))) (node (node (lf 14698143901) (lf 9372080998813587701818) (lf 14698143901) (lf 14698143901)) (node (lf 8523341855) (lf 6124949611188743929864) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 891790798524825614) (lf 8523604055) (lf 8523604055)) (node (lf 3293523) (lf 891810590539431986) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79791760533807327459983364) (lf 7526983229984559317008) (lf 1108000964973756498) (lf 79791760533807327459983364)) (node (lf 1342104577746755594) (lf 88520082128908) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 119860459298954) (lf 7748524298456525225992) (lf 119860459298954) (lf 119860459298954)) (node (lf 8121147447) (lf 945837292856688660) (lf 8121147447) (lf 8121147447))) (node (node (lf 43432789811215) (lf 9371765730346996776988) (lf 43432789811215) (lf 43432789811215)) (node (lf 168228903354419) (lf 765703206922960934) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505580115) (lf 7453250294686092181516) (lf 185823505580115) (lf 185823505580115)) (node (lf 2105597) (lf 945838392905187350) (lf 2105597) (lf 2105597))) (node (node (lf 117108525703317) (lf 9298122878036193493036) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064487979) (lf 137449758998596) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384921) (lf 6567716508253387145230) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 801734199408476202) (lf 3391789) (lf 3391789))) (node (node (lf 981886983952629898) (lf 9298140910026889052236) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 2105535) (lf 639585918440816648) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1125977980356329486) (lf 729169) (lf 729169)) (node (lf 3514795) (lf 1125997771565662258) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033287691) (lf 7822239221555506102288) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 801729253887852558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769868) (lf 74774576168968) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528440393817) (lf 7453232285785140805654) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 927828394321764490) (lf 7896044219945569435678) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11363716799950966136852) (lf 1107976778603741222) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530389) (lf 909804095509397516) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 9076563787469136674854) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 7822320306140008218676) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824107) (lf 945866983227408458) (lf 12550824107) (lf 12550824107)) (node (lf 14832853203) (lf 747675610717143054) (lf 14832853203) (lf 14832853203)) (node (lf 3350935) (lf 891806192492920874) (lf 3350935) (lf 3350935))) (node (node (lf 34636696838159) (lf 9372026971011221946454) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065542299652) (lf 666607518621007880) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9445732885817342951584) (lf 6567788569145960087572) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178869) (lf 115455700910148) (lf 3178869) (lf 3178869)))) (node (node (node (lf 42334217674763) (lf 9372080975723843518480) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879702699) (lf 1157516373631746068) (lf 11879702699) (lf 11879702699)) (node (lf 114912858267791) (lf 9076437672385918910476) (lf 114912858267791) (lf 114912858267791)) (node (lf 1702428837122097210) (lf 9224137731262988501014) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 97316511015049) (lf 7822320299542938452008) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 141298653560874) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 909804097791148044) (lf 65427317907527) (lf 65427317907527)) (node (lf 3457297) (lf 1107976775717650470) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 9298113876334496874550) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 10805411944) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 7453286324582622838798) (lf 6241820701) (lf 6241820701)) (node (lf 3424585) (lf 93466273873962) (lf 3424585) (lf 3424585))) (node (node (lf 1319071) (lf 1157506477221642248) (lf 1319071) (lf 1319071)) (node (lf 14362935495) (lf 6567788562548890320904) (lf 14362935495) (lf 14362935495)) (node (lf 68727060930637) (lf 765693308298412052) (lf 68727060930637) (lf 68727060930637)) (node (lf 3187075) (lf 909835983359918150) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3342715) (lf 945864780378947654) (lf 90117)) (node (lf 1417385) (lf 891801246032773128) (lf 1417385) (lf 1417385)) (node (lf 57729259987013) (lf 747672312182259720) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868396) (lf 7453286327881157722132) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 42334217707533) (lf 6641602569237720039448) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452199) (lf 891801246838079508) (lf 11745452199) (lf 11745452199)) (node (lf 13893197967) (lf 7305577262904345001996) (lf 13893197967) (lf 13893197967)) (node (lf 138555311210682) (lf 801723204023762966) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7674638256168252850312) (lf 9298113868637915480104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 1157562554597195818) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 9076743917160580661260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 891803992932794406) (lf 3293461) (lf 3293461))) (node (node (lf 84122774184073) (lf 9372080996614564446262) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 141303753916520) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 9224173755661961019406) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 909824986230325298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 5829873768000938803216) (lf 945866979670638666) (lf 2617368583)) (node (lf 11879653543) (lf 765700456734605324) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 801715508247674888) (lf 50033081294923) (lf 50033081294923)) (node (lf 140753663295664) (lf 891794097328144404) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 918820095555379338) (lf 7895918118056491204636) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702697) (lf 88520752922646) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 7305658327697637818380) (lf 14027448465) (lf 14027448465)) (node (lf 14093889002893308837950) (lf 891795197376643094) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 46730922074117) (lf 7600977387255553949740) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639157) (lf 141300532297796) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 666610814739972110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359007) (lf 91267250585638) (lf 3359007) (lf 3359007))) (node (node (lf 14698373277) (lf 7896161336625625464904) (lf 14698373277) (lf 14698373277)) (node (lf 12819292319) (lf 7748263089678137262088) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 909805197034340366) (lf 14967070935) (lf 14967070935)) (node (lf 3408215) (lf 909824988512075826) (lf 3408215) (lf 3408215)))) (node (node (node (lf 110512261177481) (lf 7379472327789397770256) (lf 135247849947240) (lf 110512261177481)) (node (lf 102266125508746) (lf 88520082227212) (lf 102266125508746) (lf 102266125508746)) (node (lf 51132458688581) (lf 9224263824355973709832) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 81371645935636) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863536647) (lf 9298077833243826683932) (lf 43433863536647) (lf 43433863536647)) (node (lf 102816619585683) (lf 891803996489564198) (lf 102816619585683) (lf 102816619585683)) (node (lf 119860996235410) (lf 9076563773175485513740) (lf 119860996235410) (lf 119860996235410)) (node (lf 3195139) (lf 82471157596182) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813074) (lf 9372062976718496792620) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104751533025091626) (lf 1157540566243360838) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564270233) (lf 675618016410648590) (lf 14564270233) (lf 14564270233)) (node (lf 3227955) (lf 909820588183814186) (lf 3227955) (lf 3227955))) (node (node (lf 10478164998020239958028) (lf 9298276018015710412876) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 639585921125171208) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 9224480000436622770190) (lf 2105567) (lf 2105567)) (node (lf 3244397) (lf 108858631045188) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624254603) (lf 7600977371862391160848) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 1157536164438687758) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 5460875833932270125068) (lf 1695823) (lf 1695823)) (node (lf 113643749955257345633878072) (lf 9076545764274534137878) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9346855575561) (lf 8043708244528061857822) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622741) (lf 1157522972178006058) (lf 12416622741) (lf 12416622741)) (node (lf 118761551708308) (lf 1107962482066489356) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178765) (lf 7748434242956652068902) (lf 3178765) (lf 3178765))) (node (node (lf 118209782161559) (lf 9150539922645040398388) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 111061479882826) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 765690006542303246) (lf 14967070931) (lf 14967070931)) (node (lf 3506497) (lf 909820590465564714) (lf 3506497) (lf 3506497))) (node (node (lf 10551960982613844549646) (lf 9372063002007264231514) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5302198343) (lf 6272568599774962565128) (lf 5302198343) (lf 5302198343)) (node (lf 974887) (lf 747678908983590932) (lf 974887) (lf 974887)) (node (lf 3162487) (lf 7248609348) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1196170) (lf 3473789) (lf 9224317901636362715206) (lf 1196170)) (node (lf 1368103) (lf 141296371826696) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 765686708007419912) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114456239) (lf 801722105317441556) (lf 17114456239) (lf 17114456239))) (node (node (lf 81000834017446539126980612) (lf 9371765728147973521432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 88520618999828) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 666609717912698892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329366109) (lf 891795194289618966) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 9372026945722454507560) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 891810591411847218) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 1107962482066784268) (lf 135804653068499) (lf 135804653068499)) (node (lf 3293463) (lf 7748542329347709157414) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 8855419042361449857082) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 141304022384748) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 78072305451022) (lf 16980353229) (lf 16980353229)) (node (lf 3342667) (lf 97864320057394) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 7600761199080276983824) (lf 111058459885642) (lf 4765048839)) (node (lf 101716168335497) (lf 141296639967244) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486230763086635018) (lf 945830694041976840) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727329169461) (lf 7748542319452104507412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 7822194192156302082076) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 88520753217558) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 747674511205515276) (lf 16174948553) (lf 16174948553)) (node (lf 9445881521099733975230) (lf 909809595080851478) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801122309) (lf 9150503889449974857772) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416622761) (lf 10805379140) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 666610817155891214) (lf 5973385289) (lf 5973385289)) (node (lf 3522857) (lf 1107976775718043686) (lf 3522857) (lf 3522857))) (node (node (lf 14698143883) (lf 9298239987019668127816) (lf 14698143883) (lf 14698143883)) (node (lf 17114325151) (lf 9076428662987640897544) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 945833994053369870) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 945853785531105330) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438246537) (lf 9371720687753653223440) (lf 137447141703788) (lf 109962438246537)) (node (lf 59926672416811) (lf 1157562552583929868) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 909801899304763400) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654621749462) (lf 1107966880113328148) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 81605370723245044522893318) (lf 9372026939125384740892) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102266662445202) (lf 945847192018108454) (lf 102266662445202) (lf 102266662445202)) (node (lf 46734814781461) (lf 7453286323483111211020) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 765703200681836582) (lf 3318163) (lf 3318163))) (node (node (lf 17044108140551) (lf 7896044228741662457902) (lf 17044108140551) (lf 17044108140551)) (node (lf 138001394393259) (lf 141300532576326) (lf 138001394393259) (lf 138001394393259)) (node (lf 52232909905995) (lf 6272640660667535507470) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391797) (lf 93466273546282) (lf 3391797) (lf 3391797))) (node (node (lf 14832345237) (lf 9372026966613175435342) (lf 14832345237) (lf 14832345237)) (node (lf 2105521) (lf 6124985639985762959368) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 7305586274501646270484) (lf 2105565) (lf 2105565)) (node (lf 3375473) (lf 1126008766681628740) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1400971) (lf 9371864802941729341456) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 88520216379406) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 43435743043599) (lf 639588117464072204) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 7305676347593705472022) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898505) (lf 9372080983420424912926) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508531) (lf 1157533967294447658) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254355) (lf 891789699013197836) (lf 65426915254355) (lf 65426915254355)) (node (lf 3162383) (lf 9224173768856100552742) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 9372026952319524274228) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 1157562556744679498) (lf 4094074909) (lf 4094074909)) (node (lf 14698569931) (lf 765690008958222350) (lf 14698569931) (lf 14698569931)) (node (lf 3195205) (lf 945849387484594218) (lf 3195205) (lf 3195205))) (node (node (lf 14966579343) (lf 9372081028500401651824) (lf 14966579343) (lf 14966579343)) (node (lf 5839118407) (lf 7453160220494521352200) (lf 5839118407) (lf 5839118407)) (node (lf 7584161865) (lf 6567806583544469602324) (lf 7584161865) (lf 7584161865)) (node (lf 3277175) (lf 7785513028) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1409392645) (lf 3473791) (lf 1126008766681907270) (lf 1409392645)) (node (lf 100617059377319) (lf 725157614727577612) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 765686710423339016) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654084542638) (lf 81370840334356) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 112709673787531) (lf 9150539907251877609496) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 141297177231380) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 675616914483101708) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672121417788) (lf 82470620397590) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 9297942734051098345516) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 97863514603553) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1125976880844734476) (lf 135804116164759) (lf 135804116164759)) (node (lf 3473689) (lf 9076707902657212792870) (lf 3473689) (lf 3473689))) (node (node (lf 10671595667) (lf 9372026955618059157562) (lf 10671595667) (lf 10671595667)) (node (lf 4228309023) (lf 5239505895649074839560) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 1125977980356034574) (lf 8523604059) (lf 8523604059)) (node (lf 3195219) (lf 7748524321546269409330) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541666230281) (lf 6346391609265000529936) (lf 9224480033421971603530) (lf 22541666230281)) (node (lf 1400875) (lf 945844441829752844) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 1107960283043233800) (lf 113813212455051) (lf 113813212455051)) (node (lf 2023543) (lf 9076707892761608142868) (lf 2023543) (lf 2023543))) (node (node (lf 25839664226311) (lf 8043564128240474112028) (lf 25839664226311) (lf 25839664226311)) (node (lf 16174686353) (lf 141297311449110) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 6567806579146423091212) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056889) (lf 9224281846451064619030) (lf 1056889) (lf 1056889))) (node (node (lf 10182981059645553156100) (lf 9298113870836938735660) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622825) (lf 10805477444) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9224038647673139658766) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 7453286339975785627690) (lf 3260715) (lf 3260715))) (node (node (lf 837756402579685514) (lf 9150539935839179931724) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1564861) (lf 6124958618387998687240) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 78072574181390) (lf 17114587295) (lf 17114587295)) (node (lf 3440993) (lf 1107983372787712050) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 7822230214356251344912) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 1157507577135939598) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 945830696323792904) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654554370230) (lf 6567788570245471715350) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 113811198697611) (lf 8043564129339985739806) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987412501) (lf 141298385125414) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 801717707270930444) (lf 64327672045589) (lf 64327672045589)) (node (lf 3449251) (lf 765703203097755686) (lf 3449251) (lf 3449251))) (node (node (lf 47832447000599) (lf 9371765743541136310324) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610995) (lf 1107994370789785670) (lf 138001528610995) (lf 138001528610995)) (node (lf 12765696389844770185290) (lf 7453232281387094294542) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3359035) (lf 7748524317148222898218) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 9372026969911710318676) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336097181701) (lf 7305577260705321746440) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777825) (lf 675621315213967380) (lf 1777825) (lf 1777825)) (node (lf 3482023) (lf 111058459639876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 8043744265628499492880) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637770743823) (lf 1125988427059118094) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 639588119879991308) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827243499579) (lf 765694407273168918) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 82209907429036952849072136) (lf 9297996775047603634216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 1157540564364312618) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 9224263826554996965388) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375377) (lf 91266444984358) (lf 3375377) (lf 3375377))) (node (node (lf 963870386419851410) (lf 9371846809433940754486) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 141301337915474) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9224137726864941989902) (lf 6241869909) (lf 6241869909)) (node (lf 3342661) (lf 93466273841194) (lf 3342661) (lf 3342661))) (node (node (lf 270365) (lf 725156514947497992) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 675614718681071624) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 7748398204264028389396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3449251) (lf 137447141703748) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1543577607) (lf 7526956208386795044880) (lf 1107994367904088134) (lf 1543577607)) (node (lf 12215238823) (lf 725162012774154252) (lf 12215238823) (lf 12215238823)) (node (lf 114362699792520) (lf 7305712368694143107080) (lf 114362699792520) (lf 114362699792520)) (node (lf 13577380161132188794928) (lf 1125981278890917908) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112710479126669) (lf 9372080980121890029592) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 1157516373765963798) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 675616917167456268) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609606779068) (lf 7453376400973216923670) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 97867340349490) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 5534689832924518449166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391773) (lf 945847188998209574) (lf 3391773) (lf 3391773))) (node (node (lf 12550643859) (lf 8855355999663247949896) (lf 12550643859) (lf 12550643859)) (node (lf 12819325111) (lf 6272523563778688778248) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 891790798793261070) (lf 6376054815) (lf 6376054815)) (node (lf 3342675) (lf 9076689894855773044786) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79791760605864921497911300) (lf 7822131135164449013776) (lf 1126015363751673938) (lf 79791760605864921497911300)) (node (lf 1342104577880973322) (lf 76974471839756) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 119860593516682) (lf 891787499989942280) (lf 119860593516682) (lf 119860593516682)) (node (lf 66528440148023) (lf 945837293393559572) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863553039) (lf 7527109337371195686940) (lf 43433863553039) (lf 43433863553039)) (node (lf 168229171789875) (lf 1157518573862993958) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596499) (lf 7748398199865981878284) (lf 185823505596499) (lf 185823505596499)) (node (lf 2105593) (lf 82470620692502) (lf 2105593) (lf 2105593))) (node (node (lf 117110136316053) (lf 9371909854331165917228) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 141304022384708) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 675618013994729486) (lf 14564368585) (lf 14564368585)) (node (lf 3359023) (lf 801734199945347114) (lf 3359023) (lf 3359023))) (node (node (lf 981886983818330250) (lf 9371927886321861476428) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1548473) (lf 7305550239107557474312) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 78073111085070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539297) (lf 1107983372787810354) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 9371765723749927010320) (lf 5033517067) (lf 5033517067)) (node (lf 11068532865974057410572) (lf 88520216051726) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114362968260748) (lf 1107960283043528712) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528440393785) (lf 7748380190965030502422) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 927837190414786698) (lf 7600977379558972555294) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622771) (lf 1157560355305472038) (lf 12416622771) (lf 12416622771)) (node (lf 121510330785941) (lf 945832893065232396) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 9224137740059081523238) (lf 3383707) (lf 3383707))) (node (node (lf 87421443301523) (lf 7822338320538517733428) (lf 87421443301523) (lf 87421443301523)) (node (lf 138001260109995) (lf 1157540566511796298) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853195) (lf 747675611254013966) (lf 14832853195) (lf 14832853195)) (node (lf 3375425) (lf 9076689890457726533674) (lf 3375425) (lf 3375425))) (node (node (lf 52228882882575) (lf 9372081014206750490710) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810756) (lf 666607518889443336) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 974953) (lf 747678906567671828) (lf 974953) (lf 974953)) (node (lf 3228021) (lf 115455969345604) (lf 3228021) (lf 3228021)))) (node (node (node (lf 15944059559941) (lf 7526974227183351070744) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318524477583) (lf 765700457271476244) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 6124985642184786214924) (lf 122609439695047) (lf 122609439695047)) (node (lf 1702429936633724986) (lf 801723201607843862) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 114908697059465) (lf 9371846801737359360040) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 93469293838378) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 9224281840953506480140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490065) (lf 1125991174495567910) (lf 3490065) (lf 3490065))) (node (node (lf 48929945346069) (lf 9371900852629469298742) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091067) (lf 17247862888) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 7748434229762512535566) (lf 8389369885) (lf 8389369885)) (node (lf 3457353) (lf 1107978974741299242) (lf 3457353) (lf 3457353))) (node (node (lf 1319069) (lf 725162012505718792) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 747672309497905160) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930605) (lf 9076563777573532024852) (lf 68727060930605) (lf 68727060930605)) (node (lf 3219847) (lf 909835983628353606) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 945864780647383110) (lf 90119)) (node (lf 1482921) (lf 1157533965012746248) (lf 1482921) (lf 1482921)) (node (lf 40136939708425) (lf 747672312719130632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 7748434233061047418900) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 42333143932933) (lf 7527046284777389129752) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 909815645347594260) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (node (lf 139654822838458) (lf 801723204292198422) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7674638256168252833928) (lf 9298140890235679752232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 97867339956274) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 9224317869750525509644) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 891803993469665318) (lf 3326229) (lf 3326229))) (node (node (lf 119307280507029) (lf 8043699252721969889338) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091053) (lf 141304022384744) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 891790796243107854) (lf 14832804045) (lf 14832804045)) (node (lf 3244363) (lf 945853783786160178) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 6420169578360718196752) (lf 945866980207509578) (lf 4764852231)) (node (lf 12416524455) (lf 1157518572118163468) (lf 12416524455) (lf 12416524455)) (node (lf 50032947060747) (lf 9076599799773481287688) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727597867093) (lf 891794097865015316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891648401546) (lf 8043492070646436053020) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702673) (lf 891801246972297238) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 7453232280287582666764) (lf 14027432137) (lf 14027432137)) (node (lf 17114816759) (lf 9076689879462610255894) (lf 17114816759) (lf 17114816759))) (node (node (lf 46732801155093) (lf 7822338316140471222316) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 111061479538756) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 7305577264003856629774) (lf 5973401673) (lf 5973401673)) (node (lf 3408159) (lf 1107976775717945382) (lf 3408159) (lf 3408159))) (node (node (lf 12550660243) (lf 8855392028460266979400) (lf 12550660243) (lf 12550660243)) (node (lf 17114325175) (lf 630578721601978376) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 909805197302775822) (lf 14967070927) (lf 14967070927)) (node (lf 3473751) (lf 909824989048946738) (lf 3473751) (lf 3473751)))) (node (node (node (lf 110512261243017) (lf 7527046280379342618640) (lf 137447141638248) (lf 110512261243017)) (node (lf 102266259726474) (lf 141296640360460) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928551710789) (lf 7748542312855034740744) (lf 59928551710789) (lf 59928551710789)) (node (lf 13798732086666477617206) (lf 1107966880113295380) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 43433863667727) (lf 9371864809538799108124) (lf 43433863667727) (lf 43433863667727)) (node (lf 837769598330101906) (lf 1157533967026012198) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119861130453138) (lf 9224137725765430362124) (lf 119861130453138) (lf 119861130453138)) (node (lf 3227907) (lf 1107967979624955926) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248530) (lf 9372080991117006307372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107379) (lf 108858631045153) (lf 12685107379) (lf 12685107379)) (node (lf 16711884953) (lf 675618016679084046) (lf 16711884953) (lf 16711884953)) (node (lf 3277107) (lf 945849385739649066) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663781805736230924) (lf 9372062994310682837068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 639585921662042120) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 6272568606372032331796) (lf 1826977) (lf 1826977)) (node (lf 3309933) (lf 108858899480644) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1171595) (lf 7822338300747308433424) (lf 1171595) (lf 1171595)) (node (lf 103915460059277) (lf 945844441963970574) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523139655) (lf 5534662810227242549260) (lf 44535523139655) (lf 44535523139655)) (node (lf 140754200477880) (lf 9224119716864478986262) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 26939175854093) (lf 8043735266125826129950) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058197) (lf 93469293445162) (lf 12685058197) (lf 12685058197)) (node (lf 120960574963860) (lf 1125976880844406796) (lf 120960574963860) (lf 120960574963860)) (node (lf 3244301) (lf 801732000116785190) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 9298113875234985246772) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124077) (lf 1107996569813041226) (lf 4094124077) (lf 4094124077)) (node (lf 14967070923) (lf 7305676343195658960910) (lf 14967070923) (lf 14967070923)) (node (lf 3522881) (lf 909820591002435626) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550765582) (lf 9372081016405773746266) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 43435608825863) (lf 6567716504954852261896) (lf 43435608825863) (lf 43435608825863)) (node (lf 581671) (lf 747678909252026388) (lf 581671) (lf 581671)) (node (lf 3211639) (lf 7785480260) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 108858899759174) (lf 872488965)) (node (lf 3691372583) (lf 88519813791752) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 7305676339897124077576) (lf 57729259970569) (lf 57729259970569)) (node (lf 17047617742) (lf 891794094777991188) (lf 17047617742) (lf 17047617742))) (node (node (lf 81000834017453136398098442) (lf 7822338305145354944536) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745419407) (lf 141297177133076) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 666609718449569804) (lf 1712209) (lf 1712209)) (node (lf 68727329366077) (lf 909809593067536406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 9298275998224501112872) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 909824992068845618) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 1125976880844701708) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375385) (lf 909818391173873702) (lf 3375385) (lf 3375385))) (node (node (lf 7969822190145161576596) (lf 9150566947541339553850) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 141303753916532) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 78072573886478) (lf 16980353181) (lf 16980353181)) (node (lf 3359055) (lf 1107983372787417138) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 7822122127965194256400) (lf 1107996566927245386) (lf 1122313)) (node (lf 11879653513) (lf 891801246301208588) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360156401674) (lf 74773770567688) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1675407239156768852) (lf 909808495569223700) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17043571204107) (lf 9371720694350722990108) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 141297311350806) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 747674511742386188) (lf 14027399313) (lf 14027399313)) (node (lf 2105473) (lf 909809595349286934) (lf 2105473) (lf 2105473))) (node (node (lf 10182836931263069331460) (lf 9298077842039919706156) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622745) (lf 17247830084) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 666610817424326670) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 1125991174495961126) (lf 3162411) (lf 3162411))) (node (node (lf 14698373279) (lf 9372026963314640552008) (lf 14698373279) (lf 14698373279)) (node (lf 516153) (lf 9224002615577585745928) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 945833994321805326) (lf 14967038111) (lf 14967038111)) (node (lf 3342687) (lf 945853786067976242) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109962438312073) (lf 7527055287578597376016) (lf 109962438312073) (lf 109962438312073)) (node (lf 33538124898317) (lf 725160913396727822) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 9076707886164538376200) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654621749430) (lf 1107966880113393684) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 96216999387275) (lf 9372080982320913285148) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266796662930) (lf 91270270484518) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135158293) (lf 7748434228663000907788) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326211) (lf 7305676356389798494246) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 7896125293534955274286) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 141300532609094) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195851) (lf 6567788565847425204238) (lf 67626341195851) (lf 67626341195851)) (node (lf 3424565) (lf 1107978974740906026) (lf 3424565) (lf 3424565))) (node (node (lf 12684861581) (lf 9372081009808703979598) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 6272559592575707807752) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 7453160227091591118868) (lf 1810593) (lf 1810593)) (node (lf 3408241) (lf 945866977925742660) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1663115) (lf 8043708236831480463376) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 88520216444942) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 7305550241306580729868) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827377979483) (lf 7453250300183650320406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26939175837705) (lf 7822230227550390878248) (lf 26939175837705) (lf 26939175837705)) (node (lf 65425170161715) (lf 909820594022334506) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470535) (lf 891789699281633292) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 891803990382641190) (lf 3211535) (lf 3211535))) (node (node (lf 819742003801809042) (lf 9372062981116543303732) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 115455700910113) (lf 8389107765) (lf 8389107765)) (node (lf 16846119123) (lf 765690009226657806) (lf 16846119123) (lf 16846119123)) (node (lf 3227973) (lf 945849388021465130) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627843072142) (lf 9372081032898448162936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302181895) (lf 7748308125674411048968) (lf 5302181895) (lf 5302181895)) (node (lf 8121032777) (lf 765693305077186580) (lf 8121032777) (lf 8121032777)) (node (lf 3309943) (lf 135247849947204) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 4630618117) (lf 3506559) (lf 108859436662854) (lf 4630618117)) (node (lf 100067236446375) (lf 1157503178955145228) (lf 100067236446375) (lf 100067236446375)) (node (lf 119310502125705) (lf 765686710691774472) (lf 119310502125705) (lf 119310502125705)) (node (lf 17047339182) (lf 81371108769812) (lf 17047339182) (lf 17047339182))) (node (node (lf 112710479093899) (lf 9298113859841822457880) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703087) (lf 1107974028952256532) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 7305586270103599759372) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792886373586534460) (lf 82471157268502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1466515) (lf 7822230229749414133804) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925142) (lf 97867340251186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1107962482066882572) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490073) (lf 9224281855247157641254) (lf 3490073) (lf 3490073))) (node (node (lf 10671595659) (lf 9298276008120105762874) (lf 10671595659) (lf 10671595659)) (node (lf 8523341879) (lf 5460866824533992112136) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 7453376396575170412558) (lf 6376087583) (lf 6376087583)) (node (lf 3227987) (lf 891810589734125618) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 6641539514444890226704) (lf 115455969525842) (lf 40133852274697)) (node (lf 32438747504683) (lf 1157540562351046668) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 1125974681821151240) (lf 120410282221707) (lf 120410282221707)) (node (lf 69827109511255) (lf 9224281845351552991252) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43431850270727) (lf 7527091322972686172188) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 1157560354231730198) (lf 1466419) (lf 1466419)) (node (lf 1522266157846528083) (lf 765688907030675468) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056881) (lf 945838392099880982) (lf 1056881) (lf 1056881))) (node (node (lf 117110136283283) (lf 8043744281021662281772) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 17247928388) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 6124994650483552600078) (lf 14564384969) (lf 14564384969)) (node (lf 3309867) (lf 7748434245155675324458) (lf 3309867) (lf 3309867))) (node (node (lf 981871590655541386) (lf 9371900864724097204300) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1564849) (lf 6272532570977943535624) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 78073111052302) (lf 778329) (lf 778329)) (node (lf 3473761) (lf 1125997771565629490) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033271307) (lf 7527091316375616405520) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 747686058359308302) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793849485) (lf 9076743914961557405704) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 747680006079299606) (lf 2039929) (lf 2039929))) (node (node (lf 113811198828687) (lf 7822230222052832739358) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299797) (lf 91270270582822) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 9076599801972504543244) (lf 64327135043605) (lf 64327135043605)) (node (lf 3482023) (lf 765703203366191142) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 7822257255745224917044) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325099) (lf 1157560357452955718) (lf 12819325099) (lf 12819325099)) (node (lf 121510733439179) (lf 7748380186566983991310) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391803) (lf 891806191687614506) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615890572) (lf 9298276022413756923988) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734143692805) (lf 7453151213295266594824) (lf 46734143692805) (lf 46734143692805)) (node (lf 2105553) (lf 675621315750838292) (lf 2105553) (lf 2105553)) (node (lf 3506545) (lf 1107996566926999620) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42332338626571) (lf 9372026932528314974224) (lf 42332338626571) (lf 42332338626571)) (node (lf 11142112670088899641358) (lf 725162013311025172) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 639588120148426764) (lf 14027448523) (lf 14027448523)) (node (lf 1702429936701104218) (lf 765694407810039830) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 82209907429036952849055752) (lf 9371783751342576058408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 141298653528106) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 7748542315054057996300) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408145) (lf 91266713419814) (lf 3408145) (lf 3408145))) (node (node (lf 1253401) (lf 9371864823832450269238) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 115459526393938) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 801718803561332750) (lf 6241869901) (lf 6241869901)) (node (lf 3211591) (lf 1107978974741200938) (lf 3211591) (lf 3211591))) (node (node (lf 270361) (lf 1157502079175065608) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 9076473698983914684424) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129453998121) (lf 765693307493105684) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473785) (lf 1126035154961088580) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 2617319431) (lf 7822104113566684741648) (lf 1126008766682005574) (lf 2617319431)) (node (lf 1384489) (lf 1157507577001721868) (lf 1384489) (lf 1384489)) (node (lf 118760746303624) (lf 7453286321284087955464) (lf 118760746303624) (lf 118760746303624)) (node (lf 13577380161131920359472) (lf 7453376399873705295892) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552868493) (lf 6346391615862070296604) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 765700457405693974) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 6272640659568023879692) (lf 14027448525) (lf 14027448525)) (node (lf 140754468700348) (lf 7748524306153106620438) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 29139004497941) (lf 9371765739143089799212) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 1107983375673507890) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 6124985643284297842702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440925) (lf 9076743931454231822374) (lf 3440925) (lf 3440925))) (node (node (lf 14698127507) (lf 9150503904843137646664) (lf 14698127507) (lf 14698127507)) (node (lf 12819325103) (lf 630578719186059272) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 891790799330131982) (lf 6375989279) (lf 6375989279)) (node (lf 3391829) (lf 9224263847445717893170) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 7895918111459421437968) (lf 115456506429522) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 141296640262156) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 891787500258377736) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 9076743921558627172372) (lf 8523800663) (lf 8523800663))) (node (node (lf 43432789794827) (lf 7527172387765978988572) (lf 43432789794827) (lf 43432789794827)) (node (lf 168229171806259) (lf 801732003941990438) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 765688909446594572) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105585) (lf 82471157563414) (lf 2105585) (lf 2105585))) (node (node (lf 117110136348821) (lf 9298239971626505338924) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624193450035) (lf 909835987185123398) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885013) (lf 7305586271203111387150) (lf 16711885013) (lf 16711885013)) (node (lf 3408175) (lf 9076599818465178959914) (lf 3408175) (lf 3408175))) (node (node (lf 981886983952547978) (lf 9150666036628746534988) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1548465) (lf 7453124191697502322696) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 1107963581578444814) (lf 1827037) (lf 1827037)) (node (lf 3359079) (lf 9224480020227832070194) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9597722763) (lf 7527109330774125920272) (lf 9597722763) (lf 9597722763)) (node (lf 11879686315) (lf 141296774184974) (lf 11879686315) (lf 11879686315)) (node (lf 990906280989769868) (lf 1125974681821446152) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528306077753) (lf 747680008495218710) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927837191354318991) (lf 8855355976573503766558) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058227) (lf 1125991177113255974) (lf 12685058227) (lf 12685058227)) (node (lf 120960776315090) (lf 76972793823244) (lf 120960776315090) (lf 120960776315090)) (node (lf 3178761) (lf 801731997700866086) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 8855355988668131672116) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845856947) (lf 111061479784522) (lf 16845856947) (lf 16845856947)) (node (lf 16846135515) (lf 9076545759876487626766) (lf 16846135515) (lf 16846135515)) (node (lf 3408193) (lf 9224263843047671382058) (lf 3408193) (lf 3408193))) (node (node (lf 10551816850933027094542) (lf 9298239996915272777818) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1459212463857246212) (lf 666607519426314248) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 860231) (lf 7305658332095684329492) (lf 860231) (lf 860231)) (node (lf 3277173) (lf 115456506216516) (lf 3277173) (lf 3277173)))) (node (node (node (lf 42332338626565) (lf 7822122132363240767512) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879702695) (lf 801729254290505748) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (node (lf 139654890217690) (lf 7305712376390724501526) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 97316510998665) (lf 7822338313941447966760) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107859607) (lf 141298653626410) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 945832894541742092) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 7453376409769309945894) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107210772) (lf 8043744286519220420662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 7785480225) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 801718805977251854) (lf 14832853205) (lf 14832853205)) (node (lf 3490121) (lf 1125993373519216682) (lf 3490121) (lf 3490121))) (node (node (lf 1319065) (lf 801729253485199368) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 7453232278088559411208) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 9224137730163476873236) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244411) (lf 909835984165224518) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 141837671120900) (lf 3391869) (lf 945864781184254022) (lf 141837671120900)) (node (lf 1482925) (lf 909815644542287880) (lf 1482925) (lf 1482925)) (node (lf 57729259986953) (lf 9224119709167897591816) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441399271468) (lf 801722104512135188) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 42334217805837) (lf 8043564126041450856472) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452175) (lf 945844442366623764) (lf 11745452175) (lf 11745452175)) (node (lf 122609439662223) (lf 7748299120674179547148) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072701) (lf 801723204829069334) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 9371927866530652176424) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 891810587452260385) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 76973062553612) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 9076689888258703278118) (lf 3211543) (lf 3211543))) (node (node (lf 101715094446217) (lf 9298077849736501100602) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 17247928428) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 909805195021025294) (lf 16980353237) (lf 16980353237)) (node (lf 3260747) (lf 97863514751026) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2617434119) (lf 6715317483540607893520) (lf 9076743951245441122378) (lf 2617434119)) (node (lf 11342766217) (lf 801729253753634828) (lf 11342766217) (lf 11342766217)) (node (lf 1486237360290627659) (lf 891787497708224520) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 9076689878363098628116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453707914) (lf 6641602571436743295004) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686383) (lf 909815645481811990) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 7748380185467472363532) (lf 16174948557) (lf 16174948557)) (node (lf 17114816735) (lf 9224263832052555104278) (lf 17114816735) (lf 17114816735))) (node (node (lf 29139004465157) (lf 7896125292435443646508) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639129) (lf 115459526115396) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 7453151216593801478158) (lf 8120901719) (lf 8120901719)) (node (lf 3490079) (lf 1125991174495862822) (lf 3490079) (lf 3490079))) (node (node (lf 14698143891) (lf 9150539933640156676168) (lf 14698143891) (lf 14698143891)) (node (lf 12819226783) (lf 630578721870413832) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 909805197839646734) (lf 17114587355) (lf 17114587355)) (node (lf 3359067) (lf 9076707909254282559538) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92369178460297) (lf 7600833256674315042832) (lf 135247850012776) (lf 92369178460297)) (node (lf 1417261) (lf 1107974028415385612) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 909801898499457032) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775308983) (lf 1125981278891212820) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 81604190059559036492267526) (lf 8043744272225569259548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 102266796671155) (lf 909818394999078950) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 801717704049704972) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 9224480004834669281302) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519273109) (lf 8043591159733843034158) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001394393267) (lf 108862456528966) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 675618017215954958) (lf 1794139) (lf 1794139)) (node (lf 3309875) (lf 93465468239914) (lf 3309875) (lf 3309875))) (node (node (lf 10537312397) (lf 9372081008709192351820) (lf 10537312397) (lf 10537312397)) (node (lf 2105529) (lf 9076437670186895654920) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 6567716511551922028564) (lf 1810649) (lf 1810649)) (node (lf 3342701) (lf 108859436351556) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11476787339) (lf 8855355968876922372112) (lf 11476787339) (lf 11476787339)) (node (lf 11879686285) (lf 88520216346638) (lf 11879686285) (lf 11879686285)) (node (lf 44535523139599) (lf 6124958620587021942796) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153058410315055288) (lf 6567806584643981230102) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 44531361898509) (lf 8043744273325080887326) (lf 44531361898509) (lf 44531361898509)) (node (lf 846777897163571348) (lf 141298653233194) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960776315028) (lf 7453376395475658784780) (lf 120960776315028) (lf 120960776315028)) (node (lf 3293453) (lf 801732000385220646) (lf 3293453) (lf 3293453))) (node (node (lf 118208171532435) (lf 9371900851529957670964) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124061) (lf 1157560357721391178) (lf 4094124061) (lf 4094124061)) (node (lf 16846151899) (lf 7453250295785603809294) (lf 16846151899) (lf 16846151899)) (node (lf 3547567) (lf 9076707904856236048426) (lf 3547567) (lf 3547567))) (node (node (lf 10671546511) (lf 9298276037806919712880) (lf 10671546511) (lf 10671546511)) (node (lf 5839069255) (lf 675614715459846152) (lf 5839069255) (lf 5839069255)) (node (lf 1612353544764571686) (lf 747678909788897300) (lf 1612353544764571686) (lf 1612353544764571686)) (node (lf 3228023) (lf 135247849914436) (lf 3228023) (lf 3228023))))) (node (node (node (node (lf 1409359877) (lf 3359103) (lf 108859436630086) (lf 1409359877)) (node (lf 3154436103) (lf 141296371925000) (lf 3154436103) (lf 3154436103)) (node (lf 99135754527527676485877768) (lf 7453250292487068925960) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17047617710) (lf 909808493555908628) (lf 17047617710) (lf 17047617710))) (node (node (lf 81000834017453136196747268) (lf 9298077831044803428376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 88520619032596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 9224038646573628030988) (lf 5436465225) (lf 5436465225)) (node (lf 114852675792889672658419772) (lf 945838390623371286) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237139) (lf 9372080988917983051816) (lf 1237139) (lf 1237139)) (node (lf 135801968320663) (lf 1157536166854606898) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 76973599457292) (lf 135804116164807) (lf 135804116164807)) (node (lf 3408153) (lf 909818391442309158) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161576584) (lf 9150666026733141884986) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 141304022384756) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 78073110757390) (lf 6376087639) (lf 6376087639)) (node (lf 3457359) (lf 1125997771565334578) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133315338247) (lf 8043483056850111528976) (lf 1126010965705162826) (lf 40133315338247)) (node (lf 12416524425) (lf 909815644810723340) (lf 12416524425) (lf 12416524425)) (node (lf 1486237360290619402) (lf 74774039003144) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1675405039931916340) (lf 909808495837659156) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25839664226315) (lf 7527055294175667142684) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879653521) (lf 88520753250326) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 9076545758776975998988) (lf 16174948497) (lf 16174948497)) (node (lf 1056895) (lf 909809595886157846) (lf 1056895) (lf 1056895))) (node (node (lf 10182981046451145187332) (lf 9371864818334892130348) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622837) (lf 10805411908) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 666610817961197582) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 801734196724121642) (lf 3195179) (lf 3195179))) (node (node (lf 14698373267) (lf 9372081006510169096264) (lf 14698373267) (lf 14698373267)) (node (lf 516145) (lf 5460875831733246869512) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 945833994858676238) (lf 17114587343) (lf 17114587343)) (node (lf 3375457) (lf 97863783481394) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 7600842263873569800208) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 1157506477624295438) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 945830695518486536) (lf 59929625468997) (lf 59929625468997)) (node (lf 136356019486902) (lf 1125981278891311124) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 113811198713999) (lf 7527046288075924013086) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 141298385092646) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 801717706465624076) (lf 64327672045637) (lf 64327672045637)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 8043708253324154880046) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 108862456627270) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694859) (lf 747675608032788494) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359031) (lf 1125993373518823466) (lf 3359031) (lf 3359031))) (node (node (lf 14832345229) (lf 9298122900026426048596) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 6567707497755597504520) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 7748308132271480815636) (lf 1777873) (lf 1777873)) (node (lf 3441009) (lf 111057654333508) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13624500363) (lf 8043735258429244735504) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 141296774578190) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 7453124193896525578252) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827377979451) (lf 7748398205363540017174) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 44531361882121) (lf 9371765736944066543656) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 1157536166317735978) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907539) (lf 891789699818504204) (lf 65427317907539) (lf 65427317907539)) (node (lf 3244303) (lf 909818389160558630) (lf 3244303) (lf 3244303))) (node (node (lf 963857191877664914) (lf 9372080995515052818484) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 115459526295634) (lf 4094009373) (lf 4094009373)) (node (lf 16846119115) (lf 765690009763528718) (lf 16846119115) (lf 16846119115)) (node (lf 3260741) (lf 9076743933653255077930) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 88520216551438) (lf 1318945) (lf 1318945)) (node (lf 5839052807) (lf 675614717875765256) (lf 5839052807) (lf 5839052807)) (node (lf 8121032745) (lf 7305676346494193844244) (lf 8121032745) (lf 8121032745)) (node (lf 3408249) (lf 137447141638212) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 4630683653) (lf 3539327) (lf 1107994367904022598) (lf 4630683653)) (node (lf 11678318759) (lf 725160913262510092) (lf 11678318759) (lf 11678318759)) (node (lf 118761216090310) (lf 9076563770976462258184) (lf 118761216090310) (lf 118761216090310)) (node (lf 1974385) (lf 81371645640724) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 8043744270026546003992) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 1157560354097512468) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 7748308127873434304524) (lf 7583965257) (lf 7583965257)) (node (lf 140754468946140) (lf 1107967979624628246) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1728659) (lf 9150395803058917769260) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651826838) (lf 97867340283954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1125976880844800012) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522841) (lf 945847188192903206) (lf 3522841) (lf 3522841))) (node (node (lf 12550660253) (lf 9372062984415078187066) (lf 12550660253) (lf 12550660253)) (node (lf 4228243487) (lf 5534653800828964536328) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 7748524301755060109326) (lf 6376054863) (lf 6376054863)) (node (lf 3277139) (lf 891810590002561074) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926082057) (lf 6715326490739862650896) (lf 115456506396754) (lf 40134926082057)) (node (lf 1342097980676988938) (lf 76972793536524) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 113263389532298) (lf 7453376393276635529224) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147479) (lf 945837292588253204) (lf 8121147479) (lf 8121147479))) (node (node (lf 25840603766799) (lf 7822239228152575868956) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 1125988427595989014) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823237144659) (lf 7305676342096147333132) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105599) (lf 945838392368316438) (lf 2105599) (lf 2105599))) (node (node (lf 99516339658901) (lf 8855401020266358947884) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 141303753916484) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 6272568603073497448462) (lf 16711885015) (lf 16711885015)) (node (lf 3326251) (lf 801734199140040746) (lf 3326251) (lf 3326251))) (node (node (lf 981886983952629906) (lf 8855419052257054507084) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1564833) (lf 6567680476157833232392) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1107963581578412046) (lf 761937) (lf 761937)) (node (lf 3490145) (lf 1107983372787744818) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885804043) (lf 7600878292670588829712) (lf 2885804043) (lf 2885804043)) (node (lf 11068316686594672508940) (lf 765700456868823054) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 120960239378634) (lf 74774039298056) (lf 120960239378634) (lf 120960239378634)) (node (lf 66528440393833) (lf 7305658333195195957270) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 783713206245908618) (lf 7600878300367170224158) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11363716799950966136882) (lf 141298385190950) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102762974726248130400518164) (lf 891789696731480076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3514795) (lf 765703203903062054) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044238889312262) (lf 7527172400960118521908) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16845889723) (lf 1157562556476244038) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 747675610448707598) (lf 138003542139091) (lf 138003542139091)) (node (lf 3506491) (lf 891806191956049962) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 9372081013107238862932) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 7748299118475156291592) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 6272640663966070390804) (lf 1712289) (lf 1712289)) (node (lf 3539313) (lf 1126010965704917060) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42333143932939) (lf 9372062961325334003728) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510375) (lf 747686058761961492) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448519) (lf 639588120685297676) (lf 14027448519) (lf 14027448519)) (node (lf 1702429936701104186) (lf 9076563778673043652630) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 79724190736521) (lf 7527172394363048755240) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 93469293772842) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 909804097522712588) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440913) (lf 91267250290726) (lf 3440913) (lf 3440913))) (node (node (lf 13745439023113) (lf 8855392018564662329398) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1108000967859552338) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 7305712371992677990414) (lf 8389369947) (lf 8389369947)) (node (lf 3342663) (lf 1125993373519118378) (lf 3342663) (lf 3342663))) (node (node (lf 270353) (lf 725157614459142152) (lf 270353) (lf 270353)) (node (lf 13826064583) (lf 6272640657369000624136) (lf 13826064583) (lf 13826064583)) (node (lf 66527500509225) (lf 765693307761541140) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506553) (lf 7748542346939895201862) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 4764803079) (lf 7895891089861657165840) (lf 9224480031222948347974) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 747686058225090572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118761216090248) (lf 7748434226463977652232) (lf 118761216090248) (lf 118761216090248)) (node (lf 111225898279994892218925104) (lf 7748524305053594992660) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112711552966797) (lf 7526983236581629083676) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 801729254424723478) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 6567788564747913576460) (lf 14027448521) (lf 14027448521)) (node (lf 2089087) (lf 891795196571336726) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 7527109346167288709164) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 1157560356110778418) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 6272559595874242691086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473693) (lf 9224317884044176670758) (lf 3473693) (lf 3473693))) (node (node (lf 12550643851) (lf 9298077857433082495048) (lf 12550643851) (lf 12550643851)) (node (lf 12819325087) (lf 7305541231908302716936) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 9076689875064563744782) (lf 8523603999) (lf 8523603999)) (node (lf 3424597) (lf 7748542335944778924082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001391241) (lf 8043492064049366286352) (lf 1108000964973789266) (lf 92919001391241)) (node (lf 102816082649227) (lf 88520082161676) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921925) (lf 891787500795248648) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 9224317874148572020756) (lf 8523800631) (lf 8523800631))) (node (node (lf 43433863536651) (lf 7600977378459460927516) (lf 43433863536651) (lf 43433863536651)) (node (lf 102816619602099) (lf 1157522971909570598) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 765688909715030028) (lf 120410953375891) (lf 120410953375891)) (node (lf 3162371) (lf 1107967979624923158) (lf 3162371) (lf 3162371))) (node (node (lf 810733705035423890) (lf 9372026947921477763116) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 67623924949035) (lf 1157536168196784198) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 7453160223793056235534) (lf 14564368537) (lf 14564368537)) (node (lf 3162419) (lf 9224173771055123808298) (lf 3162419) (lf 3162419))) (node (node (lf 1286173) (lf 9298239989218691383372) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 7748272096877392019464) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 1107963581578510350) (lf 1827033) (lf 1827033)) (node (lf 3506535) (lf 909835981346619460) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1155211) (lf 7896044212248988041232) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 891801246435426318) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960038027404) (lf 74774576201736) (lf 120960038027404) (lf 120960038027404)) (node (lf 113643749955258445950812216) (lf 747680008763654166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837191354310794) (lf 9298077834343338311710) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103915996995733) (lf 1157562554328760358) (lf 103915996995733) (lf 103915996995733)) (node (lf 990910679573217428) (lf 76973062258700) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211529) (lf 7305712385186817523750) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 9371864822732938641460) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845856939) (lf 141300801011786) (lf 16845856939) (lf 16845856939)) (node (lf 122610245066955) (lf 9224119712466432475150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 7748542331546732412970) (lf 3440961) (lf 3440961))) (node (node (lf 10551960966121102950414) (lf 9372026973210245202010) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1630279) (lf 9076464691784659927048) (lf 1630279) (lf 1630279)) (node (lf 860199) (lf 7453232284685629177876) (lf 860199) (lf 860199)) (node (lf 3309941) (lf 1108000964973576260) (lf 3309941) (lf 3309941)))) (node (node (node (lf 24740957921293) (lf 7895909108658213191704) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105904807) (lf 88520618704916) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 6567707499954620760076) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654890217658) (lf 7453286328980669349910) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6493974569610265067656) (lf 9298077839840896450600) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 1157560355573907498) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 945832894810177548) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178773) (lf 7748524314949199642662) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210760) (lf 9372026953419035902006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 17247928424) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 801718806245687310) (lf 14832853197) (lf 14832853197)) (node (lf 3539273) (lf 9224480015829785559082) (lf 3539273) (lf 3539273))) (node (node (lf 1319057) (lf 88519813398536) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 7748380183268449107976) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 801722102096216084) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277179) (lf 9076707920249398837318) (lf 3277179) (lf 3277179)))))))
set_option maxRecDepth 524288 in
private def p32688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab42e885cb130625fc4c0809512e6125c29785f10d1e203c44581f50642027c48e82990bf6187c3e786d30e221f3445c81808f9b1f3403886b7101e222c04a89730baa0f341e5802d006a041442d47cd8d6e1af44bf809512e6125c35d89810be21ae44c1809f123a17ec356829906e3187c3e686d10e72096e1b8825a813f1adc35e897f0d76260404a89730be21ae44c1809f224122e608d84e6813f1adc407888b03ea1af44bf894912a601c404f809d1172216c14f911f0dea1b4438d912c92a717542e584608db31b6439549498d6e203c445809512e600b401a911710b5203e34786b70d7a25fc35d8981012a25cc2f8852f0d72260c35691251292046c09d895306da0c74331880f0fdd252635b86bd12fe1ae44c19125170e17e44ba91230d1e17442e583cd078e13840c681130016025c4a451258d1e1adc35d89810d72260c2e885cb0c4e254c09d84e6a2471adc35e897f0d76260404a89730be21ae48918982a0af17441e683c720ae0632891c91d12f717ec5bd468f8d6e25ec2e585d50d6e1ae44c186bd12fe02544b9912312ea118403886bb130217c45bd85fb123a027404f885b1172449c34751238bf20f44598511b821e002a886c01107b125c6031800a812b025401685d511df174420f468f8d721adc4c183730af607dc35d89810d5a1894296866322521fba04ac5d50ba2107c35b86bd12fe1aec4c0912b0be623bc35c89830d5a448c02280431116216c0fa849b012a25d42fc868f00e203d437d86d70faa186a347c6b70d7a25fc35c89830bf20f2c1e08a410102020c45c891d2212443204ac6b70d7a25fc35d8981225617cc477804310b601144459125224617542e5809508c10966036800a812b1adc35e897f09361aec4c0853103ea1ae44c186ad00e203d437a86f70da21b4c38d8739100e1c440c0811b225a22e404f8095123a002c08b8115033617ec1b8825922362c644b8833f0d1d44b635c86b7130615ec1b981c2a2571adc35e897f0d72260c2ea85cb16f617ec2fc891d12ea1184038809d013e216c45c81f7053e15ec1b9911f0dea44a6368871b0385449e18f831d11de08044a9511f80e2027442d81f7223d449618f832111de01144455123853a0a7c477804310b544864ba85f916f5447e24d80f4a23b060438786d10e36070288dc6b70d76260435c89830ba2172c31284e112f544664048806a22f17541e683cb013a04123b8c7ab0ee12a5e54b8657151944562bd81c4a22704540055111a1321fba884c5cb079a0f0408481d49293002c522894900ca4424887c22704314436135910b80d6002a4a4cad70d6e0f2c1dc806b00ca2bf4537828f04e22522884ca6f0d6e17541e683cb141e040c071885aa1df0d74877510780b210aa882c33f20ed440e03281bca20312ec3cbc0070f2e1f2436350ff8d7a1adc30650fd86ba06ca36ec7f90db943ee28883faa1f3045c87bc065001543d62a784b8a1e71acc293858f0b7543c602f80a4a197017c86550ef822a0b32407c6d10e960b6236dc6db101e1a8a334c6bb0cd143b60ce81a10015067e0cd819f001543ae0fd837907360f3a864c3a1219143a6150826aa1cf0424872c05f001506e629d84e0836f06e400481b6a17f1af485f50e38a76107a515ca2914560f3a870c5c30b8a0f3a86fc58508b14376084800a952b2a542ed8a8a8c471af431150db8862122a86cc6bb0a8219a286bc109027d43563ae83b0a1a7000427a83f0a1a3177c66e50cf80da0fe424550cd82120b940a250cb84020292864c2cb0729431e02f80a0a18b0cfc15e50738db21eea1cac21306210c661ca83188e0f41cc38347b78dae1edc2dd46418b7e122a18cc3190c820ec4351875b1022203a861c7fb0e0d4306404874a86a7018400542c786a60c0c16350bf8956188a85ec35306060b3285dc1fd215217441e750b9838a0b6438e87f30e99062e0fe818a94f329dc53c83cea16f162c34e4ae395c62b841e750b58d52183a55dcab915760f3a841d0830e0d42ce3e48732a16314fc85450af85c204fa856c42b20cb419411c50ab83fa150c0c750a983fa063a853c4b9085a42963c28794a1471eac40046ef8fd21bba850c10d00151d4e4088752a13f0d6c122509d8d4a194a84dc6a50c191a8e35786a2a133202438d47618d6a18741d887d10fa61d8284bc6b10d6a180a360c42b0d821e0284ac7950ffb1fa43fe509380c2098c050479990221e823c6c7cb10221e32365c4b90f3218c436587dea1231cb43e0c7f90f81423e39686c18d821f0430347098f921c22846d06b085d1b163628006a117016c844c42f210f419411d473780ae09c411d46cf8d9e1cda842c7350d93001c36586c88ddb1fec37650838ff61e4a3c2c7e90f091da63b487f90e7d420682f87908dff1fe437f507f857641d425c507d8f561e6283dc7c90f2d41e6083800aa0ef12ec15e90758f321eac3a34b8d971a132459b50738ff61d02838c12515252ad61778ab48dc71fe4371506f8f921d12836c42d20d7001c3c287e90d8941a602d842ca0cf41841ec50658e6a418e3d58788a0c31e0482fc7f90ed1417635d86b70a1e192a82dc05d01ee036a82cc1190599415e088800aa0ab017400547758ff61dd2398c7e90e61414e2f18b66a0a31af435b82830c1d413e24b829d0bea1872826c3f3082d) (ReplayFast.packedGroup 6 0xa6e35b86bb0d7a27a429386b913d615ec0f9895f0d5a0a6c474859b092a16ea14dc6bd0d6e057c04a838b0352264a0adc3cd078e17440c886b70d761af44f485270f621ae44f5857b03e61ab402289ad093216ec879859b13be23a40ad888a83bb1adc35e875d0d7227ac1b981f30d7627a4356816102c623a404a831b07260ec435b86bd01ca25ac39281f312be17541e683cb01d221d408080ab03b903a635e86b705360a5c4858201127d03963ae87250e1e1ae435b86bd13d60dcc0f9895f0d7627a435685d5079a0f2c313831d1342226444885b50a4e14bc4ec89ad156605840b188e9012a0e4c1d881e50156040443a80e90d7a1adc2e883c7075e0a6c072890b03ca01144748161215103a635b86bd0d7627a4448852f135a149c4ec85b50e1e268444c831d0eba1c9435c89eb06e607cc4af86ad143a05840b188e9012a0e4c1d881e5053603a4485804513e9224635b86bd0d7627a435c89eb0c4e257c4da8a44892b12544488098937700fc0208370936b0f341e386b70d7a1aec4f4870f134222642e889b50236063418e86b913d6189c35687ef0cbe1d74392837303e6257c2ea83cb138227640b0816311d202541c981dd076202ac07289ba93831ec439286b90d6e1af44f5857b03e6257c35d89e90d5a17541e683cb0c7602540af88e90b3616ec0ef80ab01ce26ee0808874936b1adc35d86bd13d20c7435c89eb0c4e0dcc2bd81f305b21d34369871d0381268618e81f30a6204740be4989952e2a4a4c0c6bb0d6e0c1c32647298e261f4c39447cf83ea1f3a3afc10f02d91c461d8817f0ebe1fcc388495f80be444c02f800b0d6e1af402f90dd12be226408b81978d721adc35e89eb0d7627a42e885cb078e0f0417384e113a6065c4b549518d7a1adc1e583b9015609c4147895092ff046417346f783ea060407a87110fe61bda4bdc9d3027a25aa4afc95f12eb043c87249738d721adc35e89eb0d7627a4312862713a604ec4b5474f90221d3a4afc05f00160f341e385d102120632448c5d50b9622424a4c7b90e2924be2018b3709e62ca248ec0690015240635e86b7051a183a47dc10921ed1a3e0b190a88ca30dcc0e2425b84b61a3c591840716590dc635e86b706e217c432843718d7a1adc1b889ac91c3131c462c10902811b5636a86f8912301b422c488b8356002a3e7c1810f9e07123f2c7fb0fc921ae25b90750571203e2ed8b8884b71a3c206825a85af2d345b984f31711066635e86b90d6e066416b89ea8e97153c88246f5820a21d2328c5f712150dc62f988fa86db1ae435b86bb13da1af44f585d50ba2107c4d785f1006a282a19ec51b0c950b5e2fe894483331af435b819884b710145a540378d7a1aec35b89e91132242c4d685f7006e282a0eccb1f156a2b6a0ccc5f90bfe24fa0cbc62720e103c6187865081331adc35d89c50d72271c35e89c1013224042f980f112f624ba078c2070d761adc4e286bd1382026448085f30d72222c4e34099923a01c435b86bb138a1ae44e386bd13821ab404c89a1092e17c40788203125d03c614c85fb06e1026648e80710d6e1ae44e386bd13820264016804310d607dc14f849b01ea1bd4368873901e2257c100892f0bf6096a078c6b701320114448804310d61aec4e286b9138e189c0784099923a1adc35d89c50d72271c2e885cb078e0f0404c86270c4a257c4da8201032e04f427082e700be046400541978baa0f341e580a9014e01740814099923a01c435d86b7138a1ae44e385d50ba20f341e583c7032e21ac081805d01322314053857b06e608044af831d0332046c08e8948833307cc85c4099923a1adc35c89c70d7a270404c897e832f247407090cb0d6e07dc48e80710d76271435c89c70ba20f341e3895f06da0c7407888910322046c16c874d0da61c740e39115118903c635d86b7138a0c7435c89c706da1af44e0829f03ee247435683c7077214c4078811d118a017c0ec86d10e96201c16b82b5032e0ec43af86d30fe2197c319819f0016262408782b7062a02520cbc6b70d72271c356880f11c2065c0cc898913760cf42bb8690901f1adc1c7880e83b31aec35b89c5063a1ae44e3836d0d7a270414f81f70d5a1d741d8819f001626240c9838f11c103c635d86b7138a14c418e86b9138e0db435e89c109360a7c0fb891d00e21ab42e183cd07720b643a586d10dea1c3c3ae80f102fa0ec4055814903b207b4470491d8d761adc4e286b9138e1af44e085cb079a0f2c1e383c1123a17c42f989a1120225cc435897503ee2604135820112be0db450281d5118a280418e802d008a2244298811d03020b64860870e940b1aec35b89c5063a1ae44e3836d0d7a27042f989010be2268408d82d90e961b443878a05005a011444891178a620602502c3cb078e28068288230930325d435b86bd13821ae44e3897f925e17ec5c349758d6e1aec4e286bd138224742f889a10be624044b9886b0d72271c2e583cd0782189c312895f136a0804497877b118a04f40ea49738baa0f341e58043020925260c88890923b1aec35b89c50d72271c35e89c116f617ec497820711172dfc313895e90b717cc5bf480f833e26223e7c71b10121c3a3e6c6d50fa11dee0df82470bf601fc0548a408d1f281450084031415187e08b800a813f1fd43e9877a812b1af435d86b90d6e)) (q (ReplayFast.packedGroup 6 0xb435c86b70d7627b401b86ad135e125c29781db02ce226c0c18b7f151a0b64208877d0f721f5430e904f053e243c01f887885b31ae435b85d10b96135418d41678d721adc35d89ed0d5a0c844d7852f005a076c0a481f502fe1c543dc87f70cc218cc01b84970e2e1d9c3bf840f0f7617542e18a6905b216ec1d6846f09f223ac4e689db02ce096424543ad8d721adc2ea85d10b8616742cd8595139a276c4f2848b0ad6146216cc0370d721adc4d78497005a1aec4f6852f029207d4190817f0e2e1d9c3bf84110d5a1c543dc87f70cc605d41e685d50ba2172c1e584cf13ae139c0838049001604040498063138e110c5af41db8d721adc4d7802d079a170c1dc81ed11d60b6444d8b7f14d22ab40ed83ac85b30f342e883c7031a1ae435b85c30baa29a45a58109001601b416c43ad83e21ae435b86bb13da14bc01b85f1092e1ab42e885cb0b860c840a789db0a4218cc33087f10fee1fcc3dc87b30e2a16ec0c084d306e3046c18dc4e713ad0b665af848b08d6273214bc6b70d7a184a0efc7d50f721bea0e2c1ed03b623aa0e0c05f0c3d06662b8843521b9056e288816e81d703ac04c413b8f721c82072c0370d761adc4cb85f311e9025604a8831010e212a04ac081010622b201bc95f0d6e1af401b88cb012a442400581dd170d02561e0895f0b960f3435b86bd006e232c0ea86b913d61aec4f486250c4e25ea01bc95f0d721adc35e89eb0d7627a42ea83cd07960f1c1e083b9006e05240728105217621d444c8095013202044fa803312162914313896b040203ae0cc8a40812b1adc35d86bd13d217544af80950d7227ac075862521be274a075c5d512be025435b86bd07960ee41e083c7006e052407290bb11320f340828875037e283c5228177006601fc549890b127e437c100814681cb1adc35e802d01d6274c09d88990d7227ac2bd83730d7627a4298832101ca07cc88e413b806e052435c86b70d7a27ac1b9857b03e61aec4f485d1079a0f1c0c6813b023625ac0e0871d0da61d340ad40eb8d6e1aec35e89e90a5a1ae44f58625012a00dc0a483730af607cc4af86ad0baa17442e583cd078e03bc44c818d0236070438e87210da61b5c3cf880d09ae1a5422c809908a2291204ac03702921ae435b86bd13d60dcc2bd86bb13d217441e683c701d600b404a89d301de22640c6819782120962077c52d03e60c8408f911c812b1af435b809513be01b4005856b0ba2172c08484de81d71af435b809513be15ac01b814907960f1c1e083b92176226412c81150212065a04ac06d006e052435b86bd0ba2170c1e683b9012a16442ca858f139623a44ec81ed08fe187c28d409580da444c03680eb21ba00dc0a4895f0d7a1adc2e883cd078e063450c8095113103ae01b81490d7a1adc2e883cd078e0f0408d818d11320474173896a812b1adc35d86bd13d20c8429886b913d60dcc2bd81f312be1ab42ea83cd0796070438d86d10e1e1ec40c085bb005a03bc37a403792be17542e5846101d600dc04a86d10ba2172c04c81df038a0a5c08b84dc838b0254368803701d6077c04c871b0d721adc35e89eb06e615ec0f9895f0ba2172c1e583c707820ee450e81c51456290408d84450332137c518826b02260a6e037800a852f257c35e86b70baa0f341e583c10102021c43a893f020209ac12bc0670015070e0f981c283bf026440386b90d6e1af44f583730af6257c35d89e90d5a0f2c1e089d30c4a14b434a819904d6077c3ce871b0af607cc328845109ad077e4af86bd0d6e0f2c1e383c10772047c44c82970082002c43a806f010228c42228a2a81d71ae435b86bd13d6257c35d89e90baa172c4d680eb13a61894230809907a22cd20eec5d50b960f2c1e0806b00da09ac22e8199013103ae01b80950da21ce435b86bd12be0f2c1e080eb04ae089c0ef896b023a226414b800b00ca01ac0ee826b127d0a5e1e683c702361744087818c84af00dc4af86bd0d6e1aec4f485d5079a0f2c1b88aad009604040f2c0652235077e075811b006e025436887390d6e1af41008227127e07742e885cb078e0f0417384e1023243da0eec6b90d6e1af44f5837312be17541e683cb020221d403f82971442095c50a823312a103ae04a86d10e3603aa0adc627063a0b62072c5d10b9622e201bc0950da2175438d85d101d6107c35b86bd079a0f1c2e8811b0322226408e896b0baa0f2c4af810510ea26b401b80e5040201fc49f40eb8d6e1af435c89eb06e615ec074c1f30381039635b86bd0baa0f2c1e6895f020a21d435c89eb06e615ec0f985d1078e07144fa811b006a064444c40958d6e1af40f9895f0d7627a42ea85d1079a0f2c3878095113214c4190817f005a041443a8035083e26b204ac5d1079a0f1c04a818d12e62aca04ac7ef12be1adc35d86bd13d21ab42ea83cd079607744ec8527012a21d408289bb007e242c18f8a3d1382198204ac6b70d761af44f481dd13b2149c3d887250d7227ac2bd81f312be1ab407283ad063e0c6c485809502b6057c0c188e90b3616ec0f280eb01ce27d2072c7ef0d6e1af4072896b0d7627a40ee89d90a4e1ec439286b913d615ec0f9895f0d5a03a44b981830cbe18ec04a815f11d2166c2dd89c103be03ac4fa40e98eba07cc35c86b70d7a27ac1b986ad01d20ec43d883c707820a6c1c9d05705cd) (ReplayFast.packedGroup 6 0x134621d81ad01bd125e2f08b90892b428c3c444938d8e001a237c2810435110e03380de886b038c064441d8d721adc2b7867c882341442088ac50bba2b3a20dc7590de110462f285df16950ebe3c787d30f490eb62b5843a872b1f243f543938f921ffa1c7cb4b170613cc5b843718d761adc01b89e30be6241a1b7c5cb0b860db608b857085eb1af435c803713ba19bc4c541d985ea2a6c0ec82f3157d0a7635e86bb0d720a721b5c67b212a12ea18fc10f03ce05ca17ac1d905e20bd4550431b8cde19b484442d983ce037a14ec9e7121217dc4d542978ce619c401942218d7202644c3866d1309087e02d90ac83bb004c04541db909a218c062883883ab075441f80c510a1075605c80bb11a507164dc89b70bf624a20dcc2ab0201061e0c38142832706f426285ad03d9063e25782b30205060620d85cf083905f624e90da82cf12942bf85d881eb1ad430e40f183fa05840f640ef895a0402075c1fb03a9026e11e90e880830dcc349403f82c60c9c29c818c80670f041e385cb0ba20f3435b86b90066026c0338041113600fc27380eb01de275c0ea88cd02520e4c4b740418066026c033804121ba03be019809b00ce03c400540418d721adc1e685d10b960f0408d84e701d60754020409b813603ac019805d21b903ae019805d01561ae435b803701d600b407b800b10f203d40fb829f093603cc46686f3033e064c0ce8811133223ac4f28723071e16540f140eb878e0f0435b86b90ba2172c27389d70d7627b4075862912de0b9c019805d222503ae35b86b9079a0f1c2e881911136283c549817712ea2aca04dc5cb0baa03ac22c803300d2026c01686b90d6e002c88480ef119903d635c86b70ba2172c1e383c109ce275c0788129023e25bc1c9889a81e31ae435b85d10b96139c4eb86bb13da0f1c1e08a93150218a4264896f12fe2a22077c6b90d6e1aec4f683cd0ba2172c1e383c1022a043c084818d09ce0b9c44d89d712de15e41b580ee81d700cc35c86b707960f044e3826b128a03ac04388cd221243da04dc6b90d6e0f342ea83cb0782041443c895304d61adc35c89c7128a020c075409385020912020c9d7023e233201fd0dd00ca00ce35c86b70d7627b401b83cd0baa0f2c020810310f2024c019803f135e17c453480e312ea28f201fc5d5008223ba019c0930d6e1ae42ea83cb079a0104081887903ee03d408d803f07be17442e183c70772063c0f6889b11d600d401989af121e026c1f989cd052e02e4529814d13060e54109810b05c20a3c005823f2191026e35c86b70d7627b4298832113b6053c2cd8ab302fa1c3440887a109f6195c5564093808200fc35c86b7079a17441e3809b031e024c44d409b941e1ae435b86bb13da00dc1e583c7141617cc32b890f142208c428b80f081271adc35c85d507960f34020810306da21e2020c0f502361ae435b86bb13da00dc016809302ce026c0218041121e226c2f9831f03b607d429887290301026e049809b02ce00b407a811b0d721adc35d89ed006e1ab443c81f7037217cc487804511360c8429881810dee1c543dc87d50c3601c435c86b70baa172c0ee8461119a02044e341b98d6e1ae443c81f70126026c0b3802d01ea046c35d89ed006e1ab430e87d10fae1f4c3b387130e56076c487804511360c8488b4093805a00fc1ef86b90d6e1aec4f680370d5a26bc24b85f10a5e103c5bf877d0f721f540498879053e1872049c6b90d6e26bc07a83cd0baa0f2c08081b9006e1ae435b86bb13da17c42e885cb165a137404989d6837303d408690e4812700dc35c86b70d7627b42f883d10992271c5b88093214103d601f86b90d6e1aec4f68037079a17541e580f510f2040c0dc89af0be208845bf41b98d721adc35d89ed006e010c110885b121d03d601f86b90d6e1aec4f68037079a17442e583c1037203d40ea88cd09ce08844eb8b7f1526291409485f300fe25bc4878201128903d6016803709360a7c0fb803f07be1ae435b86bb13da01c407a86fd0df21d9c3e987bb0efe1c4c0e289af0be214bc20741c5805a00fc35c86b70d7627b401b86ad079a17442e585c30772139c4eb852d043e08845378b7f166a17cc268890f0b76011444d8975064207140bf42218d721adc35d89ed0ba2172c27389d7043e133416c8b29165a195c82e8b36843f2a4c54089890992417454441b9807e1ae435b83cd0ba20f1c0c8889b044206e44fc8033121e2a4c35c86b70d7627b42e885cb07960f1c1e0898904622604173896f0c52275c82e84e083731ae435b8071043e06e44d7421f8d6e1ae41e683c70ba2064444d86bb13da00dc01a821f141e0b644fc42218d6e1ae41e683c70ba2064444d85cb0782075411088cd023e0c6a110ca1913f2038c527403f8baa00fc35c86b70ba2106412d89ae843f14c424d829f03ee17c401a80f508221bf43b3877e83731ae435b83cd0ba2172c1e383c10236064444d805f0016045c08a81b905ce275c092896e807f1adc35c80370d7627b401f85f1044226ba0eed10903ba002a04ec31f043d026e01686b90d6e1aec4f68037079a17542e885cb079616e42db849b092621e44e381010086010404e809b00e2243c44d8945119a0c7c1b787cf023e0dc201fc03f044317542e8841683b70c7c1104167806e1ae435b829d053e243c0218878807f))) (q (q (ReplayFast.packedGroup 6 0x1c843f791190d2113be24484ee8f5f09f4395c223042d13be02d865106720cec19b866b08c61ef421587790f021e2c2cd87430f2a13ae3e086cf0d660ae425b84bb063a18a42a48b7d0e5636d2168c64309d613dc27786370f5e09441688aab155a3af464c87cf0f923a0a3e7d0e71ba2133416982b90c5e1f0e361873e85a31ebc12884e907f61224231805b12ea28f451c8d0918e61f2466782d1057a1d1c39f90630d8610bc21584b30bfe18b2168c251146e28ec127824b048e016c11a833b0f7210bc2158549096611042ff861b0c5a0b443f086fd05711ee651b8a3b0f061e1c376906f05720b3c16883b10e0208240f08227019600645d247af89d20fec23187c30f722ab455584890f921ebc74147c9a1de1c6c17c830305ba08141e7827d042d1ebe6a18ebd08c6016c3d7842b088a3a423d7c05b0f021e1c3c586e320de1b3c15c823705a609b46e8821721ce089c64c87af17dd1f0e02d821f089619443c447bf844e1ce23dcc4e907f6118c02d89750f72418c21587bd8896111466e47bb801e1b223dcc97509d20fec244846307f20ff402d87350e8e1f1411b909704da0e3410d8217060a089c3d88781085e10ac2a4844b0882333c51b8d0918e61edc19c82b905a209bc1d847b192ea1ec23dac78918421ebc6be47b1a0be1b8c3d887b319ba1ebc6c547b3888a44323d8cc59185a111426483d68f5f112c00687ad81c6022a3d5c4a10562188a391c44509961c8a30ec42b0c3a18123d4c2e904351e9e27984f71d3d1e9621784e908c60fea3d0c01b0d911e7e37387348f131e247418c990f3b0454872478fa1ce37423c4c9750e8a333a3bfc28d042d1df61fe83d88ef712241fb477980b61cc43c286d1046e10ac302826d0c391d9e225844519ba439c7094765899a0b4c435476387fa118c1fb475d9d7a25d4684470789961c1a1cac6110c1a09b434f82370c8a0e54399475b8032038c00686c50d9a022a2cdc7830f021e1c3c587e50f8241ec3678645097608dc34f854704da166a3acc111060a0b323aac01917dd1d367c387451d211d267d88ebd0e8b0c14877473b843a1ce613682168e53132425b46198c32092c30247278d0e185c3004723802e0f72390c2510896181a38dc35d0e1d02362ed8f210e463c8c0468ee51de6111426487071bc61c4e08582e106ba0b2a383c0170a4f12dc091d08107b902362ed85e11e023c8c7908723011a016c09184b70f2a1e6c39887850dfa08ec15e852705e6397237cc62b057502362ed85e11e023c8c790872300b61cec04682f30c720adc72e87390f2a1e443cd87310d86149c3178237099a094438a412389923bca046c5db066e3c8c7908723011a094465481230f361bf415c82d30e25048e25b84bb099a151c6f180fb80be04240e381ba81f30004095812305721c1c0ab408d8bb617847808f210e461cec02d808d0f261e543cd90c30e621bf411b82b904da149c72e86f90d56008400d8d571802019424480db0c2203e407d86228df30b3c000815702ea04846f190d7038e1c6a293c26d0e421aac29380c30e4d197e225842a811b12dc25d8547011a1cfc3f18728811b12ec2a384b70e760cdc02d86e30f821d2437c874d046e09b43a28e5d011a1b240108d570912197c30886170c090236000815902ae075c09181b71bc606fc0e381091952440c2258d57016e02323a2c5950e42355c3a286c88e9b1cbc39987e520de1ca23a4c7470fda1ca23a2c0c30cbe10aa39dc78720f61ce625b8ef309923c8a395c23704de435488c86910c0d1ca619b82b90e52191434f86848e5318a479147238bb6178478084e909ee39741fd83f908c6016c39087230e4f10ac225872592ea32a2391c3fd0f02417c779844507b11c864ba871b9952005477947178c2a151c231842e8e2b32a4389d0e71bc51c3e08a82ca8e1b1f342dd4193822e064a0ccc57f03311c2e070877a89a301b4268470580ca433a1d6c06d0759010635880408cc71acc33146618d661982350c6af0d4105fe0fa817e8d231ac434846938d621a4a381c7b90ef91c063dc87268d571d6435546fd8eb21d2237dc7590e091ba63ac86e88dc31d6437046f98f561c2a37bc7ab0e051b9e3d586e68deb1f4c3c746f38fe61de2378c8090f511b9640487548d7f204435f46df90221e9a36bc7c90fb91b4e3e487008da31fa43e146cd8fd21b92363c7fb0dbd1b0e3fc87d88bcf1efc2f346bf8f7a179a2ddc7b50b751ad63d785ba8b431eb42d043b18ec60ec2003c6bf000d1aae366800683e31b0c00341e183e207820f1c1f103c503ce0fb80f281e316b4078417d8b4a05f20dcc1ff037103be0ff80ee81370ddc04d469d8d7242da082c1ff020903fe0ff80fe820707fc081410183fe04020f6c1f903d906460fe8190831b07f40c6469b8d721a72333c6bb0ccd199635d86648d331adc35546978d721a6a34ac6b90d311a0635c8696831f07fc0c7403f83fa00fa339c41115d5149e2938d568cbf11147794651857a16e411c463b8d0e1a0a30ec61708c6184230dc3b10b7641cc3b246138eb60ec2301c3b10ece1d922fbc2bd047616e685987448b6f12241fd45b580ba03dc052459b8d021a1c30186170c1d165608781e72205149e24482d980ca0b6227cc7cb09af204439d44d385d20af219ec64d061e0cf2049c0670125) (ReplayFast.packedGroup 6 0x1cd4396874320c61f04834842b0c0e151c231868709d61a0c1828337057a3ea2483ca3514660f3a47ac28b216923be842823691d71324318408d8bc60232253c4a70c4523a628c816e91a7112c2228cc6919b13246f348cb8896111465048c983fa17340fd85d309ba050243cc44509921ee643c876d0f0a10ac23187b907f522e616e83388a5b001c82f883e811b14b404648ad88d636aa44dc4a107ed0d0600e8340913310343d948918f0a10b2331c2470cc5058624483f707f6184430a8535217e12ac353841f05620acc28e804702c20372426c4e907f509be15890be83ef17842ed826f109a07dc801484d84de1f962f187d08f07005c30487228ec3131c32dc5470971191627b884c84df176c136826f10a2085c11181f71b560d8e244864484e704246f3426f8bb609b402d826f04e6214410b821b0446089411382e903ee3f645b78b7116da313c222903706c610ac231864587ee42fc3084363802211142ed87830f021f9482f87c10f6620fc1fe840907ee0fe423b84e90c46183c34f86a90c8a0f3c312865b06c61d84300488b802e135441f487987ae0ff41fc87b989d21ee243bc251011521d625b885b87fa13a41fc48518bb6178c0468f168cd719ac3c544d389a6086a426c2f30891212e1ee84c7098520fe22283dc906309b411d47ff89b613643ff47d38d8a1ed43c287d290231da415d480d857a20268378492900f130c26084fd0ac11ffe2b085d90a1213123fdc4bd0ff314cc29085bd0d4e1fde342867d06f61a6a3f9c3810d35199e19486668fe341bc3f7c2f305791fb608c82ca8f130fdc3c483f88fd7176c80147e9847216e62dc82ba8fcf0cdc34247e38a8e130c26387dd8c120f723edc10d09b6130a3ecc7350ee2418c1ec87d38ec610aa2b0c5570ac217623e8c5e10bb63c023e7c11709851f262f187bd8bb63bca3dcc4b70f2a1e443c2905f08561d8c1eb47b58c120f623d8c01b001e124a3d3c42f214a12e23c4c4850a391d9e00c8d3a8ebb06d40fd81cf0bb11d6626684b68e9b429421746f58f2e12da345c6e90ee519ae367823689f313e413a43b18e020ec22ddc4710dea16ea32cc547097518e631c862e8caf11141ec87790ed9186e830842a8c13417c00345fd84e208da2a5c2270a93060c026452d8bb607da254c2e9043a0862236c2270411119e32b862e889305dc007801b0883055c3848492872b1b241abc74705710d1e34386068683003c3554339868e0b2a175c7cd01e90b561a682d4856f0b4c15c41f78f5e17840fb8b4b168e0adc7ca82d1a1de1c6c17c830305ba0f3a15bc5e1056e094467585e105a2403c17582f312ea3a7a176c4a902050bae3b290e71c410b561ab83ce85a325d43d342b78bc20adc80782d10ef21e5425b84c91f850ade2f0805b0c8618dc3d38651066e403c15b82d1085a1de42a384b30fb618ec31642d1888a3f0a15bc651066e043c5a38b4b0f5e1e1c3c5906f20f61b3c15c8237059e0b4c1368e2104360c2c17e83cf0392051409f84c702be12e42a381b683ef016c31982d105aa09440fb87af096219ac4ba82b709d612dc8528340856f017c873800b022a3ec42668e0683ef0b54127825104960b443d7805b096218cc19c82e90c7218fc17682eb04360864145828d044a089c33281f721fe0fdc27583fd217e25d451d8a39146e34246398ba5079e43541a69099072a11042338761131e0adc4b4838106fe279c464868b038511064e485fd08550e563c0905f0f6633720fbc4770c16182408189e910ee07dc24d87608673093c128824b0f5e016c258863306720fdc27590bf12ea18443068a3b146e3424136828d0d3e17dc639833b072a14b432286590cb61104233846d0c3615242249068888310ac21784490882152c30d452d8fda41f425b84c919b90e563c187870fca41bc83d852d0c890ce612782510496016c2318339072a10aa19cc48908c60ad4123805b0f0e41bc83d82bd09760cdc11a833b0a8e152c19c86850d52182c3a4c21b042e166e1128314867305244ba8d090f7231ca16ac7af00b618cc19c82e90c7218fc10d821904da0a341128227046e1cd439686e720c60b5410c822704360a343d784b121de0d0427581490f690d06231859b08550b56319866505e60bb417584b105aa0fdc27583fd0f610b5623184770c1618242158103128627a443b844b088208040fb829f0ec225b43ae82d50ecd0ce616887af096218cc1a084eb08c60ce402d859b0ef210ac10f87950f020cdc25d87c10a8e18ec303459b889611142cd866b947a28e43e48cce8b37017c00584ef822a3e1a19cc63309621ebc1a084eb05a20ce2275c3fb07ee14d485f851d0d4e183219cc05b0ca20ce419d866b08c612241ca877908561d0c3ca87810f1613ac2cd4395888a3f943b2876686830b4427781490f5e016c3a487890ef21db43f3834107ee0ff485f8611072a09b411b872d0f82181c31283d70e990d0602d866b08c611dc311842b043e1e043c583370f821b3c3ac90970c0a181c11b8b13052a1a34136838d0c1e0d0434f87530c8a196c309478988961e222cdc78b0b361b3c331c337047113be16887af12ea13ba296c4b70c520ae2277c05b0ca20ce433584ef07ee42fc308839504da08dc39a872d0e6641f43e0906f096e12ec15c86290a5a152418e8d090cc6)) (q (ReplayFast.packedGroup 6 0x3d4113820b0fae240c36c809c867b1aec35b85d10b860cf214ec993053926d602b80c88db7064c4c78b430bba2dc22cfc033004a015c35d86b9046e250439786ed019603242f085e90732167c14f849b0db603d24d7c1c7133f04240a2499b8da21812219c0370bf200ca1e6c98f0821064e0c9806d0ad610e20c9d0ff090643fc21881170866266c1e685c3077207b40c9819f0369267603782449337044c12c4957851a254a47bc6bd0d761ae44cd899f133a26bc31385f3124223dc4ab49af8d7a1ae44cd85fb133d23de10088f686e31ae435b8370934f177c5694995844e01324c8cb6b088a2cea486c4e9097517d635c86b70cfa19fc2a3833721150a761fe86bb0d720a742fa85f1121926361ec896da0be1cb2482cb830bc6414456748f992da2ca42668a8091e71af435d89a711f217cc4d248f18bbe2b22335cb3f0bca2b2217ac05b05e90dc61ae867e85eb19ac21540e585ea039414b837085eb1af435d86b905ea0a5c3368991132a17cc47942f58d720bd44c685f3120a19bc478498d8d761ae44f0866f1319257e1e083b912bd26b61ec906112f526ae2ed85dd16a9268635e86b707960ee414784830c1910764d0841d170926862ee841d16ad2666842823a932f104433985dd15e9264e113825a931f1af435b847d0c19262e1c9873293131d1c15e4987823213124c2c4470e0d0c6e02d831a93071f3438f497f8a9e12ea4bdc05b085525ce035835f048925be5b884c916fd25b626484d515111eb602887ac8eb701443ad496b86b20912328c0530ca11b6e36d87ca92d3179455d495f822a0d824a9c227042d06c60d8800a92a3014c11b494589ea1c1a49fc053067e1942494c10b12170b841654909870609aa47ac045066206423ffca5b14ba17623fdc56d0f9d1f4606f80d9054a04123ddc337043d0b0616082088f6709b43d44779883e170428e4727859e091c104470d87420c52354c78508551a9e5568aab079d195e0b685390321187622283dd085a131c2a384c28b77421411c45738432158613682e90bed152e17087ec858f006c3dd426f802a1f4a046c5db0bc602320d0c56d01cf045c262408d858e11140d0805b0bc202341288015046e195c3bc87d90e6a1cb430e876d0fa22d145a486e720c61f041ee828d10ee10ac21686050a5615cc6cc80e7053e164438680f4811b17841638445011a068402d863304de16ec39a877120c610ac21684630a8e158408c84c50986131c1eb83dd07fa004400b83f7187638843e8854b0ff51586163844500b602340d0826f0b761cd4831842d0a8e1ccc83787710bc2158435387d11f2a1fbc74f81130986131c1eb83dd00220ff400b8c3b0a963882353c73520c610b42a3842b08c61ccc83787710fb243ec1fb801707fa0f5c26384c3021a381c3f78dd08b77178402d823b0ac30cdc0e08ceb19520a34145856d022e1a1434184c509861a9c27e85110b0e07b434d84e7039206da168c103014909be163844500b60b4439a872d0c3a418c3e08247085610b413784630a8e0cdc30887270d050b4604681a100b618cc11d833705a204643f69059040a0b6c27582170d521f4418b87ff21f50b460d0805b04760cdc2f0808d0ada0704342890919d50b1e04685e11f863bcc3d78b2d1656068402d82c704a2112c11b87790e6a1cb43a190630f8210ac216872108c6151c34390fb0d063a4419b87ef05a23e1a163c08d0382337211ac22505f208620d0c5db0bc609b40d0824704a208d4137c08d0bc2016c13787d11f862d2c5a38b451692403c3d7821704360894113820505d230ec2b082c71f2915860088445057a1d1c3b890630d921ecc1ee842b085a0064204840b099e16442dd426f80b609bc10282170f9232a4222856102320b8400587ff1bc6017487d80171aae39743f8c0210fa515865668acf0fe2185430883fb07ee1a9c255862309fa0ef41e185610bb21f6c173426f841209bc1ae87ec8fff1ffc3e4426f84de11dc31987f10f5e086c11282270c4623d418a81130a22130487183f88fe3118c3e48ee5088a1ffc21581130f0e1fc472e426f8c2209bc1fb47ff888a2b34567846308ee10ac4038781098e1ffc82f883f002e378a0d0c08d0bc209b448587d11f86403c10b8227088a081461d877900221db41ee84c709aa3884086814500160684261490b84da242c10282170f923c8c22287790eda24a41708de3002e13541ee492980b609b44858205042e1f24222861d125208e2485c08d04da016c48582390e6641bc30e84451de62cac3d782170436089417482bd165a3e1c163c119058e22e41e7461d8e5a1f0439a90630c39242e046826d066e1fb44854929811a09b419b890b9216185430786850cfe11dc2ab8623077a1a6a485c08d0c661aa4484844b0ef21db448582170436089418a890f822614442b684c492171f2400a856d022e212a484c08d1212085c0e08ca892131aa404686330ada045c0e084c5195214442cd821a90a301940dd41f786fa0a841e74161990e1354680408d83ee023402d86330bc2176c42890031fb2089c2228c4f002205846d587f380321f4a0b0c28d02c113ae342867f0b021fca0fbc08d03ee18cc2f085db10a2400c10c821705161ebc5b88b6f1fb213ac1238251041233f419183cf05ba25d418a44eb85d2111402d82370ef2) (ReplayFast.packedGroup 6 0xcc3ae44278066201a16ac03305a9059e0198166883b00cc8754411806617621e7c033079d0f3630483da8797114438343c78ee21f7a1e0d07d0fbd0ee62f4860486e309444a8436f8992149a1b2c7710ef90cf6451814d10fd0c6e17484e90ec90b5e1318242852f045c2b681b4847f02e405b82f4844303dc02441d986be090a0e2c26d09a5067e19085310cc203d43e687f481cb10bc231890d07f5034e3fe8731047217fc33c40998a2e0c4a019c0330132034c577905103b1034e04c80330d6e1ae4069867f16d603945b3819f0d7a18342448a630d761934174860f04da0f2c1dc8233051e015c4c08b0f03470cfc2fb419f8066026435e86b70c1a17542e181a30915034e04c86bd0d6e183401981c50066026406986b70d7a18342ea85c30156122c16b819e81cb00cc04c80e483b323c45af40d38066026435e86b70c1a034c0e2ca630912068e480866a81a702ac04c80330d7a1adc30783cb07820ee40698361051e26040cfcb6701cb176c5af40d38d6e1af401980990c1e1aec828823f1592034c325905281a70f3400540cb8a22131204cc0cb0132018401985d50b96115c13182430196026403086bd0d6e183c11e819f014d026601985d50b96115c0d186b70d7a1834231860f04da17d40658033038a026406981d901ca422c2a781c116e503965bd8337067e039458c82050e1d076601986b70d7a1834231860f04da068c2fa80d30196071435d86b9088a10cc596831b03b227842f489dc83b31114065854f03822ca2069c9911715026602d86b70d7a1834231860f04da17d435d86ad05ea25ec04c82470f021e2c3e086cf04760d941c881d9171627c45c28b8f0c32034c2c986a1102e180c32e83711379076619b829703b10716019836f21c9068e06580330d7a1aec2ea85d10b960714873845715fa139c57a81c1034623e410189b3136217cc47e41a38baa00cc2e580cb08ae017c0e2800b0382068c5798b0312be0dbc2a781d98d7202644dc866f0441071657c844515cd068e35c86b70cfa19fc02f81a3014d032e35e86b70c1e09b430684630d72032c33f85f5038a0d7c512844b07721adc35e860d08c6183c13680cb0bea0f041e383cb0d7219fc1af835d15c619f419b8547006617542e5845d0d760264213878720de0af4174863f0c9a2bfa0e2c35f15f1034e35e86b90389032e01985d50b96117435e86b70c1e09b4306846303b20264069833d16fe2e3c065831b15fa414420e433d83b21adc35e860d08c610445bd8a3d170a0cf402a8689048e1b0224bc7c10f01104606980330baa172c22e81d901321af435b860f04da183423180cb0822125c344831b15f1125e35e86b70c1e09b4306846317162c0c525825105e9104606980330baa172c22e81d90196414420885df15bd104634489a6867b076401985d50b96117435b86bd0c1a118c35c8b7b165a28f45c2868900aa0054496842b04a21e0457a8997120a417c82e896f07b9034e0ec80330baa172c22e86b904060cf45bd8b7f147a2e1434480d3125a41441288af4867b081410181d9006617542e5845d0d7a1adc30786bb0ba2125c06982270426107c32684ed067907661e583c707820ee4208844b03b228aa276c80f11ee17c41b841d9888a1042069c6bd0d6e183c30685d50ba20f2c1e3823103b212240f280d3019e105c86e818d009107661e583c7040600cc2ea85cb08ba1af435b860f0d761ae42e883b9051e04040358243001643741ac819f079a045c08784e70622192c47c81d9123625e44bb88590e1622da24bc6bd0d6e18342318b87166a2914222805508561e0482f8899141e089c20ec5df15ad1046598844714810f3635d86b70ba2170c1e383b9022e043c08a851d062219321c7c30502d90dc635d86b9138617ec495433d8d7a1aec35c89bf137a189c4ae42d78d6e1ae433f83370cfa151c01986bb0c96193482e84e905d22d6c1b89077161d0a761fe83da84b713241ed41e180b6064e832906881971af435d86b9137e23fc2f989c2813b017c0e380a680670f34019898f083900ce36d80330406172c2e8819309ba02742ea85d116622e1c5bd898f0992105c5a6840311e502762e580330ba2064c26e82030db61af435b85d5013a263c307841716462d445a589a109921a2414e88f2813b1af435b860f07be064c4d0833d0bba17845c1403383261af435b8033131e183c208867313420cf42f08afe806f10f40534033931e00cc0c982330d7a1adc30789a1067a26ac5a540338d7a1adc307803304661b6c0c986bd0baa17442e589a1067a00dc04e82d709e617ec20b84dd171a0e3c49789a4813b170c2e881930466268419e85190db617542e585e1082e2cdc26e8b8d1706100c4d140378b8617440c9823313420cf428c826d00661b6c35e86b70c1a120c231809d09e613d42768a7100ae009411b872f0dda032c12d81e1006d096e0c986bb0d6e07844a185e9071d07861cc86a3102a1c040f0409d8d6e1af430686b9126e24ec04e85f9124e10c433e89350cda125a04ec5e1171100ce35e86b70c1e1ae435e809d127a1aec4a080330466064c35b85d10b8609b44d0833d0a3224e431a860d090629c4231859e813b08cc0c986bd0d761ae435b85d50ba2172c2ee8b2d082e13745bd896f1352183c12589d513a20ffc202825b1342)))) (q (q (q (ReplayFast.packedGroup 6 0x64a453c3591215215e2638144906f41ec058465d8992119a269c11505960c8c166419b8336029a19ec49d09a6131432e84c28163132c25c40af8b9a17144b484b1015e15c4058833d050e25ca40fcad90bbe2e02335c11521f90cf602781ff03f2036406b8489051a19aa05ec5d70b9a115c42640b1815e27344e580b100a2016451740b194c2015450940af816210c4027884d0906235c1ef8969009e151c42b86c1139202bc0d7810f0212267414189bd00a2276a057c04f10ae1b044e483df0962174c2e281ff03f207ec0fe81b3066e0cf450988370a36286c27a89d120ee207c50f80bd015e0a0c468483783f207f441b433d809e07ec0fc81b3066e215c36089c903fa0cf441bc83705d205b241bc04f03f607e40d9833710ae1b044e481fd106d0cf602883df0962174c2e2851b14a213d419e9076910707ec0fe8883023e229a46bc0b108fa02c4218804f109a120c4f0484d83fe07ec0514099878a07e41db81fd02da02640b740b183fe07e402780d90bae0f2446b884d14ce188c02786c113ce2c541e283bf07920edc56685e30bca2e045a3857f06221a9c17780b0909b235c0278437087a25a41e281f903f60efc2eb83c9076e151c2ee85df138a2b0c2b78ac10c462b74306869f109a013c383836b14f20cdc4f149c58bae0f244e249ed866e0aea4f3c2830c21235e0278437087a25a42a389ec90af279c5118057142520de83b84e902dd02f60ff81f903fa02b40aa881e816307fc0fc80b110ae02b446b40b183fe07e405880bd106d27d64fa8b530bc62b0a4fac5e50bc22b624f8c5e515a927b63ff89eb15f6015c53647ff8ba617142eb85cd0ffe015c57249eb800623fa4f4c6890d95276e52f89db14a9279e029805114ad0cf60ff81f903f607f419e49e583f207f4087830f02d9278e08481b293c328b40288a5e93b729b45288a4d13af13d4177876493a313d417790769393289c0288a58867b0cf4039881e92d3013c4b489c913b227424e4c96913ae01444e449d793ae276c4b449d383fe07e406c49d192d2274c2b5896913ae276c02889c903fe013c0fc89d10d5a277e2f28aca93bb07fc0fc8287090603724ecc1ff03f211fc06c46c1822a1b024ebc1ff03f6424c4e849d38ad62d024e8c96903fe07e40fd804f13ae27444e9805313b2276e1e283bf07920edc2b5890693a7274c4b449d9814610c406c49d792d2015c4e9c56b15e127464b489c98ad629924b4c969139227364e6805b00b2295a4e6caed00ae29824e4c9691392015402c8a13139707fc0fd9092939325a40ff81fb14c201448498a2e938b0a0c4e0c6230c2126f62f28a1e92d326f44d5896900b60704578496983822d62335c66b12d126ae4db89aa937b07fc02781f913770a1c06b415b83f207f4089815a936f016c0298a2e9357288c02a8aec92d30f141df83c9076e25a4574466b80b619aa4d3c3c5077e0f241db8907099628a2348c3730d21269624180d8934707e40fd81b293431af44f94997881a100c50149038946240a4c9cc2b189e100c61c432b86560c8c10c45958dee1dc4364813100620f6a2c1c3cf068a0c52075c06503ce165408781b30b0603aa41ec047009a12b40dc481f907a053440f43a3804a11ac1d186c493230f0c1dd832304d608224c7c04d008e14d425684108a470a7c24d80f48a3f148c2df851e87ab0f5425b45b38b6607b24c0c53b0a660fe24bcc6530c9a140c334497784ce09a41e7496f896e257e84083da92bb01a423f8436913742fc44d862292870fdc1fd8535083d24f6241843692770c2c10d493989ea12da49bc4d507b604c437d8772926b131c0a0492f924e24b619382189257018416b4927808e03bc4ca491b883e0fe2486c46d0646443a482c5410c95240e15280cf0201240620183d891ff132435b45af8b5e23e61d2869891ef1834479c615054f0a9c31148f187ee0fec0b3c5a302cd22de22383d89153153c3d348a38b1203aa43fc6e90f8d216620683d8908714cc290482981c600ea40bc28d043520567ca84051f0d074e17281d2901f145c0b8445f80de10da22dc45f0b92116a403c64d0ca61fd629b86688dc31b843b946eb8dba1baa3ebc33102d91eae0bb803c8ebb153c3ae42a980ce0a04049c2a901251e7e122837704811df6158821682cf14d40b3475d885e1cbe85284ba86970d2c121470b8eda0e8e3c291068553085c120839b064a0aa20b5c3a302d616b40f642a985520ddc1e7470189aa0f6a36dc3f309151b664fd86bd83fe07f435e438f83f207f41c746c183f207ec1ac81b28d7b089c02346bb83fe07e435646b983f607f408590ae8d6f1a4c1ee46ad8502035a350c0570d551a4e84084b88ce70d840d9466d8bca2c22335cb3d0bca2b1a333c2830435197629985a90821191e352864a8c6b183c30a87ab042d18662b484388c0711144bd45ff8c1a033c3074329865219a22fdc6470ccd17d60898513098117c619986688bb3057c0c645d58ce215ec88c90990dca1a4c0e182510685172e2d585ca8ba3019406d45cb874a192434c45458a8a0cd40c845c38b86020404388428b8722a404188288b3f14d42a181708b2715140c641d383a604fa2bfc51707f5146612888770f3e2542276c5450cd1134e2bf858509850aae05380a30556040a0fbc2ff043100ce01981f68867) (ReplayFast.packedGroup 6 0x1e4482f87930eea0f5420d80110bba179400490af07c642b41eb50af800600a400490d307fa43745ec8de3044e254c025826d01c2032230cc4f5001242b425b43d5805213d43bb879b07aa1862850d0af087a428450550af8bba13d40048527215b132486e8e42a147043c6e350a189ea151c01285e50bc2177425d879b22021a8405790e72133378c7228dd31be9425e26487dc8ac308642b082169ba71e7c14182ff04351866004861907e11e3e087878e96f304240878dd288df425c75d40938d76024a140cb791e42024e140809308dd425e0838e40a12b13245c24b9189062e42844c0291cb524de0bb8936a1070c3c10c50818bba3f62839c5dd1f0d41c607b907120e6280a83ac2d3026141ce0048431034e0362838c0091416067405148038dfa200a4b2c68912c9419600784050e0141762ee8fce95b710142648adaa0b717748155057880a132c56dcadb07b5088607b8220a0a7177471b505189aa40f2827c5dd204124de20289369b870d6c1214d9f8bba3a426aec5dd1d5528ae2ee8e2c84430884515804a9ab7150c023499b93361db2600c2a5079d00f600d8177081a28d4370803c91e71a94479909a814b03840524b91851a416a5c7c4c9099638925c3c4c9170d2e362658b86938b44444e24b8b946a006c3044abf8ee22afa5c4c4cb17092e1e2418b8580122e0e21d84370a8e10f435b4b7f80522df63cb8938912322443b64b7b860e199a5b9c30715bd150e0c5818d0a86012a5b8c3cf21c2174c28d4b6d9b722dae2ed8dc296cf36ac2ed8db096bf1dc483e887590ea0f6a549c5e3152511ce28883f888a7018c229841108e610da5adc4450fa52d5e00e88d085670ab415980a488f70044468434f869e0b341d0824485db11ec22940a181420bb4053432f865e19a25aac1fb03fe02821f6c05b07d92d4629984e6969b00a436449e98a9e27a24afc939002210144af4b4b8d1219e251dc927147635425a1d075096d2cfe1d08032967b1a942754b3b90120aea59bc4050f692cd6186828b04350aae22b82aa8f3f00243cf828304be086c122845587360f3a229c45308a929be5278a6e965b0e6c5964b31882a0fe227ec4fd130213023ebc2fd0fae0862596c39d04352ca615c815302612c8e145821b074a1852589cb13079d2c7e2de85bf09cd2c662e485cf09cd19f6352867c96270bfc587c22b04312356193818c911322240a788d495eb130457a84c496070e9c0f64aff8bb636d257ec1fd03f604fa57dcd7d0bb6360257cc2a502052bd62be84e695e71dcc1ee46a98d520f6a577c4ff08212bae1f486c895cf35dc2ee8d7c84cb01841324ae38b021a023cfc2830f3d2b7e56f8d9f0bb6366256fc5e10bba36da354c6a9177628d46cc46a98bba10145e043ed888a20fc468876d07da1aa2565c11915951f0e3e1863095bb1a943264adb8ede41ec49c4ad7a106055a556c77120fa2ab256acd250bba34aa569cd9d159f17746da4acd82162b2e18382c8959311143c183ef0e0d2b1618786a5213a086432685070be122ce18288b2957f29041ee4abb8d4a0d2a55ac01715671e6c3b98aad896e0f9c1ed4aa188260fda54dc11905912a5e54b85e30bb6355a54bcd5d1527177c6db447580c611d422984368cb31404260461988c6196421d433d8ad2186419e843a951b15f42084a899ab6177c6da4a819aa6177c6d1470f87fa2842212c425097113961ac870e89c713942e384e294f327b412149278bca249a534c4e90c8d0d2e0318a6908710996132834a88ab115420843c1878218ba538c2a5014129be69484d51b5d29a622a87f694c742a4855853907e9297609f90b10289294e368876c949f13242658d2e9483151c5204a4b88fa10dc478c8f10875291623e89cc948310f421c4a3d8bca28ee2ef8d9884bf097c13c8240946f249c6a84a158f2e12e2493c5dd1aad1abe113892686331abc18c471183ea1c422c1c39b0b050e8e02c83a28a33014c28c443380be10ca497c227125d17561b385d490ef014c43b4991864a2642453c115114d066e004819a8f5b00343d649d984ee1caa4e2c53114291a462bd86908197044c06545d9864e1762154c2a9102d1aee03386ba871f04441c746ad80ce1ab24b5c06b12d501062bd80408d83019c4e245b380d227621d5c3ab0b6513b603586c0866b0cd427645fb8a6e17ea0ecc06b03b1164e19a859291eb150c47a4a35802210341ed4a3180160124084810f14570cc40c64a2589460402510c06f0871251e2c38696876b0ed41e18310916704441644887928e22cc08e8886943b09f410d4a19861e086a150c2a1051d14f629e8668852b0a5407a42a385460e84109828e942b0c843304a118a2e0fe2507c0150fb91c4629883210e21282e0318438929f1a9434248e3882e0122436c1ff03f2238c43680b7129d281628784c49407120c21d48bb80fe22ea500c1f903f606da36fc6df0e3127e6034848313a5154e2bb86710aa5279e14182168e5f1cbc21649e383f20efc2eb85cd0792117413588ce9307260c07449e180ba274a4edc26d01ad1d3e3a782f693a30c1c87747f58d4a19343fa909c939b0fdc1fd83fd09d225ba4e4c115068a0b2a48dc90b123517f602b85fc938b0a1c1224969861e205a485c3f9093e0fea46bc439093a10ea468c05b0a59064e02982510896)) (q (ReplayFast.packedGroup 6 0x28ac00b82d313da10f40cd82d78bba3d820cdc00904c6066c16b49ed80ea002429383dd09ea1dcc73686fd13da0b5a88cc11700ea416c3cf8445021e04244a2c5dd1289426602a87dca113100c3da49c5938a070a4b7c4c912dd0b8e2ee8cbc80eb045c03a82e32132422402983caa11301d4840807505c6422400a83caa1131774844511584a208e2844d115211201d488c8451206942662ee9098972300a45c88e6ea13301d47b490ff21314466084810f1c6e3ad426a80290fb9422603a90888d171a2c0475117821e3ada88ac07505c60f2a740c10f022a3a026e7c109021e373a5c8c0251a82024c5c850cf821e3ad2850c1092141430608b811519990f2e2ee8cfc80eb04541e584b100ea2df608790ce87df043c73d43cb87de0f2c25880752182014c2ee80291fca3e1c0858e13002613345be43ef822a12c403a85e50bba0fba867c5dd1d050f4e13683708797042486784b1079601d417183d28c33132c88443d38bba0f4c30c80130996014c884c96f156b1aac55a50cf805212c41e590c100a60054355879b1272132c2ee8075022a381a860c4b100ea0b8c2ee8115199d0f2e03a83ca9d0f11443ee4e53821e3a1a6ecc115021e399c72980931a7137468608e7096f737ac69080931bb11866667811119310f2e2f285dd0796042c1f7cf3721fe3b921e5c61916f60f2a1e9ce07022237421e5c5dd0bca0f2c6fa90ff1bc50f2e00a85dd09962e2455a83d30d5600941f783cb22110f4e2ee805107a52dee30c85dd0eea005401485dd0bca0f7c49c879b0d56014408a8ae71e6e024c77246198bba17842f282e3199e32f46858b7b195101d61718075219e1862889c7bf06e118662ee8cdd1fca014c30c8013099a2dfc85b50cfa19e01d2884c4831b65433e2ee90cf00a6005488481090ee9433e2ee82e31a1213248678109191144460088ba4a19f177417180171712442402b90cea21b1bfc39f510980ee25be1f783e912dd441602b8076a2070e0c1214a25855e289287fc00921bd43f687e80150026385287eccdf002e322a879d0f3002a004c70d50f399ca005c64750eb851a18d2871c04701de0132268c6c1050e120c26850b7821e3a42724c4cb216d22ae26584c91c911dd626584c91c85196e1568622833b132c2648c8c80eb0b8c2f285dd21c201d400a8013021206720dcc28312a506762ee8e1280eb17748758fe3021243ac2ee807500f3043c75d407780121f74355843d0f36196c21c407585c6138c2f285dd21c200240a484f50052438c21e8439086e151c0ce8463097644043c9807900ee01d43ba83f107a222ac41684a3090606e2875c2e30bca17748708109216142e601287dca16317748758ad31e8e42e427a85dd0bc23f9c8588e90a17317747f285dd1c2642e43b250eb88a2043c871c5dd0bca251426483dd0a4e1dcc27a8e7121820fbc02886aa928b390c4a28ebca1c3002465e8ca921bf0a0c86dc2410406085a86ac5dd1911434e0878dd0a19f120c63950cb899a24e2864cd4701263982860ce5d0126350a480c451120131ee631809318f542ee6f380931a5d42e61748666a16f13246fc50b59a66024c6f450b380a21ed2858c283143142be2658ab4a143045470250718bbe40da3cfc5dd0f3e3da249bc5dd1e8d0b8e2ee8117126e0b8c7ec49938bba381a49bc11705c624dc2ee81151f5124de08b8993214224dc00b82e30212414a4e0c2e9102d24de2ee810f02120b8c0048dab1c6e3ad4169893720e2313a4c9c1170012264c00b90dd138142b64a982270ae5270617190529327428401289c105c6002485680570d421dcc4c990dd20a5264e24986d307be002426a82d320ca0f6c3ee813302620ff44c9843d037e05d40268203014d42b62ee8f68a1430b8c84450998bca3c5a844c5dd206d08c611882089ba717942ee8f229b8f08bc23682e5079d2e460159088971b045c7d44ad58bc240e2545ca8b2131270617181170f3f17942ee8f1716de1e7a354c7350bf918ee2a3863b0c61024e004809285c7043c17184750d5217745698d8b051a1ebc24189c08d530b8c6cf86a905c62b545c3c4f50bc217745698fe71e8e3f9402b84cd127241ec3d88c2d044e086417483070eca3e1a56ac2e30012098c5aa879f15a717942ee8ef28d5317743544aad821204546e3479f8f3e0a0c555c21b064a085a4b2c6990c691aa617186198012437470942e38bba1864171801717121aa41e9c10f07a51aa608786190d520b8a3c7c307221d1aa655580250996005c2f285e1156a397475f86a11ba639c230cc2e3002e2e24258811b09c6132c1ef800909ea00a449c85270bca17842ee8aad156a1e4421e880120be282c42685470c321e3c56a86a91aae36dc113821915a60c1c2b7896495ab0b8c00b8b8c92cb2b9c6d98db9067e2d2a3c7c0290d42045450580090ade06bc0ce8ae305ae029c79b8f711eee081c16989648c3317742f085e507be186479190470d42374c7b943d38906350a171c5dd07a508be11782e304110f56305834a87a71e3c1e983df0bca17741ea80110012437456a8de317222f621eac3df0bba0f52569c48315be28ec6e98d6a8c332b4c791841b851a1ebc241847513810f5600490dd15aa2e1c72143d3805213d400485dd214218643c9877507aa10f41e9843708c60fc21eac5dd0c32) (ReplayFast.packedGroup 6 0xf548678dd10992174602d87b8889b1224146877f0ba2010e02183f6888704246f7428782f6111414385df089a110a0aac155057911362228109089a42ec26487b900aa27ac63d854f04c6076485a444d888a01643dc84c921fe09ca221c17b088a0a1c2ef810900ea43fc6ee428780ea0f540848775050e0fce02c87b8850f042469581a58d820a1c24481a508850f560848e20830301643f8417b80ea002489284c907aa0b4c1f1843d08a205ec2a3843907e60604896911f0e8e1f7c15c88eb0c5e197417482ef0d1219547898add1e290606226912507aa12c408d84c905a60f8c21e845100ea05ec2a383f3001210e427180170f5e060488f889b0e8e1f7c15c88eb05d217e410c820512c1060603a8f510cd208141138c37030210344ac466980ea1dfc10c8d9505d20084227c0570729113689283d509920b4c1f1843d08a201d40bd8547001210e40cd8ce7223e1d1c15c90ff05de32921f9c00908720b4c03a8ff919ee447c0cd87470fbe3d8415d88eb067e0cdc3438683205d05ee26482d307c611342278451002e02c436587910d1a1bfc82f86c3026604c41ed862f038605dc0bd85ed0e3a1bcc20743e3802e1c1c1ee87730df61bf459443d587aa0f8c0018015002244cc3d78b8d11362e4487f81490bb644d40848e3317aa23c411390ad04320cfc17f88d51c6a19a44ca909b07e6191a89ac7af1be22bb47b38c0f1972089c4a98dc784320a2c17f89771b8d0f8e1ea912509922e344e6848922420f8c899cb910bbe04246ef43e3a1fe0f8c5be81091a4d2e3603a8b8ca25b177c77e42ed88760bb421c43d587aa44b4894513180362f02894c00908fa292c4a183f7076e0f242d990bf051e18421eac3d5225144be1d0828e87ab44b48978003002a00440848075001237bc6418bd312a642b419f8e290ade0f5421d512fa25a44942648b850906042403a8d25220a37ba896d1272259290652083dca25b43fc894c10900ea264c710512580ea2e247fe9129002e132c4e684891b4e008489291231ec944a65c481091c61449681590ff0bbe3c425c4d129002e2e2423e9129002e2e2403a91251eb244742418d9ca25312c40a491290333002423e8a4b087610dc1fd83f7079217142e98a91033242fc84d851ca25716cc1404943801211f452585d70d7a250a894c07502123892893c00908fa292c21b85cd0bae07ec0ff909308c1449603a900f21fe177c78251238d4244863cd877310e9447e265801716bd054e0988153096d447626580172209446600b847d171144160109104971b042470e4a41948212e25bec0210d41264e2ef8ddc92bb140c1fc48f18a062cc2140c95d08fe23c203ac11516fa04545c68115050201d48398993210317747d749939326177400b8fb11f421114840503f8bb640fa884c4cd0971435622290d3802e13543ee49938212264a1f7c11507dd3a0608b8e8096fb0a045be4e7f821e39fa5c6c2810bba2e3285bc5dd1f41420627a836ea0b704540848e029b8b045c08a8f9e93830b4c59d4281822e27041409080970f426c4798621217d27061408dc509ea416c14085dd15a63f940848e13170e1d944e08d8aa0b717942ee828121fe3bca75cc5df20693a3e08b810f1d1d37162ee90b69593177472e4ab5821e04246e24805821e3a323a7c5dd1e4111be0848e2e87db042408b8de087c704246f842818bba0a021ebc74f10090a061eb828100ea40a402d904107c611bc26a83ed1d76044c81a43ed802e44221f1c3d7050201d4814805b00520f8c00b8ab520a50f8e86a83d787ae0a0403a83e3002e2b2426a83ed0bba4382564c5dd159138ee08b810f1d712b261f183d7050201d4815805b022e043c5648eb887c7434c1ebc3e3002e0f5c014828100ea38ec26a88d1223138ee71d805b088a1ed42018117206d38ee03a905a87c717741f149c5867e08ea49cc117021238ea1f1d04f07af00a4140807509ea17741eb801709961c1c49c88d108a2113c3c8902b0bc21bfc36182d3026604c4475862f0d1a27121ebc5dd00ea2e4422290cf099224e43ca87910f0a417c30183e307ad433e0848e429d53045c86741f5822e043c754412d83e607d409651198bba275a88bc109022e38aa870c10f1d552ad62658ab4a1a7177486949ed821227b2869c10921a52e460848e2c85030a0400b8b90a1ab177451550b1822e042471c42818bba0a02844c11720790f2e08b911685030a041e59053822e40d24ebc11720410a062ee905317220f2c8448f71099601e400489d716fe0a0402c8db2a1130f2c82050538bba0f2c03a90289b9f045c6e7504f8212045c71b4dd1821237d25c8c5dd079628ae0848e4093db043c6e649458bba3c323cfc65515b90f2e08b8109021e1e7c4f68445128a28ac5c89053002e13543ee8055079528ae08b8109021e1e7c4a289ed099228ac00b85e50bba42c48704a2b9456005486a4a2b888a149c27a85dd21a525164f68445128a340481b8b9100aa00548444945888a25124f6c07509c6416c827807508b613244f682d314561144545c5dd19ed28ae00b80750012256c38383dd040e13d43b98e6d0dfa29e24f6cdcd190a13d400a84510a4d1e7e08b911913da1e7c222810f021228ac38385e50bba2b2427a80591ba128ae2f285e10bba2a2a4f6c1170f3e043c08480750992))) (q (q (ReplayFast.packedGroup 6 0x66e140823304e601dc0cd91291e15066e140827300ee066c02b841a833701dc0cd841b92860d8c6d04199802e13541698b7d0331066e20d8233225201dc810902316b2008488b801709aa2e2c3ee89930bb6311421e8cf50336409a20dc07700122dd45259024850301dc20d82811da201dc1398dc1034a35526e0c0771e3211141398181002e0fb2140c41b04e643fc03b82811ad20d8e3d7828d06c50a0603b8f6b088a2bc47b48181002a005c0088cbb1be630441408a318bb63dba20dc27300ee28c403b90ff083528c678591271da1106e4a18f5e84e701dc03a8eff00ea01dc1398ff721fe3d4c02d9005088a28c420d8021003637046cb4a3180ea374220dc075200e1f7426a8dc684e701dc03a90ff1ea609cc51880531b2e106c674427380ea01dc803900304e6042c70f801709aa2e2c61c878f0bb64022139c07500ee09cc6e8c0171b8f042470f427380ee01d4803900304e6365c0848e1f09aa2e2c6e0c957187109ce03b8075200e3e4c87f8f5320062df43b987e10212387c16984d504e5360e2ef90209aff180c830883e9adb177c7d44c7b8bbe3d525c8c5df1dfd2cf626a8df2951f13540bb81309463015c08b8f52945710343d544878012292c23e80af087511e624384790821224628a848707f511be084811700ee10962ef8e3687c7177c8014347a046110c6d6428780061dc483e842507b906663b9828682f728c4025409391220f7203bcc7b0332024c0088017000601dc0bd8109145643f45ed85db0f72392c21e8b3d02122a3c0cdc009044e254c3d7821905160bfc4bb83cf039a029a0ccc3470127045463d809308de05ec0cc811b139a12245c8419998f6024c89089cd08de01dc0bd8199033612241f1415185a605421f1c6fd0df634b46bf8d6d05a6016c0a886aa8337024c63d89cd091205ec237809318f627340cd85df1b65066e24490ff1ab106662448dba81270454084817b00ea3e5c8068c7b01263d5c03b805b171630f42ed9017202a11bc6cd81491c460b4c0cd83e3004e111c7818ced044e03dc10c804705fe150a049c07502f640342378d9b0126066263dc17b021222aa0a8c13102a20ae259ec5df1bc92c4e0df813288df01dc0bd802108de042402c88ab0d564482548c515090a0fea237c07702f601d40849015099201640108e23022a066e7cb86ab0d92124c169879b0e8e1b4c0a982b880ef05ec03b819b002e11ba0cdc17b00ee40c426480751ff627340cd84891b49066e084811500ee05ec71780751ff640c4264802122463d8c8908fa30d560b4c1f18051087a066c67c407780ee44a4893807780ee0d1e00b83468333177c781407780ee066459e427f8ade10e20ccc0770962052426484cb033101de08a807502f6405484a8b1302f601d47cb901509920084548807700a204246768e2303360b4c21e83e284ef09dc13f4b91821234b25c2c4c922452cf623e8b849627120c6cd4a9182f601d48828f568e3b177c807434782f601d40848e22850f1f84139c3db0bda18ba0bdc2730996005c0bd8b13050e0d1c38e88d1004e006c08a805b088a01d43dc8edf1aee255c60d471d80ea2a4408a84cb002e1c746b04347822a2c4c0bd83471af209cc03a8f910996005c38e428782f609cc1a38b13022a01d459e84450e461db43b786d120f602c42a3854f050e3e740d28d82967b01d47c881a51af12c4e5c88b3d02f609cc1a38021002e132c891811515ce3cca13fc27f16252e46010834704e6132c00b817b0012264c573811519963e8413185df04820a0c7704b899dc22dee2ef8fa0967b2e2403a817b04e60d1c0108b7b0996005c5738b3d1ea23fe402b85db17163ffc3c78c36971b005c4c98ae719cd2e2603a8273068e43fc59ec02116792dee5738f90967b2b9c77e8b298bbe3fe2573c0590f050d1e1a3912904e62e2400b9095165205ec08a848315cd2ca61a3827302f601d488e91291523045479846a98d921aa21a3c347223209ca4c9c45100a21f721a3c17b022a0d1a4acc0270fb91fc64cd83dc8de70e1433f434780ea43fc1a38f948503254c3d782271b8d09ce084827302f60a02221c00922550fce22287b8850304547058a7d09920fcc6f584431a420a0482d85d1888a1742140c0090501110e70583d52252380a1f9c2331c0e0fcc2ef8b7a87e7382c53e800907aa292c70143d5899211141f9427382f601d413943478bbe3b7a139c109022a38020bdc17b088a09cc00b84cb0e461c1c1f1876d0ee61dbc27484f705a61b4483d80b10a8e153c1a383d50bbe110c0c087b900b616dc6b7444380ea406c7ac901d1e0a2df435290eb1b390f5603a900f0ba23dca1a3c44500ea0a1c80e90490302177c6e080931e590a1e1af81d90d06091c1a34273888605ec222828707aa12c4379805b0f72132408487f1002a00446468bdd12b2177c13949599522016c1138953215a08641d08337067e393c0468e4d0cd30bfc4bb86688fe3016c22281810fa629bc013801b1bce11345ee46f382121bca38ec48913991bce2228e490f72000c02c85271a3e17e627485b688870a1c03a8443021205ec222828707aa01d45c785db1c4e264c03a8a8300b617e400a801119062f4c1138953215a08641d08337067e0bfc4bb8e290cd32cf423645f9888a1f745c5802117a6255c69243d580ea) (ReplayFast.packedGroup 6 0x8402b88090fdd1da63b482b68247132c00b8437087610f42a381229a6f008c3504c6f888e343a091c12301612e2e2ed8f0c96f7111c6554b798bb63c4a5bac0210d552d0e0298c6e961f3d840298cf6957f1aac1404ab5a21a04c23d0c0110f412ab62ef8cfc950f177c81d4a45a06a177c78c4a2b888e1f4a4f6c5df19ed27362ef8c46868f009c1a347a78f4e27324c9c4c92241259e22387b89293153c3d2c6ab22021e2c3d24875899221d2406c05b067e20324a1c54f067e422a3ccc79909f524e6011833f0f1f015c3c747ab888e326a359c4cb0d661e9e2a784630f4d1d5e2098457039e431a096c0570259078619f81e08ea700445c5475189ee2d0c3f7471180b601646a5470f80b20154633403d802e00f2372cb7d05011ace00b84cb13991aa638783da8cbb13242eac015132515ee2ef8f608a63178c81c43d780361eaa1eac05b00b235a21a1c01b145509ce22883dc80ef1e2c8344041821e01d403b804104e604246e54273821e01d403b8041022a3a84087827300ea01dc0208e9e84e7043c13942f78046264a139c07500ee01041dc84cb002e39f475182d3068639ac1398e9b05ee0cdc19f85db1d4e3a942b7894e84e7111413989390e0e0cfc174864309d23a9c84e8ea4868701dc03a804121fe0d0a1dcc10f022e3a721b4c5db1d490d0e2ef8e5685ef002415d907f157e1d1a0fac445012505fe12381d88277145c2db412d80461aa2020c04100ee0024096813b20f20444851413b80ee04b40208aac825b010403b812d021e0454742412d821e010403b812d02760454741413b808201dc74084cb002e2734231817f02760f546bf85df1bb105fe020807712863a0209dc1151cfd04b608a8e528083043c03b80411b9e2de40848dd5099204ec03b80411b9e04246ea84c914ea2de40968ab5001227342318d7f1496373209dc00302760fcc4f6413b80ee01045bc9129025b042402080771baa373c89381a513da0f5468d40798d661c42020c077027601e409d800900ee046c0fa84cb002e273417b82d3223e1f7c47584b109c60a0437d8133026204b437e82bb0c5e0c8415b838b0a6205fc020810f1ce501060fa82f705a6447c3ef865d002e132c14086fd056e0aec317807711d61bec099813106420e2c09d833f0bbe0f5c020413b83ea0a0437e82f7056e0b4c15d838b223e1f7c47584cb002e1bec099857b06d227342318689077211146bf87b9068601543ab813b03850ee608783b88797145c32743b985ee07d488f87df05021bf415b84cb002e0ba44e68077077211f487043b985a623ac34484cb0c5e195432e847d1d662b74758417f866e15ec1b486b104660914121820702fe0d0c337860b12cd05fe3ab8753129204ec309817f038603b4038890310a50bde0fa84cb002e01dc17b83b900ee0f2c4e68463088a35fc3dc8059021e122469b43cb821e44a475742f780ee0f2c0fa82f7021e132c03b8ec3088a177c3dc805921910f2e0878ebc85ef01dc17b43b9821e3b0a17bc10f224e3aba0fac01700ee0f2c7548e3b09aa0b4c1dc912903ea111449c8273107e0e2c3b687730ede1e1436886fb0dae04cc09884670c5e18c42ef85e906ce0c8434482f70c0a1d4437285d520d20d0a1dcc07707963aa416984d5002e002489381f5088a09cc41f83370eda1dbc12186d10dae091c1dc862e93af0bf45874943802e132c522478fa10a1cda23fc337057911be37e8211056d0a0600b84cb224106662ef8eaa80ef066408b8076814b0bbc1ca407780ee0294140847f014a0a0403b846f0bbe414a237c78f08de029414082ef00ee41c449cc01709aa0adc3b4883e8f1f029414080770f1e177c4eb478fa24e02941408077090f177c7b4446f814a0a0403b81151ad905462ef8e20814b0544052846e88ff177c827434785de2032052c0a50333054403b8075022e0f8a052c01702a2009c03b80a503320bbc23f86c900ae016c08b834688ff1d1c15b9088833302940a881990232177c7d7419982a2029403b8eb8814b005c0a8802700ee198405282ef022e066436485df090e275a0ccc747056e41c2052c151004e005c3308077014a015c6e28443022e04546bd40a582a201dc0cc907102a2009c00b86c50dde1b2439a86ab0ee6198403b800909aa0f741ed843d08a20ff41fb846308fe09c42fe80c9048e0294860447f87fa0fdc0a880770bbe36ac23f90208333054401380170cc208cc08c819922523e920ccc119002e1aac3b984d503322dea330c05b16b50fb600883ec897f3c8c21cc5db1e550fb6206801b0f6909ce00b84d505a6204441f419b89aa2e2a0ccc0090fba0f6c21e83fd087212fc1fc4151822e054204fc661013e103a0a8c07704e60a040cd805b03323c6c78c83ed002e13545ad883f0ee61bec37e8151022a3b8a334c8f711e616ac28e43ed80ee09cc140819b07da066603b81990cd20d8c6d646699272066402d80770cd2250c00b84d516b620fc3b986fb0dfa05441b18dab177e35ec2ed878f1b61250e0cc807706c604246944939833201dc1b18dae8cd3004400d8b5a883742443024199822a01dc20d86691f5640d40cc90b08cd3008402d807716b6005400b80112142042402d8c87150e2f5c1138953215a08641458337067e38fc04686691c79106e010805b00ee40f45ad80171271)) (q (ReplayFast.packedGroup 6 0x178c56349e3919207e4867815b071e27d2490c92102dd2326075810f13be232458249df8ad615bc48948c981d6043c0948a2715c2151c0fc81fd161a111c834878720f605bc27488c9124303ac0ad8513163a2c22464cb11119229f426584b488a704a45868a2715c2151c0fc81fb03660cdc0c98b168253017c04bc1ff03f62d5404b80a281d7114c075815b022607e40fe812902da0c3c5a348e980ca19ca094c0eb02260ad41e281f9076e07f4094816e917b2b042ef8b2a88a703ac08981f903fa05bc28984528b8707fc0fd85c3117a218403f8920903302f405444538bba17845c0431383f207ec03581b4825305b4289831281d704a4075881913ca277a18dc2b5078a07ec1df81fd059e0b9c49a907e8253043c474881901d607e40fe831b02da0c3c2f28453025229da23fd1010d92151c3a3847f140123a6075881913ca27c240cc0eb07be043c2e985c503f207f447440eb93c607ec0fe80eb020e0504094cafd098e0b3c0fc81fd02da05bc17484e910d503ae0758a8322b62a52075c9e3056a07e41df81fd021e2d4c1698b4f12ea0264521816d02de1af400982e909d2283409484b70f361bf415e8337140203ac2a380af14da0064880412983fe07ec0fe81250252206407181e514d92d4e08789e303f207f45a9816d02de0ba427482b90e8e41f425b84cb16652d4e087831b83f207f40b6831b02dd278e5a0915b16a5244e0fc81fb077e0edc8ac8361114301b40d94847888e434a422c1f903fa457211fc5cd0bae117405e81ff089610ac3c5884104a2211411f89e2908329ec00986aa905717341df8697017a2bb45638b6116c62da4517827104a21a24489482580462b9a05cc1ff03f220ac05c8825010e20cc0628840904b07fc0fc81fb104a031441140b983f207ec04180b901022272415c82b01022282415c1ff03f6211c043882aa2b707e40fe810f0a2e05ba8abc5c503f207ec2e691590ae204545bbc06503692dbe8ab800a932f456c4cb8b20963b178458e4b5396ee176c5b74b4796a6176c5a34423884644028afc6c703e1207e2f1881ea2bb0c240b6515b932e2cac20389fe95b30d742b68a0095732ae4568808d15b122c608781b4914307e40fd88b1016e228205ed157017945662e283bf0b9a0edc1b085711401455e1df83c900be09aa8aac1ff03f2122406c515380ca035a339c1f903f60efc1db8117052e19ca05ec3bf079202f4135515183fe07ec00480a290db017c05141d583fe07e40ea886ca29f29b426a8a4c853b0a74024514d8b8a07e40fd85cd036a06cc1af8570a297008c0108a98a29313d488051478bae173422b514583fe07f40245143802e005450b513f9402174c2e281f9077e175c1db913ea28304244644097812e2826020800a932f265c5048405168d44fe1b08115086544f60ff81f922770a3406b4b37803e2cda89cc5d30b8a07e42eb8432a26f016c835d06b12f5039683e906301c9119e51a83c708cd44d61128218a267287410d83a7079d44b62238092a2571bfc0985129a182063234ac6950d36155c2c390e0a24f08a413d8216a24b09f410b82b10c21448e30784850d31447e1968a9aa18314e429f84c08a6f19348608537065d413629a904c820b0abc082511d8a66161c2084137865a04dc0c6509f822a43da6e1c3e108e130061d08c008b1b163434d415d82ba002a09ec2bf0232261c870813d036e06ec032816a91470dfc4514285864e0a1222ac32308a905560aa9100956b13341698ab5056d1cae13d872a967f0c8c6e18b3f213d4466145893a8837106c11b483d830620f288bc067034a002a347c30504310a1629c868e84f30a1413c510596a24382881cf0f1dde114465250e18232130a17dc2db05f62a6a867c1190a260c240b950c982221f5a860c3070ca542ee0359103036542d64668ef11dee13346ed48cda16a23346f050b589aa132c78d50b18a3e147429a83f6826305dc00781308a0b14140c8816ca14715f429985a30821428602a8447085919d62a78674a12b0d841cf81b4a1131bf409982bb037e0cdc0dd505b8b4a104282bc47707ed414e766904f8bba3b4a59ec4c9167910d63778434a07b0cfc83f503980820962520c4c91481409e027800a9707120c5c14599838e028218cc59906310bb602f82ec920300544805025802e415a1ebc00f07ad24be1e1892e8b2b124414a425f80c2097a13fc06d04fd159600b859488a707f40fd814114ed0bb6229856505d9156e0e381b288a70bb42ad84529d0b055c74282b8a03709c42fb427984f20f3a7bbc2b111353b6676c85db1da53c562ef902c9d733fe42ed8ffe9d673c042ed8f069d5f177c8084ea98bbe35aa35dc5df1eed0aa635d82a89d0b0b3c0ba8142814b009c0524a418f361dcc5204e818c92183273fc0231a7939ce2f08f669ca717842ee8d0a9c9717842ee8f749c7f3d6c2ed8f549c7b33c42ed8cea9c77176c80d4289861a0a2410d4e3580aa32da349c54f0d2620fa719c5dd1e4d38be2ef90129bd7120c09148039f36176c7ca46439c4e176c710463d8c8618f440182bc9bb3016455f4dd19bf6176c6fa4dcf8bb6368a6e6c4c90f4d240e481804a9b8f176c7d04803900619ea6e2c0211b8301643644883910624521a1c017068535fe2ed8f1c966314145984d7b85e613dc4354809867e) (q (ReplayFast.packedGroup 6 0x7560ff807703f21ab452d80c9164a2ce403585c50bae122c0ea861f164d07562e285cd0962153c2b881d4819301dc51080c904da26740d7829a819301dc510854708be15ac4ee80af00d611f4064431b886a1b12064c06714b60084593846301320f140ff81fb077e0f241db8b71164213d488084bb0bca1e4c56080a30dda0a0c51480c900fa253218cc9dd14b501de2e985cd0636139c1df83c505ce138418c8913076e0d840fc81fb03662074474805f00ee285c5218a291492197c511407788ba01da18dc4e10632244c1df83b706c228040fc81fb03662074474805f15fa0b3c18d8077002a1a5e00689ff0cdb1af445e431b942628a45248a2306360cfc15d89f30e861af43988737143d138618c83bf076e0d8458284e1140202bc2a381fb03fa20740948b0d144e050400a8447098e024a270cb0516360c641df85d3078a173417384e714fa1354446881d02522c342238a268633045c1df83b706c2174c1e285cd09ba0c6408482e700822ccc5728b39164e29fc19f84cd09c1197e19f84d509c30b4c4aa445d802a004c53f431980822c1203bc0bd140202bc2a3806700ee2b945768a57088e0084836407780ce28042a3831916722da4539844716fa01da18cc1ff03f60cfc18c8a5b14c2111c48f88bb10b90c6619f8067140202bc2a385c503de175c01086c90d8a1cd43a388010f0a08e411d90c50fde0aec33d8249049a09b418c89f10172217c5b2850f091510a63d990c486370cfc03380af0f42004439a8747068e08ec86287b3143d0c4e031884c828f045c353413585060902060c0250d91019e04c8ab10132019c50d805f0132025c5514067813207fc0fc80c114a204d43568067153217948aa8aa4826b026409a81470182294435c8a9f021203ac42788e90a8e0cdc18d8aa8826b02640608a51028e0f141df82e714ea004c09a85b3062610a408a80eb10a6151c0578a15155110a604c84cd1552046448e431381322a94336801f0db104d604c8a75077e051c1e282e700e2174c0ff81fb0bae17345538aa309ce116426a844710ca230403f84ed017a2492060c3130182014404c8aa3085204d43ee442981320064415431381320c4a060c0c103f607f44704135813222c2060c09914ea030426684291551030604c8a7500260f140a383bf05ce04d432f80510ba607fc0fc85cd09da10a454e84e11076030406286c90e6a0dc45574429877e051c1e282e70232197c038809903fe175c2e686a715b22a9c55b8697155e1174225868910d104d635b81350b9a174c2734135813204d4189c015154504d604c86b9153e1adc0a38135098e01440fc81fb08520c4c035854703660cdc18d8aa90d4e2a8c8968aa688531adc0a381350d7210a440ec1f903f601b44ef81b48853026435b8147026a131c02884290f02417c40e83dd1545207604c881d154d10a604c8aa7085220762258aae8d6f02640fd81fd103a1adc1df8147078a046c173811509da2dba40ec0990cbe207c1df8147078a0b9c0ff881d109213b454e8251155d207e04c81fb03fa05040208aa2903b026453a84d515451ade4628a748cbf02641e283bf07920edc07189fb0d7a197a214c099085225ec2a3831315391a9e0fc81fb1089051e04c8aa3028e1a9c4588a1a8d4f051c3538099103a2a8a353c09915462a9c2228aae828f02640a385d30bae1734353881f14ea139c22b888c8d4f174c0fd85cd03fa1a9c0a38099154629d400b83dd0ee61adc50d881d80c6025a35bc09914ea051c2e985cd09ce207455180170d6e294402880e310561aaa35bc1470132174c2eb85cd10c201c440f8a7509ce2324446845910a61ada446c1fb03fa256c460811d11191ade46480991546051c43080151552010435b854701d5232604c8aa310c222c62288aae828f026455181fb03fa131c26a814714e9218604c8aa31436017404b484f83f207ec42746d98db22a62429c1170ad603aa427c065036521162b5806d036920760ff81fb03fa214c416811d103920ae36c914a903f174c0fd85cd03fa1a9e0a384dd021a2bf232fc65f153119b604c802b004e2a9232fc5df0d4d0e3e02a865e8077457c01d4099871e13b404c438f81320e3c087829a871f043c04c81f903fa01ac490914c83b707fc0fc80671375056e26587dc81d707e40fd8b76813322c408781db01d6174c0ff81f903f6175c2e68099071e1af4586913913fa2c1451381b500ca11642238a5901c6107c58a840d10c1026645880bd021e076c50085d303fe07e40fd85d70b9a0f241db81fd013245140b7904d0cda105c27486b9108a056c22b80a9103e02ac147835d03aa02e44158a490a9e28ca40fc81f1426213c8ab481f9192207c8ab48c994c2293452d898514c9026645880bd021e076c50083c503f20f240fe809902da0afc118484f945e291c511808d147d0266458810f03b603ac2e281ff0bae0f241db8ae1161a44e455e809913fa0794513848b16122964147846b04e2038c427466d81d62af404c866c9163076c0fc81fb00da22c242fc1ff03f2252c46c80b710bd22be00686aa83b723244f1811104b102e60ff81f903f602e40ed88db122201fc45748db816e02ec46d49e391920e3c2e285cd13c615c48778309103f207c4f249f1815e151c4f8481f903e2ae24f8d069085e118c05c49e596ca) (ReplayFast.packedGroup 6 0x15b450083370fd1025e03d807d01ba2b9203ec1d900ed01ee03d80150022025c05c89f30d7a01f205cc1ff03f602a405180610179025e13f807680f701dc13f807a810b00a4880407b80ee01ec020808080f7021403d85c5078a07fc0fc81fb077e175c1e483b7017a066c05489b7142e025c48389a7008202e4355879b0ee642bc25c84b707b628b42a384e907fa06d438283f4817307fc0fd80a900ce009c00d89a1143d025e03b85d30b9a139c3fd408580f601dc03381ff03f607f40848081017a066c05489b7010a019486b8a13059e00848a08ad90ada289c5008337167502160fd807703f20a5c8a0408183f207ec042407b80ee07e40fd807b01020424042c06b052e4532040c07b0212019c05e8081017202140a5809703f607f449a87dc80f7025c03d80b9888e11445b0409780e202bc06489aa80f701dc033807b03b602f404280810296053c0a686ab0f16076c0fc81fb00ca0a5c3358097008211fc22981b4812f274c2318af112f62d62040c097010102160fd81fd03aa21ea03dc077010a03ac03d8a8500ce008405e8a7b09c21e2c05c40eb80ee021407580bd00ce00843628731000e1b8c0f18aed16c2094411b8877016e02020f1c0bd00ce0084355878b03c62bdc05cc97b20d2118c2a380b9140209b419b899883c7019c01086ab0ee601c441f8783047e1ed4263846308d60ff43fd83f7168103ae03b807b83f207ec03d4085810a293203dc06b06be01ea042c06701d6009c00d808514a907560ff81fd110a01fc40d40eba1a629b204bc1ff03f207ec04b889f00fe20e204bc1ff03f207ec04380831045025622387dc80fb287c2ef8a3880ef03ac04a807d00ee0754276806d012e288a0eac0eb00fa01dc276819b83fe07ec40c8a2281d701dc03e8071033607542768aed012a111c4d5801501d6151c216878b03c601948aa913d06221aaa0f1c07d033601dc2768aed012a111c03889ab085a1e2c00a806716ea295a075c11509da03ac8708a57098e019c01087dc83ab13b457689ab1602455c578854f0869066e04a801500fa01dc03381f903f613b408a814700da2bc40da8547015e04a421b8a5708fa00848a48ae8825301a449e409580fa01dc2768ae480fb07fc0fd823300fa025451480a9062602f204ac07d012a01dc0ff81f903362c9408a812908be296a094c07700fa05e404a8128810307fc0fc81fb119e22740408832833701f403b809513f2296c094817980261ae453f412980ce008402986c50e6208e406ec251165d01f604a80770252066c0ea807d213e298203ec233017a0054029844700fa03744bd829d0f16087c367883081bb111c08a801500a607fc0fc846302f203ac06e854704da421c22e417980a6019c0bc823b0d721cd452682c713ee266435e802714a901f603381f903fa08e444288cf00fa1cd20bcc9ef00ce07fc0fc81ef03fa092412686b9149a078c03f881b02f220e20f1c06703f207bc0fd81fd113e21ec0bcc3970b3a078c0bc83b0853b07fc0fd8863124601fc45f421f83fe07e4231821f04a2454c53541d5833608cc05e8129002a014c04a80670042106413682710172118c0ea844720d5075611980bd0ba6175c56386bd140e2d7420f840d0b85066e094801500a60254033829d06da075423e819a8833014c00a806706db00844cc429d83aa04a400a809508fa066c138836d012a04a4029801500ce11f40cd8021053a174c2eb86bd0832265c2e1436d80ce008402986c90e6a08e41288ad08337066c094801500a602540338a5f00520a7452f85d30bae299c20b84030b85066e094809503fe07e403489db0b6601a400a805303fe07e411d87350d9244ec1884129812a01dc1b6819b0252284c2b88a2d00ca44f44de457183fe07e42d98a2f022a117e03280eb01b2035c2a3846304da422a1b6c1ff03f6005c43686b9142d066e033802100ae025403b81ff03f6066c054829d848e16ea0cdc05700ce008436487350e6e287c35e86b913e6285c51c819b148507560368436812b01dc03385d303fe07f419b8a010a8e02bc0ea811920b20ba41b6805f00d6051c427843508be025450986b92286285c57a8a4309d213545be84490ee60a744f9409580ee0cdc50081d520b20db402f811900d6051c4278547015e10d422f80bd002a0254223845d0f16138435c914f012513865be8066812b005419b81d50fda0b3c82c8119140202bc03385d303fe07ec5b48a6100421ae45428af516c6172c86984d516fa02543f0866f0c61117e05e82e9023202bc03385d3079228a452d8b250d7229fc57a801309d22df4224878b13fe27c435e912e88bb111c834443580ce2b945118a5715da111c010842d0f161ae4420436d80ee0cdc0ea811913450c46033802700522b0a0eaca010b8a07e40fd85cd0ae20454450407b808206ca03bc07700d6002c020807a819301ac0fc81fb008206d2042c6bd13ed01f60a586c880f701dc035806701320f140ff81fb076e2c140648b2503aa0c4456082ef086a0db419b8347014628a403e885500f622d203ec1ff03f6021403e882686db17140fc81fb0b9a28041b681b2886b07e40fd80af00aa06d48a88a2883ab01dc14180c9164a07fc03b81f90d5a296c02c8b39160a17142e681d504360ba41b08571164e28042a7833701ca26221b0c06b0c3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c1648a5d07360de420e85a513b2082410b826721d10c4628783f90622246a32fca1d025519661708acc8c830b844594495a0d212545a543a5851618d41d2821a8c732e7c2ee8ba48c3f177462d45ed9882176c61d45d7846a42f42e9c8b90f5e04aa2e6c061141117162d985c3808243922ddc4450a9e047a2d9c5b3002e00540088b948b6716ac5e8800d190116ae009800f1739169618b82230255167e18a83b305cd16762ce8c2b001e38422cec01700222f5a2cac5db1ec112ce6c68d91011a361a1d4c3a9046a09f409582dd13910b1608a82c487070e0c0db442f8b9e19021f8c3f1096610ba2c1c50f01d507e61ba81f88ae31c248378e848a7f018c0ea453d85724434098421584f60852288d1290a7e235488f450b87660ef414744ff88a2094430344ed802e1c02273c4c30982155427f814689c3136432c40cf819e2be226fc2ff061a066a269c6a5213623dc31084a6895b038c2258518883f242c0a381cb028106161fc81db02de061420f44ab8b3e246a082c0d7020a037a0b6c93b06160e9c0b644918306123e0268047095a105a240c5ed0c5911fe22287aa88f306d40d881ba88e3017c0e380fb20aa06c40da445f898e1fea22cc547012511562a3884a88a7145c1878171066a193a21ac403081a30e2218d0130bb6407a06ec51301ba17d2213c4271d6214447ff44278a1e144c74d40eb81d6131220cc569098502be08880ae8067045416584d3006507f603590ef03fa1392192c2b1064a04aa208c6a50c1d101e4ba81ec878b123c1e243f5892216543c68470879f0a9408042f185e20e520efc52303be09e21e4c01521310e7e7e5833f1e8106c61cf81ec835f06bc0d843c58b2e370a13cc49b04f10efe28584c4876f41bc83d8393057612e43158678876301ac86f4105894604121cbc51507f50db62d5860c867b0cf460c8c1b0806308219ec815080e10347c043339d163a7c2068be8863316a42d5861486271ef477c43118a761302176c477028d0b560e5814485872cf47a284cd1bd90a767248f4a852f38544558e3884f30a7c0794277877a0f0c173424d8c720ada0d6c3fb121616940a340918122011a057d0cf0a2602bc0d689868493016c0298ca4847f0d2485d41db820e060c0b74167845208ac09540d982160b32021c1db02ce010c06c40db8012036a10fc49f0956426a109c2cd05922cb41ba812a8197032c28880ea80cf019c600420180ce09e20ffc067223907f60338b3e83f7019c85141f980ce11520f7c067226507ae03382ec83c7019c13b41db80ce11e20eac067067906860338a4a8337019c4bb417980ce160a0b3c067131d055603381668067019c019414f80ce109a0a5c06705a9051e03384108257019c1e7412793d61324049411f93d6132485340eb80ce0fec2d2890b098213f454640dd861e086432783330a790326033843b11ae13142408aee817b004456d40b98a9e1cba057c309059902b60348a02813301940f587d0812f019c2be84df0a1e242c82d83fa810b143c0d0408188d6441a03ec54f085901ee3528add0426183a03bc11504b1019e033825900ed019e020806680e713a4260406780ee01cc0ff81fb2126019c03e807b0d2e28a2039c06700fa01ec0398a29002605e453f8109103901ce039854703f207ec031913f010219ac582408180e6151c500833700fa2b94031806700f62d5412382390e6641bc2e981fb0b9a07f415a8673103a042453f84df0576049c090812b10f901f60ff81f9009e01dc03e89a50ffd01f603b89cb1452014418c406780ce009c00d8ac10d7a27fa03bd14700ed01ee2e685d700ee1184039854714020cdc0ff81fb0d8a1cc486382470472424c572407380e62c9c03b8147228d01ce2e685d700ee01f4038845900da17342eb807700fa01c422c84b10132174c2e281ff03f201ec2d98b210a36020406c806709ea07fc0fd8431010a231c0398872810317342eb807700e211642d985d303fe07f400688e313fd01ee03e869714b601f42e685d700ee01c422c807b00fa01440338021096207e40fd8a01036a0cdc0848115012e02b4582407d80ee451c51481f903f6018c03e81b5145201f4258808121ce025e0fd81f9114a07f444085d30b9a29fc26f811f11c9020604b89ff03fa07fc023807d0962174c0fd85cd021229fc26f8081104220bc08f886e8103018c04b89ff16aa020452d807d03fe07ec1e483b703fa02dc84986bd04020a3c44340ad8d921d1c0aa409780ce020452d802100fa280419b85d30b8a07fc0fc85d703fa10cc084811514fe2c1400781771102208405687b120de0552040c07d14020cdc25880670132174c2e281f903fa16cc590851b09ea225c473814d12fa41dc58282c320a901f603e866d13fe003c8738a7e80fb01dc218807d13c2296a03ec07700f710c405780670042440427484f507f62c8203bc07704fe01dc03e807b164a019c0fc81fb0cd613b41ae804f00be019457280bd140228a452d817900422df4364878b0e6a27c413680dd046d01f603d8b2500ee019c05c8a2900aa01f405e81db14b60084040835f022e04245008b2714fe151c00986ab0f3612e42668b3280fb01ec59280b91452025c03e8ae500aa2ccc03d8b0500ee174c0fd85cd03fa032486b8a7f09ce0b4c44140c9878a0efc16782e72282) (ReplayFast.packedGroup 6 0x10403a810f1d15069e0d3844300821d320d3c04100ea3efc02185df1dda037e24180ad034e037a3a6c04306c6177c77741a586c60694765463b8bbe3bc228ec11500860db4020851d1ac643fc2ef8d4e8a3b01046c7804100ea361400481a11b0e016c0878109022e34ec0d68d8905a613342ed84ef1b222ee447885df1a9e0f5c31c8d9286db01d40208f8100120fbc0a48117042a3b7487f81a10f5e226c31d846307f60fdc306853506da14743528649107518ee02080751f0200247c481171f1604243d18f85042a3b740d08f8321fe3cbc02d87af035a22a47c7808d1f1a16d42a3894f069a052c40c91348b6b1d3488444378086010421b804100ea0d8c7c044378bbe3b72161c5db1f1906b602081ad022a37fa0d6c041035a045c70841ad808201d470681ad1c3210dc1fc82c31c364274323854106510b0e02080751c1a10dc2db8d2307f6118c00481a11c1e0b0c6f6805b0a9e250c072826d04e21d1c6ed84778f52431221bc04100ea383400481a11c1e0b0c6f6805b035a38642748503042a376c1eb8e1b067e153c3ae874b06d6118c174869f0c1a287444d43d7952201ec2ae814708ee087c1fb407b8d4a253c31a833704fa158444d85f100f50b0e02090ff1bb608562ef804283d7176c70941ad8bb6010e02080751f86085419b84371e8e04547c3833f1fd2043c08481171d22384c7ec83d70086362c02b8fe5099a35ec2778fe7058623c40a9801319ba07ac7e781ad05721d1c39f80e50d8618ea0d6c2e905de443c77941538042015c3508493072a1e6c36981528087010408b8fd90212384c3a88041086e3d1c03a8fc308863f3c02d81151f0e08540848e1307ae045c7ec810f1d220cfc7f48337001235ec2778fe705862244478804301ee08842098147039e1574051858b0d05010e0208215086e3d1c08a8f87022e043c74881091c260f5c03a8fc308863f3c02d84ef05863f646bd8fe711e222442da833f1fd20cdc0048cdd00260294779912704d60eec1c2818d0d06069c2ae8043035916d602080751f86110c7e784371e8e042470981171fb216d466e8757099a138c7f1844b04a2116c492475780823f922dac041086e3d1c03a8fc308863f3c02d81151f0e042470983d7022e3f642da8751899a3f922dac1171fb20424709810f1d2235ec7f384ef02f60b0a277c7b10da604c20bdc0090b6a03dc478875702f510de02084ef008201d47e191171b1643fc7798023001206847e78059042a0cdc121810f02123a4470982ef07ae0e54009826319b908560208215022e3f6210ac04100ea3f0c00481a11f9e043c7488109022a384c7c383d705761d1c83e8fe5099a1d4410a8fe70d0e12e42a3854f0cfa3fa21ebc2d31fc905561fb800907f610ec0aa8436855f045c084804107ae3d0c7e68e0f1fae0cfc11d8057055e205c77782ef0bbe1d9481543d7822e042402083d71c363d3c7f0805b1fe613343b284b705de41ec77d87b10432089c61a43d7822e04241fe88411e8a0f5c422c5df1e8d0f5e2a784bb0f261b1c4208ded1d96086410e822707ae302a420c05b138920ee08b811502120fec27480411e5e3e147c18dff1f1e016c2a784bb20f61ec460c8f870bbe443c76e45558aaa051a1bac45121650b361ba82cc8a0b14140b946db8b521b6a41cc33f0d120852419c055088e0fb2238c10908e1121600d8484904f0054413459f8646167a418c011166d02662e080988a6f0c1c29b40d78222035a34bc1090d2d00be24c802e8b57005c2d544e1821a1382417c05b046d20ae08980ca855b0ab485f4485802e05dc242482780a63a1a411ceef21fe3d0a0fdc51b03f5037e004828d01bd12a60bb86c721860f5c25481569043112c02a854f20d9207e2f285e31eb52076202840303bd206e22885188943128430a435985de0d621b6c5a906d91f0e2818146875716b485883ab0c991e8e07984cd09aa3e123ccc6f10f451dde2ef8cae8d6b3c1c2ee8f248d5b016c11c435980ae406a1a8c7990d690abe0208d8684f709443d642158f860aea06ccacb060e1ab2019c06b06b225ac019824281af0c1403281e721921ddc06c83510256085413d82af01ad1dde0e4834503650fc635587770f160fc45594819861a0bfc09548158ee241f443a47ff9592395a116c12b033608b410447ef802a170c64847d1888a047a3dec35f129d1eae23191368f1b111c093472f871e003422580e30f021b8c43b4709838e431a024c18300911c16371905f011e0f740df88568e0313342648dc8806b26a444a803510e105c6087817085870104616429d85860a747b640f39c0a382c2648dfe805f00bc14980b301e51b6608983050d5a0b2228dc5c10b9e146a35ec01317351ae60118bb48d6f2a6c356c37520b11a9e08b82588ce72f8c0108bb486eb0dd45968a1d0ce51a5e0e3813e8ce70cac09545b18d0e41ec83786a50cfa19fc2a383370df212e206ac5b101aa2c0a242d15f00710bb624282ec8cdb01b40d0466b8b0a051a251c6ab1325033e25180ce8b4b162426e43118b4a005418880110b862e8c2648a09174a000c0368ba10bba2e7c3dc8445174d18e62a7903c8623282402f831084cf19641334311802200545048ba5001218e418883788c73004400a86388b4b2824008801500be2ea21bcc5db1755099e11a82e10c82)) (q (ReplayFast.packedGroup 6 0xab6360828d1ea618d419f86a5201504d661c8fc10022401480182ad1ea60aa46cb8019043e33a4030826302690ab67e087af200a400c00482ad102e41541748ce904a21942156cc39002210d46cb805700321ed4364821f087a111439a8ce91fee08e423a8063048e0b4210fc43506e9059e0b38216842b0024193832d0591084e02f855a8363015c05241ad881a20a20d3c307034b2874004821306560b220d0c44b04a21d6a0bdc05b01cb153c07287350e8e10a4420416982d205ec498862b128105ee3148627126505a648c89170c4a24520accfaf00f7176c7db407580f6009c03a407b80f634d400e8bb080f7008c010807a829b009c0118d3e822344c46a140f7866224b2062c51707960cd40b8407b80322f8203ac02100362eca021c3870b1900de736854f1cf1002608b80430ea2177c03d82b5006e03dc28e804100ea00247768ef71dea06847778059021e042472a81ad09c642d42ed82d309de3be45fd8a9111e203142a3854f1df602fc4a782e9076a23540d8876503f22222062c2d3008201d4776800903423bbc07b851d00b2039436587470fbe1a2415b862f1df60ba43cf40bf899a427456e84e90caa0f043ac407b806e010431d40378ea205640a680c5008200dc08481ad0bb63f7c07b851d00ae01040888fdd1fc20b4c19f82bb0ac21d1c11382c7185500de084807b018a11f40ac814d017e01040d68037034e05a42ed8ff082d303dc28e8057008216d426682d30bb6151c2a784ef1fea30cc11389530ac2182c3f3403781ee147402b81ad08fa010401b8fd11fa61334169811110723f5a01bc0f70a3a015c08880370436086430586530c9a140c2f8403781ee147402b82e9006e153c0b2d0c501ca1d1a01bc2e901ee147402b81ad008200243d78ff31032133416982b702a61d1c879906309be073401b842a82b303dc28e814d018a01ec05f820b008243fc23e8f45042a016408481ad0f5e3d2c14e85db0b6a0b4c27788a91e9a151c6058f4f044e253c1a688190431053615680bf00f6053406241578bb63a5a0a6c0411d1e03dc28e8057021e11f40848e8d0bb63a5c0888e9911521c0474a41118d4a0f5c281890507f103162218075008203141368fc1034a03dc28e811506da176c7e48fc51f8e04240d682c105a61334254875902a620e42a384e900263f2c28d8abb19ad03163a880750082031410d82e9155606940888fc51f8e18d434f86a51f960cfc86286890e861ff433b4111856a0e9418a40c5808201d40a6407b808201d403d826d018a3f04088814d94320552088c6151646069410d8aab02220db4183815682231a7c03a804105d2002415a83150d4a3f2c19f90c50e861ff433d85470a9e10ea062c07b04da086c1fd81690c2a0c6432490b0817f118c03d826d043603dc28e80bf018602ec062814d06da0c1c088815707f60c648584157808201d40aac5db1f91053610d821701ee010403a815502ae05340ac8e8b0c22041c0b28953040a06b40c782d31069056617483fb09d21d943a6414d80ea010410b81550e9a0b4c0a641579f821844892889a82ab1844158889b1f8d053610d82e9008201d41ca82b9001e1d04861815909d20fec4a98c2680f703dc28e817b00f60cbc0a484370f261e543cd90c30e621bf45be84bb07ee0fec0aa84e9021206b410f823301ee147401081150a3e0db40a682af05d2055a0a6c121029a0ae228fc11506da08cc07b851d0042056417482ae89770b043a6443b88763efa160c0f70a3a1e6c37e87950e6241ec02b804100ea3f1c3d88c27044e08dc10c824705d20b0415b836c886f0cbc0a4804100ea002421b84e909ee0fec7e4851b097610ea28dc04100ea3efc28d8fcb0a9e12a43a6451b81ee147402b804100ea42744e882e906da17dc19b894f097704242a381ad095344247e344378212010403a81ad0eb23f1c1fd8155008201d421b83f71f7e147c28d897f11e63f2a21bc1ad0082087c25d84b7099a3f4c2a78ff2843f14d410f432fa1fe082c0d28155042a0fec1fb8149065e1e4c3a690ff034a0fdc1fd853509d20ff407b851d0042052402084a91816104c113866911ee172c10c432f8a6a13a402084bb0a9e3d3c10fc6690b82087c858407b80f60ab687f80410012446c73442218bb63d3210ac04110450696020807521fe3d0203dc07b0349069e2ed8fd4834b01042218155100901ee087817b08860fdc1fd853500820fbc07b851d00ae01ec4208e9907ae42c42e0866880f7010407b851d00ae1cd407285db0a8e153c74b807b1d3105ee02080751f820fdc1fd8535021206b47ee811506da010403a8fc1001206847e690ff1e8a03dc28e805905a6176c7ef83d71fc2210419f85b881ef05ec020807501ee045c7e040f78e9a1d440bd804100ea3f1c26680f7102e0ba44ab8c2705a614f4221417b86c603de10a804101ee045c77840f7842a010477b80751dda069c258810f0212045472a81ad216a10dc16980f717f613bc02d81a481ef01040d3821500ea3bb40218109022a043c72a81ad0962138c85a8ef7086e0b4c2ed8ef9065e1084478817b01ee08841018207055a011c47689610b2617cc4b1432f9dea1084650845b119601544ad84ef04ee08145fd889b11fa23c44d8832f0be626ca3a8c11506d91d3608481ac89131dec2448b868887) (ReplayFast.packedGroup 6 0x28942a4421381f6084c2b38b028e2f1a9438b894e8fcf111c3ec46f38d4a1bcc2c0450f92f641841ee44c19a86176c6a444a18d4a1284208415582aa3f0a04bca050a1e23c404b84c08b031a944a7867f0b021a6a3e1c5df0bc63eca221c5e308851ece2f18f148f5313ac165479f889610b23cbc2211e8d1e4e2ef8fce8efb132c2648e308dbf1aac36f4777804e434a3b4c5e507c514fe004853e8ebb177c7c344d388ea23ca094c1290906134a3abc5df199d1d4600e802317711ae600e86b88e9b177c675474b803a2eea3a1c5e31d5d1d062ef8fc286e70dcc054472780361e9237ac0250a9e423236fc78b21411b2e19b894e8d83006402c87a48d3f132c51a433980360ce234ac33f00b62034345c7b313310cbe4f3866705063ddc197860e8cf7262c5a543c7878e18c22d3c5a7065119ae83d87b08cd3132c349465580b61e5c87a46538082160a328c00b0603013c3e940c58a2e2844062864706024362041c4c90105193600e87828b23111404043f58c0a16441fa464b888e283a31ec05b056118ee10d83a912f118ae89587908c530c1c10f4597898e4482292c1310da61bfc3b7879110e912763b484ec87c3182451a40cb8232032a1bac01506e908a60a382ed154103f624e866a808f03f41148046875f14941d743c587823bba1d7c59707c20f141d784fa882f105c0254627906e124a312c42d0c17429487a455f80b608ea194c64b0652194a273c4e70abe130a1bdc37b128d17ce16988388a7b2c4c0dd44a585a60bbc29e4373894a105a0e1c3730aee154c36f81c28be340bc81486892055172e31182a70ef9145628a87c28b7307fc34145af988a038c6d044598bea144c263845909890abe3c582ae8b4b00540088b968b27014465e458d9a46003c5dc432d9fea176c7f44141828a0cb40a0458b802a00445c9456f85c20b222b0c4c9104d156e00a8017190d155600a82510a61124600a8451092114c622885308a87015c0d1453193360f6228fc51f0bbe35fa28fc5311e2d14762af855486b30cfc1ac451b8bbe384a0f5c1eb1c31140e7f184e18bb63fb226fc0150d160f6225dc5db1fb10a5e14b84bb1fb613347f544bb89964142254cd030bb633f2248c98d06e111f600a801906e9114e2ef8c2c8887177c7f3443b8bbe3f62196c32d14c510de39a872d0dce1f0404581df0c090f5e111822502550dae2228606810f153c19f863d067e153c3a5863f06d5020e4b786ab156501fe03f882d0106230203fc07f010e21921e0cefb0a9e3bc21c3c09b064f0e1c19343b59986176c65e434f8bb6337204dc1a505f20b0400483cf12a6089c21b809b05c20b740338542813711b404d82ca800b341c002834f19a10e1e2ed877686db060c0a040eb801203aa1a7c5df070e32aa19cc4c909ee1bd2143c28719b90aa62ee8cdc850f176c6714005887612ec1438ba7000a006400f8c7506c633b2002c00519360db40f28c74800b0a1c5d38d0f003610ec0028d0719be1d4c264849307ae33fa002c287174e006c1058005078233e4248836d05510a1e1a78149056a002468385df1956002c4a98227086e09b410c80f707420c5423e85df195608641748cdf1a1e114c26485dd19da01ac0369121197e110c67c40058876337c00284a90e8e1b241438cff0d4e33e41da83c0850f013c37e87471a1e1324520828719f10016254800518ea0ce425dc3b519550ce61b1895719da007c5d34005800a1d1c68780c1004233b419c8cff102a337a254c2bd1a0e337c17485df195608641138ba7062212a4154801906d912a66878d070bbe32ac15e82e90432089c5d382bb05a6322c254801911f631d2254cd0719be177c65582bd05d2086411383110012002c02784a904da2662254cd070bbe086c6554491866e0cfc689846180da09fc2b788d70d06162c230443b9a0e337c2ef8cab056a0024188843b12a6089c005821901de0e8407b831508a611f667f831919da17746834453856a337c68385df195610ec18889530012002c11380ef01ee08641d08315066a0ba413680031a1e09640358cf9197e17dc19f8d1308861e6c534872888871b3c37e882f0e4e0ae21b6cd0f1a0e337c004836d19fe17742648ced2242409c355436d869e02ac1b683cf8012002a1b6cd0719be177c655804f000e124c82f83d707b61d4c1fe8403174e33b41b68953044e0f3c02543d79a1e337c6838009098e13542608c8b09d217742b88ced05e60c64688434f9936341c1a78d070bbe32ac004845307ae344221dc00921fa0c440058183086f254c11380ee87af176c68343cb828604fc4c085a48783016c02c82a8876b177c6834387834e176c688436d8826415a1a7c5dd19d90ce664d882b19d903be0268047019a0a94077433182321a541c08338865f172c19743258256449413e8217064a448a197c5af07f50b7e16f89c8827b438408b90590fda06ec09e88a283ab01b408b81d4864f32a42f18d0a86130c2406243198012160a168c4e109210aa66558c75055232fa166c3f107a22aca160c305034900ce004806b069e00ca158c6c50d561e14157c7730c390ab627b836e843f0b341644135a006087c19b81351721087e61c8fc10022400c21a90050bb6177c8048eff026a0ab46cb8019043e33a44958f53067e015c80587b50d4a1a142b784451fed))) (q (q (ReplayFast.packedGroup 6 0x25c1d88f6720663f541ef8387084e03aa1c3cfa70292138462683110042015c19f87a113321d1c2144085812e01ec042890f1e263f5481680091d620e940f5847309c23d9c626805708be1d4a04bc07b012e2e2c06581190c660c5e09086b683d708d42e9409780f607ac5c5831700f620ac04b43178c6601ec0a484e11b8e0ec403d831706220e1c404859483d71a5403d890f0c660e94239809700420c5c3fd81c1098e07ac2ed8cf7104e40a234ac07b171519de4b683da8ccf177c7f4458380f6373a1c3c5db205d0c9e7ea83178bb63f3a0f5cf43197217547b140978bb63aaa03dc1c1064e046403d83170b66025c1c38013002a07aa18bc1190b060c5c04d810a8c7f003c616463b99ba004c709406180c20f3a193c319064d16e62e28bfb001e376a2d2c5df19ba0034616432790560c9a224c449001a32d2270c09109c1162e2c58c6b001a2ee22cdc7ef1ca915ce2d28c93001a2f9a2accbf900223b721a7c311183200346634327869e070403d85e30416177c19380151fcd155e2ab8c35002a2eb22abc00d00223392284c5e309fb13f46198015175513f6006801119c511265cd8015181502461138953079e08641d08315121a03dc048434f80f60d3c22481c109c23be400a8cae889301ec0e084e108921f22270c227125e254c386821888930054193434f80f60d3c22483111865112603d800d00220704671434f869e01ec18885db18590d3e0e0807b002200341a744339f1a176c7c3432f88c60ff44d6407b863201ec1978a92862f0464170854b10560b241cd8317042a00cc34b899086d7177c2f19042865f0c6403d85df00b2008c2f1904305623f9a17cc4470f69087e222870a83731a241b541799a5a11245e1416780aa016402d8c6882af04ac13e816680f701ec31f8119043e160c0658120829f016402d8d6282430be418187af02f204ac16e82ca812b0a2c1eb407b863218fc0ab807b012a048448783a5001203ac27e84730a1207b42ed8d491b2235c4222805b07da1f645e38953045209b42e4855706e210cc63c412180f602544878db7074a02342398d6a812b0cbc6d9407b812a01ec0908059121e0e94239814f0ae60ac20a7cf8d011a3cba03dc07b024301644878faf1d0600841588f86812b06e402c890f074a002407584fd0a1211cc04a81210bb639dc74b82b10ab208a485685c90aae0cdc2dc814e824303ac02c890f0042371435582b10d8a1cd43c586cd0bb63d34110812119c508861c7844b06e202ec43b409581d6243c11080590042025427044738cce166c4f3436580421d520dcc059121e03ac1b284731d223afc158808d003239c40dc8bee88e7016401082b11fce02341b08f4686cb01647f18ebb00420252197c5db1b7908862ed8ec4812b1fec09084c7012a0012090c7fb21ce04845a84157863218fc0ab822115f62dac2ed83b11ae2016c34a833f215a2f1c00d8d4908e643ec1fe84631b2226b4223897518f10b0e2ed85588443055c31f8db91afa08845e08d8b079e36cc027844505620cbc3ec87668443088423990fb07620ff42318d6b1b1626b44ba844718e508860168db902221a541d88d6a82af0884010815706ca15cc16190fb08c611cc1fe870b0bb6111c3924573804220da1b2c82b1d05055e110802106ca15cc415802102ad15ce4158e9086cb088431f8365004215cc2ed882b1d8d15ce01080590762176c41585591cee254c113833f0ae50d96010863b07620d9231dc82b1d810d9600c802100b219dc22287d90ece316c5f7863b06ca11ca31dc747100218ea3b3c95304da20ac42086be8c77304c62c833f218a1a2431d467790563aea110c63f0cee08847c387670bb63ef23b3cdc10f8a0ec403d85db1f763cf434487210e4b070466a42218cee18fc39283b10442176c7fa42218d2a0882392c6770c7e3fa434a832f1e8d19de31f80590cee1c945ad807a8e4b19dc02c87d3088e0704667467780b219dc3e984470bb61c940e08d188e4b1a541d881c1198519de02c87d3088e19dc0e08d0c8cef1a541d881c1197918fe18c8a97063219dc0108725108e00842ed8e6308e643ec1fe84630c7e1c2a392ce5d1de611cc87d83fd08c61c2c22387248e171c2c1ec46778cee1d9c423c5db1df120ee344844b0c011d9e779867780b21f4c31fc44703820c9a198c56d06ba0cc4341413189aa04c231dc63f0ced14be183863a835b00540d641859216061204fc52f013d166602a8846842704241094531802a14c2133c05f0b31042e085826685ef005417b458d8b8a1632288c1190a211d0e2f287428adf042c2b746db802221620fdc4bd03f5127e24f86da89fb002427e4705802a1c1220fc109083d0eae0b583aa830b041c0c243c9888e0f2235fcd6b004239c2158c0410561184e69d8d2308922ee223bc26d20de11da2e0c6bf0c2515665fa80191a9111e63b38be685570aac5db802117c90aae00c801b1a71073e2e082aa8243017c08b85bd039e156423c40f989ee000600080f910d612dc0908ad6906f176c744483580b6015465e482d83ca42c2079c0f30f46132c7d64823803a015451547e38d561e2c22387e3214113ce27984f51d2d2016617808d18651ff600e802717d51fb62f28b288ec301640288cd88acf00745df421386be084c4b94549935e1d8407d40498092) (ReplayFast.packedGroup 6 0x153c2ed8f3f093e3cf2059c06b1d91021e0358f2e8093011403d8ee31f0a254c00483cf04da43947d5806b199a08fc3b38f34808b021c02280b3010e002c032804f21ca011402480cb0bbe368c67b802304e20054364873506e240a2065c0870f260112024c049016701043c9404983c6002a022c08700124394005831300ca0db402480451dde354c6ef809701960ff405940cb9e1a3bbc1b6828116fa39645088b78808b002c03590e512a6089c065823f04320ff420a82e911aa17640228327012e1df45af83db0e8e1dbc15e82b920f60cdc16784b908da151c1c190e88093021c1c2800921ca32947778015001601946a98049082a0ff4189836d072e39640c18b8b1e26145c40781db05d207a40ca841f027e131c1678b5f06ad0e5e01083751e1d02ce6528eef002a3c44787910309920dd4248912101661ba443b4385810e0124004800b00ca4394065818309c2089c10c82e912a609b420a841307fa0024872831306da002c0328385072e124400a8da520623ab412d8b7d0ee50e5e7e88251127e127c7eb4385882a104c032804f215a0cfc24f8cfa80930024872831306da08fc77790e5047e002c03283f907ee13a41c280491cb10e168728ca5002a002c0328d5316fa1e6c3948f1086db01ec7e68f0b19ea08fc4a983fd04da1244811431380f64394005806b00ca3d7c7a18ecf1972359c11f8227019600541fe821902ea3d947b182e9156a0dd46f88021030639b20f1c06b0af505962658b5e810f021c0b2804103c6016c1b6800b0626177c0328447002a259c26487d3004636d2189c16506da078c189804100b6439468384450f721324684436d83c6059404385c300f6010400587250bbe01946d58271088e005402d807b0fb20dc481a4335802a1b7a0f1c1650082021c18990e503c6002c027806500d635ac65e8023002a1aac3cd877310ea3dca0f1c07b0082002c0358f68831b008c8694165810e06340f1805b0bbe3fa42f1833f1fce059419a8d8b027623ec748863b068d0cd603d8fd904e20d6419a894282cb01ec7ec854f00b625d474882ef02c90cd6231857f1d2106360f1800921ca0c4c7f18cdd011a09442258fe711e22a440c682288627177c04341e3810e177c0f142d580d60f3a0f1c009001601ac7a341cb80aa057e2a7844701d6216c05c40d5821e078a043c397010e03540e8800902be439438788cb03961ee42648cad002a1f6416a910b1dad0b5600490e5195a1c3c478825104720cdc19f8a9104523cb40f0c55d129d072e00490e5119623c403d8ca1001601ac7658251152208a40c683c103c23bea0c6c5c911e61a942ae84630f761a120afcef5001243940028015088e1c3c478815f0ca21ee426384c91ab20084548822903960db473040d5889a00240f188f106260cd422290e501aa059c3dc84c7044e032c4978219031a0c34548822902ae0b9416a43358012078c87280d502ce001422380150f721f4c2648dbb00423b0a189c00903c623c403d831321ca03540b38953019624bc11f826d066a063420984a908960e14856837104a20cdc39a82f520c6118c21683fb0756151c28a81cb036d0e161138219061a439411f841311e2032c0f1892f031a116c7a58a910452055c24f81cb05ca3d3c23681450a9e1a241c2857d137112a6872823f0826059c4788cb5215a127c19f8ce48627002406a8312865b00845be8dc5000e1e2c39a86e304410c4e0a788f100123d24872823f215a104c19f849f1fdd035603590db22360352043c08703a3002487b415f800a111c3dc84cb1bc9021e1cb800902be43940e888cb0e1e021c3dc84c9097d021e77c808705db442c7654087811a021c77d41d18012439400280550626111c3dc84c91e51057e1cb800921ca0f3c11384e1019624bc027806b04322cc418581750306057c0b182e907f612a40e884450f72132426587750bb639320e8c46312a609b43cb90ad1286055c176833703a206dc2ae832c895301ec002829721fa259c7f58ab51c290e5e00484a921ee002403d800b009e439403583971de235546538f191da2174c00a82510fa61f6411c8021067e396c0628f1e872f0024005806b21ca013c478822704320ba411f83fd0826172c1cb855b0eaa111c3b687850856118c74083fa8ab701ec7a28fdb04a224fc24f8fe0872f08fc20980090016013c478807b197642b419f849f1a0908fe3f183f683c7011450840d583c608fc58180d5072d0116841830f008a203a254c00921ee002403d87ef07fa4394005806b0a3e01ec00484e1044e032c10c816303060fec23184bb0ab612a422389ad0e1635a23f7c00900f60fdc872851f0fc7254c11389028f43016402a8c708f1b084410785f68ecf0ff42484755802a22da392c07b1559127e35288f3093e0ca234acfb10bb63eea329c0150f1905b60b68047025512ee25d8fde8ba7232c5bd4595804e16622c1c5df1c8911ce02d8055193909261248ece8853016c02a8cb4884f19b47a140eb802a03aa1c3c0150fc501ee87c807a863300548964317905e2544665411980a61d4a075c44720ce4282065c953044e03bc005408581ee42a203dc66d010a01ec06583191b51032e2c1808580f6021418c87b2812f005c00a8c84810b01ec04b80851dde194c78940858632021408c80cb062d0216042831900f6)) (q (ReplayFast.packedGroup 6 0xad40598041204e14242f187eb0d561dcc3cd87d310ea1114637418580ba122402e80d1020e010481382b50166082c0c280750bbe063c0cc83470d560cdc3c585810a161c5a0ccc0152221063e2b9847f212e3af20c2c041030a002a083c8fb00ba0344083819908860ad4059820b0d4a0a8430784a1031e196c3844199856a02cc2ef8f471d2233746c58fe30aba30b2083c05d020e002c22181858a2e06140d581a9129d034602e866d01a206643c9804104ae084c3c9804104ae0aca0ccc05d01a20d2c15a80450f26010482a820b03321d7402b8a80833305340cc89cd0022124c1a380a520f610521a5c793008243dc159c14d0bbe0dd2068c97500ba0acc336810700160d2c392857f0a2e03440c2434b856a011439287d914220ff42ef836e85671e4c336805d8bca0f8c2f2805d06960ebc2ef82b30e82010474f8ceb004e00542238055014a0764167824707390ace1d787410bbe33ac8078055088e005426482b30fba008c0f38d98869717941a58740875f098c0ec439d80aa00543828006847b08f43794375a05240ac67b865d1b450dbe8148cf706ea368a1a5c5df20723fe2159c4c9002a111c325836f003a13a40ed8c3a851f0a8c3fa40a78bca1d02051c01d115d018e20884a10cb501763a185e500c602ac0948c7b0e820a3c1f1805d02521a942ef87ed201e40343e885470cfa0d340e3869d0d36029c05185c90cb617fa147c3e30c66177c3f6900f201a33ac02d84c9088a0054413852712b2143c10783af0921018e2f2820b051e1a941ce82a100c611d41a584d308220acc311439d841628ec63d80230bbe403480790031f861584675428f8bca082c352832904da142c150858102ce0cdc1ce828f0786201c17485f718f50ace0be82b28543142c2c0839d00be071c1508a71051d0ca635284a10c2a10bc24585a90651059e29981668fdf008c00e8bc28fd7008c00e8bc686b3082c2ef85e50ece28ec7ca8f5506b23a7a3f1c02b004e39fa3ecc023003a2ef23a5c46b1af91766011874a82cf059c2ec8d668f7b153c83447bb8cda28ea3d9c33f05051d2e015874a8f53083486247898bca31ea3b3c5e51c5d1d762ef87578cda3d821aac66d1e65097612e835502551cde00688208e4b1ecc33687428cf719b4810457d8a9e0cfc33d44ad801a12b208ac1150e490f8600883e082b7005c0ad4143820e050a18cc055063114be11a852e835b00640d6447380f61e221e8ce4b1c7d0e0e00683d08367043c0d941e980f60e0a06bc10f01ad035606a81e8849311cc12440f985e603e2299c0570af9116601485328093108402440b3884202ca089c11308b116f623881cf8b7a073a0a0c4c702810996132835f0b011ca64ba82128e4b0d743d4434186821e6c884467b8cf61cda385d0910e411bd61b8909109fd1ba652983dc8dbf151c3de468b80d641e2342c5690b0d19ae03d8ade895701ec25546638b9e10bc47b465780da14ea328c05700a2330a2c9c0570b25186663c85db18e5161e352858709850b362358059004a1a8416644238bc217747f3434d869a253a166c2cd226d0fc623580590de90fae00f840507e220c41f584228c13015463545d980a232e22c3c67d0b0e1fda2e5c54f2091087e2358405043d096e304825a8b87007c5d845ad8d1643122bec05b16850f4600c805107a1157602b800d0659156e02683a502ad105619b84148a93111c7e2453b8d4229021f0c01907c10f46071803a82db0b4c2668152828b176c62641438306275c0b640898cda011201cc4c7028a050c0df817501120f4401c45338042006c5dd452187563a9228ac4470e09138680685db202d127e2f0849e897f01ec25441b383ce06ca255ce731ea112a61cb8eb881bf037c48e449f8bba410a23bc803089b17842ee8fb2883f42dc7c84415859e1522209c5dd15a90f062238055017108ae19f8300830f114402987b4809b03dc195822b009a061c29d848e854f1b1439882a6875b1fac80443ab8bb63a7a1cbc5e10bba40b20dec5dd1fc506d60de841d03690c7e089831e870b133483a431b8032014418d4383a1c2210c4c3436d8ad6130c26285330a4216a41d64357802e186204ec09d0cc603ea18fc513098907ee0fd85210b5a06d206bc0d7060a079c18f90c90cad0cbe33590ca8637003418d43138896004c89b430180a60a0c0069084854f0cfc11d847709250a0e0299114847f014c009908506e108e626c84e68453043c187880e83d3043c5088517061e12aa0f1cbaf00422f220f0cbb9004211e20cac54f0d81057e02c87f2827f00646e04087810e2842082c06503ce0412065c3631b11011602280b3171202cc02289531f0600241e7826d21ca3e8c0358ccb047e1d9c79940b38092011405980410eb902ce024804500161d7487280650eae177c6be8023002a111c1804087865e15fa024c00900920114005804f010e02cc872806501963b9477390e5193e094400a84470fb2176c11c8ee9066e23c4548822903c2057c77540cb8016013c0228953047e09b41fe8413082a032c24880eb0a9e3ee424f81588197001443c8cd281673b747c390e512a6089c11f8cc704da08642098f89054e234c12882f508c6176c1fd860d0c923e32043c00b009e012402280870166254c141844d1e6e3cec87284c9047e32cc18c8413082a) (q (ReplayFast.packedGroup 6 0x211207dc0171a6e264a04bc017008241546e685df1b72008c573904480571e7407d802b0bbe40aa015c5df084a017407d8355012e00ac1e0805313261c943558309004e3aaa1e0c5df01f633da1aac79301f700ac212805d00b60fbc1f1845306aa323472780fb0f1601741e08d3709d216dc69744538992259c647854f0fa200121f1c05b08a6117410083e288bb016c22984cb12ce345a229c0170996177c6e689671a190fbe212805d0a360fbc2ef8fe487df0ad422985df1fd2177c26686550046009c1f7800b00ca362a229c05d0bbe18ea015c4250fda0174053802b02a317940a8402b80561d9c00b84cb0d26177c806402b802e132c02d802b01061e0c32a904a884b1e74212830120e110961808d83084a114a22ac01d0b31109602e830108aa1094180820b0bbe147c67e83090b2a3ad222ac3010875114e1808768885f0c0424344298bc6160a20bc4cd0c56432a20ac4cd0ca90d062a78340860300cc353830086b3014c67343018bca01ec0e0805d21f20c042f2805d00f6177c7e1900f06b23882122c245077d104603d8788878f003c61343c3a1c22c7c0f443b7a20a261a1c3c3c7107d0dbe26a863086b3403403d87430bca177c3f680af00b611143bb8e9e86ab0d54670801719190d5600a80131c2d0d4e1a48c83002e335a1a4c01500263832180cdef196e3d047ac8f571aca135417b42f183ca3252177c5b10c61043e03d8ded1e960bbc14e82d3000e02941ca82f10dfe39a41748f4d20ea043c0ba880e85df10a47a1429b8a9e4422130c10f04b1090e007800d18f908be08b83868403111c0aec4cb0c161ef2093c66d1bdd03ee7278e31088e1ef202ec05d114e0174170812700f6177c2f28fc3201a152c19b810d0f120574039c28300a60944228836e80bb049c03d85df0bca3f0c07d8127021a01ec02e874300e641540ed835904c608bc1004073824e01ec2ef85e51f2a01743b3900d01f600b4086820b19d6005422882431eaa095c3458a3b1d3e008c02882f705de124c26380730ae1090e12887b300a624e421b4201848608020edd079063e144c0d581da81f7049c03d85df0bca03ec7e141c78e161eca07dc5e50bbe049c03d8f9504c2049c08682570bca177c093807b00ba082c80687671eaa30ec19f801d00220c041ce8ceb0fda071c086856b01f50986093810d00f6017410585d90bbe17943b38a3b18763e547e1801112723d541a98ceb06960a6c3f6425d821a0962093c1092216049a118c2cf040e29e2100c06b040208c2121c06b04c20d2412141018202105a122c5bf0b46169a120c02b004e39f2118c24504ba0902116c66d1f8505760ae8cea824f049c116866d014d08b681c8126842b0d5479841c7877a0eec172826904610576170800905920b2c1cd81c700be0b7c34b815d042a08b452e4127a1ce049a138c445092903ee0e3805f212a03ea093c05d031e0edc1e18185024e001455682710a9e1f441f1c5df1a1109c62ef8d0c824f01741058127150e177c52290370d121bd413888fb1b55049e00a83e30a9e1ef407581270bbe17943c583fd2082403c367877b04a217f46da43e3802a01742ef9049208a1324128883f0eda23ec39885fd1b710f0e4f68d83002a01742ef902b205217c426484510dd213fa1dbc05d031e1e4c21d90d100ba199c2ef8fe51fc6112c34487bd092e1c820c7c845090e15ec0c2818f000a33042dd8cc4831f005435d854f024e063a1d7c54f06310e7602d833f0f1a0cfc02d880d041a26621bac33f0a9e43d41db879b0e661bf43d4884084df0154223826e830f00540c341ad881a06b4370875486df1c1439643619062304a150c26d092103463b8906301a1017602e810d05420d6e2b4807b0b0e1d0a150c05d06c2017403d85e5021a082c159874320aa0a82159c07b068e1d042ef900d19d60acc7aa434b80aa0e1a1a3c07b0fd90a8615083288567016c00a8199055e083c355419980b600541b886cf055d034600a844708aa117202ec71301a201746b640d181a206641ad8928833301742ef85e50332084e3368f948333177c068805d1f0e3ebc3e18fa11f621b7c3e840d180ba03440cc8713042612243e142138bbe3cdc7d78fb11afa19b42648023008a3e8423d8c20839f011460e41a9832e01120ccc05d0bbe17943898f9481a301742ef87131f0d0276011856680bb0b5404e805d0416066428f85df1fb2010415a80b304163da40689055148a313c35282a1088a007400887ab0c2903462ef8f691fb2010415a80b3204e034424485df041603145228dab19fa0cb475a4199813a01742ef867a820f25c402240d1802a00445d1409d80ba034404e81070082442a0c2c445088e00120bfc05900aa31ca083c00904ae1ca415a80b308a60ad40598751020e050436286cd0bbe362c7f18cdd089605fc3d6414188421d843044107856a02cc2d2409d80ba034408381850282016c15a80b30352066400e85df013a1984820409d80b61b2439a86ab0f3613243ee84b9087a151c04e41a98282016c15a80b3002206662ef8c5710f231620a0c04120aa050402c8ea882830ad4059804120aa1ae40cc80110d561e6c21081c712ea017c0e784710a8e423425c8463028106662108c150332151c0e3897500be16f20ccc7d1031f177c7b9418591f6061402e80d1020e) (ReplayFast.packedGroup 6 0x177c2f28ff9008a08fc266820b1f4233dc6239117094a2a040288012803b00746c1809d80ee02742e680a6813b029c2ef809d0996028c07d81291a1103ee0e780a380ee028c88b80a7013a132c0518129005602cc2ef801d01f504a602a896681f7341c0bf83f48147029c04e84cb00ba007400b85e50bbe178c03b802b01f633ac02a84470c960f7401182110eda1dcc3b787850dfa41ec21582b708c6028c7cd82411aee08f416c40fb802e03ec675844700d6063207dccc91f3a02962a78652813b029c00b85e5003a01dc015809d1a02401c4118128813b005c2f285e3005613540d880b301f60b4c88b87a1013a02943558599192e1dcc3548d0281f7333422a80fa8363135400b85e519d23e4c22383dd0b3211bc3b940a78bbe3f94015801d0876029c26680b30bbe3e1c7f181b105a627a47f441cf8bca1c720d8c5df088630b406284a51d210636169804109aa0f7447f87730a8e1bec84440a383b2028a0a8cf8101663062009c4cd00260b4c2498b3b0bc62854369907b0dae41d43ac86310a52163c2a9879909f504a680380b318a503ee7c980b3183d007603b802b00f6177c2f2836b013e0b4c1a3801d025a4034495888b066e204200ec3470bbe179400e809f80f6403a00ec12d00ba179403d83530056178c2ef836b05a603ec00e8211056e1d1c39f86f70ee21b0c26a84ed20ea0f743178321087e027a07dc5df0bca01ec7e1859919d501de07d866d00ed03ee3c4807701f606340d8866d08421c942f285df00ba082c801900f201a05441698301002e1d9c09480bf0f760ba4011844e836317942ef822d00ed063607d85e50bbe01dc02e807b025a0024807900d06b605441808766825b01ec05340fb805601dc2f285df042501de07d857b01f601742ef8df50bbe178c07d8077005601740c6829d1e8e3cdc0d880b3025a1ae410781cf07c608347b8420f9ef235bc5738f6c841b0b4c00b872315ce0e1c3b78d710b6235ca0e7cf6b07aa43520d8c0170bca207c7ac8f571ea60b4c3918693070e1dbc2d88f5c831b104407dc07700ba177c106818d0fda38b4815805d005601140a680fb05a625d46d181b11d5503ee03d802b1f4a3e0c6bc80fb1f3d0636106805b031a073c15982bf005602cc02e85df1c26171410784451c810afe15f802b0166016c2ef805d05b60c4c2ef877507820d041f987ee8683005c2ef8783000e124c82086c30b620b4c1b743138bbe362c6168fe50886003c16980c503623a4216dc02b016601747ec859d013a40dc26a88d120690afe01580b30bbe3e1c02e802b0bbe381c7d48c211afa00745738fae856701742f285df06aa3f0a0e7c18d057e00ac059805b0bbe017416d82b30bbe016c01580b305b601740e7839d1fd236e482480fb2075073e2ce800f039d0b6e015805d1c0e3ed47d48c2106823ec215fc5e50bbe00ac02e82bf1f29063602d807b077217942ef900f1b323f0c0c6900c857f17942ef81511f86404c00b839c856734ac71b8e431c8e15f472041cf8bbe31640e78c5c841b063c03b41cf899a0dd20c7c00920a904b60209054821f25d45f640a39f323e4c7ce829b1c0101de2ef80a31ec2028c2ef802b00ba04b403d80b31e6e01dc14e818f197a01544b38c0b003a043a096c7890147177c02e82b3014604b467b90291c5a178c2ef902b00ba00ac022814d039e0b4c106823f803a1ff43ec813b18990836029823f041a0e520e7c02b00ba073c7c3801d01e6209a096c7ed01470acc015805d00b60c4c05980a30b6604b415f8e151c720a5c4b342bf889600ac059805b00ba083e2ef8bd91c2638dc721801d212d04b602e85b3190e2e546408c8b003a067429640a3805602cc02d85df00ba082c2d58425057e028c14b8a4512ce3f8a051c05b0bbe112c12880a3025a10dc1b8820f041a0e5416982db18a50afe01580b300b6017415f8f8701e6259a212c05b000a00ac05983f5974a33f43268cdc862701740a885e50bbe10a41f78313201a004c02d85e50bbe0944051812d086e0dc4107820d084a0e52189c5e50bbe00ac7ca40a380b617942ef801d01461e2c3e3805b0026001c371844b04a208fc189827b07ea41a2214c5e50e990ace03d83b905661fb21dcc07b012d0ace2f2807b0bbe016c02e835300560dac21280a500f612c41dc82b2884b0b4c80743ef889615221b5c07b1f29063e7a28cbb031e3042180c2d309aa20e215fc05d0b6600ac7d68fab183e3e143d18b56838f1a240e3424398760034675414d8b8a0afc614407784862f3400786bc805701dc01581fd02990afe2e2800f1c1d053601585e30bbe053408a8f74829b177c01580091172017415f87ed0e4a3f3c71684890612160400b8da3029a0cdc3c742bf8bbe0c0402e820b00b60fbc15f851f06d61d0c3ba83f2857f00ac00488b900560afc38d43ef8056110c08ac6a502290b6e62f878318610afe16d8581057e1fd21e0c20b152e0dac4128428831b11140c643558bca177c105900314763fe4806882502a100ae019802a812f01740a8402b80ee00ac04b857a831f111c02a80a315e5025e1aa802b00ba0f0404b8df91bfa153c3e88df6812f063c1aa83c1008200ac02e8301053a0f8c7be85e51eba41546b98059012d0f8e00b80410f12002c02787a6831f0c04015818e878300ac21743558056))))) (q (q (q (ReplayFast.packedGroup 6 0x6563a78f028267017c1e741019da6002c2238100822f132c0944101804e13240208ed90cda002c08f854f0a8e3b6c4a780c506ba39440598bf702521d4c64e90550e21009e77b8195022e374c78280b3180a00440808f1b004e3b5c02d8f23081a087c6f382130bb604cc795421f9dee065408b8dd31e0a02cc6028f23081a00440138ed700b623ec03a80190f6a1114794419582023c6c08b81951e5a009c76b8ef700823ca4222815d1bce24a4170833700e6439465641959e46045421c41798022087a099c019003601d409d8e60822f0424005409780f623342e84049822e025a013c1330212002c0bc80750066009c0248f050166301411981951e5908ce0bc80750212002c1af81d91256091c656875b08963ca2024c23d0212002c0bc807500b2009c23583f10bc2423479686df1e55009e0198109001608cc6028049004d08f60bc807500660424005802500323c140598c048467004477b423187d21aaa0bcd117004d05a62a786248267040478d41098cda009a080c07b004f374c782400b82f23bbc00584c91e21002e78685dd1dfa002c770804517fa28d43b587730ede1b1c37e907b096e13a42db807507c208f4027810104c6097c118820912ea099c10e8e590686377a005cf0d0bba3bf402081691cb23c3c0058f11009e04246ef80170946009c12b81331d9d04260848eef05c2439c65284e505963b3c19b80731e1d03e607c82f309ea00a4092cb7f072a0494220417982f23c2a109c4cb079903b612880110fe20f743b686cd0e6221dc3d68237050603b4291838d09f104ce03d8f0b213e3b840228eef00822ff44a28efd034a04cc82a91030bf21c1a099c4cb002201d400c86a11e22001c4138a150f361f843ac82d3042623ac37f858f02650696119824900ae415403a41699e1a176c789830902d105e6786807b02d3177477e4101994a014403a82490bba445c77e40f79e16111478c40278042009c03a408581ee0214855895c80ff13742e48100806b00d403f830700120b2201ac03516e600d456f85370752086a0a0c23500ce085a085c227046a0864236809b0606066a081c2270d1d01fe56f8035834a0c0c0a08035046a026c0cd846c806b00240a082cb034a0c0c174823503d6069c33282db05820c4c08583210316138c2e385cf0d021ebc192866d0762040c20e837708ae05a4054807f02ce00d20a0c1a506060b6c16081a7046a0ad416782e105ba08140958217054a356c0a08d41176234ec6a4870108ce350a0a0c58d05b605046d88bc704ca34c453785248283163416d85db1b56362c3ba8bc10a4a34aa03fc66d028100d6537832109c60b6c01a817900fe1a2463a417994de01fc4e789d50c6e31e201ac4e305b613a429a84c10c2605e4537868900fe00d45c9432192361de4239431383d62db217ecc7300a635aa13ecbc11b1636ac4af8d42828301ec0a08d8884cb36442978d748283162c6c98bb91b0e34ec2a781410e4d01d66a787bb1aa609f46aa8d59088a01d46a682db09921f442a78d5f03fa1c441328d1d06ae1ee46a8426580ea353413e8d550f76354c6a78d5905b61f442a787131abd01d66a78d590f76354c22282b51aae249c6a880451766004444c826520be2a5c6a58711000e021c03a42659a9e17346a78c67002a1eec6a9870f04fa355415a82db04ca020c6a8426581662ecc54b82db05fa357c13e8d550992355c0948c67018a099469a87110ea50bf613e8d550a9e1f446ac42f780f60bdc13e80d915bd0bde03d8a3c85b72a240d4c1a915fe36fa0d4cacf1b3a363c03d804101aa18a46a390e518ee36d416d82f714de06a412c8bc51066369a17bcacf1b3a01ec6d78d8f0082259c12c8da685b7363c02090e518ee013c02990df1add0b6600b863c857f11642e18d3c856701ec004809715bd0a3e0538d6482c300240b0427d80f628da11fc7af223204ac17e823e84833bfc47f8f04847f44641eb8218847b015c3888ece8387007c00c8d948267070c09942398ca235c20fbc32904fa07dc112828e83ef2cd40fb822d8d4a1fd40cd820903f213aa109c017138105be280816e84233b942ee8ede83d700242eb41578012254c14581eb044e08644ab815705ca11b40cd8377107a1bcc18a420f85a6005c1ca420d86222e120d8c0250d4105fe72b817f0842395c72c8e551cbe06c41068e508363396472a8e5700f6396c73084c903623994094835f12563242106c07b1cb617442648e60839f01ec3ff41b19cae166c72a8dcd00b6016472891171a690676007841482ff19b472c41618ad201ec26287f9083104b602b80591d9d048e77f85dd1e2d043601280211cad03ee08684e70472136c0a3851d077d03ae02a80eb07d20cd2034c4c900d22e0a053c05b00ae3652051c19d02c1027e0c885450a0e193a04ec05b06b1025e2b6858680ef1a0457187da80bb045c1b6401d8b1e0d42009c01d0cda004c03b805d012e177c2e68e12812f0074009805d0bbe38b404b807b1c6d025e7218e13191201be2648128803b025c009c01d002600ae0048970803b004c33685e50bbe403c03b8013003a13342f285df00de082c675900d1f86048c17b84830f7500763b485e50bbe01dc009809f0bbe17941058ceb025a403426884d505ee1eea009c07700c202742ef902b013a01dc00e85e30056) (ReplayFast.packedGroup 6 0xb2415941fd802a071c02980d1060203ec15a807b02c207f415d82b300421b2411787351ff6444c61b42bb851a43ac1d286a50e9107f603d875307da20cc263845106963fea0e3c0d105aa01ec7aa85db00923d6a068c0d10d4e071c038807b05aa3d440ee822f1e81071e03d80d105aa03ec01081d11ac906666138c3f033230f2068c6a701a1066622881fc81a30c5c0cc830101f601ec0e38fc305e6034400d873518761efc42041c780f60aec7e381c71f890aee180833f01f601ec41980d10e6a1d1c15d87b30d5a0b3c61e824708d9066618080fb00e201ec7e583bf12a609b40cc9018862f01ec800807b00a60cfc7df83170fd209447fd4317859e0c5c70e82d31ff90c5e19f80731ff504c616a807b18860e7c0988e2886031a9c07d8301062e004c00583a300f6328c87c80750756005477643ab85923c0a1d1c013060201ec8738ddd062e002c1d18f0305b23bb21d1c07b031e008a1b4c07b20390c5e18082d500f63b3416a807b18f50c061dc85e50bba002c07d802915a60bcc1f180170e29073e1698a8e81f70c5c03d8ea300f6004c0bf80fb192a01ec1d181cf1d36037c0558be905aa39ac750822b02c23a9a07dc07b05aa39ac0e78e9b0a7e11d47458ea71d420c046e58e9f01f60da21d1c07b039e0c5c74d82d51cd6004c0b0817f066a3a9c11389531a7a086413682e90a850c5e0e7831682c30d6c0b0431784b235720e7c3ab062e073c00a85dd026632620e7c1cf07560c5c16a85dd1ce23aec02d8445074620c46a1895717dd0eae6cf8316839f073c2f2831780f60b547358ea31d163a8422283171d4a012475381fd060232548738dca862f01ec1d5417982f219dc18b417985aa01ec6b08f3918123cc40bc82d509550ec616a8c1907623cbc2568cc6834b004c0d243e58c7e384a1eac07b07a90f8e2ee836b1e410f5687c8022878f17141e38e0c879b004c76e43cb8772004c76643c185aa01ec1e843bf9f96404c621883319e50716249906f038a26621dcc2d50bca413a011c0230fc601d21d8c2f71ae90ebe03d82f71aed0ea62ed84231f910d0e1a18328865708941958208873b09941b7c07b06dd0e4e132836e87231db41ec838787d21b1218ec4450ba6439c6f24307860e2e6214ccddb21ce32820ecc44503b109568738ca280fb153c02a807d0f0e41ec25a83930f021b0c3e086891076181c31686310cf219d414c8255063a17a431b83910b810106264804086ef111c30d875486eb439c65441a580f60c0a004c00903490b6600482d882df00240b7436f80120f2a1b6c0090b0d0dae004863c81a30024068435f80121452039c00900e509160048244833300240cc41078012041a1adc0090d090d66004855a8073002401c41b5801206d2026c009009907ee00481fa8243002409042af80120aba1aac0090a090d4600487048697002420c40c9801203221a3c0092251074e00481d28687002486043418012297212cc00904b10cd6004891c865b00243eb432980122bd2192c009117105ce0048172864301d4013801921a50c4e3368122861300242e384c3098a13645a84307a1ce2f2a181c7e50d690bce004834a85db329c8738de084673bec7198033004d062e2238055002a1dc483186c90eaa0f9421540339e1201ec119879d0065027e04f818a821f01ec0874213802e084a132c2652151043600a881a8047008c08641b380ca06ca168c013001500d617b8034859700441f542c980aa0cb212bc07b05a108ce7848f1f04ae32c2019cefb0012063c03a8107180e01ec78f90e71bd2132c019805707c23c9a019cedb02da445c019406184663792019c07500c200cc00880190cda002c02c80270992174c3ee403381ea00cc210804517320b06037802682db0024176414d829a05b46c342bf899a17ca133c0df1b550996855853907f1098e1fe81751329097e2f2800a815702ac15f41fd8d12094484787b283773b447b481a7146103d6336800a81b7108415a804517f6300c02d83f30992009a055c0ab004a116400c8be880d7103423e40438cda004c10f4041875e3c2402a8447084200547818043085610b402084630a8e3b34128806b0f8a1f1c37386cf10ee0884047828306e203846a881bf066e09b406d885080d710840208ecd00aa111c21685470e421a1c33e808d1e0d010e7818447002a1e043c586e320be1f04367875507ba14ac0218ecd04a20a0c1b888770c0a09b41c682930932185c2f580f50f961f5430884d70e06118c13a872f081d010e00a84470f02417c1ee87550f0e41bc3e08f031e123acc78085eb0d4a1804343867f03fa009c19b86f91dbd0106020800b002a3c0c02a844700863bfc30e876f0dae1db4368842d0a8e130c26380271e021f9478385871e121a2441d85e90c59010e216854700fa3c24035835f0d06010c0dd42578cda01bc00542499c96394c2f0841300a6020c823409980f6026441683fa84832f747218c8d1066375204ac219012a086a11ec019001a20a20eec05b1c6907662658017008212c401382410a8e153c1ee8f090eda1dcc36687310f0a1bec0ec807500ca08f476f871b06ba0b3c29e41d980b2441c86980b5021a030c4ba8ca303ba091c0ec8ecd0abe0cdc4a78eb2847b005c0c642338082409c03d8de1088a42d43dc421180f6084210fcad31dd9)) (q (ReplayFast.packedGroup 6 0x33e01282d50bc217742118e4b072e410c07d836a815302ec2cf8205042e09b43bf80c106460b9c1bf837d05d209dc47c80e9019e23dc30684af094e02a2067c0c100f6033c08687cf06122c6407e848b14160152086c07b02fa02a6054805481db303400c8d6481d301ec40182d500f60f44218854315bd03662fb83d08193073c56f40558176394c2118055089903062df850d065102ee06c86d902421ada056ce3b201d023e0b1834281030b5403d80d901ba000c798405d8026333c06c8ca880ab000c06e849f005f015405d85dd00ba133c26a808106e200bc141408184a2014c22880150e6a1cb437387c110ee023c27f86050a461a344c1402f80aa014c228801503620e3405d805d09aa133c2ee85e500aa09440298451002a21dc047829306ce03a438c871f09ae1b543e682750a4609ec017853080bb17742f2805504a2014c228801507ba1fc4076876d0ee61b340ef887680ab01542a385dd01d6030202ac7cf0176114400a807105aa01ec26383dd0eda1dbc3c286d10dae178402e842100aa10ac040845b08ca02b44c3833105ee0c2403281e5027a0dec0648f7f078607ec34481b91076177409c862d111e094c0cf40c988a2005426383dd0eda1e1402e8081015a0bdc0f280d907aa0f22056c01508a2131c1ee876d0f0a017404080550bc202b4089818703ed02b616a8f3d1ae20794001405d8bc20b5405684db00ba032412e8f6681930b5418f80031e6601b4064405d8bc2043402e80d90d4e097a02ec2d500f601747b3410d85aa0c7c3538f66815b005422884c70bc201c416a80ad03ca0c7c11c90b91ae102b600a8451098e0f743b786d701760b54001810d03ee02b401485d51ac1043658f8b19130e07a41db81ff0b0a162408640ad85aa02b4799410d898e0b5419880d90a2204343448631111e230c2f2811d1bad043616a80131db502ee16a80bb021a1a9c7b2410d81760054228810d098e0f743b6878505aa020456781e51cea061e01483c8821b02ec2288015021a0f643b687850f9e0b542a3856b21423d92086c40301760b547b940c185aa15ac7b040bb88a2005402982510176137c04786cd070d02ee0fe805308a2005405d84ff0f8a1dc457583d8817709440298451002a02ec348880b10621b5406083d90a62061c3b680250d9a09e443b40c18d22202c3e686d500a611444188251002a0ffc201802f021a21dc37387c5052a1812017c25100a600bc39a872d01821f0413c8604805f09440298371005e1b243e285230c0902ee128805308a200540f98877017614c430282310f8d07ce0298451002a06c636683908177014c228801504560f6405d81b1050502ee00a845104560f6402980bb03632bac39a40bb8cde19c400a845104560f64200890106e2207424d86b10af207cc05d80b70a461f543db81b107ce1682115c29f002a1db43b9873106e20a0c1c680130bba148c3e584d7036209d20fec25100a6114400a83dd0fe21db43b986cd10ee004c2ee80ed03bf06c40ef41f785aa000c73341058efe0a3408241cf803217b2053c07b014e107a0b0c2d500f60ea47a341318e860c0a07dc31107c9000e0e08002814f0ad418080a700060244098818f01f600a416a85e10cd6177472584232086015c15886a7072d04c605385e1014e187c00783110006439c70c400386020ad400182d50262055e1138953043226443864131814e04c400185e109f9000e09881f7002a0c040e7822704320bfc1e7895301de0d1c174826d00060b540b08f470346055c7f441f78602073c053822704320bfc1e7895301de0d1c174826d0262000c16a85dd197a055c0d18d0c839f04c418882d50892029c07d80290092155c2ee81c79fc630b41158cdc8263073c05380fb038e2d3439a813105aa07f40fb85dd1e8e1ecc0ea8fe883ef073c0fb905d014d07f60de80a683ef073c0e3813101f6029c180820b05aa12c449b81bd00521b143c280070dc62d343e287350f66094422582c905060dc41c78721011641a419d84690aee0a4c13a85510de21cf20e7c259014e03ec01481c70bba04c416a81cf045e3d820e7c259014e03ec01481c70bba2d3439a8131045e40a43d9882708be40ba0e3c6a70262014c02a82d505ae029a0b0c5dd014d04c609880a705aa0b8a098c1310552029a098c0a70bba058409880a701f600a468681d519ee0ac4683416182620c0405380fb169a1d1c19f80290b5904c602d80570602029c54585dd01be31ca068c7391331029e35380d1014e04c403d81c119ad029e03d8161013a063c053416185aa01ec65b8f51031e0164147413181a201ec09881c119cd04c618080d1056a01ec098822712a6255c10c826d05160ba40b081c118da24bc2a18315009233ca0b0c0d105aa01ec0998cb68263034407d82d500f60c440988cb71eb2303400d80070dfe439c0e78dee8263034407d807b02622e7c0b0818f08b10586188807b056230f2098c3010622034407d807b0036001c37f8161038e07dc87382a7038a0da471482d3026107de16a807b056207dc27041c780f60ac46764161800e417c03d818f19d6226467640d180f607f406881c702c23efa0e3c1c703fa01ec7e280d100e20c0407d82b505760acc2ae82c9184e0d24497815683fb01ec0fe900d002a071c068830101f60ad40b082bb1ff2) (ReplayFast.packedGroup 6 0x8fc17281c90122435c2638981123613a4142821b04da140c1b8873520fa12dc25d40a18cda001486e8363056a0224027831101020284057823f0122131c4c081292242246c35584e90032149c2288da4815f020418890dd009e02bc09491210d56006400d8d3e815f020426482db003209bc815806b2061028633682b5011200141b18081062243740278093177a311c2ed8c4d01aa2fac01084a31895024e336800506c60204094806f04de131c048823f17e600840d4409185ca07244cf4081800600141888081188a313c5df84470bb6060462a80d517d90206001808104de40846d0806b2045020600180050032006c6a080d516cd0016009800480e7439c65e40058006024416a8081000a3b44039810121ce3272002c08101ea024c00280910102046c02d80b3014202d405781d1060e1fcc03a40b58166004406d8558815f024408d831c8143000c08d82ec8127000c048808107be005402980730016111c04987d3003605fc04382c10a3d024e0018081000a01cc022800b17f2036c5ff40738cda0202002c003023601cc17680270122020403982e121ce0014336871b001616ec1194073810203d4170871b0006009c17080910466029478c8073066e24a2048c0810026024476e866d02da000c08d829900160b84494871b066e3bd41e281928123004c040866d00160ad40598bfb02da439c6508ef5089609443ad81d100e9023e00180131de10206009808080f702747a8405180ae014403d408180ba023c040805300a90206047808115a600540418026811f023c040c1970102009a047c5dd06e90206001800b1dda3bfc020825480f7439c65b40778032038c11e86eb018d017e1ef8019003601d409d817e80bb000c091405585aa414a01cc2cf007100be11a80550cb21904170802f07a101566fa85dd0bb637bc2978dfa805f042c1ce4003800600bc56986a7000600bc00985dd00ba378c87c802f002601d400580030bba009c0408f208007017401790f9002601d402f805700f63c0c7768ddd002e015403b8edf00060c7c2fa8547098e07d4005835b046617cc013407780aa017401790f9002601ec6ee8eed002e3c0c03a805f00ae02bc01182d900161aac1ad87730fc23c04084823309da1354344848080bb01ec02e802f02610176017801300ba004c01780270236017c047854b0d4e002c03b833703260d7414c8271046501de009802f004e43e404780af0a9615bc1cd86a7001609140f682fb0c66151c073836d0fb60c2432485fb046601dc0a386890a9a123487382df1196116c09588df1386271c148862107321a8c4df88130bd20baa047c02f0026023c04886a700150246009802f00f6087c001831f0a8e17d42638013005e046c87c807500be015c0fa83190022076c183408f802600bc10840818b224184445405f80f600bc16a83ca80bb01ec0ca4055834a00be0e0802e807f017c1de8269007d012602f822504460f5c0cd803f839a0282017d0f9007e012401f80dd000602ec02a907300aa00fc06e80030176420402a803f01ba000c01785dd00b9015601f80dd000602ec03d8f971f3a3e643448cc9010201547c0895304da1bd202ac2d500f63e746648f3118363e647cb83af1f021144344827b10fe13fa01fc09300aa00fc04980bb05aa0f3c4a9822702ae03bc10c8257011d00fe048803f00f6075425440a9862209ca048c093017600fc16a807b08420774401800301220c440c283d10152131c3ee850f020a0acc00c80c3016a2e7c28c8c3c81531fec01f4093817601ec4ba8003100602ec4ba809281230b5403d8fc51f923d040468fbe807f02ec16a807b007e02a4113821901ce0c2424781630122055a054c1c101fa0324286803f0f9e446434c90f900f602a458c88f704c2122a054c05501fa0f3c87c803f0192143411f81c9223202ec17290d701e206dc19b80a904da013c03d88030182033c56f801913320f02067c2d500f62e7c62181991819030603d80c0819300fc07340c189fa176c12140938006113201fc56b007e07043d780fd0126255c0c186ae8127024c2b180a8812702ec07e823f05ca07041e7804f019e15ac571826d051a06bc87681ab01920e240b984c7048e0ba406880c10126155c188833f02c1024e0e083cf009e15ac2a384bf01b2061404940d985aa01ec211839e81a301ec19e834f02f23e0c1d88f88819f02ec03d80cf097a08fc064c56b007e43b486640c185aa01ec06c40a9874a2592053c05318d900fe09987af03a2029c11386af043200fc1a140a78266029c05485b301760f3c02782d500f60154401820307a210c419f80d08153074409980c8814f0f3c0e880bb02661ebc05482d504120cac2d983a5014e030408986990c4618d40868b19054606443e781ab0ebd029e03d80ab01d2029a089c0a9074a0cac10481d1079e0b5403d80c10d3218d4086860d05460644245875f163206ac3e740c980aa01ec064410d80f6198a07ec0bb000601ec23b40e980060b5403d83d1089a05641b58f80815302a41028218819f000c23b40a9817609dc03d859f0616081404780c10efe02a4871848f080e05ba054c0bb079e013c102877f06460b9c1c0827703f20ba4167807b01520acc3418569019e0f1c07e815501d212a207ec07b09c103a603d82af05621bf400c82b91835))) (q (q (ReplayFast.packedGroup 6 0x360068de28053015c02d80250002177400280291b4638b41cb89691d5640947e740298006015c0128001005a0b542ee800501be0bf44ba8d8b149e09f2012c0030bca0b542ee83df00ba3da4012805b00ae099c8104025800617747ec80030002007c00285dd1c6e003c355877320ca40da000c0030bba001401780011c6e313c20983cf221e255c0d38fd9009e40dc1748dab1f5200941074001805e0b542ee85e1000a00e45ec8c1318b6069c61080471782037c4b48817188e2fbc174805b005213d40008124808f177401c82d5182600145ec805706ae30b201cc133005e443c17483cf009e254c11385dd000a03bc04d8175008e00e470980831c85011e2ee80050c7600541ab8c88807317741ab8fe5156a3e1a017c5e505aa17741ef80051da6378c02e800d95a617941ab804f00b6015c0058deb00e90016873803905aa00bc00281dd009a0cd403d4005800600bc023800d0622439c01c805100ce33a421a81971fee001417c406784b200bc00690e7008e00e40028067173e30dc1e484c9187d019e0288047001a0c44002800720be103412d802f00723ff4006840d005e439c01c875519dd001601790e7008e00e40028067186e006c0e181051d35019e01780470072439c0338b9f0032006c1788c6c80cf00bc023803921ce001416a8073020a03b40028039008e003401780510bb601cc0338019188230f450c823f04a209b4172823706be1cb2039c1d10155019e0178047007200348738005020a2b7c5dd8d9b143210341504051805e011c01c800d21ce30ec0cb8ff900a200640e88d9880a3000c8018ceb07921324807402f8006011c002800d062200bc87382d50bba01440338073003e02447b49021106210f413f82a720750246023800d06221774873805100ce020c8158005008e00bc00683110bba439c0288073106210f4041801f05aa3dcc13f82a7209101ce0018c4f01063162033c00300ce439c2ee8051008e0034188809100e6025462782cd1781025600185dd080a0b2c456837680e7000c87385dd00a2003402382d51ed20b2c6094067800a439c2ee80510bc2003402382d50e56019c0488073088e0d82048c00321ce1774028800d008e2e941658cfc80e7001402385e10bba1cac03390e700a20034017881705d2062c3a384470bba17840758831218a0af42a38c5b0d963172033c335205a25a43bf8289044a02ea028c2d5106a164c17e8335161d013602880a71ac90036017804d008e00e461380051f86176c7e4800d0032006c6c289691d15003601c8fc30bb63f240238c2721ce335c006800505aa3d0402986c50f0a07147a08cd700a60cdc1cf8461129e3efc2a383ef0859013601790e7008e001416a85e10bba3f9c6168f4719ba007c029800d0d8a1e140268337067e3fa4230894f1f9e3f8c2a3879e809b003402981c4805f00bc02685dd1f0e001432c8422809b00e40028f810cb20552017d0e7008e00e4002804d005e332460d80671f2a01cc130896921063e446bb821d035901ce16a8f3100a639f41f684511f2d019e01c8802805f000c01c80050cb2190429083ad000a196401c80ad09920b5408d802f008e0c4487380670bb633c408c8c4080cf33ac61d901100a60ce2026c003008e001418890e705aa17740268659049101360268003008e17747418c211f5202f47d8404d8bba439c0238039000a0b543208261067a3cdc2268fa1199e016c1bb89690e95012e145865e808f00e4002822712a6443c02683a100e6066c23682e5028604ac03380470096062409b837280e700144a983cf044e00e4077818900e501fe128849108a217ac20d40738006089c16a87af12ae0d64172846d121201fc4cf4039800a00e404482e1021500e60018039000a01cc87380af062202545d28cfd016a0d8c11f8c73012200643508596816b000c01c90e7012a33f45d280af062243740278c990036128c68440958006176c00280af21ce01cc01c8363012a2eac6818c790032083468a40afa1ce00e40028cdd0bb6025467140a1816a078204ac0d50129024e15580d51b020064612407380720b540398093000a00e42ed80030622437402782d506c6028406a8c171ede35c4206801904b63dea050c2d5012a439c66140958f5e021404083b303a60302049c039000a0b543cb8cb501aa02140e980818f5e206404a4039800a0b5403880a1018e00e4605879701aa0d8c3d78d6301820c3406140398006031c00282d50236028401780811e6e3da4609803911f635aa040c00506c6020421085db018e028416a826f0126006405780d51ae10206063800505aa046c050802f07be085433683630102303c01c8d66818f001416a811b014200bc04440a180e20014050809b0111028603880050f5e028406a8b3501810286050800521ba19b4063804f0866032411f82e50392024486b898102b2246c1288451050a0d4410d872d07a5032600280c7086601c41a788fb21ba013c155869509460202063c003046a190417083928073005400290dd009e006407180c30d8a001c35582e90d9a1b74890803907290306060826502560b941b740c38432087410d826d06361d8c1c140a1814201c400287af056a022406083a50175030616a83bb04d60caa05dc12b05ca07241a040b5803611e2050c0030142001415a808901aa) (ReplayFast.packedGroup 6 0x7e00182d5000a0a740018009003a035433682d5003e39bc7af8d6900b21d4a00fc003001a005c20683db0ede41ec00482b5003a022406a80850cda0b5400280b1096e13a41fc891b09c61504323803702ee00f42f78892803b00bc0068001003a007c00780250a421ec40bb86d300620e140564031800600041d640258006007400f8009001a000411f87af077600942ed90091f92132c51a83e10ede2b7c83d88170162151c03281e7036900960008fc30006000400e90112006007c00684cb015a0094006401f8006003400480010062176c61d9003221e3f0c00f900e8063000c006800900023104804910f1f9202b400fc2e900a10076004805d2106089c030801d047e25a401f801e803b017c006803b0996005c03083dd07b6002402e8a1904da052402a863300021a7c5a28b490812102c00e87950f221e6c39886ff0d5608ec00c8031066e366409781bf0365007600684cb000202c425b857500390186004805d2106089c112830f00be003401d84cb000a1dbc83d84b709d2027c0b8405d80ce018402f800d0076132c00b86330012082c000805d0156084c313815b092610341998409081615d483d8b451692179c25b84f10f6d0176039874700ce017c006803b099601540048001102e017417490c520261d4c753407380ce018402f800d0076132c00b80010ee20b1c19983da80cf018402f800d0076132c00b8055001200045f48c3f05a6054c5dd80df00ba30dc31c8c4280c3017c006803b099601540048001000a089c1e78953221e09b417482ff061a068c2fb8d5b066e03341528051203a06a480a8ea3045a11840108b8c80a3005c55a8263093900ee001805f001a0024000803b1d3a018461c910f12ae401c17480511b2d01860018001005a04d201dc0030002400c006805f002e002488c823f12d2420c1dd8d97043a089c61c843500321ed401d8383087a0384674819b21e1017e00180011f820154000805f1f9600340008fc7057e3f1202fc055001a0024000800500ba361402f8227221e420c3d783a51f8e0bfc74582d3099a08b41a9815280bf0004004805d1b0a003400283c7184e006424986d71f8e0b4c26682ee80bb1a948754055801a002416a80011eaa01546068f4100060b547a984cb07c21d4c6b289691cd5015600482d5001a0004113910f12ae3d048418f5905d2359473580518042083a023c00305aa36246b18d8701ca12cc6c9401f800600340008c39187a309c5cf84cb01510036001800905aa0ad4002800d003e022402380511be637c45e68ded06c6347c02c801902660132028c003008e0ad400f808900120034002836300a238ac5ea8e0f1a4e015c00c84a31c610146001800500a201540998c8680ab000c00282b5003e02240288bd700120d8c694801904de3842028c05b0012007c1b18047056a0224002813300a22f446918c81003204fc35580070e6a1e2c37182211c29014602d8363000a0134028801b0032346c6318d2d01aa072c698808d1a6501460028b9500de2f72026c00504de128c6464047856a007c0448005026616ca01cc0051ba1007e00f8005000204cc1a9401f800a00340008e1d00120b546f7805b003e349439589570efe205c1468bd3044a0ba471085db1c4e25a46e5801b0d5620343c58e2902961c5a00fc005000238340048005001a000470e8e230006001416a80011bde00e470f8b8f11a1003600482d50002001433680df024e34940068039003e383201cc001000a00640108bd31b96089c8418642803f000c00280011c4a195c70f400d8cda0004002802b06a500260098003056a001400680090466007c047816d1bb619b41e2833f001601145fd80391942064c77a4039831e01d400c819d004d00be02783ce803f003415a8089003d00a600182d51da232743368100803f000c0148017001208cc00682d5003e3b4476a866901e9007e0018029002e0024119800d0002007c005805b0d662ffc07b851f1e2e021c1f6817e80530034002806101e900260068005003e002c0178061001a007c0058009005200bc09482b5008a00e402d85d1180632ac0c7807507c23c8201cc2d517ee32740c780750e2200643c18ed4805f00146ed800d02da00a400482b5003e01142dc80010f923be42448027018a01d4169815302fd00a600180052169002600180051de223340018005001a0ad400f82d51da200240228bff1de216e40148f1d01ee017c3ee4029800600146f0800d056a007c16a8ed1001201145ff8ef1004e009616985650e8e1f7c126401f8cda00360018001000a377477f8eed002e003478181d9001601b413f843d031a009a006c00300020b547668233000a377477f8eed001a328c1008259001500360018eff1e060764015800a80030b542ee8005004a00a40008df506ae3d1a000c0250bba1794002800d000200b42ee80050072069c07d801f009a3e1a00fc001005a177400280fb007200a4012801f009a384c7f2832f005e011c5628e90809b000400f80290d5600942ee80050eea2aca023c1c71fd100e601480250bba17840028e4506ae108a017c9751d2100a601280010bca0b542ee83df000a00a402a83d11bea00bc7b080591ad625a47b98f47017a39c2017c1a71e6e00b406f8d6b1ee6164c169803f082e08fc7384029804a17742f280050052)) (q (ReplayFast.packedGroup 6 0x3e081803a80030014000400b8342007a000c0030012002c00080150196007c001802500263f6c000801501661674615805b003204fc35086c50e6a1e2c36682210266336a005c0090026002c0068dfe8017002400d8027003a007c0118027004a016c210800b01aa00e4007808d026600cc671400f803e009c011802501aa003c02d84210266337c0168047027e030c3a382e9056e3faa016c01f004a04cc06a8023005a016c395806503ce0264196835508c606d42a385b51fd500e600f80d5004a016c2108fef02663394019c25108961d6c1b180468047009c009802500020054059800b01aa008a013c0130065006e0048013004a006c0138f891cf60f3c01c80651ae900e600f855d0266331a013c01b0012009401380391d2e3a4c00b801f0016023474c4039803e003c004802500b605dc3d886450da60e147f84027803e003c016802500b600740058363010202843d28547004e007c099834d1b263fbc2ae8ce4804f0d3474c401b8012004c0128421003600e40138013183230bc618801f05a60afc3b28c3505d202fa01cc01f0026009401c8c2f17ce04cc2d98b9d059207445dc4039804a1084022801509ea007473d401b8012004c012801b09e600540a880b30016008e0118c348037002400980250842006c0118027808a005a011c805003d006e00f80090026009402d842100363e3c61a8ff51d32011407c80148037007c004802500b602e44bf87950266007c012854f0026016c00d800b067e005406981bc8037234c7c44013803e009402d81a7007200ec0138013185e30cc5f3808d09ee30d405c844b02662e72009c01f004e00e40d380250026385470c8dc9011a006c70d873702663202009c027007200ec009801f001e069c012805b006a028401181f10f361b1c3768001002a252401e875909d200dc0998286807b07ac7f9403b846a089c02c40398006069c25d801f0206069c01280391fc63f947f38c2d1c2602347f4819d0032035c01a4039803e069c08180250bb63fc46198e1900721e6c01185dd006a0d8c00a4039834e0a6c3a28ff4804b00940d38259064d00c61a2803a804b00940184033800210cc06a8014804b00cc0128fcf003a176c06a8fd4804b000c00f803900663f347e98e8d000a0074006802506c6053201cc327006719b400e40278006069c25d401386c6005a005c17b003d0026005800900860b42004c00b00120f343ce801f0006004c77a8ca104a2232c210845b00b63bc400290b509c605a44928efb040e1c6a005c0390066002a008c4cb0ba1002e002801f0016004c0138001002a01bc09980971955002e0098233007a000c00f803f0022004c005805b000a00246f08ee3064a03dc020845b003e0b540018f19194e094400288cd09c6143c3f8892508c6185c87486108083004c0c78320807f000c009801717fe011408a851e807b000c0098312806700cc01cc25905a100ce0098033000a009c2a780390fa2379201cc01f00b60d5c35980148067000c0098005216a004c0138003000a004c6f084211e3203dc344888b0eda1dbc36886d70c0218b42f48f16806309647c14029800631442228c44803f0b5400b800507be00f40188013003e00240148dd71d92063c03a80270cda002c09686b30066045476c401f82660014336803106c600fc2ed8039034e007c79c8d61008201ac0228c08807300f40188039076a045c7b34041876a069c659403f8002005401e80311bea32f426581290ead00f60018f69000600f4001803e807b00f479a403f802606ea01ec01f146100ee18282dd058900c60098ecb0f2e069c00f8f2e8047006401f4017800200560998015002e007466440178266004c00a8ca3034e38f200ac003003a010401880410076005400e804f04b204cc04e8023007a005c61b8f911c3a069c3208fff1d360ce47fe403d80a2010401e81a70076111c0118015000a38947148e27055a1d146e540518266010401e809b0076111c02780a50f7a1e0482f8c3f0db6403a01ec03d00470154027803b0046111c0ae8041034e0142011c0230083000c01d82590026002c77f8041004d00ee0098eed00760152011c2590045015602a8003003a3e0402781331992094402e88d316162c1c7c9825908b6004c16a8f951f3200142ed87a3023e01f42718f9b0a8e3e744928063069a43a202ec259003a3e4202cc10b1ab60b740a0910e80ab00747cb405183d610c2027c01305aa3b3400e8f31034e0f4201ec005007900fe00786a0807b0074700403b834e0552018cf93034e00c200bc013002e002c011c01d1f22069c2544017802e00ac04d83cf009e00ac4a9826d004600747ca8cc91f0201fc7cb402385aa007479840179dda009c00182d51d9a3bfc0028ddd002e01a403a806d04c2008c29d403781c600641fc83fb07fa118c11e873b136900960028009003a009415a8227079e254c887810711e22354077401f800a002400e802506c6007a012ca11210623d4114401f8006007c00e82d5006e00947a2403785aa109a012c00d004a003c00f8009003a020415a808905aa053c6b180a10d8225242a3834d1e9d009600f801d056a022416a8c0a803f000c15a801d011219b4004800d05aa005c06a8025003e303c6088bb50ce63762012c003001a005c00e82d51ec235ac7b486bf1bb1) (q (ReplayFast.packedGroup 5 0x14c248800b04a21144136861707b21db43668785011619b430884630c0616ba003c66d000d002e2aa801e800f007c0028007001636cc69580111b45002e16a8005000e04cc0b380350bb6002c003803505d2001400785c5157e024c14086fd056e0b6a005c00d1a41001e099866d003e015c002800f0b8a001c0d3830503d6002c1b28775094628542e5902a8017002c2ed8bf518c22eac5ef8c4d00421662005c01f00ae00541f04007803e015c2e2800700360c3c0058019081a084c006804d1c05002e00f800b174e2e840088b9480170074265812918922fac01085d4800f17140038ba5188e045c5ec4007803e015c00c86ab000e1b143cd86dd0dde009400f803709d212dc2658e2d0016390200dc01f00ae008c00c840d0036084c10e800d042e31fc1508e0880470de400e84cb0252051200dc01f00ae00642068213001a31fc0d68e0280270b540e88001001200140078219043a08940138013002e086c1aa80d504da075c1d380490cda059c016802f004600a400c840d00ee084c00d402985aa007c0b3821b04da00c411b8379003e086c1368371005204a462440318d9e176c1408bde8047086c13685c50062008c5d287e7188d00c600c80c30d560a04644402f800600bc2ed8c4f018633f2017c00318aa030c681402d80062d9c57d800d0502132c3678619003e04a41b88da48027005c004800103a2004a014c01f0006030c1288c5109962f6a012c00319120a0467e40138006007c0028027001e0094016802f00260a5c12881330145004e00f8057043609b401880290032030c1068133002500a6001801f00ae00cc6288bd717da094401090d3002600ac0144033803e015c2e284a3132620545be81e30df61b3c37e87df17e20b4c15b90750476092c127862f071601e2018c003003e17140188bf317ba1b946294031803e000c02b801907c21a848909036805f000c00f80570b8a03cc15586a10ee600bc2518e0b1f621a7c611402f803e000c02b8fa907c2307a016c003004a0014013800f035229bc017802d176e35f43a98d38805b003400f82d300620944099802c80632f0c2778d44805b2e4c2778c64804b000c002821b04da003c2e2802d14de00bc00f8003004a08dc08887350ee22d7c51a8bbe805b007c00185c500ae009411b80210032078c39a816517d9009e10c8005001e17140138005001e0864112801706aa00c40f74027844a007c10d826d006a015c0d3804b05ba0b1419b899900420b0c1b2402591de007a011c01f174a0dc462b401d801a2f3a00dc00d18fd00563be84c909960902009c003192e2e8c3a98cfc801f00140078089002d) (ReplayFast.packedGroup 3 0x5c00180090002074400980050016001c0998cfe800b007c001800b000e003c0028053001a36b471c80e3206a10342428eb7061e40fa006c00318a1002e001801f000e003c00583fd07f20fdc0b5846300220034038825108a21d6c627866d0f5e311422d80ff11360bd42f58867016e2372008c003177e10346d5400d803e001400780070016004401585c500ae003422287d303020064087401180062e8c2068cfc8017001c002800f0b8a002c008866d00190046001800f000e00142e2800b002211140af813317450046001813318e100360038003026633d2005c01f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32688 : (runProg 6 (evenMask 217) (s32688,get4 s32688 0) p32688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h77 h82 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2555 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s32688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3871,Z7775,(R u1 Z3 1)⟩,⟨(R u82 Z920 82),(R Z5992 u98 98),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1820,(R Z6812 u116 116),Z1820,Z1820⟩,⟨(R (R Z2755 u50 50) u53 53),Z7239,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z262,Z4932,Z262,Z262⟩,⟨Z1186,(R Z6196 u98 98),Z1186,Z1186⟩,⟨(R u119 Z2017 119),(R Z6907 u98 98),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3155 u117 117),Z7346,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z403,Z5389,Z403,Z403⟩,⟨Z1396,Z6490,Z1396,Z1396⟩,⟨Z2219,(R Z7019 u122 122),Z2219,Z2219⟩,⟨Z3417,(R Z7599 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z591,Z5706,Z591,Z591⟩,⟨(R u96 Z1558 96),(R Z6666 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z7126,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3661,(R Z7688 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4746,(R Z7797 u116 116),(R u1 Z99 1)⟩,⟨(R Z1015 u18 18),Z6052,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1871,(R Z6833 u116 116),Z1871,Z1871⟩,⟨(R u119 Z2876 119),(R Z7259 u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z294 u66 66),Z5065,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1229 96),Z6252,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6961 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3235 u55 55),(R Z7365 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z473,Z5464,Z473,Z473⟩,⟨(R u32 Z1432 32),(R Z6534 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,Z7042,Z2240,Z2240⟩,⟨Z3456,(R (R Z7618 u116 116) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u77 Z653 77),Z5760,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1603 96),Z6723,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2427,Z7145,Z2427,Z2427⟩,⟨Z3716,(R Z7706 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z185,Z4799,(R (R (R Z7834 u116 116) u118 118) u122 122),Z185⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z6084 u118 118),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1927,Z6854,Z1927,Z1927⟩,⟨Z3018,(R (R Z7278 u116 116) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z318,Z5158,Z318,Z318⟩,⟨Z1283,(R Z6410 u98 98),Z1283,Z1283⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6979 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3318,(R Z7387 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z507 u66 66),Z5506,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1489 u13 13),Z6574,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2285 112),Z7061,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3555,(R Z7643 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R Z694 u13 13),Z5813,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1651 96),(R Z6742 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),(R Z7171 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3810,(R Z7734 u98 98),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1126 82),Z6138,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6881 u122 122),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z3077,(R Z7329 u122 122),Z3077,Z3077⟩⟩,⟨⟨Z353,Z5284,Z353,Z353⟩,⟨(R u82 Z1341 82),Z6450,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R Z2185 u122 122),(R (R Z6998 u98 98) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3359,Z7580,Z3359,Z3359⟩⟩,⟨⟨Z545,Z5634,Z545,Z545⟩,⟨Z1514,(R Z6610 u118 118),Z1514,Z1514⟩,⟨Z2333,Z7107,Z2333,Z2333⟩,⟨Z3617,(R Z7661 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z747 u13 13),Z5866,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1770,Z6766,Z1770,Z1770⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7220,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3849,(R Z7753 u98 98),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7780,(R u65 Z28 65)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z6006 u116 116),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1831,Z6818,Z1831,Z1831⟩,⟨(R u119 Z2823 119),(R Z7243 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z269,Z4984,Z269,Z269⟩,⟨Z1191,Z6208,Z1191,Z1191⟩,⟨(R u119 Z2022 119),(R Z6911 u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3163,Z7351,Z3163,Z3163⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5413,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1402,Z6498,Z1402,Z1402⟩,⟨Z2226,(R (R Z7024 u116 116) u122 122),Z2226,Z2226⟩,⟨Z3427,Z7604,Z3427,Z3427⟩⟩,⟨⟨Z606,Z5724,Z606,Z606⟩,⟨Z1570,(R Z6684 u118 118),Z1570,Z1570⟩,⟨(R u112 Z2387 112),(R Z7130 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3668,(R (R Z7692 u98 98) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4758,(R (R Z7803 u116 116) u118 118),(R u1 Z103 1)⟩,⟨Z1021,(R Z6062 u98 98),Z1021,Z1021⟩,⟨(R Z1893 u33 33),(R Z6840 u98 98),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2962,Z7264,Z2962,Z2962⟩⟩,⟨⟨(R Z299 u66 66),Z5092,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1238 96),Z6266,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z6965 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z3252 119),Z7370,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z478,Z5476,Z478,Z478⟩,⟨(R u96 Z1446 96),(R Z6544 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z7046,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3512,(R (R Z7624 u118 118) u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u77 Z658 77),Z5772,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1607 96),(R Z6728 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z7150,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3735,(R Z7712 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4806,(R (R Z7841 u116 116) u122 122),(R (R Z189 u66 66) u67 67)⟩,⟨Z1098,Z6098,Z1098,Z1098⟩,⟨Z1932,(R Z6858 u118 118),Z1932,Z1932⟩,⟨Z3044,(R (R Z7284 u118 118) u122 122),Z3044,Z3044⟩⟩,⟨⟨Z323,Z5187,Z323,Z323⟩,⟨(R (R Z1304 u81 81) u121 121),Z6420,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2144,Z6983,Z2144,Z2144⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩,⟨⟨Z512,Z5531,Z512,Z512⟩,⟨(R u77 Z1500 77),(R Z6579 u116 116),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2300,Z7066,Z2300,Z2300⟩,⟨Z3561,(R (R Z7647 u98 98) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u77 Z703 77),Z5832,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1655 96),Z6748,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),(R Z7178 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3823,(R Z7739 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1138 82),(R Z6148 u116 116),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1988,Z6889,Z1988,Z1988⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7333 u98 98),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z359,Z5309,Z359,Z359⟩,⟨Z1360,Z6458,Z1360,Z1360⟩,⟨Z2189,Z7002,Z2189,Z2189⟩,⟨Z3380,Z7586,Z3380,Z3380⟩⟩,⟨⟨Z554,Z5647,Z554,Z554⟩,⟨(R u32 Z1523 32),Z6626,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z7111,Z2338,Z2338⟩,⟨Z3632,(R Z7667 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u77 Z763 77),Z5870,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u51 Z1775 51),Z6770,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 Z2633 51),Z7226,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3854,(R (R Z7758 u98 98) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7785 u116 116),(R u1 Z39 1)⟩,⟨(R u51 Z956 51),Z6024,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1844,Z6822,Z1844,Z1844⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7250 u98 98),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z276,Z5028,Z276,Z276⟩,⟨Z1201,(R Z6222 u122 122),Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z6919,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3181,(R (R Z7356 u98 98) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z446 65),Z5422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z6506,Z1407,Z1407⟩,⟨Z2230,(R Z7029 u118 118),Z2230,Z2230⟩,⟨Z3434,(R Z7609 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z617,Z5748,Z617,Z617⟩,⟨(R u32 Z1576 32),Z6712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R Z7135 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3697,Z7697,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z150,Z4767,(R (R Z7809 u118 118) u122 122),Z150⟩,⟨(R Z1040 u116 116),Z6072,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1899,(R (R Z6845 u98 98) u122 122),Z1899,Z1899⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7269 u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z304,Z5107,Z304,Z304⟩,⟨(R u96 Z1245 96),(R Z6282 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z6970,Z2083,Z2083⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7375,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z483 u9 9),Z5491,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1456 96),(R (R Z6552 u98 98) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z7051,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3521,Z7634,Z3521,Z3521⟩⟩,⟨⟨(R u77 Z664 77),Z5798,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1642 32),Z6732,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),Z7156,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3759,(R (R Z7720 u116 116) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4821,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z6106,Z1105,Z1105⟩,⟨Z1943,(R Z6864 u118 118),Z1943,Z1943⟩,⟨(R Z3050 u115 115),Z7320,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z341,Z5229,Z341,Z341⟩,⟨Z1311,(R Z6430 u118 118),Z1311,Z1311⟩,⟨Z2154,(R Z6987 u118 118),Z2154,Z2154⟩,⟨Z3331,Z7571,Z3331,Z3331⟩⟩,⟨⟨Z520,Z5583,Z520,Z520⟩,⟨(R u77 Z1504 77),(R Z6592 u122 122),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R Z2318 u13 13),Z7098,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3574,Z7652,Z3574,Z3574⟩⟩,⟨⟨(R u77 Z707 77),Z5848,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1723,(R Z6754 u98 98),Z1723,Z1723⟩,⟨(R u112 Z2482 112),(R Z7182 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3829,(R (R Z7743 u98 98) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z247,Z4887,Z247,Z247⟩,⟨Z1160,Z6164,Z1160,Z1160⟩,⟨(R Z2002 u55 55),Z6894,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3115,(R Z7337 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z377,Z5368,Z377,Z377⟩,⟨Z1375,Z6466,Z1375,Z1375⟩,⟨Z2202,Z7007,Z2202,Z2202⟩,⟨Z3390,(R Z7590 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R Z562 u67 67),Z5662,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6632 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z7116,Z2342,Z2342⟩,⟨Z3639,(R (R Z7673 u116 116) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5950,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1787 u33 33),(R Z6774 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2645,Z7230,Z2645,Z2645⟩,⟨Z3860,(R (R Z7766 u98 98) u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4733,(R Z7790 u118 118),(R u1 Z89 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6036,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1866 u98 98),(R Z6829 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2853,(R Z7255 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z287,Z5053,Z287,Z287⟩,⟨(R u32 Z1216 32),Z6242,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R Z6926 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7361 u98 98),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z5441,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1414 32),(R Z6516 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z7036,Z2236,Z2236⟩,⟨Z3451,(R Z7613 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u77 Z648 77),Z5752,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1582 32),Z6718,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R Z7139 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3704,(R Z7702 u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z163,Z4775,(R Z7821 u116 116),Z163⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z6078 u116 116),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6849,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u51 Z3008 51),(R Z7273 u118 118),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z309,Z5137,Z309,Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6402,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6974,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7380 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z498,Z5497,Z498,Z498⟩,⟨Z1471,(R Z6566 u98 98),Z1471,Z1471⟩,⟨(R u112 Z2275 112),Z7057,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3528,(R Z7638 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u77 Z668 77),Z5809,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1647 96),(R Z6738 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7162 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3763,(R Z7726 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1119,Z6126,Z1119,Z1119⟩,⟨(R Z1972 u98 98),(R (R Z6871 u116 116) u122 122),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3055,Z7324,Z3055,Z3055⟩⟩,⟨⟨(R Z348 u67 67),Z5262,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1333 u18 18),Z6442,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2166,(R Z6993 u98 98),Z2166,Z2166⟩,⟨Z3339,Z7576,Z3339,Z3339⟩⟩,⟨⟨(R Z538 u9 9),Z5610,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u77 Z1509 77),Z6602,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u77 Z2328 77),(R Z7102 u118 118),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3613,(R Z7657 u122 122),Z3613,Z3613⟩⟩,⟨⟨Z741,Z5859,Z741,Z741⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6758 u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7216,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3842,(R (R Z7748 u98 98) u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z257,Z4903,Z257,Z257⟩,⟨(R u119 Z1178 119),Z6184,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2010,Z6899,Z2010,Z2010⟩,⟨(R (R Z3130 u53 53) u57 57),Z7342,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z385,Z5375,Z385,Z385⟩,⟨Z1388,(R Z6476 u118 118),Z1388,Z1388⟩,⟨Z2206,(R Z7011 u118 118),Z2206,Z2206⟩,⟨Z3395,(R Z7595 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z568,Z5691,Z568,Z568⟩,⟨(R u96 Z1548 96),(R (R Z6654 u116 116) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z7120,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3654,(R (R Z7679 u118 118) u122 122),Z3654,Z3654⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5964,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6807,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2748,(R Z7235 u122 122),Z2748,Z2748⟩,⟨Z3866,(R Z7770 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3872,(R Z7776 u116 116),(R u1 Z4 1)⟩,⟨(R u114 (R u82 Z922 82) 114),Z5994,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨Z1821,(R Z6813 u118 118),Z1821,Z1821⟩,⟨(R (R Z2756 u50 50) u53 53),Z7240,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z4953,Z263,Z263⟩,⟨(R u119 Z1187 119),Z6198,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2019 119),Z6908,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7347 u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z404,Z5401,Z404,Z404⟩,⟨Z1397,Z6492,Z1397,Z1397⟩,⟨Z2223,Z7020,Z2223,Z2223⟩,⟨Z3418,(R Z7600 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z593,Z5707,Z593,Z593⟩,⟨(R u96 Z1559 96),(R Z6668 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),Z7127,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3663,(R Z7689 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4751,(R Z7798 u118 118),(R u1 Z100 1)⟩,⟨(R u82 Z1016 82),Z6054,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1873,(R Z6836 u122 122),Z1873,Z1873⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7260 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z295 u66 66),Z5067,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1232 96),(R Z6254 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z6962,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3236 u55 55),(R Z7367 u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z474,Z5473,Z474,Z474⟩,⟨(R u96 Z1440 96),(R Z6536 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,(R Z7043 u98 98),Z2241,Z2241⟩,⟨Z3460,(R (R Z7620 u116 116) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u77 Z654 77),Z5768,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1604 96),Z6724,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R Z7146 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3718,(R Z7707 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z186,Z4803,(R (R Z7835 u116 116) u118 118),Z186⟩,⟨(R (R Z1093 u81 81) u117 117),(R Z6090 u122 122),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1929,Z6855,Z1929,Z1929⟩,⟨(R u51 Z3019 51),(R (R Z7280 u116 116) u122 122),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z319,Z5163,Z319,Z319⟩,⟨Z1292,Z6414,Z1292,Z1292⟩,⟨(R (R Z2134 u97 97) u121 121),Z6980,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3319,(R (R Z7389 u118 118) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R Z509 u66 66),Z5507,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z1490 u13 13),Z6576,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2286 112),(R Z7062 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3557,(R Z7644 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R Z695 u13 13),Z5814,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1652 96),(R Z6743 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),Z7172,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3813,(R (R Z7735 u98 98) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1127 82),Z6140,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,⟨Z3078,Z7330,Z3078,Z3078⟩⟩,⟨⟨Z354,Z5287,Z354,Z354⟩,⟨(R u82 Z1347 82),Z6452,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6999 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩,⟨⟨Z548,Z5635,Z548,Z548⟩,⟨Z1519,(R Z6618 u122 122),Z1519,Z1519⟩,⟨(R u77 Z2334 77),(R Z7108 u98 98),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3618,(R Z7662 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z748 u13 13),Z5867,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u51 Z1771 51),Z6767,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7221 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3850,(R (R (R Z7754 u98 98) u116 116) u118 118),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3877,Z7781,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z936,(R Z6008 u116 116),Z936,Z936⟩,⟨Z1833,(R Z6819 u98 98),Z1833,Z1833⟩,⟨(R u119 Z2833 119),(R Z7245 u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z270,Z5001,Z270,Z270⟩,⟨(R u119 Z1192 119),(R Z6210 u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2025,(R Z6912 u118 118),Z2025,Z2025⟩,⟨Z3175,(R Z7353 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z5414,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z6499,Z1403,Z1403⟩,⟨Z2227,(R Z7025 u116 116),Z2227,Z2227⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩,⟨⟨Z612,Z5743,Z612,Z612⟩,⟨(R u32 Z1573 32),(R Z6688 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R (R Z7131 u98 98) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3670,(R (R Z7694 u98 98) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4760,(R (R Z7805 u116 116) u122 122),(R u1 Z104 1)⟩,⟨Z1023,(R Z6064 u98 98),Z1023,Z1023⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6841 u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2965,Z7265,Z2965,Z2965⟩⟩,⟨⟨Z300,Z5095,Z300,Z300⟩,⟨(R u96 Z1241 96),(R Z6270 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z6966 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3260,(R Z7371 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z479,Z5478,Z479,Z479⟩,⟨(R u96 Z1450 96),(R (R Z6546 u98 98) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z7047 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3515,(R Z7630 u122 122),Z3515,Z3515⟩⟩,⟨⟨(R u77 Z659 77),Z5784,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1608 96),Z6729,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R Z7152 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3756,(R Z7713 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4812,(R (R Z7847 u118 118) u122 122),(R (R Z190 u66 66) u67 67)⟩,⟨Z1099,Z6100,Z1099,Z1099⟩,⟨Z1934,(R Z6860 u122 122),Z1934,Z1934⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7285 u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z326,Z5189,Z326,Z326⟩,⟨(R (R Z1305 u81 81) u121 121),Z6422,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2145,Z6984,Z2145,Z2145⟩,⟨Z3326,(R Z7568 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z517,Z5536,Z517,Z517⟩,⟨Z1501,(R Z6580 u116 116),Z1501,Z1501⟩,⟨Z2306,Z7095,Z2306,Z2306⟩,⟨Z3564,(R (R Z7649 u98 98) u122 122),Z3564,Z3564⟩⟩,⟨⟨(R u77 Z704 77),Z5834,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1656 96),Z6751,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z7179,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3826,(R Z7740 u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4875,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1145 u118 118),(R Z6150 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1990,(R Z6891 u98 98),Z1990,Z1990⟩,⟨Z3105,Z7334,Z3105,Z3105⟩⟩,⟨⟨Z360,Z5312,Z360,Z360⟩,⟨Z1364,Z6460,Z1364,Z1364⟩,⟨Z2192,(R Z7003 u116 116),Z2192,Z2192⟩,⟨Z3382,Z7587,Z3382,Z3382⟩⟩,⟨⟨Z557,Z5649,Z557,Z557⟩,⟨(R u32 Z1531 32),Z6628,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2339 77),(R Z7112 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3633,(R Z7668 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u77 Z765 77),Z5871,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u51 Z1782 51),Z6771,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 Z2634 51),Z7227,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3855,(R (R (R Z7760 u98 98) u118 118) u122 122),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3884,(R Z7786 u116 116),(R u1 Z40 1)⟩,⟨Z967,Z6030,Z967,Z967⟩,⟨Z1851,(R Z6823 u116 116),Z1851,Z1851⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7251 u98 98) u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z277,Z5039,Z277,Z277⟩,⟨(R u32 Z1209 32),(R Z6224 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R Z6922 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3182,(R (R Z7357 u98 98) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),Z5429,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R Z6509 u116 116),Z1408,Z1408⟩,⟨Z2231,(R Z7030 u118 118),Z2231,Z2231⟩,⟨Z3436,Z7610,Z3436,Z3436⟩⟩,⟨⟨(R u77 Z645 77),Z5749,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1578 32),Z6713,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R Z7136 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3699,Z7698,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z158,Z4769,Z7817,Z158⟩,⟨Z1042,Z6074,Z1042,Z1042⟩,⟨Z1901,(R Z6846 u98 98),Z1901,Z1901⟩,⟨Z2999,Z7270,Z2999,Z2999⟩⟩,⟨⟨Z306,Z5110,Z306,Z306⟩,⟨(R u96 Z1247 96),(R Z6284 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6971,Z2084,Z2084⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7376,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z484 u9 9),Z5492,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1457 96),(R (R Z6558 u98 98) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z7052,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3522,Z7635,Z3522,Z3522⟩⟩,⟨⟨(R u77 Z665 77),Z5799,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1643 96),Z6735,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R (R Z7158 u116 116) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3760,(R Z7721 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z6108,Z1111,Z1111⟩,⟨Z1954,(R Z6866 u122 122),Z1954,Z1954⟩,⟨(R (R Z3051 u115 115) u121 121),Z7321,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z342,Z5230,Z342,Z342⟩,⟨Z1317,(R Z6432 u118 118),Z1317,Z1317⟩,⟨Z2155,(R Z6989 u122 122),Z2155,Z2155⟩,⟨Z3333,(R Z7572 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z522,Z5597,Z522,Z522⟩,⟨Z1505,Z6594,Z1505,Z1505⟩,⟨(R Z2319 u13 13),Z7099,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3589,Z7653,Z3589,Z3589⟩⟩,⟨⟨Z714,Z5849,Z714,Z714⟩,⟨Z1725,Z6755,Z1725,Z1725⟩,⟨(R u112 Z2483 112),(R Z7183 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3830,(R (R Z7745 u98 98) u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z249,Z4889,Z249,Z249⟩,⟨Z1162,Z6166,Z1162,Z1162⟩,⟨Z2004,(R Z6895 u116 116),Z2004,Z2004⟩,⟨Z3121,(R Z7338 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z378,Z5371,Z378,Z378⟩,⟨Z1376,Z6468,Z1376,Z1376⟩,⟨Z2203,Z7008,Z2203,Z2203⟩,⟨Z3392,(R (R Z7591 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z564 u67 67),Z5671,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6636 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z7117,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3641,(R (R Z7675 u116 116) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5954,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R Z6776 u122 122),Z1796,Z1796⟩,⟨Z2646,Z7231,Z2646,Z2646⟩,⟨Z3861,(R (R Z7767 u98 98) u122 122),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4742,(R Z7794 u122 122),(R u1 Z90 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6038,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6830,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2864 u55 55),(R Z7256 u98 98),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z288,Z5056,Z288,Z288⟩,⟨(R u32 Z1218 32),Z6244,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z6927 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3207 u122 122),Z7362,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z459,Z5447,Z459,Z459⟩,⟨(R u32 Z1420 32),(R Z6522 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z7037,Z2237,Z2237⟩,⟨Z3452,(R Z7615 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u77 Z650 77),Z5757,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1599 96),Z6719,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z7140 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3706,Z7703,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z164,Z4777,(R Z7822 u116 116),Z164⟩,⟨(R (R Z1068 u17 17) u53 53),(R Z6079 u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6850 u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3009,(R Z7275 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z310,Z5139,Z310,Z310⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6404,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6975,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7383 u116 116) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z501,Z5498,Z501,Z501⟩,⟨Z1477,(R Z6568 u98 98),Z1477,Z1477⟩,⟨(R u112 Z2279 112),(R Z7058 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3536,(R Z7640 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u77 Z669 77),Z5810,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1648 96),Z6739,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R (R Z7164 u118 118) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3764,(R Z7730 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1121 u18 18),(R Z6130 u98 98),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6872 u116 116),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3056,Z7325,Z3056,Z3056⟩⟩,⟨⟨(R Z349 u67 67),Z5277,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u82 Z1335 82),Z6444,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2169,(R Z6994 u98 98),Z2169,Z2169⟩,⟨Z3341,Z7577,Z3341,Z3341⟩⟩,⟨⟨Z539,Z5618,Z539,Z539⟩,⟨Z1510,Z6604,Z1510,Z1510⟩,⟨(R u77 Z2330 77),(R Z7104 u122 122),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3614,Z7658,Z3614,Z3614⟩⟩,⟨⟨Z742,Z5862,Z742,Z742⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6759 u118 118),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7217 u98 98),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3845,(R (R Z7749 u98 98) u118 118),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z258,Z4912,Z258,Z258⟩,⟨Z1180,Z6186,Z1180,Z1180⟩,⟨Z2014,Z6904,Z2014,Z2014⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7343 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z386,Z5381,Z386,Z386⟩,⟨Z1390,(R Z6482 u122 122),Z1390,Z1390⟩,⟨Z2214,Z7015,Z2214,Z2214⟩,⟨Z3397,(R Z7596 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z569,Z5692,Z569,Z569⟩,⟨(R u96 Z1549 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7121,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3656,(R Z7685 u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5966,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6808 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2749,Z7236,Z2749,Z2749⟩,⟨Z3868,(R Z7771 u118 118),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R Z7777 u118 118),(R u1 Z8 1)⟩,⟨(R u114 (R u82 Z924 82) 114),Z5996,(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨Z1822,(R Z6815 u122 122),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),Z7241,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z265,Z4957,Z265,Z265⟩,⟨(R u119 Z1189 119),Z6202,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2020 119),Z6909,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7348 u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z405,Z5410,Z405,Z405⟩,⟨Z1400,(R Z6494 u98 98),Z1400,Z1400⟩,⟨Z2224,Z7021,Z2224,Z2224⟩,⟨Z3420,(R Z7602 u122 122),Z3420,Z3420⟩⟩,⟨⟨Z595,Z5720,Z595,Z595⟩,⟨(R u96 Z1560 96),(R Z6672 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z7128 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3665,(R Z7690 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4754,(R Z7800 u122 122),(R u1 Z101 1)⟩,⟨(R u82 Z1017 82),Z6056,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1880,Z6837,Z1880,Z1880⟩,⟨Z2958,(R Z7262 u122 122),Z2958,Z2958⟩⟩,⟨⟨(R Z296 u66 66),Z5068,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1235 96),Z6258,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z6963,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z3248 119),Z7368,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z475,Z5474,Z475,Z475⟩,⟨(R u96 Z1444 96),(R Z6538 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z7044,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3462,(R Z7621 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u77 Z656 77),Z5770,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1605 96),(R Z6725 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R Z7147 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3721,(R Z7709 u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z187,Z4804,(R (R Z7836 u116 116) u118 118),Z187⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6092 u122 122),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1930,Z6856,Z1930,Z1930⟩,⟨(R Z3022 u57 57),(R Z7281 u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z320,Z5164,Z320,Z320⟩,⟨(R Z1301 u81 81),Z6416,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6981,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3321,(R Z7390 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z510 u66 66),Z5508,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u77 Z1498 77),(R Z6577 u116 116),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2287 112),(R Z7063 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3559,(R Z7645 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z697,Z5815,Z697,Z697⟩,⟨(R u96 Z1653 96),(R Z6745 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),Z7176,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3816,(R (R Z7736 u98 98) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4869,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1129,Z6142,Z1129,Z1129⟩,⟨Z1978,Z6885,Z1978,Z1978⟩,⟨(R (R Z3100 u116 116) u122 122),Z7331,(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z356,Z5293,Z356,Z356⟩,⟨(R u82 Z1350 82),(R Z6454 u98 98),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7000 u98 98),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3375,(R Z7582 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z550,Z5636,Z550,Z550⟩,⟨(R u32 Z1521 32),Z6622,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2336 77),Z7109,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3619,(R Z7664 u122 122),Z3619,Z3619⟩⟩,⟨⟨Z749,Z5868,Z749,Z749⟩,⟨Z1772,Z6768,Z1772,Z1772⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7222 u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3852,(R (R (R Z7756 u98 98) u116 116) u122 122),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R (R Z7782 u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R u51 Z954 51),(R Z6018 u122 122),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1834,Z6820,Z1834,Z1834⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7248 u98 98),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z271,Z5022,Z271,Z271⟩,⟨(R u119 Z1193 119),(R Z6212 u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2030,(R Z6914 u122 122),Z2030,Z2030⟩,⟨Z3176,(R Z7354 u98 98),Z3176,Z3176⟩⟩,⟨⟨(R u65 Z441 65),Z5415,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z6502,Z1404,Z1404⟩,⟨Z2228,(R Z7026 u116 116),Z2228,Z2228⟩,⟨Z3432,(R Z7606 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z614,Z5744,Z614,Z614⟩,⟨(R u32 Z1574 32),(R Z6704 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R (R Z7132 u98 98) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3680,(R Z7695 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4761,(R Z7806 u116 116),Z141⟩,⟨(R u82 Z1027 82),Z6066,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6842 u98 98) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7266 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z302,Z5101,Z302,Z302⟩,⟨(R u96 Z1242 96),(R Z6272 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),(R Z6968 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3264,(R Z7372 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z480 u9 9),Z5479,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1451 96),(R (R Z6548 u98 98) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z7048 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3517,(R Z7631 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u77 Z660 77),Z5785,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1628 32),Z6730,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z7153 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3757,(R Z7715 u122 122),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4817,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1103,Z6102,Z1103,Z1103⟩,⟨Z1936,Z6861,Z1936,Z1936⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7290 u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z329,Z5192,Z329,Z329⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6426 u116 116),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2146,Z6985,Z2146,Z2146⟩,⟨Z3327,Z7569,Z3327,Z3327⟩⟩,⟨⟨Z518,Z5553,Z518,Z518⟩,⟨(R u77 Z1502 77),(R Z6584 u118 118),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2309,Z7096,Z2309,Z2309⟩,⟨Z3566,(R Z7650 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u77 Z705 77),Z5837,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1657 96),Z6752,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z7180,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3827,(R Z7741 u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4878,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1148,(R Z6158 u122 122),Z1148,Z1148⟩,⟨Z1992,Z6892,Z1992,Z1992⟩,⟨Z3108,Z7335,Z3108,Z3108⟩⟩,⟨⟨Z365,Z5345,Z365,Z365⟩,⟨Z1373,Z6462,Z1373,Z1373⟩,⟨Z2200,(R Z7004 u118 118),Z2200,Z2200⟩,⟨Z3384,(R Z7588 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z559 u67 67),Z5651,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),(R Z6629 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2340 77),(R Z7113 u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3635,(R Z7670 u122 122),Z3635,Z3635⟩⟩,⟨⟨Z775,Z5872,Z775,Z775⟩,⟨(R u51 Z1784 51),Z6772,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u51 Z2636 51),(R Z7228 u98 98),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3856,(R (R Z7761 u98 98) u118 118),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3885,(R (R Z7788 u118 118) u122 122),(R u1 Z42 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z6032,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1853,(R Z6824 u118 118),Z1853,Z1853⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7252 u98 98) u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z282,Z5040,Z282,Z282⟩,⟨(R u32 Z1210 32),Z6226,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6923,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3184,(R (R Z7359 u98 98) u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5436,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1409,(R Z6510 u116 116),Z1409,Z1409⟩,⟨Z2232,(R Z7034 u122 122),Z2232,Z2232⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩,⟨⟨(R u77 Z646 77),Z5750,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1579 32),Z6714,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z7137,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3701,(R Z7699 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,Z4771,(R (R Z7818 u116 116) u118 118),Z159⟩,⟨Z1044,Z6076,Z1044,Z1044⟩,⟨Z1906,(R Z6847 u98 98),Z1906,Z1906⟩,⟨Z3005,Z7271,Z3005,Z3005⟩⟩,⟨⟨Z307,Z5129,Z307,Z307⟩,⟨Z1254,Z6288,Z1254,Z1254⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6972 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7377 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z495,Z5494,Z495,Z495⟩,⟨(R u96 Z1458 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z7055,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3524,Z7636,Z3524,Z3524⟩⟩,⟨⟨(R u77 Z666 77),Z5801,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1645 96),Z6736,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),(R (R Z7160 u116 116) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3761,(R Z7722 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4840,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1115,Z6118,Z1115,Z1115⟩,⟨Z1959,Z6867,Z1959,Z1959⟩,⟨Z3052,(R Z7322 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z346,Z5240,Z346,Z346⟩,⟨Z1326,(R Z6438 u122 122),Z1326,Z1326⟩,⟨Z2156,Z6990,Z2156,Z2156⟩,⟨Z3335,(R Z7573 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z531,Z5601,Z531,Z531⟩,⟨(R u77 Z1506 77),Z6596,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2326,Z7100,Z2326,Z2326⟩,⟨Z3591,(R Z7654 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z723,Z5850,Z723,Z723⟩,⟨Z1727,Z6756,Z1727,Z1727⟩,⟨(R u112 Z2484 112),(R Z7185 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3831,(R Z7746 u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z251,Z4900,Z251,Z251⟩,⟨(R Z1173 u55 55),Z6170,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2006 119),(R Z6896 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7340 u122 122),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z379,Z5372,Z379,Z379⟩,⟨Z1380,(R Z6472 u116 116),Z1380,Z1380⟩,⟨Z2204,Z7009,Z2204,Z2204⟩,⟨Z3393,(R (R Z7592 u98 98) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z565,Z5679,Z565,Z565⟩,⟨(R u96 Z1546 96),(R Z6642 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z7118 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3644,(R Z7676 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5956,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6777,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2647,(R Z7232 u116 116),Z2647,Z2647⟩,⟨Z3862,(R Z7768 u98 98),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4744,(R Z7795 u122 122),(R u1 Z91 1)⟩,⟨Z989,Z6040,Z989,Z989⟩,⟨(R (R Z1868 u98 98) u116 116),Z6831,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2865 u55 55),Z7257,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z289,Z5058,Z289,Z289⟩,⟨(R u32 Z1219 32),Z6246,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z6959,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3210 u118 118) u122 122),Z7363,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z471,Z5453,Z471,Z471⟩,⟨(R u32 Z1426 32),Z6526,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,Z7040,Z2238,Z2238⟩,⟨Z3454,Z7616,Z3454,Z3454⟩⟩,⟨⟨(R u77 Z651 77),Z5758,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1600 96),(R Z6721 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),(R Z7142 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3708,Z7704,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,Z4778,(R (R Z7824 u118 118) u122 122),Z165⟩,⟨Z1070,(R Z6080 u116 116),Z1070,Z1070⟩,⟨Z1924,(R Z6851 u118 118),Z1924,Z1924⟩,⟨(R u51 Z3016 51),Z7276,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z315,Z5148,Z315,Z315⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6406,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z6976 u116 116),Z2110,Z2110⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7385 u116 116) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z504,Z5504,Z504,Z504⟩,⟨Z1479,Z6570,Z1479,Z1479⟩,⟨(R u112 Z2280 112),Z7059,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3538,Z7641,Z3538,Z3538⟩⟩,⟨⟨(R u77 Z670 77),Z5811,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1649 96),Z6740,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),(R Z7165 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3784,Z7732,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1122 82),(R Z6132 u98 98),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R Z1974 u118 118),(R Z6873 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3067,(R Z7326 u116 116),Z3067,Z3067⟩⟩,⟨⟨(R Z351 u67 67),Z5281,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u82 Z1338 82),Z6446,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z6995 u98 98) u116 116),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3351,(R Z7578 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z541,Z5621,Z541,Z541⟩,⟨(R u77 Z1511 77),(R Z6606 u116 116),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2331 77),Z7105,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3615,Z7659,Z3615,Z3615⟩⟩,⟨⟨(R Z745 u13 13),Z5864,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6761 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7218,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3847,(R (R Z7751 u98 98) u122 122),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z260,Z4914,Z260,Z260⟩,⟨(R u119 Z1181 119),Z6190,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2015 119),Z6905,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7344,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z391,Z5383,Z391,Z391⟩,⟨Z1394,(R Z6484 u122 122),Z1394,Z1394⟩,⟨Z2217,(R Z7016 u116 116),Z2217,Z2217⟩,⟨Z3399,Z7597,Z3399,Z3399⟩⟩,⟨⟨Z588,Z5693,Z588,Z588⟩,⟨(R u96 Z1556 96),(R (R Z6661 u116 116) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7122 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3658,(R Z7686 u122 122),Z3658,Z3658⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5986,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨Z2750,Z7237,Z2750,Z2750⟩,⟨Z3869,(R Z7773 u122 122),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3874,(R Z7779 u122 122),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u114 (R u82 Z927 82) 114),Z5998,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨Z1828,Z6817,Z1828,Z1828⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7242 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z267,Z4974,Z267,Z267⟩,⟨(R u119 Z1190 119),Z6206,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2021,Z6910,Z2021,Z2021⟩,⟨Z3158,(R Z7350 u122 122),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),Z5411,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6497,Z1401,Z1401⟩,⟨Z2225,(R (R Z7022 u116 116) u118 118),Z2225,Z2225⟩,⟨Z3424,Z7603,Z3424,Z3424⟩⟩,⟨⟨Z605,Z5723,Z605,Z605⟩,⟨(R u96 Z1561 96),(R (R Z6680 u118 118) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R Z7129 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3666,(R (R Z7691 u98 98) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4756,Z7801,(R u1 Z102 1)⟩,⟨(R u82 Z1018 82),Z6058,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6839 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2959,Z7263,Z2959,Z2959⟩⟩,⟨⟨(R Z298 u66 66),Z5089,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1236 96),Z6262,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z6964,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z3251 119),Z7369,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z476,Z5475,Z476,Z476⟩,⟨(R u96 Z1445 96),(R Z6542 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z7045,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3465,(R Z7622 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u77 Z657 77),Z5771,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1606 96),(R Z6726 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R Z7149 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3733,Z7710,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4805,(R (R Z7840 u116 116) u122 122),(R (R Z188 u66 66) u67 67)⟩,⟨Z1095,Z6094,Z1095,Z1095⟩,⟨Z1931,(R Z6857 u116 116),Z1931,Z1931⟩,⟨Z3035,(R Z7282 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z321,Z5178,Z321,Z321⟩,⟨(R (R Z1302 u81 81) u121 121),Z6418,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2136,(R Z6982 u98 98),Z2136,Z2136⟩,⟨Z3323,Z7397,Z3323,Z3323⟩⟩,⟨⟨(R Z511 u66 66),Z5516,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1499,(R Z6578 u116 116),Z1499,Z1499⟩,⟨Z2295,(R Z7065 u122 122),Z2295,Z2295⟩,⟨Z3560,(R (R Z7646 u98 98) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u77 Z702 77),Z5816,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1654 96),Z6746,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),Z7177,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3817,(R (R Z7738 u98 98) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4872,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1133 82),(R Z6146 u116 116),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1981,Z6888,Z1981,Z1981⟩,⟨(R Z3101 u122 122),Z7332,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z357,Z5298,Z357,Z357⟩,⟨(R Z1356 u122 122),(R Z6456 u98 98),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7001,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3378,(R Z7583 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z551,Z5637,Z551,Z551⟩,⟨(R u32 Z1522 32),Z6624,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2337 77),Z7110,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3620,Z7665,Z3620,Z3620⟩⟩,⟨⟨(R u77 Z761 77),Z5869,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u51 Z1773 51),(R Z6769 u98 98),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R u51 Z2600 51) u55 55),(R Z7224 u122 122),(R (R u51 Z2600 51) u55 55),(R (R u51 Z2600 51) u55 55)⟩,⟨Z3853,(R (R Z7757 u98 98) u116 116),Z3853,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R (R Z7784 u116 116) u122 122),(R u1 Z37 1)⟩,⟨(R u51 Z955 51),(R Z6020 u122 122),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1843,Z6821,Z1843,Z1843⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7249 u98 98),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z272,Z5027,Z272,Z272⟩,⟨Z1195,(R Z6214 u118 118),Z1195,Z1195⟩,⟨(R u48 Z2035 48),Z6916,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3180,(R Z7355 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5417,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1406,Z6504,Z1406,Z1406⟩,⟨Z2229,(R (R Z7028 u118 118) u122 122),Z2229,Z2229⟩,⟨Z3433,(R Z7607 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z616,Z5747,Z616,Z616⟩,⟨(R u32 Z1575 32),(R Z6708 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R (R Z7134 u98 98) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3684,(R Z7696 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z148,Z4763,(R Z7807 u116 116),Z148⟩,⟨(R u82 Z1029 82),Z6070,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6843 u98 98) u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7267 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z303,Z5106,Z303,Z303⟩,⟨(R u96 Z1244 96),(R Z6274 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z6969,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7374 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z481 u9 9),Z5480,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1452 96),(R (R Z6550 u98 98) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7050 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3519,(R Z7633 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z663 77),Z5788,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1629 32),Z6731,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R Z7155 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3758,(R (R Z7718 u116 116) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4818,Z194,Z194⟩,⟨Z1104,Z6104,Z1104,Z1104⟩,⟨Z1941,(R Z6863 u116 116),Z1941,Z1941⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7291 u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z336,Z5213,Z336,Z336⟩,⟨Z1307,(R Z6428 u116 116),Z1307,Z1307⟩,⟨Z2153,(R Z6986 u116 116),Z2153,Z2153⟩,⟨Z3328,Z7570,Z3328,Z3328⟩⟩,⟨⟨Z519,Z5561,Z519,Z519⟩,⟨Z1503,(R Z6590 u122 122),Z1503,Z1503⟩,⟨Z2312,(R Z7097 u98 98),Z2312,Z2312⟩,⟨Z3572,(R Z7651 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u77 Z706 77),Z5841,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1658 96),Z6753,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z7181,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3828,(R (R Z7742 u98 98) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z6160 u122 122),Z1151,Z1151⟩,⟨Z1995,Z6893,Z1995,Z1995⟩,⟨Z3109,Z7336,Z3109,Z3109⟩⟩,⟨⟨Z366,Z5362,Z366,Z366⟩,⟨Z1374,Z6464,Z1374,Z1374⟩,⟨Z2201,(R Z7006 u122 122),Z2201,Z2201⟩,⟨Z3385,(R Z7589 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R Z560 u67 67),Z5652,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),(R Z6630 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2341 77),(R Z7115 u122 122),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3637,Z7671,Z3637,Z3637⟩⟩,⟨⟨Z777,Z5883,Z777,Z777⟩,⟨(R u51 Z1785 51),(R Z6773 u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 Z2637 51),Z7229,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3859,(R (R Z7762 u98 98) u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7789 u118 118),(R u1 Z44 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6034,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6827,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2840,(R (R Z7254 u98 98) u122 122),Z2840,Z2840⟩⟩,⟨⟨Z283,Z5042,Z283,Z283⟩,⟨(R u32 Z1215 32),Z6228,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z6925,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7360 u98 98),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5440,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1411,(R Z6514 u118 118),Z1411,Z1411⟩,⟨Z2235,(R Z7035 u122 122),Z2235,Z2235⟩,⟨Z3439,(R Z7612 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u77 Z647 77),Z5751,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1580 32),Z6715,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),Z7138,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3703,(R Z7700 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z161,Z4772,(R (R Z7820 u116 116) u122 122),Z161⟩,⟨(R (R Z1065 u17 17) u53 53),(R Z6077 u116 116),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6848,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u51 Z3007 51),(R Z7272 u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z308,Z5131,Z308,Z308⟩,⟨Z1255,Z6290,Z1255,Z1255⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6973,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7378 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z497,Z5495,Z497,Z497⟩,⟨Z1466,(R Z6564 u98 98),Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z7056,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3525,(R Z7637 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u77 Z667 77),Z5807,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1646 96),Z6737,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z7161 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3762,(R Z7725 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4841,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1116 u18 18),Z6122,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6869 u116 116) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z3054,Z7323,Z3054,Z3054⟩⟩,⟨⟨(R Z347 u67 67),Z5250,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1329 u18 18),(R Z6440 u122 122),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2162,(R Z6992 u98 98),Z2162,Z2162⟩,⟨Z3337,(R Z7575 u122 122),Z3337,Z3337⟩⟩,⟨⟨(R Z536 u9 9),Z5608,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u77 Z1508 77),Z6600,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2327,(R Z7101 u116 116),Z2327,Z2327⟩,⟨Z3595,(R Z7655 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z724,Z5852,Z724,Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z6757,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z7215,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3832,(R Z7747 u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z256,Z4902,Z256,Z256⟩,⟨Z1175,Z6182,Z1175,Z1175⟩,⟨(R u119 Z2009 119),(R Z6898 u122 122),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7341,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z380,Z5373,Z380,Z380⟩,⟨Z1385,(R Z6474 u118 118),Z1385,Z1385⟩,⟨Z2205,(R Z7010 u116 116),Z2205,Z2205⟩,⟨Z3394,(R (R Z7594 u98 98) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z567,Z5689,Z567,Z567⟩,⟨(R u96 Z1547 96),Z6646,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z7119,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3651,(R Z7677 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5958,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6806,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R Z7233 u118 118),Z2648,Z2648⟩,⟨Z3863,Z7769,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4745,Z7796,(R u1 Z92 1)⟩,⟨Z1014,Z6050,Z1014,Z1014⟩,⟨(R (R Z1870 u98 98) u116 116),Z6832,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2866,Z7258,Z2866,Z2866⟩⟩,⟨⟨Z293,Z5064,Z293,Z293⟩,⟨(R u32 Z1221 32),Z6250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z6960,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3211,(R Z7364 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z472,Z5455,Z472,Z472⟩,⟨(R u32 Z1431 32),Z6528,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,Z7041,Z2239,Z2239⟩,⟨Z3455,Z7617,Z3455,Z3455⟩⟩,⟨⟨(R u77 Z652 77),Z5759,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1601 96),Z6722,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z7143,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3710,Z7705,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z184,Z4779,(R Z7825 u118 118),Z184⟩,⟨Z1082,(R Z6082 u118 118),Z1082,Z1082⟩,⟨Z1925,(R Z6853 u122 122),Z1925,Z1925⟩,⟨(R u51 Z3017 51),Z7277,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z316,Z5157,Z316,Z316⟩,⟨Z1281,Z6408,Z1281,Z1281⟩,⟨Z2122,(R Z6977 u118 118),Z2122,Z2122⟩,⟨Z3317,(R Z7386 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z506 u66 66),Z5505,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1484,Z6572,Z1484,Z1484⟩,⟨(R u112 Z2281 112),Z7060,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3553,Z7642,Z3553,Z3553⟩⟩,⟨⟨Z671,Z5812,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6741,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),(R Z7170 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3791,(R Z7733 u98 98),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4853,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1124,Z6134,Z1124,Z1124⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z6875 u118 118) u122 122),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z3075,(R Z7327 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R Z352 u67 67),Z5283,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1339,Z6448,Z1339,Z1339⟩,⟨(R Z2184 u98 98),(R (R Z6996 u98 98) u118 118),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩,⟨⟨Z544,Z5624,Z544,Z544⟩,⟨(R u77 Z1512 77),(R Z6608 u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2332,Z7106,Z2332,Z2332⟩,⟨Z3616,Z7660,Z3616,Z3616⟩⟩,⟨⟨(R Z746 u13 13),Z5865,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1765,Z6762,Z1765,Z1765⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7219,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3848,(R Z7752 u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z261,Z4915,Z261,Z261⟩,⟨Z1185,(R Z6194 u98 98),Z1185,Z1185⟩,⟨Z2016,Z6906,Z2016,Z2016⟩,⟨(R (R Z3153 u117 117) u121 121),Z7345,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z400,Z5388,Z400,Z400⟩,⟨Z1395,Z6488,Z1395,Z1395⟩,⟨Z2218,(R Z7017 u118 118),Z2218,Z2218⟩,⟨Z3412,Z7598,Z3412,Z3412⟩⟩,⟨⟨Z590,Z5704,Z590,Z590⟩,⟨(R u96 Z1557 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z7123 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3660,Z7687,Z3660,Z3660⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5990 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z6811,Z1819,Z1819⟩,⟨Z2754,(R Z7238 u98 98),Z2754,Z2754⟩,⟨Z3870,Z7774,Z3870,Z3870⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32688 ok32688)
