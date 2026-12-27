import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s17247 : Store4 := (node (node (node (node (node (lf 1106053) (lf 114912724082829) (lf 3260743) (lf 111057922768916)) (node (lf 188437) (lf 65426781003799) (lf 1071931485487005704) (lf 9224470997635414523926)) (node (lf 11342766245) (lf 1827037) (lf 7748398199865981878284) (lf 8781397866791225835556)) (node (lf 16845856939) (lf 138555110105300) (lf 882787994900283412) (lf 945849387484594218))) (node (node (lf 11208302727) (lf 114912858300615) (lf 3457393) (lf 1126034055449444372)) (node (lf 13745439023113) (lf 9076798002144061571222) (lf 7748515291257270468616) (lf 1071947978161569818)) (node (lf 59926403964965) (lf 1958119) (lf 891790796242714638) (lf 9002893903664964468772)) (node (lf 1630279) (lf 16712114393) (lf 134148203429908) (lf 9224317900536851087428))) (node (node (lf 7379454317793767399556) (lf 8781650092016033906830) (lf 774702707247513624) (lf 738672809508896790)) (node (lf 14765236364) (lf 67626072694811) (lf 738667307118788620) (lf 1071964470836232218)) (node (lf 96218744414351) (lf 136354878521512) (lf 78072573542414) (lf 1098968476817391652)) (node (lf 114912455614661) (lf 1056881) (lf 891803990382395412) (lf 9224317903835385970762))) (node (node (lf 43432789811215) (lf 119861130453186) (lf 981880384734838830) (lf 8781532967083465801750)) (node (lf 98967590600869) (lf 14832853197) (lf 891789696731136012) (lf 1108000964973576218)) (node (lf 12550856885) (lf 1648386740299874350) (lf 882783599538503694) (lf 909818391442309158)) (node (lf 181425459019851) (lf 3227943) (lf 891820483057057812) (lf 181425459019851)))) (node (node (node (lf 1597575) (lf 114912724033677) (lf 3244363) (lf 115455969345556)) (node (lf 679959) (lf 119311441748119) (lf 738665108095582216) (lf 891802890870751258)) (node (lf 11342766217) (lf 1810641) (lf 945832894810177548) (lf 7305676355290286866468)) (node (lf 1614019) (lf 2023543) (lf 82470620020756) (lf 1125993373519151146))) (node (node (lf 13355835527) (lf 122609439695047) (lf 3277175) (lf 882787994900316182)) (node (lf 14496768150) (lf 14564384969) (lf 945830695786921992) (lf 882798990016725018)) (node (lf 11611185293) (lf 16577847527) (lf 1071934784021889038) (lf 8781541981979301953572)) (node (lf 179226167279687) (lf 139105067163867) (lf 765702099425329172) (lf 1126007667170312260))) (node (node (lf 11476787339) (lf 16174948559) (lf 7600896313666168111132) (lf 9224110709665224228886)) (node (lf 52228882915343) (lf 138003542139083) (lf 891789696731086860) (lf 945864778902454298)) (node (lf 1071952929991475342) (lf 16040943787) (lf 7231862345302922264590) (lf 7748398214159633039398)) (node (lf 14027399367) (lf 3482023) (lf 1071947978161569812) (lf 1126015363751706706))) (node (node (lf 113811198828687) (lf 121510330785989) (lf 7231763262812585050120) (lf 7453376400973216923670)) (node (lf 1368103) (lf 16980353237) (lf 1098955282677186572) (lf 135247849947162)) (node (lf 1482805) (lf 1080995317913796782) (lf 9002920913168100835342) (lf 8781596026274342125606)) (node (lf 129207314800843) (lf 3195179) (lf 1071964470836232212) (lf 129207314800843)))) (node (node (node (lf 11074084997) (lf 990906280989769868) (lf 3293523) (lf 130849266565140)) (node (lf 118209782161559) (lf 122609976631447) (lf 945830694041632776) (lf 1071946878649925658)) (node (lf 163830319906859) (lf 1892547) (lf 1071933684510982156) (lf 9002776810074652622884)) (node (lf 1613893) (lf 136905775308983) (lf 90162369609748) (lf 8781541999571487998020))) (node (node (lf 7305658333200028598407) (lf 131405532717199) (lf 3244411) (lf 1071939182068449302)) (node (lf 3959660571) (lf 16711885013) (lf 9224317867551502254088) (lf 1071950177184858138)) (node (lf 61026049810471) (lf 16577781927) (lf 7231799294908138962958) (lf 909817291930681380)) (node (lf 113812943986823) (lf 138555311341754) (lf 945846087204503572) (lf 9002956972751445442630))) (node (node (lf 42334217707533) (lf 16174948553) (lf 7600896314765679738910) (lf 9224119716864478986262)) (node (lf 14899470478) (lf 138003407855819) (lf 1071933684510261260) (lf 1107994367903711258)) (node (lf 1974447) (lf 1126030764498567338) (lf 9002749776382260445198) (lf 7748515307749944885286)) (node (lf 14027399365) (lf 3293453) (lf 882798990016725012) (lf 14027399365))) (node (node (lf 7600842271574581174410) (lf 134705007206597) (lf 74768535683080) (lf 9076707893861119770646)) (node (lf 819750800968704134) (lf 9298154428528259072156) (lf 9002749775282748817420) (lf 1108019656671526938)) (node (lf 65424633159703) (lf 1974385) (lf 9224317870850037137422) (lf 1107976775717978150)) (node (lf 8634004080183119200394) (lf 3326251) (lf 909835981346619412) (lf 8634004080183119200394)))) (node (node (node (lf 13221798021) (lf 61028197556295) (lf 3244399) (lf 1099009158747635732)) (node (lf 963870386419859607) (lf 135804653068487) (lf 7453223270889304653832) (lf 882796790993436698)) (node (lf 1053944578930204810) (lf 892965) (lf 738668406630416398) (lf 7453367401470543560740)) (node (lf 954875284611965122) (lf 135805122822326) (lf 108856348983316) (lf 945863681135755332))) (node (node (lf 6198790635083801870468) (lf 8781650092566125297862) (lf 6420241635954756255760) (lf 7231862349700968775702)) (node (lf 15944730714125) (lf 16711884953) (lf 7231763265011608305676) (lf 891820483057057818)) (node (lf 11745452175) (lf 16711753897) (lf 747675606019424270) (lf 945846088949710884)) (node (lf 8486466154191170060422) (lf 16980590836) (lf 1107975676205760532) (lf 1126008766681940038))) (node (node (lf 112711552868493) (lf 120410953392339) (lf 981879285223211052) (lf 8781415873493153955862)) (node (lf 3557105701) (lf 1126020867820241098) (lf 738667307118837772) (lf 1098989367538040858)) (node (lf 1384593) (lf 7315497005) (lf 9002758783581515202574) (lf 9224254833649393369126)) (node (lf 1663051) (lf 3293455) (lf 93465736462356) (lf 1663051))) (node (node (lf 9346855575561) (lf 1098999269653364932) (lf 891787497707831304) (lf 1098960780235997206)) (node (lf 1035927981531652230) (lf 14967038159) (lf 747674511205515276) (lf 7305658340891777351716)) (node (lf 135801968320663) (lf 1974481) (lf 82465117093908) (lf 882798992701292586)) (node (lf 59928551710789) (lf 3293509) (lf 1098987168514752532) (lf 59928551710789))))) (node (node (node (node (lf 1138821) (lf 121509793849541) (lf 3293511) (lf 1071967769371164692)) (node (lf 221205) (lf 65426780905495) (lf 1098953083653881864) (lf 747687700647411738)) (node (lf 92919941079177) (lf 1827033) (lf 7748515293456293724172) (lf 9002758795676143108132)) (node (lf 16778748074) (lf 138555110105268) (lf 891795194289242132) (lf 8781596028473365381162))) (node (node (lf 13355786375) (lf 131405666967755) (lf 3482023) (lf 738672804676976662)) (node (lf 119307280507017) (lf 9076798002144061472918) (lf 891787500258377736) (lf 1098969576328445978)) (node (lf 59926403964941) (lf 2023655) (lf 909805195020632078) (lf 7453376408669798318116)) (node (lf 1468220762757857351) (lf 136905708437720) (lf 135247849275412) (lf 1071964470836559940))) (node (node (lf 9597722763) (lf 7583965201) (lf 783709906502271000) (lf 8781388851895389683734)) (node (lf 1302559) (lf 67626072629275) (lf 747674506507747340) (lf 1098986069003108378)) (node (lf 131403384971431) (lf 136355549610152) (lf 1071934784021938190) (lf 9224443983734231646244)) (node (lf 119310502125765) (lf 3219847) (lf 909818389160312852) (lf 1098989367538319434))) (node (node (lf 1216014783430656015) (lf 1744981) (lf 630578716367486984) (lf 9002893895968383074326)) (node (lf 94569275629700) (lf 16980353243) (lf 945832893064888332) (lf 1126015363751493658)) (node (lf 1491124) (lf 132507192090831) (lf 9002893891570336563214) (lf 9002920926362240368678)) (node (lf 120410416455883) (lf 3260711) (lf 909834881834975252) (lf 120410416455883)))) (node (node (node (lf 1597579) (lf 990906280989769924) (lf 3260747) (lf 1071972167417741332)) (node (lf 679963) (lf 119311441649815) (lf 747672307484540936) (lf 909817289648668698)) (node (lf 1384613) (lf 1777873) (lf 9002956940865608237068) (lf 7453250307880231714852)) (node (lf 1630403) (lf 69826975031351) (lf 1071939182068416532) (lf 7453376426261984362564))) (node (node (lf 11208417415) (lf 113813078204559) (lf 3309943) (lf 891795194289274902)) (node (lf 14496768136) (lf 16711885015) (lf 8781596009781667708936) (lf 891806189405683738)) (node (lf 95119165653132) (lf 16040911047) (lf 1098956382188765198) (lf 9002902910864219226148)) (node (lf 179226167328839) (lf 139105067163835) (lf 882795691481792532) (lf 9002920943954426413126))) (node (node (lf 13624270987) (lf 14027432137) (lf 6420241643651337650206) (lf 7231871356900223533078)) (node (lf 122606218043535) (lf 122610245066955) (lf 909804095509004300) (lf 108858899480602)) (node (lf 1433773) (lf 16846250187) (lf 7305649321597894688782) (lf 765703203366191142)) (node (lf 114912455614601) (lf 3178761) (lf 1098969576328445972) (lf 9003083080138081812562))) (node (node (lf 6420178585566483398790) (lf 134705007206611) (lf 7748272096877392019464) (lf 891795196839772182)) (node (lf 161631296618535) (lf 14832803997) (lf 7305649320498383061004) (lf 137447141638170)) (node (lf 16443154597) (lf 1080995317913600174) (lf 945833994321805326) (lf 9002956955159259398182)) (node (lf 120410416439435) (lf 3244331) (lf 1098986069003108372) (lf 120410416439435)))) (node (node (node (lf 13221568645) (lf 990904631520952460) (lf 3318163) (lf 134148204101652)) (node (lf 118209782210711) (lf 135804116164807) (lf 74774038659080) (lf 1098968476816801818)) (node (lf 163831125213227) (lf 15705358530) (lf 1098955282677858316) (lf 9076563786369625047076)) (node (lf 1459212463857270853) (lf 136356019618006) (lf 91262015455252) (lf 9002902928456405270596))) (node (node (lf 22541666230281) (lf 131406606491847) (lf 3277179) (lf 1098960780235325462)) (node (lf 3959676955) (lf 14564368537) (lf 1098953083654602760) (lf 1098971775351734298)) (node (lf 61026049810447) (lf 15503777959) (lf 675618016679084046) (lf 9002920925262728740900)) (node (lf 8486466157489772093634) (lf 138555311210682) (lf 90167201529876) (lf 9224317901636362715206))) (node (node (lf 1207006484530069517) (lf 14027399313) (lf 7527046293573482151976) (lf 7231889371298733047830)) (node (lf 270353) (lf 9224371956933029675210) (lf 1098955282677137420) (lf 1126008766681628698)) (node (lf 1417385) (lf 7584194637) (lf 7231871352502177021966) (lf 882796793678037030)) (node (lf 14564270277) (lf 3326221) (lf 891806189405683732) (lf 14564270277))) (node (node (lf 7600842271574581174406) (lf 990910679573217476) (lf 747672307484491784) (lf 945838392368316438)) (node (lf 1035927981531660455) (lf 14967070935) (lf 6272640659568023879692) (lf 1126034055449444378)) (node (lf 12282290327) (lf 1657395039200706640) (lf 1071934784022609934) (lf 1125991174495895590)) (node (lf 8634058123378647646346) (lf 3277117) (lf 945864778902454292) (lf 8634058123378647646346)))) (node (node (node (lf 882795696314450053) (lf 43435743043599) (lf 3285391) (lf 1108016358136594452)) (node (lf 963870386017198214) (lf 135804653068439) (lf 747672312182259720) (lf 891803990382395418)) (node (lf 1053944579064422538) (lf 958533) (lf 747675606019375118) (lf 7748515306650433257508)) (node (lf 918844288368394372) (lf 2039929) (lf 115454224056340) (lf 8781596042767016542276))) (node (node (lf 7379454313395251101828) (lf 8191291231262545068174) (lf 7527046280379342618640) (lf 7305649325995941199894)) (node (lf 1286284) (lf 1794139) (lf 7748272099076415275020) (lf 909834881834975258)) (node (lf 11745419407) (lf 136355549855944) (lf 882783596853805070) (lf 8781596025174830497828)) (node (lf 8486466157489704943750) (lf 16980590812) (lf 1125990074983677972) (lf 9003083073541012045894))) (node (node (lf 7526974222789667537028) (lf 981902380739748034) (lf 7600896323561772761134) (lf 7305793441184017317910)) (node (lf 1315079681447624741) (lf 1126021967331868874) (lf 747674506507796492) (lf 115455969345562)) (node (lf 1974441) (lf 1957999) (lf 7305676343195658960910) (lf 891803992932794406)) (node (lf 50033081294923) (lf 3195173) (lf 1071950177184858132) (lf 50033081294923))) (node (node (lf 14026940559) (lf 1098999269854716100) (lf 909801896485748744) (lf 9003083047152732979222)) (node (lf 1384489) (lf 14967038111) (lf 9224119711366920847372) (lf 7453232293481722200100)) (node (lf 135252212498582) (lf 2007157) (lf 738672804676943892) (lf 8781532978078582079530)) (node (lf 42336231399437) (lf 3162439) (lf 1107994367903711252) (lf 42336231399437))))) (node (node (node (node (lf 1597573) (lf 112713566560397) (lf 3342663) (lf 1098989367538040852)) (node (lf 679957) (lf 119311441748167) (lf 1125974681820758024) (lf 765702099425329178)) (node (lf 11342766245) (lf 1827025) (lf 891789699281633292) (lf 9224119724561060380708)) (node (lf 95509714816837451367415836) (lf 136355885252788) (lf 909809593067159572) (lf 9002956957358282653738))) (node (node (lf 10134610055) (lf 131405666967751) (lf 3211639) (lf 747680004065935382)) (node (lf 10268885128) (lf 5973401673) (lf 7748542312855034740744) (lf 1107976775717404698)) (node (lf 59926403915789) (lf 1892551) (lf 945833992576466958) (lf 7748524313849688014884)) (node (lf 1468220762757857351) (lf 2056315) (lf 137447140966420) (lf 1098986069003436100))) (node (node (lf 11476770955) (lf 14027448525) (lf 7600770212876601507868) (lf 9002749780780306956310)) (node (lf 17044242358287) (lf 121510733439179) (lf 765688905285664780) (lf 1107993268392067098)) (node (lf 131403384971407) (lf 16846282987) (lf 1098956382188814350) (lf 7231889380094826070054)) (node (lf 13490512069) (lf 3252619) (lf 945847186716147732) (lf 1071972167417954386))) (node (node (lf 1216014783430770703) (lf 119311307530437) (lf 7748263089678137262088) (lf 9076680872263355498518)) (node (lf 98967322140804) (lf 14832853149) (lf 76973061914636) (lf 130849266565146)) (node (lf 1523892) (lf 132507191861423) (lf 891790798793261070) (lf 9076707902657212792870)) (node (lf 113813212455051) (lf 3309863) (lf 945863679390810132) (lf 113813212455051)))) (node (node (node (lf 106661890015364) (lf 8117504253868195217548) (lf 3293515) (lf 1098993765584617492)) (node (lf 1237015) (lf 122609976631495) (lf 765686706262458376) (lf 945846087204503578)) (node (lf 11342749833) (lf 122060556402896) (lf 9076743917160580661260) (lf 7748398213060121411620)) (node (lf 1663171) (lf 1684412239320891446) (lf 1098960780235292692) (lf 7748524331441874059332))) (node (node (lf 13355901063) (lf 131406606491851) (lf 3187075) (lf 945838390623027222)) (node (lf 2080612379) (lf 14564384921) (lf 9002956938666584981512) (lf 945849385739436058)) (node (lf 1433647) (lf 16040911015) (lf 1125977980355641358) (lf 9224263839749136498724)) (node (lf 118211393167559) (lf 138004481663163) (lf 891802890870751252) (lf 9076707920249398837318))) (node (node (lf 13624500363) (lf 16174948557) (lf 7600842271570151194654) (lf 747680008763654166)) (node (lf 10671538318) (lf 138003676356819) (lf 945832893064839180) (lf 1071965570347876378)) (node (lf 1433769) (lf 16846250155) (lf 7748371179367729233934) (lf 7305793449980110340134)) (node (lf 14564270279) (lf 3211529) (lf 1107976775717404692) (lf 9224471030620763357266))) (node (node (lf 7600770206283894702214) (lf 134704470319301) (lf 639585921125171208) (lf 8781559988681230073878)) (node (lf 161631833489447) (lf 16980353229) (lf 7453223273088327909388) (lf 1099009158747635738)) (node (lf 16376045732) (lf 1080995317645164718) (lf 8781596013080202592270) (lf 9224317884044176670758)) (node (lf 8634058124478226456770) (lf 3260715) (lf 1107993268392067092) (lf 8634058124478226456770)))) (node (node (node (lf 11074117765) (lf 990906280989720716) (lf 3473761) (lf 135247849947156)) (node (lf 819742003801809030) (lf 118211661586583) (lf 1071931485487054856) (lf 1107975676205760538)) (node (lf 163831125229611) (lf 958573) (lf 675618010907705358) (lf 9224137738959569895460)) (node (lf 117111747322053) (lf 136356019617974) (lf 93461307146260) (lf 909834884116725828))) (node (node (lf 1188989886728896521) (lf 122609439662223) (lf 3309947) (lf 6125057705276382412822)) (node (lf 6107160603) (lf 16711885001) (lf 1107960283043561480) (lf 1107978974740693018)) (node (lf 61026049777679) (lf 16711999689) (lf 9002686725987477143566) (lf 9076707901557701165092)) (node (lf 7896134315035445444742) (lf 138004414546106) (lf 1071946878649925652) (lf 1071965570348187718))) (node (node (lf 1207006484530167821) (lf 1728595) (lf 7600842279266732589100) (lf 7748398205363540017174)) (node (lf 1351717) (lf 1126021967399051474) (lf 1125976880844013580) (lf 945866977925742618)) (node (lf 1417361) (lf 7584194605) (lf 7305658328797149446158) (lf 8781532975879558823974)) (node (lf 13490495625) (lf 3211535) (lf 909820588183601172) (lf 13490495625))) (node (node (lf 7600842271574514024582) (lf 1098999269854716114) (lf 765686706262409224) (lf 9002956946363166375958)) (node (lf 1035923583082487942) (lf 14967070927) (lf 7231871351402665394188) (lf 1126035154961088538)) (node (lf 16577388711) (lf 16175194321) (lf 1098956382189486094) (lf 7453367404769078444074)) (node (lf 8634058124478159274122) (lf 3350935) (lf 108858899480596) (lf 8634058124478159274122)))) (node (node (node (lf 9597689991) (lf 61028197556239) (lf 3309935) (lf 1126030756914511892)) (node (lf 963870386419851398) (lf 135804116066455) (lf 7231889363602151653384) (lf 945847186716147738)) (node (lf 1417261) (lf 958501) (lf 765690004797292558) (lf 882795694166409252)) (node (lf 954873085387358340) (lf 16712130805) (lf 7247970324) (lf 9002956971651933814852))) (node (node (lf 7379454317793297612932) (lf 8781587041621250719886) (lf 783705508455759888) (lf 7453223278585886048278)) (node (lf 14765236364) (lf 67626072694859) (lf 639588120148426764) (lf 945863679390810138)) (node (lf 16040452263) (lf 136355549855912) (lf 891790796242763790) (lf 9224317882944665042980)) (node (lf 1646665) (lf 16980541660) (lf 765703198936973332) (lf 945866979670638666))) (node (node (lf 7527046280383705464964) (lf 117661972979906) (lf 927837189206294574) (lf 7453367393773962166294)) (node (lf 99517145063557) (lf 8389369933) (lf 765688905285713932) (lf 1071972167417741338)) (node (lf 1974417) (lf 1648386740367253550) (lf 765690009226657806) (lf 8781541983078813581350)) (node (lf 181424653697099) (lf 3162407) (lf 1098971775351734292) (lf 181424653697099))) (node (node (lf 114908697043081) (lf 1761367) (lf 945830694041583624) (lf 9224443976037650251798)) (node (lf 31338833174565) (lf 14966972575) (lf 7231889365801174908940) (lf 7748380198661611896868)) (node (lf 1531963) (lf 136905641074869) (lf 747680004065902612) (lf 9002893906963499352106)) (node (lf 59928551710733) (lf 3211591) (lf 1126008766681628692) (lf 59928551710733))))) (node (node (node (node (lf 1138823) (lf 121509793849485) (lf 3195211) (lf 1126010965704917012)) (node (lf 221207) (lf 135804250415315) (lf 6051207670890045292552) (lf 882795691481792538)) (node (lf 1384615) (lf 1810649) (lf 909804097791148044) (lf 7231889378995314442276)) (node (lf 11806492702015303909408) (lf 138554908508340) (lf 945838390622994452) (lf 1098971775352274986))) (node (node (lf 11208351879) (lf 114912858267791) (lf 3252619) (lf 765694402843852822)) (node (lf 118757524684936) (lf 14564384981) (lf 909801898767892488) (lf 1125991174495322138)) (node (lf 11611234469) (lf 1892519) (lf 78072573493262) (lf 891802893421166628)) (node (lf 179225630408775) (lf 1702429936633724986) (lf 747687700647411732) (lf 1107993268392394820))) (node (node (lf 13624254603) (lf 14027448521) (lf 6420241642551826022428) (lf 9076536757075279380502)) (node (lf 34636696870927) (lf 138003542139091) (lf 882782497342128140) (lf 1126007667169984538)) (node (lf 131403384938639) (lf 16040943819) (lf 6125057700878335901710) (lf 7305676356389798494246)) (node (lf 110514274869385) (lf 3350935) (lf 91266713174036) (lf 1098993765584830546))) (node (node (lf 113809185431687) (lf 134704738771155) (lf 639585915219591176) (lf 9224254824853300346902)) (node (lf 98967590576260) (lf 14832804045) (lf 1071933684510310412) (lf 134148204101658)) (node (lf 1523894) (lf 1080995317913796814) (lf 909805197302775822) (lf 945847188461338662)) (node (lf 129207314784459) (lf 3326247) (lf 107759387836436) (lf 129207314784459)))) (node (node (node (lf 9463472261) (lf 936861435992506508) (lf 3342667) (lf 1108000964973576212)) (node (lf 47830836387863) (lf 135804653068499) (lf 891787497707880456) (lf 90167201529882)) (node (lf 1400875) (lf 1925351) (lf 9224317869750525509644) (lf 765702103854563364)) (node (lf 1728707) (lf 1684415537855774774) (lf 1125982378402168852) (lf 891820485607211076))) (node (node (lf 13356032135) (lf 122609439694991) (lf 3219847) (lf 82470620053526)) (node (lf 50029859676187) (lf 14564368585) (lf 9076743914961557405704) (lf 93465736462362)) (node (lf 25841409253391) (lf 16577781959) (lf 6051207674188580175886) (lf 7748542328248197529636)) (node (lf 127007486189767) (lf 138555311341786) (lf 909817289648668692) (lf 945864780647383110))) (node (node (lf 909820592747806859) (lf 14027432081) (lf 783713205037154334) (lf 9002758787979561713686)) (node (lf 14899470486) (lf 138003676356811) (lf 76973061865484) (lf 1098987168514752538)) (node (lf 1433745) (lf 15772246187) (lf 738668411462385678) (lf 7453367402570055188518)) (node (lf 13490512009) (lf 3326217) (lf 1125991174495322132) (lf 1099009158747635820))) (node (node (lf 7600842263877932630150) (lf 134704738771141) (lf 675614712372822024) (lf 9002920917566147346454)) (node (lf 161631833538599) (lf 16980353181) (lf 7748371178268217606156) (lf 1108016358136594458)) (node (lf 1499191) (lf 1076488969238724782) (lf 9002956941965119864846) (lf 1071947978162143270)) (node (lf 8043708269824413548682) (lf 3309867) (lf 1126007667169984532) (lf 8043708269824413548682)))) (node (node (node (lf 13221601413) (lf 1695823) (lf 3211631) (lf 137447141638164)) (node (lf 963857191877664902) (lf 135804116164759) (lf 1098953083653931016) (lf 1125990074983677978)) (node (lf 1053937981860438154) (lf 892997) (lf 78067070566414) (lf 7305793448880598712356)) (node (lf 117111747289221) (lf 1117028512710705334) (lf 107756703137812) (lf 9002920942854914785348))) (node (node (lf 1188989886728962057) (lf 131405532684431) (lf 3342715) (lf 6272631657866327261206)) (node (lf 6107389979) (lf 14564270233) (lf 6051171644292049518604) (lf 1125993373518610458)) (node (lf 11745452199) (lf 16712081609) (lf 738668406630465550) (lf 9224281854147646013476)) (node (lf 8486430125394151096454) (lf 68727732084845) (lf 1098968476816801812) (lf 1098987168515063878))) (node (node (lf 112709673787525) (lf 1522266157846528083) (lf 8043564137036567134252) (lf 765694407273168918)) (node (lf 3020234789) (lf 1126021967399051466) (lf 6051207673089068548108) (lf 111057922768922)) (node (lf 1974445) (lf 62129722466349) (lf 747675610717143054) (lf 9002893904764476096550)) (node (lf 7969930299079227113608) (lf 3244303) (lf 945849385739436052) (lf 7969930299079227113608))) (node (node (lf 1187857) (lf 1098997070630109380) (lf 882780298318872584) (lf 1071939182069121046)) (node (lf 1035927981128999046) (lf 14967070879) (lf 7305658327697637818380) (lf 7231871364596804927524)) (node (lf 16577388695) (lf 1974511) (lf 9003083042754686468110) (lf 7748515309948968140842)) (node (lf 1679437) (lf 3473729) (lf 1071965570347876372) (lf 1679437)))) (node (node (node (lf 10134560903) (lf 61028197523471) (lf 3342703) (lf 1108019656671526932)) (node (lf 1253401) (lf 9076798002144061571270) (lf 7748398197666958622728) (lf 91266713174042)) (node (lf 24741897609229) (lf 565285) (lf 882783596853755918) (lf 8781532974780047196196)) (node (lf 954875284410613892) (lf 16712130777) (lf 130849265893396) (lf 9076743947946906239044))) (node (node (lf 7379454317793767399558) (lf 8781650092566125297806) (lf 7527046284777389129752) (lf 7748371183765775745046)) (node (lf 1802397) (lf 50033349713947) (lf 76967558938636) (lf 107759387836442)) (node (lf 16040452239) (lf 131956832010408) (lf 945833992576516110) (lf 1071946878650515492)) (node (lf 40136939708425) (lf 69827243729007) (lf 882796790993436692) (lf 9002956974950468698186))) (node (node (lf 7527046286980775231620) (lf 119860996235458) (lf 9298140893534214635566) (lf 882787997585014806)) (node (lf 99517413499013) (lf 14832853205) (lf 882782497342177292) (lf 1098993765584617498)) (node (lf 1080959579624636560) (lf 1648379043718479918) (lf 7453367389375915655182) (lf 7748542329347709157414)) (node (lf 181425459003467) (lf 3211559) (lf 1125993373518610452) (lf 181425459003467))) (node (node (lf 936828446616682632) (lf 65426781003847) (lf 74774038609928) (lf 9076897045045469675542)) (node (lf 22542605918217) (lf 106390194915959185433296928) (lf 7305676342096147333132) (lf 747687705345048612)) (node (lf 67623924883483) (lf 139104664330421) (lf 765694402843820052) (lf 891806191956049962)) (node (lf 114912724082885) (lf 3227975) (lf 945866977925742612) (lf 114912724082885))))))
set_option maxRecDepth 524288 in
private def p17247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74446a48f5862e0c640ed873b115e1c6a1fac3f5034d23ce12f8199057607dc0ef48f1862a19121b7c7d501de04b41b748ef868a23b60c7880891d7238c0f048e98392073446a826104be0a34135830c917709b445d48e7838a066a472c26d1091238e15d88e184fa098246ec1bd0335235616382cd061920f610b883d033522ce136825c83b70c5c18c88b111ba235445981db11bf08640ee8407119b1f843e941db8116076c18c88b3119a1a2246ec8d503b60c6445988cd11ba0fbc1ac811302fa022c04488890c452376201808b0fa61a2246ac1db063222cc46a88cd864e00bc0e281b7042e233446c88db825a0d52466c1f703fa066c00b80850981231e18582a0917b0c542a848b5810a02242bd48b383b60c64193808b10720d143484861868a20e2208c327027a0d5608380f485030f641f74257805e229a0edc8b3116a231c18c88cd0502236c0ed808b06aa0fbc3fa825703b90d56045813102220d54430825784321a220edc13103ee07f41ac835302220fa41f7841708220d7c10c81db09d622f412b48db8502235613f88d1810a16b2140c1310502234446a88d983ba2184207835511af0f1c08848d5838a0c9410b821d036e022445c48d3838206da468c1f706b20d4c08883e907de105c208835f03b6095c13181c50331233e19281c5036d0a0613e8281114e00b4042857a919b0c64465c0850b6923260998110918f0c6446148c58026212a461c0850b4d2306122819a917f09bc1088198914f0c9445348bd84c622ee00b8848834708640d148b9805200b429748b782e203ba45ac8af11670c6418b88b181161a1a457c345115b0c8441c436f8fc20dbc0d548ab825e03ba454c7d90221229e0e281b8914b0c5438148a3802e2286425819b054e0b9c186489f85560e8a44ec3170ded226e1f58110913305f40b78166912f04bc088489581f6038a3f7c21b0fde0772449c3450769224608080f4911f01e4029436f842e0dba446c3d107dd222e10b81b6911305cc0b3442f868a062c418441b82fa045220ac0191091104e00c80e687eb07740de81f703350fce0fe81dc8793086c0d542ff87920bfa1e9c3f507a50f3e1fa83ce87a3104c1e84185883606121e6c42f07990bfe20a82fe830b0fcc0c247fd83121ff20cec01903390fe61e083f890a300b4428484f8312213a0cdc189033507c60c681f084bb063c12e425b831e096a0ccc189033106e60c581b8836b062c0da41b7831606da12fc18f04bd09860c7826083db06340f641f5831a07d20f7c18d03dd07ce0c681f2884306242104829809a20a2443c02903751d1e13f82bd0fe1090609a81330e8d08f61208305047921ce1e181a2886b00ac439440d874e10d42064885809201d21ecc41307b1220e14181aa91030634189487f83560e342008429883610a2219c41b086521f60d588778fc20fa21fec3fd01dd109e43b81aa8833109c20c487b877e0e9a43cc2c303c121de1ff8875877e109c20c836090e705cc04e4437880606aa1f8c3f1074e0fd421b4871877e0d8220bc42f082d21be40880ee90db09f40d5486b8622005c0cd486983fa048c40f41038206038a40fc81f022501060c083b0807f0104000803e90c30d7c0ee87f50839092e12582e106191086009842081230244430486786020c14108486585520be4431c2470619218615680a890bf007c006485d8316004c0e3819a90b70d3c3efc18b064a0c4a1b9c18b0fbd061e0c3837290b305fc0894857831607140ce485586460c4a429c04d0019203e190833c884b10bc212442183aa066a1e4c3c9084110b608680e287f3090c1b9436d88260fe21b5c36d061e0daa1eec03507ba0f2e21683ca87cf0f9c40781a890a30a540ddc18b037506c6123800d036206240eb4847855e09d240dc12f1035067e0c4824705ea213c423830d03c60abc0cf484f85be0b840cf4847848e211c186484d83c60842425c189033921260c4819e908f070c11d41b1831606c40064845820e05ea39ec73d057e1cda19cc3390701210e1a6831290830ccc189483f8bb20c542ee483d83ee077241dc1dd0fee044a1eac3d5085e101a41cc189062510d62098434906f019441ac3d707fd20ce3ea840690630cac189482f869e0c4a416c349062520ae1a4882687af109c1eb4829831a0d3c0fa482786520c4a412c34d0302046a211c34506250fde1908398878b0f5c1e283e101d506ce0c581b2830f061c210842307ed10c62138430904706240e281b2904313040b584d2903f1fdc0ef481d87be044240dc3df10310ff61fe81a68807104c2014819825e04523fec0430ff9205e08a83c7878e0fc240ac1e10fee04523f6c7ed034d204e1e383e690230f9c0d5880f878e1012406c42f07a9202e14a802d01390ff6201841307c90f0e1fe83c3080e0782404c3210625201e19083668813109c2044805831a005c102819e8823104c2084803838a0cea400c13102211ffe09a80ee8ffb005c00647fb8fea07823fcc18f06251fde1f787f5882610323f9c2190fe307843f7c1ab0fdb1f8420347eb82621f441efc3e907860f7c07547e9804a00323f3c12503fa02e605c80548fcb010c00e800c8fc7010c00647e1885e0ff21f5c42707d51f7e14a82608fbb04c43edc7d10fb303bc3ebc3e90fab10bc1ef47d3843206aa3e8c1310229) (ReplayFast.packedGroup 6 0x1f8a019c703064e041407b812d0ed21e4c1a980150022085c0db81bb0392024409d81d9041e11a425c807f0296048c0fe843b087e00cc229475589e20d640ed831711b21d543a88903826205ac3ed48d986b20c5c27888d906a6086448187e28fb705940b1817d02de1f6a481c35911b21da418a831703b613c40c58903011614ec361842b09be048c08883e90faa03bc0b784b6922f02142cb491580ea053c0364911810a11da481c317111523661ac8131062e13c4445464b8c9602042df476b84320772278c35903b6006418a879309e2228c46c80e701ca047407d876b103b04c440e476b912a1daa46cc31511b204c41a9821902d61ec246cc16b0ed522ee098821906a5228e00c8189119e229c0e282f9033a066c15382e7048a0c32278c1db00321e4c0ed835906b613c4085831500320394451813106a60864045816b0d9d228e045816b0d45225600c88d687a70f4c2074769843a04cc1a9435983b60d643b48019062e20f62f480830d811da60ed8359062a23340b5861901061bb21acc8ef06b11d5e1a28808885f047444a436f819e01d21acc1db06de10bc1ac883d0eae1da400c83150f9622ec07d80eb07c20fac088811d02d6039a3abc1050e060c5c3cd80190ead0d66217836f03b60d144518321115e0d643aa48b9865606da451c42f115e104446c4645876a0ec417183bc885f10bc322489382961c0a3c9c1050e061d5e0a580e2885f0dbc1a2842f064222bc47981db062a0c5c3c980fb01d60f841f5808b022204743ab80e68f2722e4072475782d61b0a217c42f06de076c45783170f261d5c082888a8f270c841a288f28eaf22bc18a831703b609fc071811d02220fa43f083c9114622ec3ab81470ac510be1a2836f03b6240c19088af085e0c5c18a879306b30c4c00288bb01f603ac1f283e10fea0fac088811506b205f40ef82bb1125240e4578411085e0c5c3a648f783fa07e427a436f86de23dc41e836f11ee076c00c831511ae1f2a480c2b3015123de0ed8345064222bc18b83150f3a23d6189800511ad23ce002831291b30c5c3a8436f86de191646c864491b710a41f148d983b6006418a808b0dda235e0b588cd8216039245dc16b01c91c0e193889086df076c096834506420c5c18a870304fe22bc451836f117305ac45c436f862600140b2816301ce05f40b7811d06de0fa408948b9810a17aa451c31703b60c84448888b81161a62436c16b02c91c0e18b8321068a1c0c41c87e3810a1782381c12d03b6076419288910e0610bc3b4812f0ada1f8c41ec3170f351f8e0c58019119e229c0e28227046a06740cd88a305ce08423aac3170e570c543ce470383b610bc2788645862e154604285e88a8f0c5c3aa44f18316076400c88cf114e071417c819d03360b9c12282110ffa08fa25bc16b02c510ae00a87e280a7048c029438d821a073c19f41db83b623d418c838d0a8e10ac18b84b706a6086410e87170052152225bc13102661bdc013854888570c54000838908560d4c10c821d096e152c39580250c8912de01484b70aa20f940e2826d0fea23ca215c001026204cc21584f1004e00ac2a8864584da240a278c70309e209b40fb88488a8f151c1a98219043a1c94014854c8a8f04c409986fd004e153225bc42b116e22e2215c02f0052151a1c6c319062e222c1c6871711ea08641a981310dee04b419380f9107a10ac0ee84070fc2220c0b9863888570c5c10c835302621bdc1ac85ab096e242c1ff83eb0226020421544b7880e103c3f083c71106044c215c63902fa22221c6c315111620f418c88f5071a0d4c10c821d0e5609b446c89111201109646b840e871b23d418c883d111604b4098813311760c5425b812309e2109410c872b071a09b421587f5120110960ee883b080e05f43f08425071a220c436826d11121912436c25d04fa1f4a1c6c18f0e560c9c13680f90626097c12e816f075209f41c6839b070113c637c8703043209b40ee825d080e09f446644b791b208640ee84070fc212dc3fe84f104da21b412e44b7896e154400b826d034e06f442548bb862a07dc0fe88bb0ffa13c413688f7033122ee25b88bb0aa10d5e0ee835706bd23662a587fd09d5222e41e831911ea2364199888b11b60c5c18a83530e42085c47481b6911723d444588db91b6236641e831911ea0c5c46c86f702620c941a9821710a2244e31c8909810216aa46cc315107a0c6447a88d912112446207812311ad242638181c5119e09b448448d98262222e4458352907b0c6447a81db107a1c9410c83170e360d4c096813102661bf42a6832701f223640ee84070fc2220c0b9863e91b307f43fe84ee86a723641a9835906be0444487c3c7083d20f618c88f503b6243c37e8333062e1c6c0e281b7042e236c41e811106b2236246dc33311b5243e18c88f503b604c441e8111062e0d6438d88d911170c940e2888a921b0c940db483d87de1fd418b871b064a071441e81b7002e085c27781fd11b1242e10c88eb91d61f4a462c1d51189241e14a88510372091c4834909920a09140cc4907837209840e688d4920b097c12e828511a9240e12f825d10960b340e982a2920323dc47948ff877a0eba112c225039206da41ec1c5107a06da47ec21b07e923d618c88f511de23ee34888f9810616d23fcc3450ff123de12f825d0552)) (q (ReplayFast.packedGroup 6 0xc323d9c0cf01a2009404d42bf857e1ecc16186c8857f0afc15e86d293f3053c1b54891824e10b2175c2eb04e92096135825e8e7b04c407541798276224208cc1190296209207bc179005603da09ec1d1067d03ce09e810701e51cbe39786970d1a0af4345472f8e7a0b0c160872e8283041c0a049f7805602524fac27b04bd27ce00c80e483d327c40f484f1082927c617081e305ad27be17082d681c305ac07049ed926a0a5c0bb896d92da09c404c4101826e04024f5c17506620e624ecc17b02cd26b6203895b882e21c2177c695077e1a42080c10112b501ae03589ad00dd030617780c092b7049c4ad830f13b1256e093813712b527a600088d693cf0974000824a92970414193894b029603ca4f2c30f013f027c0f9424b8496212a4f1c0850b7927860fd81de84972124125825e93bf0bd418647b5840a066a1e0c3170f690bfe026868481a7034c17f41878782061a483c02d120d26d619289b492730d2c49c49dd831e210a14cc029053103e619680f882330d3408c4995864a26524c7c325131d2636197898c90a7063442949db862e1c9a4c0c18d13010146028803493b303844ae80e2939b06341938980933f0c9c084899e910f08ac4434091939a02424ebc3170bb102463f087d5034e02440754961820a25821a0c70f069e1cc20adc15b0681275618b878693a70e741c049d1864620ba048c0fb0121273e097856c939b0dc41af49cb862e18024e4c1fb09f1271e08280e2938b0c5c18f86fe938704cc08a49c186361f1a4dfc31b0ae926f618d861293770c6c3594361883e0d824dcc317063619e24dbc31b0b95193e18d864e913704c444d49b5839a0e8419d4943861e26c2497c2eb125d050e0a1834912850e161ce8384936704c4088842f01d526c61ce8392935f0b0c0ef423582420442113c235044e0c3214cc299046a06ea3f3c25500650f4e0fe87e707a6077a3f8c21b0fe126b617e80ce89e71d2c09284f2935706fc0d34119830204624d4c301061208e207cc14301f102a613f81aa814b029405482b7007509ce1538272934f0bd42784201808e0804186822103e109ee153827a840f05d407942018402081a4d2c1bf0351268e180830304f52686184830b04f5267e01080f6933b097413082df04f5247614281cd1239266e0b98162933305d40b1499782fe1f424cac02d039a0a2c0dc499385be0b9c0f949918302059249cc2d11272027e04f81f4931f008c0e781b8931b0a7413cc02d037109de13c830704ed081e103830c8fb704c43ed42ff87820bfa0c3c0d3030d241e1928906929f01344a7495583122552437c24510dd209e1a2882693070c8c4c14141804e05024bcc1d312f123fe02388fe92730d2c49c438d864a0e32112c32b04492526199894892e30c944b8491d866624724acc18912b10bb617683ba82370d3c08d482f831a20ba420c18b108121be123819a85b7087c09a886e85b30b6c18082d887f305dc0b14365861e07fc0cd824703e1090e1b2823e830f090c0c342ff84860bfc1fc498b808e07ca4c4c29304c125de1188976930f0efc1c7498584da097a4c1c39d067526061a5831292ff0c9c421497d8106022c2d840bf85ca02fa138c2b3015505060a080f484df09bc138830c87ab087409a83d492f706e412381ba924f249c08a47fb838e1fea47fc20503dd11a61a588fe83d307a40f181eb08d10f0e10c83c30fa5027e122893104c2027c12f497984ca212a4bbc34703e906760c4819c8fcb003c3f24975864620e24b9c325038a0cfa494c105067d237646e81a680e7100c494407180e2001c0394971839e008c0db496f85520a7a4b6c01f0139033606680d105220bdc130486b840a21aa4b5c30f087710ec07c4969855e0a9c0dc496786020c2411f496583fa077a4b1c347046207c24b0c32701ed040e01087030296040a4afc2e30775257600080dd01e9256e08b800301c5256615a82b10339255e00c804d129e038a4aac86505f20674153830c88d3006442481f308d20abc17a82df10c5092e179824a92a70bec06849518692045a4a7c34f029a045a4a6c26104be0a9c15143cd805e0f324a5c105064e038c00080f6929300bc0dd4213848a08fa107c2130612083a229c33308a5251e168826084970aa41254945843a07824a1c333005e03d44a0c153022d24fe10e83d583c20f540324925869e249249ec2c3074d24ee0828327068108ee0d6823a879b0ccc0db409f854e0be4186403780021f841e687d5035200dc076827d013e05bc04d493985a207ca49bc2f7019d24d614b825c81270bec04980ce911b0ae405540538246014c446811092670b4412f493185c20b9c12f492f80be055402d492d868e0c4a41dc123107524ae00c80e287870b0c1e14929837a069a493c28100c9249602681188237013408d4923808e08140f84921837a247e10d878c923b00bc0dc41038022040a48dc199002e0842212c42503b924660fb8198818b031403243f187e2045246cc13501d51fee01181b88fdb1fec1f747e384321e363f681dc8ed3008407a475585d60302278c2df05ad12e6025800c88d300640cd4453805e03e221fc149005e10ee0a680f686a70abc15381b280670d640ed84f10eaa0c5c0194091837a0cfa019c703025a0d4c10c809100661e32048c3170e0604b401983530432) (ReplayFast.packedGroup 6 0x73418647d982621f644004237838a08da4b5c17312d50f1603c83c48c1f05ac25b838502f5104601784108067183c01986089597212c500819a80eb012c4b1897704620b8403a80cb05a90bee17d80ce85630ac412e42df805e0b7a541c2cb058a295412e482b809a027a07cc1751056002407c49c3843e21f44e1495184361d1a172c8b3130a09f454140bd817a0b944124937804e10ea03ac02500e9051602689770462051449b895102aa01c240ac21d02662052441c21f1105264e4c982af045e0c32564c3170c812a3e18b85b293e305fc4ad494983860a140dc422d845a0c32140c28100c501ae0ac806a867704c420b835e82b7056c19d480f858a0c323fdc377101d0bd6170886705ad08ee17c823a85bf0b7c4b482f4838f1fec0e38a8e822f0d2408b42f5805e25220f4c2f503d124a6193892885ef022c17b484d85c221320d7c023035d05e6013817891730bd44f840f3864e03ca448c011112108de11b88b885330cbc14c4ac785261da2562c10b12552a461928a9095870c8c4c1839d02b52b062b083190a912afe18c86be957b0aac186427986321582108c3150e65082e195827880af093c108820b00ae212a2aec3190ab92aee18c85568ab7092411f45558aaa04c42ad4ab981fe2ade08f881c8983130408f8121099d2ad618c864c956723541304ab1865e0a4c0d94aaf82ee0a5c5104aad82ea0cc421d4aab85e60a8c18382d6856f05dc15b4aa986960b440f64aa78452088418682b1050d256e4e1813312b60fa202cc421118a0754216810d00b22a96480803e954704742164aa1863e18d2525c2b11495045e0a28049022e055403748b9805222e21efc12f07be225a54fc2530335297e017833301e926d619281c5067626d41cf82b114bd2a460e28a9080db033c0364a9d800628fa54dc86503352a660ff830c952f0e74187815b130528c61108a30952b012c49c4a93852a00b4524825c817f0a34134830c80b702fc02d4a9183722a3e52081b6854306e415081b69143093445047b5802e1ed20cbc26d0332065c4254a8d80561e4a545c0190f252a2601287fc872f026c4468396950f08ac4674a8582de1f5a541c2bb0fe12a06094810b01c51b5637086db00661b523c2c31b0d510da63c083150f090bde04180870b0d0426084836880d30bdc53f82d505b2012c03482e103e129fe17b80d0813b030c13e809c94fb000453dc32f052629e613081bb84ba06ec4bd82f505be25a418642b7865e0e62159c2931339083615b82b306160c1c425820c856b0ad41d14a778026263c462885d12e20a9c17382f910de0c32460c1c5064a0a4c0dc81b30002215c460826087070e741c282e9070526c602389388ed30c8c4d84369864e1da401081d50026053c01d432986520da253ac18102350a1e12f825d058a0a1c18648779192087c43b81a6924b07ec0ee411b8236052c4924a7382c20ec2538c675062a19ca029c07903fa014a537c3d900c51eb602689388ce300b40db46698cd219c414a87ac8cd30a4c14b866893db03344f6445382e6114a1b4c34506d109be01681c5119e229c4ca82f9044209bc1868203033129b617a823e94d709a412f4a6986321b5a533c3190dcd29962d08a63862a1672530c1ef0006212252fc8571006000444f88a694bb0aa418649f982ba27e2525c1d310951dfe52584d90d0a048c34742b985720e8a27fca5d14b61dfc09284fe94bb1c9c27581230e11296e090811f0a092136122884c851f0a3c1304a59864e295e015817308752956132830c93cf09b44f343c5843e04d41e24a53851a0c32260c5b302461302528c08b0b2913e608f84f8949f0c7c2df4a4d949a1c3a44ec89d0dfd293618b87069497292c092811f0d5d292e272812109b9277e18f879492930ccc4a4897b13bd230617a82df04ca089c186819f11812926138809692db05844b64a478102171a522c32510a20a5448389a685f70bdc17d8260935b08744d681e087e30efc0bf813107e1290e0bf83f094830be40cd82451141269e12e89a704c1245e18f8916947f09b41254a3d839e008c01d429f854e0a7a51dc3190d0d28e618b8738946f04bc4934a35862e1b9a490c2bb04b5092e125825c9023212442581f7124103ae40880ea946307fc5188a33800607c2518c1c103fe066a517c17702cd25de0258976945b02ac04b41af8026071c14a81b5037206bc42583731262091413289de945700044534823864a208a514c32f072506be0d7819a944f004c25c4a25864a20e21c8c8b304da097c1d683a90722059a511c21910f10e461c88380885b004421649638096258a510c3230731287e08f8110943b06040b343dd81fe0f740764a1b869222b250cc34910110f9e1f380ee887301e408f8438942f101c20787d511570f1c40cc8ab1132206250ac17d02cd1f5e3eb881892ff063c4bf4197832e097a509c32710710f161e28062942307140ce498d838a2632507c21d026621c2506c8970faf1f5c4554a0b857625123f6c7ed0221282610f81aa8973063425c4a07825e03aa502c1bf0f19280e0988219084912e600e84b894030b9c13a42a185f20a82073c01913e6054c07342078662081a1dec26104be0a9c17c82a287730ee41de82c705d2097a4ffc04b00e927f61dc895f104a0eea156c2ad056609724fdc2a705d2))) (q (q (ReplayFast.packedGroup 6 0x15e656d82b70312210a15bc579006e05d415b47b384da2a6a2bcc7b304aa2b6c0c480370af20c4a3d9c0370f66285c52b831d0c6602042d047b39346267c56d8189006e0c4c3d98af30722166a579c26d15e515e63d985789347267c01b884108220d424cfc9a3006e295c1d48af90102267a57cc59503b616724cfc62f03b6189a051c02f01450d56013813b06a9026e017899502e6267c055809a820f04dc083820695ef05d450e4af394ae2a6a56dc96b142d01061a683b90081285e01b8a57152d103620681e091c70c340e481b6806f00dc56d46d784361afe50b81e08793238c1e4407380522a4201bc03700e6095436b85788c5b0c64317441d811218ba01ec1d50079089e0e286d880e700dc35f8073044e299a1f9c31d0d65089e0c4831300e6089c54f4391810218b2113c26d130a22cc179822680e701cc0e3868c80e706241d48843104e01cc1f9841d0722299a15bc2b702c50e460c4839110a9107635686dd0db62bcc36443f394ee230424886ad0dba1b6c07f835782422072039c1891086209c34686850d221a3c46081310d12024410c83e9080e0fcc0ee880109b207dc1ab8017033601cc20e4af58faa035c39e40918262086404843fd94761a1a0dcc3fd07fe05bc0dc4af38262086411a83e90123105c0484aef8d3a2bae0428592806f00dc56dc68315570c6434f49ef863a1a8a4d1c9a30d29108e37080850b450f6e04285a0870f07dc210403795de2b6c01b41698e8e167a01bcaef084600dc35f40db84da065c459819905e627ba01bc03714cd014618e86ce806f2bac54f826d130a22cc4628aab006e0c64249403784da22cc4c282f305ae0b8c1c38169126206640de827d057628fc00b83a901fe0c6436584e5035200dc1fd83db080e0f2c06d805103bd2bae5338a9f117307144f3826d15d6233c45c819895df254c5774803900626d41d1474784321d1a577c68d0846071c35f4693862a1a4a0e3c1c712cb1a4c18a868e838f0ea41368a3f1166261400b827d05760bcc16b84d9126206640de81c50d1206a41ff840912ca1a3a011c0130046071a574c31d0de1268e18c86e888471afc4d18adb0845299e18e8a6695b70c6455fc0850b39108e2118a9f86321b6a211c3a9153e108a55ec26d0d561ac4559c25f04ba277615d827d0fe5108e0c4842313ba2a9e18e83190d961b9c37286af04da086409888c5092622cc07f827d01d524161228904953f241c18c859d010218ba4d1c6bf0d2a0ea40c488431345285609888750432205e0b78871142a205c20f437d86fa0cf254dc25f1556097243ac13110e92a5e31180810b2129a636d83150dbd21d60778219083721d41f041b982ce0fac20d41b7805206dc0dc49a391261a124b5c31f157d254e04285908d7f1afc18f8a3a9127076c347409b812a254c04d47b3805625aa07bc331020e03da051c175087500f6009803d01462b2a36cc189152e215236bc3f902ee0ade1918395073a05b214ec29d056d1aee0168a90871b087c09a80ea849f0044086838d02ba28f204cc01111ad01663d98098807f2314480810d0842075402c88671496093c01f468b820a27a444980e087530ea436c83150dad0ea6534868b11ae006435d83170dad089e4e9825f05c60ea416b41b7844e06da0ddc295005a06ec1b944f1934613c2163c2c7104929b6024853694d70bcc55e4a5d85e62972524c31b0cfd089e14282269467047c3ec4a2b81a2025a384c0d114910a1e08f83de845b1c3431b83730e11029e15680a683e328ac47341c1838208840f8819a84470a1c165825e80b7005c02d41ed868e07b4111822c90cb09b445988650331017e00b805e91ff011c47f8393153e016a47fc26904c22a6c47f473983a206622aaca330e7107c6000800303e20c3c0db40cb852200940658a488483012c02682410aa90aa615782a904b909d6180830304e929861628a6a94ab09a4407830d15d209820d9c0bf1566269c0d94a3384ca070c0cc473994aa28c439c880f045228ca52ac1ad04ba29540e0839304c129561878aef0371082e1058a6d06e5292e1738a5487770eec1c040cf80de01c401280ce87270994407432f865e2a9c1c948d3914e2bb40008a4a807b007c01e41ad91a60a341428a99044206b405f819891a70a341428a990e720c3c53081c115de234a530c28d050a2a6405f880f14c11ce6518880f03d913be2778509023e1ce2277c12315b613ba0f7c1c90096203c186893103dd253e0a9894e95e30b8c1c04aef8002066a122c1c110960664000824511a52bb619281c502b5218e54c82691552218c0cd4aeb838a065a05cc3ef07a202e21b7c06d029e0dba54cc20315312ba617982f903d928ce535830c92f7066442482471465235618688d50522098216fc33304ba0b7c13041cd864a25ec0e681b895cf0cc44c4829305be0972455c813115528ee18b868e8d7f28ec35f4ae5868e2202571c6c315c30c5435f4adf84aa15e256ec0830c412b6e09281210a01270618b89c0946b0c6c51a480f8596203a56cc0830bc920c61a3818d1061236e04186bc916f1244041847c871f05c445b88db071d2b5e3cc80850bcd2b56041860895a702142e84721862e0c5418c872094a302145284ad1861a085417981ec8af3021417b80890af12b3e3bb83170f012b3618b870e839b) (ReplayFast.packedGroup 6 0x70c08784568387021422a851708aa070c230834b12ea22b426c811f010a168c2cf827f01a507d618e85448387070c56f41f3869628920f1ca750c4d070e230845507e6070c00186ba83870d2c0e181f503e608a44ca8a98838700b41a58a3105920b3c186828b038606d40f1819910ba1c22230c455122d116653a86a888af29d42ca41178462045a22ac25507d9112e45e854e813b087c4e1809d146d111e009885e88470c5c2a743ed80aa25f2173c3e507de2062148c31f05b9015602a804712720154148808b0696020c18f805b0bc90b7618c879885230154045831f0696067c4d88ad880cf0c7c18c865e80b7011c102892313161ff4033805a80ab29d402a41e5863e079202ac0550522022c54a808309990a4602a829101160b7454a834b115a020c3058ab701fe289c23e42dd952a0612152c3ef07ca04c43e8889901dd0a4602a808b152a0c7c56c405594ea01520f2c31d0f39061618c8780813f0b9c0f24055863e0d2c0458055013e061413c88ad030e12ec2358ab90ad9061618f808b00aa049421088c505ce020c0f28524824b020c28f409f8106147202ac08b00aa027c0978125030a0a4407f8a0701060f841f58235099d0a46232818785a22614057c93304d202ba0c2c0d90106021c23e8939128e24cc13280fd08dd049618f8083098e11dc06cc0ff050d034e10f887d1001027e02a808b063e027c1a58083010e034c45680d91272251c49982650afe03f6001829110c5036624f80ff0845034e0c6849d09fa03fc1e287570ef5032618c877880ab022c092808300aa108446282e703ca031e18c860880ab027c18f8083098e047c041812f031a0c641438111141a1d5c07e80d907d20fbc1f6816f0bd21f84406841707a2059c10f887703560194031835f02fa0a9406480c7015a034c0c3805505ba06120f2c2d1130a11a2092c08b063e027c074834b0106021c2e888ad029204ac2ec81e5024a176c10f813508a9049609284c483cb07542108013031a29040f2894710be1952211c501078a1e0a0cfc017040a248c4c5819f0335107618e83190f6d0f0618c8504813f022c04f4311862221ac00b82051246067c4c54311808e21ac402892310de264a16dc31f056d0b6618c8564856f0c643c7409f93020c9404f4241810617ca04fc09f02870c643d740af85a211a204fc981064a260405782d10696027c0018143147e0c841e08790828702bc190831d0f7502be168825f0696027c4d88a95019a20ac074835b02920c941208755025613fc2238457015e112a04dc013147d014601b83a9064e0c8c190832500a2026c15b8aab006e0c8c04d805107520c9c1908325056e0b640a180370646026c211414386420c9c1918325056e0c640a142d9864a0c8419180eb063a0c644b586e50dd206041878a1d02ca05bc08c83b10006012416c86df0a8a09fc16d42d987520dfc4088540856f1a0c34a868d0d121a4415b827f0fa610144098a1d02de04643ff8a6c838f04d4438409b838e026c01b896b102e299a0e3ca3b0d0e071c04dc05102d2026a15fc8b313ba261204dc05112d6026a0b4c11913222a740b640eb86321b2a04dc09b02da264204dca3b0d0e2a7408c4051806e0c941908323064e0ea404d805106220b6415b80eb0d4a1a8434d869d0e8e1a9a075c321064a0c8c07586b50dea1bbc36886e1057a086409881e10fda2bd420340eb86420c9415f841d01d61b74042816881d7086409880eb04fe15e4371441d8d621ab43a386b6857f0c8419286ab0da60afc36486cd077e04c44d6853d064a1aac19086cd026202243158a8909c2047c22c814b08c10c460288037064e2bbc01b832300a2108c1d4803706460c840288311083a1b5c43a86dd010a167a43ac3a9063203ac13f86da81d704c410c80ea8daf1ab426cc0850b29107601b8051064a1b241f9c0850b31014604d8037064a0c8419183270752107426c8051063a205c3784051875200dc193832306420c9404d841d09b2014440b89ee80a30ea401b832706460c84192809b083a13641d48321064a01441f986d7102e0c74376481784da036c4c288b303a20cd45788a5c8daf08640988ab304da0c743798579902e21d2028c6cd0d5601441368a3f118a005c2478ab909c1136634186850d2e1a543448a150d211076193832306222aac1918321064a2a9c18843f3957a0fca188c68511261a5215bc6970d2a1a3434487470d21026e1d4803706420c94191832701360adc18f86990d8a1b0435c86a90d7a0864098827f01d71f4c07583ff01ae226a15bc09b0373254c346409b875200dc04d82b7063e0c8419283270d321b0435c86a9037214ea15bc321064a0c9c34186850d121a4429b81b991561b5c20282bb11c21f4a04dc96b006e0c4404d87e5064a0c8419383a90d0e1a0c34286890d2213640fd877f1405026e1d4803706420c94193896b0d0e1a0c34286890d2212240988219037e06e44d54037806e026c08382b682d316940b4859882871bac37286db0e8e1b2a04dc03715b60adc2bc809b028600dc2bc83a9118e259452c8319083a1b6a4b2c6970d2a1a2429b89510d19231e56d80370af22bcc5338964828700dc0a082b6813700bc54880030286233c12b82f90282267c11f809b1172231a4cfc02f1006095c54888cf0492000c17c8143047d)) (q (ReplayFast.packedGroup 6 0x21c1454451810e18e2226c1d900a2021c0ec8a4500cd1126523864c888b0b8c4fd825e87ab0d4418943c18102147a1d8c64706c302042dc4257810e18d2109c02f0666084a122ca0f121e232211fc8a7119e09b41468245047d084e12b88cf051a259c109823f04922194401409f8ffe027c1b042f9839606d2048c3230121082618c89de83c30c9414688e2833f19cc0408608830b021404485888183021430040b9810a02de18c85e680fb0214044857e801f003c08c80b7033e01f4477805500a202e406081b7010602b2060c0b911de020c2ed8ab304da030205cc0830632180205bc19f00fa23bc02a81b307aa014400780870106160c2fb82f9151202dc2648ab908f102de21081f7002628fc0c487e5036604c405b83c1023e02e450f40b783660c742fc407d833e0f5402a805100fa020c0c487570bfe06142eb860b0106086415287f503c202dc3f580ff08f906160c487570842175c0fb860b030a1daa03ec19f07aa01540288083041206243ab807c841329dc02d407d8bae11f407f807c833f003c08c831f088a067c02a805101060ec410481b70ba1082618c88ef0f4506de10c82a508061fd4475419f801e082422281b7120e0154028831f033d111e04380830b01067e043819e836f0c9416388e9036d11161ea8290841301541048050886f020c2f043ed86320c7c3d1432986ee0ca21ecc1d515850f5602a838d8116014208cc04902310d5e18c858885ff15bc18a856a85f3174c2eb8a450afd0b76042852684830c6418e87ce847b0c6418e878683bb0c6404285d8801f01540078050815b0c643084045843a0772007c045001e020c120400f863e08f40568045001e063c3ab80830a520afc28f4241863a14aa11ec04500aa020c29140b18ad20c542b340ad801e015402280ad036607d2056c0830a41011600788ef001e08f402280830436019405680ff063e02c42ed81690bd102c646c838d07ca09f43fa8a0b04c102b6058823d008a020c10d8065015a11d2060c31d0bb9011600788ef00aa003c11e808303420304301821f008908f60078055047a09040d9808701060c7c2c041b3864a23040e2890504da099440183790365090611e80870106160a11ec055001e0904522820911de003c041816906ad082604182f8833f0c7433140bd84fa22ca058c00f05ba067c10480ad801e086c0d0818f00aa1d5c022c119008a06044c880cd047a05b405e80ad088a02c42284209932204640018055063e0ec451f816c833f0b74007805507aa23bc0cf82ff010603020cfc4211262004c4bc818f088e2354104804e818303040cf42ff8436019404182fe87ab0b7402a831f0762086c03283b5810617421d8c0830bc503062ea812f019a0684074823d0292180c060821f0fb609f4226825d016625b422d438b8ffe0d86419894485bb003c02a82dd02d223bc53b824101060d5e2e985f7043a0192120c08304810b7604182dd069a1f7c17c42dd80aa003c16e82f9148a25c410b806505ff021c2bf42f9863e178216ec31f0f162914167c0870cb909062f88a45033f021c2c241858fea0a92060c2290c05003e045800f01061492007c00f00aa022c0a1821b034206141a681190302002c0228757013e020c11e83b1018202b41ea860a815b02cc0568448830b086c0c28065825e0b9c1ec87f500ca02d40f04143810617fa007c0550116067c12081430106003c0c242c9863219ca007c18b0eae003c03ec60906ae182a007c0fb01fe11f40078971131e28f417c807d047d09e618c831d0ae90906022811883eb0c7c13c41ed86320c743e1419f8116067c0a1818914ee0c943ab88430632142425487c515721e020e1c3190acd067e18f808b05b903f618e87a4813f0aec1da405b8116090202ac05b152a027c02a853700aa03f4344805500b624e417f82d104c209f411488ef0d2103f602a805b12720bfc16880e906e62624311869502e21f5c0be89d8813f016c0e1819f01fa0154168826104be09f41328269013e07b404185b5045214620e1c19f01fa016c168805504c209f40e18549045223bc38f41c380b623bc02a81c303c7020c28c41c380b60b4402a819f04c209f407e8229062e1cfa0cfc2cf00aa020c2d640fd80b601543d680eb810616a2069c1d30f69016e02a81c307da1a3202ac0d3152a034c02a81c306960c7c35e8a750d5a03ac02d84e281d70d2c07588ad0db903ae55b80ff144e1242069c0d31362070c02a80d3063e0d2c0cf86bc81a70c7c02a81c301fa0d2c0f182d101a614ec4c281f481a70b441a580d309be098412f8939013e0a9c001836081a70b441a5811f01d6098412f893904fa0a9c00180d30592027c1b0caa910de2952164c18d04b71d5c36040eb85a20b240758555035a027c12d42c9859e1ae20f1c4e30a7e1af408f812f144a25d445686c90dc21b7451980d3043e0e2c455836081fb0c7c02a81c3059203f40f18a750102165207ec2d104c2097c49c8459051203f2167c32513010b2653a86ac81930c7c06441c388aa254c0e1834b08c2005c188883885172b2431c41c388aa070c4a94145863219aa08bc145004a045a0e1c455038609fe04284be8387070c2308a2704fe11541a5808508e203fc55b88ad0b3d09fe53a845509b1070e0e1808508aa12fa114c21f086e0b9a0e1c08508aa) (ReplayFast.packedGroup 6 0x32024c8f713910036006802914f601240d68134809302fc006802900920c9453c81e102f205c4280838b149102fe1d8804982f603a405f800d005201241928a7903c205c41ba417b817e00340148049064a29e40f0817902e2193c04089b682e309ac307414f877e04c43f5811501f60fa419e841706e20d7205fc1b30102021c2cb406d858605fc4344049817e0124028806d063e0c5c043864080db02fc024805108a20c64043865e809300340148049045620a416582fb00da053c4ff40bf82e202fc18f849108b215ea0b8c0bf02e203a40d7817a836716040418628835f003c38e871903b61c1a0bdc18313b105c60b8817b017e115c028417b8c9605c60068325005210ec422813b14bd01ae014813b00d6297a09ac1b31172003401481cd08a902fe0068029039a0c941158887121a0a340f74097862e126a032c3bf127901860648a4c801b006c032800d012e01840d68267012e01840d68134801b02fc0bd800c826b02042d0831b0b2d025e00d809681eb020c2c540bf8442018204bc061035a021c041820b08d1023e12b831b13a9019607a800c80c30184460800d003228fc05f813480c3003407a832500ca01840dd82b30cba05ec4dc4061801a03d4032808d056605ec030831b062e1f0a030c795062a1e5a006c00d00c205c4418809700aa023a0b8c171001a019419281af036905c6030800d001e05c44188097011d05c6030800f001a23040b841b58c7a02042d74061801a06b403281a100c223043b282df03e219a20d6c1c1035a2a0c1304061871200340308171826a22e405f4135847e0c0a04bc1ad0aaa080c0e0832f15620654111408f91720c0a030c1b3001b0034149802d88461522006c201052607240068171005a0334047864700c20b3c389408f84420802030c64705f21a52016c22106c100360b881c9052608040668831011e0034321801b864a06ea006c2011062033414981c902e2023c074818b026a0efc1458295005a0dcc167801b012e052400682ad089e07ac407845d036a0184129843c811f023c043869082e30a4c10081c900aa033434b80870c920a5401683730036025c12e845b055a07ac40781b5039609c2047c171011a03a409a83bf0ffe0e3c1f0827d0862098412e82bb074e05f408d89010292110c047844e83930a4c44e820105be0a1414681c901fa0c344078824879b021c3544293864a06ec2774221864a0a4c4c4825d058a0cbc55883530a49072611081c907990be6405817f15090b3e100802d0036214a100ca4500ca014410080870c7908060328051063e0b3a00dc00303760c3c4f282cb058a000414a8a2b055a203c100801b04420be2292c1c9101d148e15a833c8a3f1c6428ec3170e61145e0b681628a0b0c543a944f184c213c412e44ff862a1aba25fc5b7062a16ca0bdc17b096d12ee29583150a4d0fbe1f283ef13650abe1578561062a158a157c317137d099e319831b0c51084e2bf80830c4d082e18b8580813f26e404f406580ca12fc03282130416235c008826706e629fc5494267896e03a40bd420b84ce0c0c0ec820b06ea13fa105c295005a09744ce89a1055e082c0da438b8636020430f426780ca12fc19581bb00ca084c074826700ca0e2c19581bb097613fe04f8081049111a62c480830c5d0e2e19581bb06eb0c6c18b89b905fb020430941af835e00b414a885106ea252417e8a2c8493179c18a85ea845b0c5c4de409f8cc60c5432f406584260924007806509fe241c297406588d2084c12484ff0a0a13fc12480cd03b2084c028800f04aa068410e8065013e18dc116880b057605bc1c5409f869a28740c0816f013d141600789070c8513fe0ec81f088d311a4124c24911822b1c07e424989fe09221d8c3b1063e140633280810bd913fe0ec8a45117213bc27e8081051513f654785aa89df0c7c271c31906c7179c040865e8493092418180fc849303f405fc249017e28940e2800106c6243222cc08300a10dd60168295035e25240558a2a860711644698454839b0c1c1818285039907c60438050817f092442b81f106ea02fa0f8c24906ea07c207ec72109c603f438e44e386360c7c3a04449826624fa131c2631241084e10984bf04260c940dd80f5089212ec32544e189c215f4041862489c30204043859288930c9410981bb01ea0c5c22444d98102193207ac325020a247401780f50f2629f434583a302a20cf2133c32513d2183c135826714f2089452944bb864a12ea25fc8c1056512ee0e280191146279c4bc83a302b50ace53e829311ae0acc1cf8a28893f005446b449d83f626ba248c325010e00da23bc74b062e1d12238c3170aa511a619287f888cb099452a420b852a082a22cc1ad08b1028e19980a288c3005c47f414d821e13ba035c14d00d51116180844484930c9440141ff83fe25ea05fc265017d090e12482428623005c188445b831e0032123c34f105508ee123823a838307fc0e0400f81aa003a1cbc177072d078614281e088b32304192823f10060a3422c423f864a279c11f445988b200042ad88ce88b3071445088e688ab0e8c576423388aa19420f8c8a7104607c400082331496215a22bc0871541095e3be83150ef1084e10981d9148a014412b80871569115604085ce889b0c7c208c3190ea5084e0ec8a4515ce1044109844d00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x296433e866d05861fc413e831d00ce22cc33d41338542051404680cd01e2014408d8a5900ce04cc13e8201916608ba099ca0907fe020c204858f07fa161208dc31f023625fc32c828b0ef5046e18f897f0426295c0b9843513ee0a24187811b0eea2acc13d8259075d046e11180aa81e30c7c046814505420334078827d086a0acc099865281e30a84062831f011a0514150811b04021984078877a840308041818658840303c409a867b062a19da08dc08d028a0a8450483ff086204cc08d8a590ca5046e07882470236199433382bb06c104ce150831d063204cc1818656826703c409a8678818b0b44499834b128e061c1d7827b043902360a2808d054e27ac13e817502ce05f44e1817506620e541ce8240811b07c418f82a7028a0a84046827d0506021c36288b315d1023604680c5010e0c6437240c5843e04cc50483ff07ae0fac06282350dd20804375408d811a0872153c1f1054e0b061988175072a10fc1ce823c854f0a9c18c80870dd10a9e18f831903e2051415082a705820acc3bc42c185060ba4160888307fe100418e84310852261c0b7816702fa21ec15d8247130a1e1a174c0870dd50a9e53a81870799087600682d1126626c41a58947030e25341de82a706020c1456840b5816a08740998449124e0aec0be825f02ca0ecc1bf83b8828b0c7c0a2427b85d2266c1bf827a828b1104150800d028a296432d41458542003418181448517088c0b98435051627da220c2a1001a04de04380810b3103c61a781730056013409b894101e110fe026834f026e250410340c38266087c444817d124e030c4e142a185422a7c043831914b219ca079c17501e50a860448085063229642c44225805e0cb40e2822514b20a82112ca91038a0894418830712d2246a21ec1fd107510361ce89fd070106ae18e840c816704cc10f89c3035602cc41b4281843e04cc14088c8826b1eb409a4427831a0cb44964311861e0c42206c3190965101618c861287fb086c43c43f18b0e021c2cd43d9802e28fa1e4c06b0b690efe15d887a87630cb43fc41e783ce1ce440743a7865a21821d0c06b0e510e7e035873a871f01ac3a14141864e05021c5c0890b090e2603588ca86eb02142e94373810a02242c142038432080a1b7c5d701021952164c2c90102031a1adc0850112163a1aac21700dd0d0604185dc8667047c42c42d581061b2a160c6e50106184214cc32706a909ae291833e830b0c640c2422f863a0c6433c414f85aa012c117891480d70d6c0a7806b035f00340d785ac83e7276c38b41af81061a22035c22106b60d7442d822106b601ac02a81f3035e22720f9c35b06ba07cc03541af86b60d74035834b108105ee51c871a80d706e40d7806b04d605ec0ed82bd1186021428c821d0d7d09ae14c81d306ba09bc45a41af817e01ac1ae81af0e1609ac383831706821f7a0d7c089035e0a6604583fc835f0d7401481af05320a7431e822b00960dba0d7c35d035e0ccc1b986230c8e0b041f8437386ba022c137805086671bec137863480d702fc035835d116a0ccc0b9843f08a501ae1ae802f155a01ac39b870b0e6a014439783bf1486022409684530c7901ae0178333009610ec0b9806a86c305f443d435d82d2234439242fb8e1613b4091873084df09bc4c6899508a909ae0148a8682d323ec0a7c14f07fa09ac0a7c14f014205a417d4303933605cc066843513ee0a240b6809b01550bee181814f057e0bec25f41e38102078a17dc08305f50cbe136898512be274a181c2fb029e028404185af026a12fa17dc14f0142014434781350d250be604084be85bf06fc0d0c1fb0fc504d60d0834f026906861a782df03410b2e0e88a5c8343068413689851166298416582a305df0aac1dd42df84da26144598a6103fe0b2c144830c859f021428c42b3864e20ba156c323067d0a5645586bf080a0f22149c405135502d605a80b31029080e1df82c304050a360138aac850b021c51d41b780961fa20dac173086a059c13e81b681d706d434140a181d60284142428b851202aa142ca3b04d7020c27e4267843e256a075c0a10b56020c343402180422ab205fc1d90719028605f80a111f2014205fc0a1017e03ac0284223813609aa0dbc17d138502fe11180a100a2099c0db81b500a20afc05f826b82da266a133c051010616ba12bc9e702d9094e455823f880a103c47e40c3818609f421a4223814208864be8050841702042d8420382fe1032031c83500c5080610f8133084d074e04285ae82b7074c1d0815a83df0c5437f40ef826203ba0f5c1e10e1d078e478864083c30c5438840a18142053a0edc0850b7506e64be868c829f25f40dc41098646004c0ea83d902b60e7c56540a7810a16e2050c171029e06b41938109030e295c05380bf014106ee10f89f0814304ac2c8869705de1224311877f014211020a7c8fb0376061c0e481db03c206d41c480830b7614640bf83f100960aec130898513ca227c0a741e1843e27c404185ba83b7061c0b886830efe07363ec81cb82de060c0b341c98b52020c34241c7843e071a0ddc179155e02fc54b41b58106169a0d9c1e30a6d06be2dd80830d2d02a610f80a8835b2ab40ba89e70a2d05ee04285a882f316e4041869482e308142308804826b09b40ff8222817f021c041857a8037229437f400d8036) (ReplayFast.packedGroup 6 0x176c46b81a1043a17520aac0830989018e1318003850600340c782a10006018c36784b702d605bc0b2817d0eae1f743664063801a0c6c35c400385420a0c12d82a5031e1d5c10581bf0566018c46b8003043a0ea401081a103f6150c3c6821713d2042c0708155029601ba031c1bf0dda04c40d0806307522a542a242b384aa13a448184e68417125c481820a854b0a0c150831b04b7063c57086c31206096a150c283001a063c15082a5010617e40b587db0eae17da152c29505430a0c14082a1056606fc04182c1037e095406a82a50fb6240c2018821134a068413e89470c090b060c7875704aa186426888d713d2000c10e8603021600840fd80e10a521e340aa814b06a90ace0c78083090605ac3ed875709010a861408283031e020c2f5816b0fb61d5c2f4428186360a02141c28305421aa414589ba854f020c2e942a185060ed404189d6852f020c23a429586360a4e006843685070a0c149828b14690a4e141829305161b0a149cae105070a0c18d808304ae0a2e0b5828583060592141c2550502020c2f785eb098e05ac3ed883d0446178c03685e685030dec027427b8f0a1aca131c31b0769096604185f884af0c5c309404f81060922018c031009e116a038c13f13f201c2109c2130102021c2ca4255802a2a02021c0430fd10296008810d085a00e40aa80a483ab043421681d5118a0554552403b8022043421681d502aa00ea10fc3ef043e29ba057ca3f015d090618a8608846b17e418a85f4844b0c542ec415382a61fea111c34711d9088600c8a3e843b000c49c4211852e1da2105c8ef0929064e0fd89e104c6064a103c317099d00e607181550071080603c828083ff063c42a41f982fe0b0c40f41f387de100c3fa890a80c7087c03141f186361b3a0edc72b0f31074e0ab833c838704c44e741bb8f620c543d741b9862a1b920bdc23f10260f1c0bd8a06836f1efc18a87bc836b0c5436541b3862a15020d7c0ff078906b61b58350831b0fbc10c84030fea0fd201ec10d007905ee2178896809306440244145861e0e52099c2790895046e0c681b6820f0c2422240f98dfa02fe14c8006803706cc00d80f9017e0e7c3928831044103e605f88d1071220c41c640bf803602fc0dc40c3868e202205fc0bf0186147c07bc16901e70c8457240cd86420d2444040c383a605a4053c321031224b2051c21b00cf0af435f4063935601e4031401b803606ba016c26d130a07fc53083bb14d622ca00dc16900360d1c456802c803700b400d8a1b02d1006e003802d00361c2c38782e503c1006e00d80210e620b9c20183d1062a1ccc13688b301360f6413e849905f613b40d4888f037a246200dc6fb05ca006a016c00d005a07ca017c34911d900b60b4802d0642063c4168060805b00b40b4800d074100b6003800d03e6063c190802d125a147a016c89d0043086c14a40078042001c033802d014e028c2a580f302d100b600381ad0042019c006854b02d20ec40108067001a152c0b484270042019c006854b000e05a42a7832d14ae030c45e4021800e019c01080a701460d74003802101e6029a010c067001a02341968a57000e019c0108641005a109c31e402d84aa00bc17288f08043001c0d68007065a019c0108861084e0cb452b873101860842010c00700ce0ec40ec832d14ae030c17c400780ce00b403380cd02f6001c033800d03e5001e033800702d20cb452b8912800f019c0038169065a295c564400780ce001c01080810b720a0c3f781f90b6500860b484270a39001e03380070a92019c2114007819a019c00380210e36003438b402f8c7e003431d4021800e019c556802f13b5001e0ba80f700ce05a407c81070c7218dc556802102ce109c0038001090e05f431e81bf04360a4c1e783c7022a044c096811d040e03ec01a807700f2135c02e81f7123d041e033890900ce0a12066c255019a019c45a80f182e60cb4015843a814f019c053854d00ce0b3a053c0cd065a019c05380f114ae18fa078c0670415029e03380a701e2033403383a70236041c0e9895103b5046e21380cc820f019c46840f1844a0336033839f00ce0e22046c1690741019e03381f505420234556806713ce09e2046c08d00ce033418f8a590a610336033808d063e0f02046c107054203c41968a5700ce0334046410785420ec4078c0cd00ce0a8407881c3063209e407ac2bf0ae503c600682d8819b019c1508279064e284c0ad898504da079a046c0c304f1019e066806702ea02341968395073a03f2066c2a1035a019a062c30b055222fa059c31d06320bf2033c08d016603141968a5700cd031605982a1011a0cb452b8427076208bc061c00d0f6502d64fa8260816707c4213808d811a051415080b313da05d44f5816704fa05f405a89c3040102d615080b313d609f44cc8aad13da02340a282c100a202d412b80c3020e1962061c31f0cba0f0c33340b595ee084a059c2a1019a02340a280f1018a014405980b514b219b418e83190cf60c7c172865e816b06d418f800d02360c743d98681037619fa059c145018a014407882a1011a02cc52c80f48167030c18f831d016a02cc32e80bd0cdd031607882a1011a0514062813314b2080618c8676826703340da831f0c5a02cc13e82010237199c0dd866481e30a84066808d028a03c4028811b0266)) (q (ReplayFast.packedGroup 6 0xc401f809d80e601f6042822c80e70214124404386460e5a01fc031000600fc3ce83170f8d00fe18d8003062a1e62018c01911ae00fc021803100321aec03e403f808600c401f83748063006446b8031013a00fc00c86bb010a08d2018c09d006202141c54031815e02741ad801900060af40448073064a071450888e7010a16342c48515159609d417683b7025e0d4c4da80310486117a057c03f06e6027600c88d700850136001803c808700fc021800300321aec0dd404380060274031403f8032235c01f883f010a006446b803f0083000c1b4403f8032235c026803f008200640c4817b010a02bc02184ba815f02242c483150b19013600c88d7007e000c0db8003009a018e120860c809b01340018063013b02040018a7080c72a2417f404f862a12a201fc01911ae00fc41f8085000600fc1b4403d807a0752026c01902f500fe001803f0752022c0a1403f809a00fc027808b157d013e18a808b07b5013601d804d062a022c274404d81161392020c0c1062a0214302403f94d200fc3e683150f9100fe0368ad48077142c18a85088063213c169401f84ea219c42440118746227c15840038022000c00c88d7001a007c12c86ce803f004400681b500220034001801911ae020c11a40118006006446b801f008200440018019003e00ec1d488d704aa00c427486e703fa043450d86ec807701341254031849600ec13282690752286c0dc8219021a07dc0fe819b0dd616740de81a707fe02042348419155e00fc21081d1038e0c3406581b2803f0044001801911ae007c05783a9009e22bc018404f809e004427f80030032007c0578011075207cc01085430dca167c0408631155e00941ac86ee809f000c457801e807f0c5437440318032018a00fc0110006006446b8255003e029c01886b30b4213a402786ec806300440188a62803f0044001801911ae095407483a9003e00fc031c6b3031a1bb200fc0190496099446b801e8063004412a8031007e00ec0dc84ff009f000c00c8011039a020408e812308d224ac2168493023603ec1e28540807f0044001801904aa0ea401d81b9031a04340fe86ae8063000c00c824b04ca235c12a80e9003f007c1d181531589007e053801f0032003455780310642029c085813f06ee04f4031836a80770c5427240118006006446b803b0082000c01d80110032235c057804f115e020c2ee818d0c310046001803b0106089400c80af007e0c54008403f810622bc00c818d0042184429480870b162abc01283590c3500ee0018019049600ec01f804d809a091c4178365072500fe001801911ae027456e809d0006006446b803b0106177401f80a70c310276001803b04aa027404185df09aa185c09181cd014e187204ec003062a00ec04185d9007e029c308403f932e0fa43ea81cb01dd00ee001801911ae095401d803f15ba013c04e80831436186201fc0030076006412a80b5007e020c26a861703fa043450d861c821b1f8c46f81bd04fa066c17a8260816b0c540418011062a027450d8610813b0b0c10c87f3144609f420382610fc20bd446e404f8106181201fc0830c0d00ee12a80030032235c0278add01061774269861300da181200fc03b003e00fa031c019049609a44aa89a6809f000c00c824b04ca235c18a8011010617640c68611158a054c04383a3155e1622008c0830c01000e008800d009e1ae4001831b0d9e00e6093810b01c1004600180630006224404e804f000600e41d4894f002228d201cc0b5031e000c50c809d04aa013c086803907ca100c1b687f502aa06fc4d589a5043209f40c984e682ab1254231821912490436376849705be13a205ac31b013b013c3638003031e28643608ae10d8605ac01c816507ca0f840be84030fea10c448583a9048e274415d887b0d89013e0018063009e000c14a829304aa00340c78a19010613242fc816b02ca05f404e85f1129e004204ec00d0bfa17dc161849d081610cc043887b0b0608442fd404f8006013c031c99102d60102027c0031122000c1408083009e018c04e894f0022095a04ec18f1432027401c83e50fea272c0fd89af0ed6187204ec61909060b7c302406384aa081a027c18f143217ac2f785e902d600e40b283e507c205f43fa84311446111c2f18211048e0efc2f64039896e05bc07680fb0023049c070400380060264008827b0022000c04c804f068100460018099001a027400881f10d71004604e8003013200440c780b500721d5c376806303e60ea201cc0030132027405a85a10022063c3798039075212e42a288ab083e020431980c3155e1bb40e386f08073000c04c8255013a02d427486c303b200840fd84f10a8a09f400e88df0dda0264008810d014a00e43fd8aaf057102d6001809d06360264571409d80060264006809d04b20a5404ec0030132013c04e8083016a018c30240b5813200440c7875703e6186204ec0990022063c041862102fe02d430284b90a561f5c043816f0b1a007c04e80c30c3102d604c8255016a020c310815503f62a8c0fc41558106134a05ac0830bd5018e168834b128e02d408383ae809f0c6c0018099009d000e12a800d031e0a0c001806309ba1aac354848d037e0c6c35988d7043a0ea40d087570d61018e001800d054e000c1418255031e018c3ab83b5052e06fc0aa80830bba) (ReplayFast.packedGroup 6 0xfe01f8041863217d201fc319010a1eba01ec00100360c6401f85f4806f000418e801a8027007c01b80010036004c0208319007a003c021808b010a1692021c12f001e1f04287821b023e0364212838709610106000801b001e15c4042852c8027000400d803b0632004c01ec017115608fc06087bc80270c6401f801301461802009c4cd0bfe0364129801308f900ee000801b0632149c000801b063202142b540378002006c01b803b07b200840f6403b87b2000409940378002006c01b80210632141c0f680d90136129a01bc001003609e418c85670a4e020c07a8321006d00960408534803f007c012803b01720a4201dc001004a007c38d80011161009600f803d0082015401d8a2700b2021401280ad156e03fc18c847e804b003c012804280b3021418c84ce8077031c513805900b6003c16480250075016e55b80ff116d016618c850880ab013418c803f0c1100f60c4801f007a00c2026c001071900960128068808702241ab40419512061416440338c162adc266403180020144000897c803f007c0188041006625ac04180b68067063c08780010066030c00084590b5501064c2826d0082003c021802d061e056c0f34043801e22cc4c282f304fa09b41ec809b021e0004021812b05ae036c17181bd06720c641c0839b066e060c0b3813f02be05bc1b5807707ba085c251887f0969010e459898505e609b40c782d701b60b8c1c0833507a9010600083d911662614179827d04da063c087803d011a22bc02882d701b60b8c1c0839b066e060c0b3813f02de0dac10b80410e5a13ac391806d0e4d010643f8178803f007c020818f007a000402a8a270a2e05bc0b88a67008606aa020c00100a2010418e83190106184a021c0ff01da0c741f0808307d6134c19986208083000425f803f8002116201ec00101860232018c031001e063c0008827011900ce0508716806300cc557803080670cbc5578033016608ba019c00103c612fa018c4e30002244a00fc00101f90076023820502b20172002c3170abd000e0c7802508550006018800114ea000c5288005112a00fc001c005003a000c25b816f0216038408e8085011601d2001c00502d6007400184b702ca05bc0be87dd00b50076018801d000900564e081da800b00140268085000b000c534808300c500060188001030221b40188001069a06043224001800600040028a51159d001644a800500022942002c0410003000c0028001006600c44f48085011616741d487e70b4500060028003000200f404e4001800a000400c809c800300040188005000601cc085800b01ca038c18783250252027400f80cb016a19140b0805880030c8c0188005000601f40008019002a23cc13b820f01762b7c1fc8177145e0a7402180df01ba05140be83ab075a09f4155829b111a0bc404a830d01a20de403d82ad02be06f4096811507d21f8403c407d800a01cc0bb8a2f053a042c071811d02ae0ab40de817d02260fa43f08323073209f403cc1a901160fca039cadf000b00c4002801d096e05bc08580e1023a000c454813100b7182c01dc0830db900ce0b5838507060c8c03c83131286039c139401d864203ba002c031000a000c00e80010daa06dc0418032803b001400181b70012000c005832500e606ec04186091176182a005c10b01c6055c13540098642042c3fd8377056a0cfa002c005006210b402d8003023a093c01d8009145e05f4089800b07d10026216811d049e029400e81c302220fa417b800880b7052c19440058006024401d80030062005400280190176083c13b832311e6000403e83f902ee28bc14e804301be03740a2817d07560eb413e82ab053622341788095061a03441bc807b067e057c0de812d022a0fa43f080090352016a048c003021600ec01880050006038c0488a2f00f9024608e800302fa044c1f4807d053a002e004808300b6024430540098dba0244364400586461d5c1a2800b000a002403c864502c20fdc1ca810b06ee0aac19f81b106cd03be1a288f480fb0fc417b839080f3001446640738db61b2445d86dc8077050c1d44031807600e4018403b8076000c03e89c0807701e401d8072819709c4055820d109102d64b7829f109502be093895680f3000c0ed803b8062049c5624031806201e401d808513ad00ee018803b112a2b4c03cc03b112a00c401fc003159d00ee018883f010a0104018c03f00f200ec0b58031096e05940b7817d01e602bc25b816b02ca05f40b783170fba1842057c7dd0bd101e644a803a80eb1f642cf4069868e25dc4b1807505c201a40a7403b807600fc026c08b14c900fe042803b807605ac0188003007e12dc0b2816f02fa1f74079860a807f000c01f804c809f020c36d404d807605ac0188003009a179420989f3023a03ec40e80a70c15013601d800311ae006446d403b8076000c4e0403b806200ec001804d11b61792026c047002a201410287b5125e211a01dc03b0006013401e85e4809b000c01d804d11b500ee01d800303b6000c00c8a1111ce2bb44ac8a008077000c031803b000606ea01dc003009e02bc0408031000600ec03c879d0f8e19d4091811b014e15bc10087ca80f3000c018808100760c545388799023615ac0978079014e087c3e240af8032076a027c04f095900c61458030807f020c18b86da8063))) (q (q (ReplayFast.packedGroup 6 0x6a41ff84090862015c0118139110a033c049807702ce0f740be85c910f6173202bc3fd00d2132c0d7860280ab00141d2826d04be011406d402d8db20e74039401f84da097c00f826d04be097417983d9000a0e94006840d05460c1c062401f800a0e940168045061e056a002c005002f088405f4005800a007c13685cf002e261412e83d904420aec14484fb0e0a011403486a707a61dca022c26d03ce00b200bc01f0466001600f806b04da003402a8005002e06f40ce819700a2001c15d83d900d20b9402b4017802e07dc022401780aa0014035826d001a23944598985082a005c13e82bb00a2001c0348057043621ca022c055000a016448f800d00aa011402d88ef0eb9016602a806b00b1011602a806b00b20154002806b04da003402284070fc2261412e83d904420aec13e8051000e068c02b406b84da24ca02cc9e700b201a202ac3d904da261412e82c70596015202bc75b09ee17041e986f880ab28fc00c8a9d152a09b40cc82c700ae279c4c2884d00de04ec09681f705760144052811900d201ac0ef840f078e044402a40a5801a02340a380ea803f0034000801f001e23bc046401f801a007c000872d06321ee200fc0a50026000400f8a1b0e29029600983190f12000409a80510106185a023c0470d39028e18a8766813b01d4048c31b0a0901fe18a807480fb24dc003407b863a01d203cca230fee216203ac6a30106172a035c4f3024213e2034c06b00d201d43a7406980d21d82035c06b0ebd01d618b876080d702142e1406986321bec00c8315147e1d8a02fc3170eb500de0b486f8804b222c3a8400b864e002c135815112b9008e002802500ce008c000801b006e017c03489d1081a09b403c4037804a00dc033c067000d0096035807500be009401bc037004501d60358099013601d203cc051063e0492035c18f00d6008c000801b063e0c7418c805f00d2286400685730aca158409a82bf0acd01d60fa801a80e709b4459898503a20e040838a5c80d70034003806b064e0414036c26b002224ec154825103ae055c495406b800e0404034c0630046004c000855d0035018e345800680bf14ac04185448047155c23885571576006c1108022800b00140068521010614f202dc221000d00960818006800b018c02d800700be00640028025147e15da012c063000a0c542b9400580b6001c002805f003201a418a806b00da239425d8a8d004901b60de81f70fc501ae0038019138e055c494406980b6001c02f80190a4e001c54680810a65017e02d80070d160aba002c05f00b6001c2b3806904420012034c05f0161019e0ba894a80c70ec402d405f939a016e02d805d8a36020c29c405b8002003c00d40599516001a02ac0830b79011e04580830b89010e0a08006807f01ac380403d863e006a01dc219140900ce407828e8053151c3b74023862a156200ec00100c1004e00e831f003a004c01180290066005c044808506321aec2c4402980460074009802914ee00ce18c800d15ad00a6014891101fe00cc01d8ab70aa100ee04584de806720c40264029806600ec07f8029007a2adc14380850a5100f6045827e805300cc014403b8066003c0148325038a0224042846f08ce1214137867108f6085c0334029801e062c0878029064a233c11583d480670c6401980ff046e00ec14382dc80770c640068001097a00f41ef4033810a11fa011c013003a008c0068291003a0c6401d80128047008c007800d006600fc08f8a770f421e6c0f28131100225c40e783e9042e105c1af887106e2260c3cf403380460034019879b09422ae4281403386320034087800101d2010c0a481c30066070403f8509095204ac21c856a8067003418e800f006603fc06b84b1095612b4252846b044e09142574033801a000422c8032808700a418c831d001a010c07d80ff01ae25cc2558801119e0dc41f482170675010e014800f00862adc098800d0a1e142c46782270e7a085c20d850c808700343e24023801a008c18c82910077003400b86bb033d008e195800d00760c640118798807f003453b8502807700ec0068319007e03fc02182870ad5010e0068508807f0034254403b801a08dc148401d807600740008388803f00041c7401d807600740008317003d0076009803b00020074458403b8002004c006839f00260034000803b0e36003451c403b8026007600082370035004e009831f003a004c00089da804304dc2c180830c550076009831f000203dc009831f003a004a00fc0850b65007618b800108b216ca009c01f003a004c00082b70035004e00f8013003a000400d804306322b5c00783190f5222ac20f80f307da0d8c0e38aaf0f4d00760098001003e006c010803b007e000400d80a70632015408e80d7007a206c00b8311040a011c069880500be01740be801d05d605741be816480ab225c1ef83e901fe1f8402a847f0c22182408480a90c29015604180850db500f62608085029900ee000801b007605c452d831907be10742fa80ff0136020c247403b8002006c007810f06320c7405381710076047c0e58a0c8077144428980bd0451008601d803d0002006c05381710ae612f455b80ff04f2026c2364013803e004c01080010412006a010c0010036010c15b831900422b5a021c001158100f600083190035004e00f80130079) (ReplayFast.packedGroup 6 0x6c0008037001a000c00d80010122000c00d8005001e00444f6800880230034001801b000200b4002802300e9000e00e80110006000400f802f062e1c1c00281e0803f000c0178001003a004c387401d805e004400e8005047900760178011003a000a008c0130007000c003c005001a001c2e3808300a5001e006807e8007003c006800700d2258c0018977058a08541268231068e201c0074007801a003c0ec80070139000e00f800f000e00440018a8901f9004600f800f000e00340088021000201d40168023862a003426c4021803e003c003800d004201d418e81ee8043007c0078007005e004c0134011803e003c00380fd003e0044007401f8446003a008c00700b1003e0088041001e0084029400f807e007c0078045004300fc00f800f00fe00fc00f800f0045007e00f802f06a207fc0088163004200140b58051004600860148021013900a600f801102c600fc017803300d2015403a83150e961dbc3b8820300a500860178001009d007e017801f0002004c010800500c1008601f801f000205a4009802f0479007e00f876f00fe007c0028028803f008400f80550022059c01f817d0076099c4e1827d0046288402b807480770174025803f005e063c011807501220c5418e85c70142006404087e90c99008e0088163007e00140b58046804300bc3a5802100bd007e008816702fa00fc54a8947004609f44e1818700bd0046006803b002200fc00f8047889a05a201dc02f0022013c00fc03f002205a40178005003e004c11e401f807e00440b48005001a01ea008c00d007e00bc000803b000a019400c824b00ea233400f810b0022038c08e81d302ae0c3c1a18a7303a2065402a8465062a01a43a5876f00f21a7a01dc00d00c6011c000803f00d2127c0b580990052017c0b2821902fa00ec3a9843d09e900ee014803f009200ec04b4063805e016446b816b043a0a1202fc02f08ed0166006804780020272006c067001901061938040807f00fc033803f001b02fc193800d02060414345806c8083252c03e403f801a010401f8001008d00fe002800d007d01060208001001a011e023808c808300340204053805e1abc009869e80670014019403780ea03cc0034027847a07aa003c00702d60594017818f0eae060a003c00701e200dc0298005005e009a029c00500a300bc027c01300c100de01b802f063e2b3201bc007002603c44e240278822013a003c00700a2000401b8027000a1a6418b869e806f01440038037004f009c0a3870280a3001c000806309c100de003800100b1001e0288037000e014c0098059810e020c2be4053805e084a01bc005005e0a6401b804f00c2004c208404f8dee004c3834037853200140178061063e0c5c00986fe805f013c0178036809f00d4000804f03b21162027c02f0086013c01a8001031e014c50c816880a7082400281ec809f00d4000804f069e23b4021404f801a1c8c18e831f0f5600143c54047801a107400282da8087216c021803500720004046831905a9010e0218035000205a401c808312d5010e0218039006a00040b4808314cd010e0218035000205a401c80050632013a021c085007300d400083c900720c64045859c807300dc01a8001018e0f2201bc03500020f2418f8037006a000405b83c8806f00140298035806e040401a4037808600d601a8036802f021400b4037808e003401b8039000a010201fc05f0e9900e600680370e9a003402f8037805e00fc03a8005007201a401b806b00b21a6404c849f09160b7c26d4059800a016401c8069043205ac04c899100aa288c20380830fc226ac239406b8d42020c2e44037801a00dc01c8051007e01d40028083149d00fe0488315005a020c34f40398072040405f4039807200fc02dc3190d3e011604185c68073011418d8038808b02bc022403f8036045c01f4059810616fa02ac05b00b201543ac400b820a002a033c28d00cd019600283b880b7016c3b64055800a015403a405b810a173a02cc3170ee5015e18a877080ab0c543b9400f8002003c0b440538002014c18e84be80a7000420285b6808b1d4c18c80910dee00e601c8074808301d418a875a806b022c5754033800205b2016c5c70043001403f401f803225e44ba8323049609a408580e302ae052c093813d061a00cc14782cd03d206b200bc3150b8d0016136825d000a0e9400b830705dd005e136825f000a0e9402280170442116200bc02104da097c04d825d000a0e940068479002e11cc00f8013051211d40228a1b08f62acc2404021804205bc110802d064e01f2016c16f02ce05f4136825f04ba0bcc13e8221013600141d28a9d13ce00340168041003e0a2402280ab00aa02540de81d114fe060c52e80510272286c4d4808d019e06a403b83fb07fe0f2c218803501fe173403480650b910106110800d008216b2010c26d04ba09f41108005001a014c2d680210b8200b400980ff01da17ec2e983e3143610a44c385f6804329640104053803e00141d2826d04be097449a828914b2011402a826d04ba097c0e8822100a20624039833506260cdc0de8005074a0bcc15d827d07b22a744f380571436060c0b3809300b2008c11d836b025a0f9c26185bd00d2014c2e3405980e2085c0d283ff081221e403480130ba9015e028827d074a0034046823906a2)) (q (ReplayFast.packedGroup 3 0x3c01a80010522006a002c00f000e062450c8035000200e40028458800f001c002800e800f000c0078035002200040038019801e013401a4011801e004418f8003006200d2008c0350002001401e400f8022003c0e440118022064400c868b011d006600089e30006003c38680010e9200241b740118006003c528870d0eee000400c8749151a0dba005c0bf020a27cc03388950015003e001831903ba1e02004c02b001100360668042801305cc4b0400785221c6a002c1170085000e0018319000600bc004800d000a03240098006801b001c01780130f0d002618e8002800f003400180070899000e007800d0006) (q (ReplayFast.packedGroup 2 0x2c44a8075002e000c000800b112a028c03a4009800e0034007868b0012027a007c0030d16022400a400d801a001c00180010049003600383170002171c0018001010a1d9a003c005000603e405f88c2800b004c0078035000200140c4800d1432116401c4005800a00640078043019a003a002c003000a) (ReplayFast.packedGroup 0 0x2800300b60002001c0bf01aa000600480070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17247 : (runProg 6 (evenMask 217) (s17247,get4 s17247 0) p17247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h88 h89 h116 h118 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u24 := (R u88 Z1201 88)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17247 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1954,Z3647,(R (R Z7267 u74 74) u118 118)⟩,⟨(R u9 (R u1 Z408 1) 9),Z2205,(R Z6760 u74 74),Z7396⟩,⟨(R u88 Z1016 88),(R u112 Z2472 112),Z6975,Z7497⟩,⟨(R u89 Z1510 89),(R (R Z2993 u114 114) u121 121),(R Z7178 u74 74),(R Z7668 u118 118)⟩⟩,⟨⟨(R u65 Z117 65),Z2004,Z3829,(R Z7291 u74 74)⟩,⟨Z567,Z2238,Z6841,(R Z7419 u77 77)⟩,⟨Z1102,(R u116 (R u113 Z2602 113) 116),(R Z7044 u74 74),Z7528⟩,⟨Z1765,(R u116 Z3092 116),(R (R Z7199 u74 74) u77 77),Z7753⟩⟩,⟨⟨Z193,Z2029,(R Z4965 u127 127),(R Z7315 u118 118)⟩,⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z2314,(R Z6903 u74 74),(R Z7449 u77 77)⟩,⟨Z1186,(R u116 (R Z2678 u114 114) 116),(R (R Z7077 u77 77) u118 118),(R Z7558 u118 118)⟩,⟨Z1845,(R u48 (R u32 Z3284 32) 48),(R Z7218 u74 74),Z7802⟩⟩,⟨⟨Z309,(R (R Z2135 u73 73) u121 121),(R Z5580 u127 127),Z7358⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2376 112),(R Z6937 u77 77),(R Z7472 u77 77)⟩,⟨(R u89 Z1281 89),(R (R Z2813 u51 51) u53 53),(R Z7132 u118 118),(R Z7607 u118 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3501,(R Z7248 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1963,Z3665,(R (R Z7273 u74 74) u118 118)⟩,⟨(R u9 (R u1 Z421 1) 9),Z2219,(R Z6779 u77 77),(R Z7402 u77 77)⟩,⟨(R u116 Z1025 116),(R u112 Z2478 112),(R Z7017 u118 118),Z7503⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2999,(R (R Z7183 u74 74) u118 118),(R Z7681 u118 118)⟩⟩,⟨⟨(R u65 Z127 65),Z2014,Z3855,(R Z7297 u77 77)⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),(R u112 Z2273 112),(R Z6864 u118 118),(R Z7424 u77 77)⟩,⟨(R u88 Z1133 88),(R u113 Z2612 113),(R Z7049 u74 74),Z7535⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3139,(R Z7203 u74 74),(R Z7762 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),(R u112 Z2064 112),Z5140,Z7319⟩,⟨Z739,Z2329,(R Z6908 u74 74),(R Z7454 u77 77)⟩,⟨(R Z1200 u95 95),(R u113 Z2720 113),Z7085,Z7571⟩,⟨(R u116 Z1850 116),Z3335,(R Z7223 u74 74),(R Z7826 u118 118)⟩⟩,⟨⟨Z346,Z2167,Z6738,Z7362⟩,⟨Z936,(R u112 Z2386 112),(R Z6943 u77 77),(R (R Z7481 u77 77) u118 118)⟩,⟨Z1307,(R Z2835 u127 127),Z7149,Z7614⟩,⟨Z1911,Z3519,(R Z7253 u74 74),Z1911⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1974 u118 118),Z3704,(R (R Z7283 u74 74) u118 118)⟩,⟨Z548,Z2228,(R Z6786 u77 77),(R Z7407 u77 77)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u113 Z2513 113),(R Z7027 u118 118),Z7509⟩,⟨Z1712,Z3035,(R (R Z7188 u74 74) u77 77),Z7737⟩⟩,⟨⟨Z139,Z2019,Z3869,(R Z7303 u77 77)⟩,⟨(R u9 Z624 9),(R u112 Z2280 112),Z6868,(R Z7430 u77 77)⟩,⟨Z1161,(R u113 Z2616 113),Z7058,(R Z7541 u118 118)⟩,⟨Z1798,(R (R Z3153 u121 121) u127 127),(R Z7208 u74 74),Z7779⟩⟩,⟨⟨Z263,(R u112 Z2073 112),Z5260,Z7331⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z2338,(R Z6913 u74 74),(R Z7459 u77 77)⟩,⟨(R u96 (R u88 Z1236 88) 96),(R Z2731 u118 118),Z7092,Z7590⟩,⟨(R u116 Z1856 116),Z3378,(R Z7228 u74 74),(R u116 Z1856 116)⟩⟩,⟨⟨Z350,Z2179,(R (R Z6749 u74 74) u77 77),Z7375⟩,⟨(R Z983 u81 81),Z2399,Z6956,(R Z7486 u77 77)⟩,⟨Z1380,Z2840,Z7157,(R Z7625 u118 118)⟩,⟨Z1920,Z3525,(R Z7257 u74 74),Z1920⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1989,Z3821,(R Z7287 u74 74)⟩,⟨(R Z561 u73 73),Z2232,Z6798,(R Z7413 u77 77)⟩,⟨(R Z1093 u81 81),(R u50 (R u49 Z2529 49) 50),(R Z7039 u74 74),Z7523⟩,⟨(R Z1759 u114 114),(R (R Z3051 u121 121) u127 127),(R (R Z7193 u74 74) u77 77),(R Z7749 u118 118)⟩⟩,⟨⟨Z188,Z2024,Z4799,Z7310⟩,⟨Z676,(R u112 Z2287 112),Z6891,(R Z7444 u77 77)⟩,⟨(R u88 Z1177 88),(R u116 Z2674 116),(R Z7069 u77 77),(R Z7547 u118 118)⟩,⟨Z1815,(R (R (R Z3206 u94 94) u118 118) u128 128),(R Z7213 u74 74),(R Z7790 u118 118)⟩⟩,⟨⟨Z289,Z2110,(R Z5502 u127 127),Z7339⟩,⟨(R u50 Z898 50),(R Z2346 u77 77),(R Z6932 u77 77),(R Z7465 u77 77)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R u50 Z2753 50),Z7104,Z7596⟩,⟨Z1871,Z3388,(R (R Z7233 u74 74) u118 118),Z1871⟩⟩,⟨⟨Z354,(R Z2187 u74 74),(R Z6755 u74 74),(R Z7389 u118 118)⟩,⟨(R Z988 u81 81),(R u112 Z2432 112),(R Z6966 u118 118),Z7492⟩,⟨Z1406,(R u116 (R u88 Z2885 88) 116),(R (R Z7173 u74 74) u77 77),(R Z7647 u118 118)⟩,⟨Z1930,Z3639,(R Z7262 u74 74),Z1930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1955,Z3649,(R Z7268 u74 74)⟩,⟨(R u9 (R u1 Z411 1) 9),Z2209,(R Z6761 u74 74),(R Z7398 u77 77)⟩,⟨Z1018,(R u112 Z2473 112),Z6994,Z7498⟩,⟨(R (R (R Z1516 u77 77) u94 94) u95 95),(R (R Z2994 u114 114) u121 121),(R Z7179 u74 74),Z7669⟩⟩,⟨⟨(R u65 Z118 65),Z2006,Z3830,(R Z7293 u77 77)⟩,⟨Z600,Z2240,(R Z6851 u118 118),(R Z7420 u77 77)⟩,⟨Z1105,(R u116 (R u113 Z2603 113) 116),(R Z7045 u74 74),Z7531⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z3101 u92 92) u128 128),(R (R Z7200 u74 74) u77 77),(R Z7759 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R u48 Z2050 48),(R Z4978 u127 127),Z7316⟩,⟨Z724,Z2315,(R Z6904 u74 74),(R Z7450 u77 77)⟩,⟨Z1187,(R u116 (R Z2680 u114 114) 116),(R Z7078 u77 77),Z7563⟩,⟨Z1846,Z3320,(R Z7219 u74 74),(R Z7809 u118 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z2136,(R Z6716 u77 77),Z7359⟩,⟨(R (R Z932 u81 81) u114 114),(R u112 Z2377 112),(R Z6939 u77 77),(R Z7473 u77 77)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2816,Z7134,Z7609⟩,⟨Z1899,Z3503,(R Z7249 u74 74),Z1899⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1971 u118 118),Z3666,(R Z7274 u74 74)⟩,⟨(R u9 (R u1 Z424 1) 9),Z2224,(R Z6780 u77 77),(R Z7403 u77 77)⟩,⟨(R u116 (R u88 Z1028 88) 116),(R u112 Z2481 112),Z7019,Z7504⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3018,(R Z7184 u74 74),Z7733⟩⟩,⟨⟨(R u65 Z128 65),Z2016,Z3856,(R Z7298 u77 77)⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),(R u112 Z2274 112),Z6865,(R Z7425 u77 77)⟩,⟨(R (R Z1146 u94 94) u118 118),(R u113 Z2613 113),(R Z7050 u74 74),Z7536⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3140,(R Z7205 u74 74),Z7773⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2067 112),Z5208,Z7322⟩,⟨Z768,Z2332,(R Z6909 u74 74),(R (R Z7456 u77 77) u118 118)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R u113 Z2724 113),Z7086,(R Z7573 u118 118)⟩,⟨Z1851,Z3351,(R Z7224 u74 74),Z7827⟩⟩,⟨⟨Z347,Z2168,Z6741,(R Z7365 u118 118)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2387 112),Z6950,(R (R Z7482 u77 77) u118 118)⟩,⟨(R u89 Z1342 89),(R Z2837 u127 127),(R Z7153 u118 118),Z7615⟩,⟨Z1912,Z3521,(R Z7254 u74 74),Z1912⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1975 u118 118),Z3756,(R (R Z7284 u74 74) u118 118)⟩,⟨Z557,Z2229,(R (R Z6788 u77 77) u118 118),(R Z7408 u77 77)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z7028 u118 118),Z7510⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z3046 u121 121) u127 127),(R (R Z7189 u74 74) u77 77),Z7738⟩⟩,⟨⟨Z158,Z2020,Z3870,(R Z7304 u77 77)⟩,⟨(R u9 Z630 9),(R u112 Z2281 112),(R Z6875 u118 118),(R Z7431 u77 77)⟩,⟨Z1164,(R u113 Z2617 113),(R Z7063 u118 118),Z7543⟩,⟨Z1812,(R (R Z3154 u121 121) u127 127),(R (R Z7210 u74 74) u118 118),Z7781⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u112 Z2074 112),Z5318,Z7333⟩,⟨(R u48 (R u32 Z797 32) 48),Z2342,(R Z6914 u74 74),(R Z7460 u77 77)⟩,⟨(R u96 (R u88 Z1238 88) 96),(R u50 Z2746 50),Z7097,(R Z7592 u118 118)⟩,⟨(R u116 Z1858 116),Z3380,(R Z7229 u74 74),(R u116 Z1858 116)⟩⟩,⟨⟨Z351,(R Z2184 u74 74),(R Z6751 u74 74),(R Z7378 u118 118)⟩,⟨(R Z984 u81 81),(R u112 Z2428 112),Z6959,(R Z7487 u77 77)⟩,⟨(R u89 Z1400 89),(R (R Z2866 u24 24) u52 52),(R Z7163 u118 118),(R Z7626 u118 118)⟩,⟨Z1922,Z3602,(R Z7258 u74 74),Z1922⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1990,Z3823,(R Z7288 u74 74)⟩,⟨(R Z562 u73 73),Z2234,(R Z6813 u118 118),(R Z7414 u77 77)⟩,⟨(R Z1094 u81 81),(R u50 (R u49 Z2530 49) 50),(R Z7040 u74 74),Z7524⟩,⟨(R Z1761 u114 114),Z3052,(R (R Z7195 u74 74) u77 77),Z7750⟩⟩,⟨⟨Z190,Z2025,Z4804,Z7311⟩,⟨(R (R (R (R Z718 u74 74) u77 77) u80 80) u94 94),Z2295,Z6894,(R Z7445 u77 77)⟩,⟨(R u88 Z1180 88),(R u116 (R Z2675 u114 114) 116),(R Z7072 u77 77),Z7548⟩,⟨Z1817,(R (R (R Z3208 u94 94) u118 118) u128 128),(R Z7214 u74 74),Z7791⟩⟩,⟨⟨Z295,(R Z2130 u121 121),Z5534,Z7353⟩,⟨(R (R Z904 u2 2) u17 17),(R Z2347 u77 77),(R Z6933 u77 77),(R (R Z7469 u77 77) u118 118)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z2787,Z7109,(R Z7600 u118 118)⟩,⟨Z1873,Z3489,(R Z7234 u74 74),Z1873⟩⟩,⟨⟨(R u88 Z389 88),(R Z2188 u74 74),(R Z6756 u74 74),Z7392⟩,⟨Z989,(R u112 Z2434 112),Z6970,Z7493⟩,⟨(R (R Z1411 u92 92) u95 95),Z2946,(R Z7174 u74 74),Z7648⟩,⟨Z1931,Z3642,(R Z7263 u74 74),Z1931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1957,Z3651,(R Z7269 u74 74)⟩,⟨(R u9 (R u1 Z415 1) 9),Z2217,(R Z6763 u74 74),(R Z7399 u77 77)⟩,⟨(R u116 Z1019 116),(R u112 Z2474 112),(R Z7004 u118 118),Z7500⟩,⟨Z1544,(R (R Z2996 u114 114) u121 121),(R Z7180 u74 74),Z7670⟩⟩,⟨⟨(R u65 Z125 65),Z2009,Z3852,(R Z7294 u77 77)⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R u48 Z2247 48),Z6856,(R Z7421 u77 77)⟩,⟨Z1114,(R u116 (R u113 Z2604 113) 116),(R Z7046 u74 74),Z7532⟩,⟨(R (R Z1787 u3 3) u33 33),Z3105,(R (R Z7201 u74 74) u77 77),(R Z7760 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),(R u112 Z2058 112),Z5065,Z7317⟩,⟨Z735,Z2326,(R Z6905 u74 74),(R Z7451 u77 77)⟩,⟨Z1190,(R u113 Z2718 113),(R Z7079 u77 77),Z7568⟩,⟨(R u116 Z1847 116),Z3322,(R Z7220 u74 74),(R Z7823 u118 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z2164,Z6724,Z7360⟩,⟨(R (R Z933 u81 81) u114 114),(R u112 Z2378 112),(R (R Z6941 u77 77) u118 118),(R (R Z7479 u77 77) u118 118)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z2823,(R Z7140 u118 118),Z7610⟩,⟨Z1901,Z3505,(R Z7250 u74 74),Z1901⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z1972,Z3668,(R Z7275 u74 74)⟩,⟨Z512,Z2226,(R Z6781 u77 77),(R Z7404 u77 77)⟩,⟨(R u116 Z1031 116),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7020,Z7505⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z3023 u51 51) u57 57),(R Z7185 u74 74),Z7734⟩⟩,⟨⟨(R u65 Z129 65),Z2017,Z3866,(R Z7300 u77 77)⟩,⟨(R u9 Z619 9),(R u112 Z2275 112),Z6866,(R Z7427 u77 77)⟩,⟨Z1148,(R u113 Z2614 113),(R Z7052 u74 74),Z7538⟩,⟨Z1796,Z3151,(R Z7206 u74 74),Z7774⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2070 112),Z5227,(R Z7327 u118 118)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z2333,(R Z6910 u74 74),(R Z7457 u77 77)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R u113 Z2725 113),Z7088,Z7588⟩,⟨(R u116 Z1852 116),Z3352,(R Z7225 u74 74),Z7831⟩⟩,⟨⟨Z348,Z2170,(R Z6743 u118 118),Z7373⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2388 112),Z6951,(R Z7483 u77 77)⟩,⟨(R (R (R Z1359 u74 74) u92 92) u94 94),(R Z2838 u127 127),Z7154,Z7617⟩,⟨Z1918,Z3522,(R Z7255 u74 74),Z1918⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1976 u118 118),Z3761,(R (R Z7285 u74 74) u118 118)⟩,⟨(R Z559 u73 73),Z2230,(R Z6789 u77 77),(R Z7409 u77 77)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u50 (R u49 Z2527 49) 50),(R Z7037 u74 74),Z7511⟩,⟨Z1749,(R (R Z3047 u121 121) u127 127),(R (R Z7190 u74 74) u77 77),(R Z7743 u118 118)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z2021,Z3871,Z7307⟩,⟨(R u9 Z631 9),(R u112 Z2285 112),(R Z6876 u118 118),(R Z7432 u77 77)⟩,⟨Z1167,(R u116 Z2662 116),Z7065,Z7544⟩,⟨Z1813,(R (R Z3157 u121 121) u127 127),(R Z7211 u74 74),(R Z7787 u118 118)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z2083,Z5423,Z7336⟩,⟨Z883,(R Z2344 u77 77),(R Z6916 u74 74),(R Z7461 u77 77)⟩,⟨(R u96 (R u88 Z1241 88) 96),(R u50 Z2747 50),Z7098,Z7593⟩,⟨(R u116 Z1860 116),Z3384,(R Z7230 u74 74),(R u116 Z1860 116)⟩⟩,⟨⟨Z352,(R Z2185 u74 74),(R Z6752 u74 74),Z7380⟩,⟨(R Z985 u81 81),(R u112 Z2429 112),Z6961,(R Z7488 u77 77)⟩,⟨(R u89 Z1401 89),(R u116 Z2872 116),(R Z7164 u118 118),Z7644⟩,⟨Z1923,Z3613,(R (R Z7260 u74 74) u118 118),Z1923⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1993,Z3824,(R Z7289 u74 74)⟩,⟨(R Z564 u73 73),Z2235,Z6819,(R Z7416 u77 77)⟩,⟨Z1095,(R u50 (R u49 Z2531 49) 50),(R Z7041 u74 74),(R Z7526 u118 118)⟩,⟨(R Z1762 u114 114),(R u116 Z3080 116),(R (R (R Z7197 u74 74) u77 77) u118 118),Z7751⟩⟩,⟨⟨Z191,Z2026,(R Z4825 u127 127),Z7312⟩,⟨(R (R (R Z719 u74 74) u77 77) u80 80),Z2312,(R Z6896 u118 118),(R Z7446 u77 77)⟩,⟨(R u88 Z1181 88),(R u116 (R Z2676 u114 114) 116),(R Z7073 u77 77),Z7551⟩,⟨Z1818,(R (R (R Z3210 u94 94) u118 118) u128 128),(R Z7215 u74 74),(R Z7798 u118 118)⟩⟩,⟨⟨Z296,(R (R Z2133 u73 73) u121 121),(R Z5565 u127 127),Z7354⟩,⟨Z923,(R u48 Z2362 48),(R Z6934 u77 77),(R Z7470 u77 77)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R Z2809 u51 51) u53 53),(R Z7113 u118 118),Z7601⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3498,(R Z7235 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z392,Z2189,(R Z6757 u74 74),Z7394⟩,⟨Z991,(R u112 Z2436 112),Z6972,Z7494⟩,⟨Z1466,Z2988,(R Z7175 u74 74),Z7649⟩,⟨Z1934,Z3644,(R Z7264 u74 74),Z1934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1959,Z3663,(R Z7271 u74 74)⟩,⟨(R u9 (R u1 Z417 1) 9),Z2218,Z6765,(R Z7401 u77 77)⟩,⟨(R u116 (R u88 Z1022 88) 116),(R u112 Z2477 112),(R Z7011 u118 118),Z7502⟩,⟨(R u32 (R Z1642 u24 24) 32),(R (R Z2997 u114 114) u121 121),(R Z7181 u74 74),(R Z7679 u118 118)⟩⟩,⟨⟨(R u65 Z126 65),Z2010,Z3854,(R Z7295 u77 77)⟩,⟨(R (R Z613 u74 74) u80 80),(R u112 Z2269 112),(R Z6858 u118 118),(R Z7422 u77 77)⟩,⟨(R u88 Z1122 88),(R u116 (R u113 Z2605 113) 116),(R (R Z7048 u74 74) u118 118),(R Z7534 u118 118)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3131 u53 53) u57 57),(R Z7202 u74 74),(R Z7761 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),(R u112 Z2061 112),Z5088,Z7318⟩,⟨Z738,Z2327,(R Z6907 u74 74),(R Z7452 u77 77)⟩,⟨Z1193,(R u113 Z2719 113),Z7082,Z7569⟩,⟨Z1848,Z3328,(R (R Z7222 u74 74) u118 118),(R Z7824 u118 118)⟩⟩,⟨⟨Z333,Z2165,(R Z6731 u74 74),Z7361⟩,⟨(R (R Z934 u81 81) u114 114),(R u112 Z2385 112),(R Z6942 u77 77),(R (R Z7480 u77 77) u118 118)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z2834 u127 127),(R Z7147 u118 118),(R Z7613 u118 118)⟩,⟨Z1905,Z3506,(R (R Z7252 u74 74) u118 118),Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1973 u118 118),Z3670,(R Z7276 u74 74)⟩,⟨Z519,Z2227,(R Z6784 u77 77),(R (R Z7406 u77 77) u118 118)⟩,⟨Z1042,(R u113 Z2511 113),Z7021,(R Z7507 u118 118)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3025 u51 51) u57 57),(R Z7187 u74 74),(R Z7736 u118 118)⟩⟩,⟨⟨(R u65 Z130 65),Z2018,Z3868,(R (R Z7302 u77 77) u118 118)⟩,⟨Z622,(R u112 Z2279 112),Z6867,(R (R Z7429 u77 77) u118 118)⟩,⟨Z1160,(R u113 Z2615 113),Z7054,Z7539⟩,⟨Z1797,(R (R Z3152 u121 121) u127 127),(R Z7207 u74 74),(R Z7777 u118 118)⟩⟩,⟨⟨(R Z244 u77 77),(R u112 Z2071 112),(R Z5234 u127 127),Z7329⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z2335,(R (R Z6912 u74 74) u118 118),(R Z7458 u77 77)⟩,⟨(R u96 (R u88 Z1235 88) 96),(R u113 Z2726 113),(R Z7090 u118 118),Z7589⟩,⟨(R u116 Z1854 116),Z3359,(R Z7226 u74 74),(R Z7843 u118 118)⟩⟩,⟨⟨Z349,Z2176,(R Z6748 u74 74),Z7374⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2390 112),Z6952,(R Z7484 u77 77)⟩,⟨Z1360,(R Z2839 u127 127),Z7155,(R Z7623 u118 118)⟩,⟨Z1919,Z3524,(R Z7256 u74 74),Z1919⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1977,Z3820,(R (R Z7286 u74 74) u118 118)⟩,⟨(R Z560 u73 73),Z2231,(R Z6790 u77 77),(R Z7410 u77 77)⟩,⟨(R Z1091 u81 81),(R u50 (R u49 Z2528 49) 50),(R (R Z7038 u74 74) u77 77),Z7522⟩,⟨Z1756,(R Z3049 u121 121),(R (R Z7192 u74 74) u77 77),Z7745⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z2022,Z3872,Z7308⟩,⟨(R u9 Z637 9),(R u112 Z2286 112),Z6887,(R Z7433 u77 77)⟩,⟨(R u88 Z1175 88),(R u116 Z2671 116),(R Z7068 u77 77),Z7545⟩,⟨Z1814,Z3163,(R Z7212 u74 74),(R Z7788 u118 118)⟩⟩,⟨⟨Z286,(R (R Z2104 u33 33) u57 57),Z5426,(R Z7338 u118 118)⟩,⟨(R u50 Z896 50),(R Z2345 u77 77),Z6918,(R (R Z7463 u77 77) u118 118)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z2750,(R Z7102 u118 118),Z7594⟩,⟨Z1866,Z3385,(R Z7231 u74 74),Z1866⟩⟩,⟨⟨Z353,(R Z2186 u74 74),(R Z6754 u74 74),(R Z7388 u118 118)⟩,⟨(R Z986 u81 81),(R u112 Z2431 112),Z6962,Z7491⟩,⟨(R u89 Z1402 89),(R u116 (R u88 Z2873 88) 116),Z7167,Z7645⟩,⟨Z1924,Z3617,(R Z7261 u74 74),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1996,Z3825,(R Z7290 u74 74)⟩,⟨Z565,Z2236,Z6822,(R (R Z7418 u77 77) u118 118)⟩,⟨Z1101,(R u50 (R u49 Z2532 49) 50),(R Z7043 u74 74),Z7527⟩,⟨(R Z1763 u114 114),(R u116 Z3086 116),(R (R Z7198 u74 74) u77 77),Z7752⟩⟩,⟨⟨Z192,Z2027,Z4957,Z7313⟩,⟨(R (R (R (R Z720 u74 74) u77 77) u80 80) u94 94),Z2313,(R (R Z6902 u74 74) u77 77),(R (R Z7448 u77 77) u118 118)⟩,⟨(R u88 Z1184 88),(R u116 (R Z2677 u114 114) 116),(R Z7075 u77 77),(R Z7557 u118 118)⟩,⟨Z1822,Z3222,(R Z7217 u74 74),Z7800⟩⟩,⟨⟨Z298,(R (R Z2134 u73 73) u121 121),Z5579,(R Z7357 u118 118)⟩,⟨Z926,(R u112 Z2375 112),(R Z6936 u77 77),(R Z7471 u77 77)⟩,⟨(R u88 Z1250 88),(R (R Z2810 u51 51) u53 53),Z7129,Z7605⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z3500,(R Z7237 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R Z401 u80 80),Z2203,(R (R Z6759 u74 74) u118 118),Z7395⟩,⟨Z992,(R u48 Z2471 48),Z6973,(R Z7496 u118 118)⟩,⟨Z1486,Z2991,(R Z7176 u74 74),(R Z7655 u118 118)⟩,⟨Z1951,Z3645,(R Z7265 u74 74),Z1951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17247 ok17247)
