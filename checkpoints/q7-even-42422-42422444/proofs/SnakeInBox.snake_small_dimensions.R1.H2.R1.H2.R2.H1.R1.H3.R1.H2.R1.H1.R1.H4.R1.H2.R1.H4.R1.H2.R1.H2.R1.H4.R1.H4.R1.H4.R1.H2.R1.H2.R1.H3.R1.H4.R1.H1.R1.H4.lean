import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s22769 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379409281792660979736) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999046) (lf 1044943976006484038) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455598217) (lf 1126015368717549636) (lf 114912455598217) (lf 114912455598217)) (lf 1080995317645164718)) (node (node (lf 13624500363) (lf 9371765739143089799212) (lf 13624500363) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 1126015364691017736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14027432137) (lf 139654822838458)) (node (node (lf 114910844559497) (lf 9372081028500401651824) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622837) (lf 1126007669317468186) (lf 16711622837) (lf 16711622837)) (lf 1794139) (lf 3309861)) (node (node (lf 120409073868939) (lf 130852689494042) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548473) (lf 945849391376908326) (lf 1548473) (lf 1548473)) (lf 2105553) (lf 3309943))) (node (node (node (lf 13221798021) (lf 6862900449926877265948) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1157559260223012968) (lf 128104447385737) (lf 128104447385737)) (node (lf 981896882577490058) (lf 1044950575827714130) (lf 981896882577490058) (lf 981896882577490058)) (lf 1675407238955171892)) (node (node (lf 112709673787525) (lf 9371909855430677545006) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 1098971776962953228) (lf 16174686381) (lf 16174686381)) (lf 1744981) (lf 9445881518900173848766)) (node (node (lf 98966516727940) (lf 945844441561317384) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845856939) (lf 765703207124254756) (lf 16845856939) (lf 16845856939)) (lf 9224371956933029609626) (lf 3440961)) (node (node (lf 34636696870927) (lf 1157552658589745188) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 1098989370893828134) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 878285499884830736))) (node (node (node (lf 1188972293469110281) (lf 7379454321087469649950) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 102266125508746) (lf 1071941382836535304) (lf 102266125508746) (lf 102266125508746)) (lf 990904631520952460) (lf 69827109511223)) (node (node (lf 1216014783430656015) (lf 9372026953419035902006) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1482917) (lf 1126008768023805966) (lf 1482917) (lf 1482917)) (lf 65426915254343) (lf 3547567)) (node (node (lf 117658348617862) (lf 93467883872268) (lf 117658348617862) (lf 117658348617862)) (node (lf 16980091061) (lf 137450363322404) (lf 16980091061) (lf 16980091061)) (lf 16980353181) (lf 3342663)) (node (node (lf 1319057) (lf 1157559255793827878) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 137452108202052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621361843598065704) (lf 6198808649475800924176))) (node (node (node (lf 110512261243017) (lf 7379517376979811090472) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360121175547961358) (lf 891806193835098120) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 131405532684431) (lf 66528440393833)) (node (node (lf 7600842271574514024582) (lf 9150548940839411433544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023607) (lf 1071947981114359834) (lf 2023607) (lf 2023607)) (lf 5973385289) (lf 3440913)) (node (node (lf 50029859676187) (lf 141304022548494) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 130855441039396) (lf 17114325175) (lf 17114325175)) (lf 778329) (lf 3178857)) (node (node (lf 1026919682631049348) (lf 141302814818408) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 1098993769208774738) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1024045) (lf 7600959357463881646096)))) (node (node (node (node (lf 1597575) (lf 8855148807692109463576) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 141304023007302) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1126035159927144516) (lf 128107132035209) (lf 128107132035209)) (lf 13577380161131920359472)) (node (node (lf 42333143965709) (lf 8855392013067104190508) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 6125012663782550487052) (lf 1450033) (lf 1450033)) (lf 14027399313) (lf 9445872513900345000124)) (node (node (lf 7674638256168252850312) (lf 725157614459142152) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 1126008768829112346) (lf 1531963) (lf 1531963)) (lf 138003542139083) (lf 3260711)) (node (node (lf 981886983818403978) (lf 137449759260698) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515697) (lf 1107978977962541094) (lf 1515697) (lf 1515697)) (lf 1876163) (lf 3449251))) (node (node (node (lf 13355786375) (lf 9297870667660967264284) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 17249026286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458639373) (lf 137453047988306) (lf 51132458639373) (lf 51132458639373)) (lf 136905641074869)) (node (node (lf 112711552966797) (lf 9371765743541136310324) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856885) (lf 945866981818122252) (lf 12550856885) (lf 12550856885)) (lf 119311307530437) (lf 1056889)) (node (node (lf 116560313417860) (lf 141303217192968) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107771) (lf 7748380198661611896868) (lf 8389107771) (lf 8389107771)) (lf 8389369941) (lf 3547567)) (node (node (lf 10671579279) (lf 93469628743713) (lf 10671579279) (lf 10671579279)) (node (lf 178126521466949) (lf 9002956955159259398182) (lf 178126521466949) (lf 178126521466949)) (lf 16040911015) (lf 981891931351760920))) (node (node (node (lf 84122371432583) (lf 7379517371482252951582) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 909817293809418248) (lf 97318390292645) (lf 97318390292645)) (lf 12322848423588720590862) (lf 1684415537923153974)) (node (node (lf 87420906365063) (lf 8043681238323460374586) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685058213) (lf 1126015365093670926) (lf 12685058213) (lf 12685058213)) (lf 135804250415315) (lf 3293449)) (node (node (lf 1253401) (lf 1157540562351046668) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 8560172045895129923620) (lf 4228341791) (lf 4228341791)) (lf 6375989279) (lf 3490127)) (node (node (lf 160531650773029) (lf 107763549347908) (lf 160531650773029) (lf 160531650773029)) (node (lf 179225630408775) (lf 130855172653126) (lf 179225630408775) (lf 179225630408775)) (lf 128108474212521) (lf 7526983229984559317008))) (node (node (node (lf 7379454317793297612932) (lf 8043618178033072422952) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524477583) (lf 130853293326344) (lf 97318524477583) (lf 97318524477583)) (lf 8781650092566125265038) (lf 113643749955257345633878072)) (node (node (lf 44531361898509) (lf 9372062992111659581512) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 882798995788300314) (lf 8120639543) (lf 8120639543)) (lf 5973286937) (lf 3490073)) (node (node (lf 3959676955) (lf 93468823396378) (lf 3959676955) (lf 3959676955)) (node (lf 516153) (lf 8560235096289913225252) (lf 516153) (lf 516153)) (lf 1827037) (lf 3285391)) (node (node (lf 161631296618535) (lf 135251339690017) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259987013) (lf 137454524121192) (lf 57729259987013) (lf 57729259987013)) (lf 7583932461) (lf 9372026932528314974224)))) (node (node (node (node (lf 1122437) (lf 9371765728147973521432) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 17248927946) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 137452511084614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1153054011731607728)) (node (node (lf 1207006483456327693) (lf 7896026214343152943150) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703081) (lf 765703205513641996) (lf 7583703081) (lf 7583703081)) (lf 5839167571) (lf 14093889002893308837950)) (node (node (lf 14295474329) (lf 93467615436808) (lf 14295474329) (lf 14295474329)) (node (lf 103916399583387) (lf 1098989370088521754) (lf 103916399583387) (lf 103916399583387)) (lf 138003676356763) (lf 3457321)) (node (node (lf 85837127663781805736280076) (lf 141298654019620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 8560172046994641551398) (lf 2105521) (lf 2105521)) (lf 15638241477) (lf 3391869))) (node (node (node (lf 1368199) (lf 9371765730346996776988) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 765690011105476616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 1071984268756713554) (lf 121509793849541) (lf 121509793849541)) (lf 1135043461982748884)) (node (node (lf 7527046286980775231620) (lf 9371783759039157452854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1523894) (lf 909817294212071438) (lf 1523894) (lf 1523894)) (lf 134704470319301) (lf 2105593)) (node (node (lf 12282175623) (lf 1157560353292206088) (lf 12282175623) (lf 12282175623)) (node (lf 4094009373) (lf 882798996459388964) (lf 4094009373) (lf 4094009373)) (lf 14832853197) (lf 3260741)) (node (node (lf 1318945) (lf 891803996489564198) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 137454926741542) (lf 117111478853765) (lf 117111478853765)) (lf 9076870068535266164902) (lf 5756068777307456864272))) (node (node (node (lf 84122371432581) (lf 7600959365160463040542) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059277) (lf 7231871349203642138632) (lf 103915460059277) (lf 103915460059277)) (lf 114912858267791) (lf 136905775308983)) (node (node (lf 113810124972175) (lf 9150566947541339553850) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515703) (lf 909817295017377818) (lf 1515703) (lf 1515703)) (lf 14967038163) (lf 3244301)) (node (node (lf 1253513) (lf 738678859104550926) (lf 1253513) (lf 1253513)) (node (lf 4228243487) (lf 909835987386417188) (lf 4228243487) (lf 4228243487)) (lf 17114587355) (lf 3424597)) (node (node (lf 99517413531813) (lf 13557383201) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 115462278299730) (lf 127007486189767) (lf 127007486189767)) (lf 136904835670185) (lf 7379472327789397770256))) (node (node (node (lf 10403029131) (lf 9371846801737359360040) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 1126007668109508616) (lf 131403384971431) (lf 131403384971431)) (lf 5436448785) (lf 9445854497302006923448)) (node (node (lf 82208726765350394861289480) (lf 9150666037728258162766) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 1044928582373933082) (lf 8120639529) (lf 8120639529)) (lf 16711885015) (lf 3391773)) (node (node (lf 10404369013426501156891) (lf 891801247240732698) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 466993) (lf 9076843009546522525732) (lf 466993) (lf 466993)) (lf 1826977) (lf 3178869)) (node (node (lf 96218610196615) (lf 17249026218) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 137455329427572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735727) (lf 6346382606463792283672)))) (node (node (node (node (lf 11074117765) (lf 9150566928849641881624) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 1157552661676752978) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813212455051) (lf 1126027463479853126) (lf 113813212455051) (lf 113813212455051)) (lf 68727597867093)) (node (node (lf 95118293049483) (lf 7600959373956556062766) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702673) (lf 882798994848776204) (lf 11879702673) (lf 11879702673)) (lf 981902380739748034) (lf 140204578824383)) (node (node (lf 12147990661) (lf 1157532865501102088) (lf 12147990661) (lf 12147990661)) (node (lf 16845889723) (lf 1099009161297821722) (lf 16845889723) (lf 16845889723)) (lf 138003407790235) (lf 3424565)) (node (node (lf 121506572230797) (lf 1157533966891794468) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 7748524314949199642662) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 9298140883638609985564) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 7231817306008113594376) (lf 102816082649227) (lf 102816082649227)) (node (lf 990906280989769924) (lf 1126035160866668626) (lf 990906280989769924) (lf 990906280989769924)) (lf 1135041811574325428)) (node (node (lf 43433863553039) (lf 9371864823832450269238) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622757) (lf 111062084075534) (lf 12416622757) (lf 12416622757)) (lf 14832804037) (lf 3416479)) (node (node (lf 14429708423) (lf 725164211797442572) (lf 14429708423) (lf 14429708423)) (node (lf 12685107357) (lf 1044928583045021732) (lf 12685107357) (lf 12685107357)) (lf 16980353237) (lf 3211591)) (node (node (lf 270353) (lf 1157552658723962918) (lf 270353) (lf 270353)) (node (lf 125908377182341) (lf 1044942877098836036) (lf 125908377182341) (lf 125908377182341)) (lf 62129453998121) (lf 7895891089861657165840))) (node (node (node (lf 110511187370117) (lf 9372026940224896368670) (lf 110511187370117) (lf 110511187370117)) (node (lf 846773498580123812) (lf 1071947979906400264) (lf 846773498580123812) (lf 846773498580123812)) (lf 131406606491851) (lf 1144050661371592886)) (node (node (lf 6420178585566483398790) (lf 7896134315027861192776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819292327) (lf 7231871359099246788634) (lf 12819292327) (lf 12819292327)) (lf 14967038151) (lf 3244303)) (node (node (lf 12416393353) (lf 891801246435426318) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 9076689887159191650340) (lf 12819325087) (lf 12819325087)) (lf 14967038111) (lf 3440993)) (node (node (lf 810742502202318980) (lf 115460130742354) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486173319) (lf 135253487599734) (lf 127007486173319) (lf 127007486173319)) (lf 9150666052578913616040) (lf 7379517363785671557136))) (node (node (node (lf 11476787339) (lf 9150548923247225389096) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 1044946173352017928) (lf 131404458746023) (lf 131404458746023)) (lf 14027448525) (lf 139654890217690)) (node (node (lf 79724190736521) (lf 9150666042126304673878) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 137450363240474) (lf 12416639129) (lf 12416639129)) (lf 14564368537) (lf 3178789)) (node (node (lf 120407060603019) (lf 111061010227226) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564857) (lf 1126035157779660836) (lf 1564857) (lf 1564857)) (lf 1810593) (lf 3162487)) (node (node (lf 127005338427527) (lf 1157552660737228868) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035271) (lf 945866985576218692) (lf 128107132035271) (lf 128107132035271)) (lf 131407143362735) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 1138821) (lf 7526983234382605828120) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1157552660871446598) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906181) (lf 1126027463345635396) (lf 128107668906181) (lf 128107668906181)) (lf 1144046262788145326)) (node (node (lf 7453250302387237781643) (lf 8043618180232095678508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1126027459319103496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16174948557) (lf 14020102025498824769596)) (node (node (lf 6493974569610265067656) (lf 9372081032898448162936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 909835986715328538) (lf 12416524441) (lf 12416524441)) (lf 121510733439179) (lf 3326245)) (node (node (lf 837756402579759242) (lf 141303217340442) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548465) (lf 1044928583179239462) (lf 1548465) (lf 1548465)) (lf 1712289) (lf 3342711))) (node (node (node (lf 9597689991) (lf 7379409283991684235292) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 141304023285864) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982089117834) (lf 130855978221650) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104933028053)) (node (node (lf 95118293082253) (lf 9150666020136072118318) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 137450363125772) (lf 11879653521) (lf 11879653521)) (lf 64327135158341) (lf 2105473)) (node (node (lf 116558702772356) (lf 1044923633363648520) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845856923) (lf 7231871364596804927524) (lf 16845856923) (lf 16845856923)) (lf 9224362949183415074970) (lf 3473729)) (node (node (lf 52228882915343) (lf 130852889853985) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 1107996570148585510) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 15638257831) (lf 878287699444989976))) (node (node (node (lf 1188989885655154697) (lf 9150341752166807830558) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 102266259726474) (lf 1125984578364981256) (lf 102266259726474) (lf 102266259726474)) (lf 990906280989720716) (lf 66528440148023)) (node (node (lf 87420906365067) (lf 9372062982216054931510) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154597) (lf 945866981952339982) (lf 16443154597) (lf 16443154597)) (lf 52232641470535) (lf 3178761)) (node (node (lf 117659959279768) (lf 882794047046451212) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 7305793448880598712356) (lf 12684992669) (lf 12684992669)) (lf 6376054863) (lf 3457353)) (node (node (lf 1351717) (lf 1157560355305472038) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 111063963353158) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 7379400270195359711248))) (node (node (node (lf 6198790635083801870468) (lf 8855256902879259574312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524510375) (lf 111062084026376) (lf 97318524510375) (lf 97318524510375)) (lf 8781650092566125297862) (lf 66528440295513)) (node (node (lf 1187857) (lf 9298122893429356281928) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9002758790178584969242) (lf 12819292327) (lf 12819292327)) (lf 8120901717) (lf 3490065)) (node (node (lf 3959660571) (lf 738678859909857306) (lf 3959660571) (lf 3959660571)) (node (lf 12819226783) (lf 1098989370759610404) (lf 12819226783) (lf 12819226783)) (lf 778273) (lf 3211625)) (node (node (lf 1368103) (lf 15973302305) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1108000968463532114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 630829) (lf 7896107262643771342864)))) (node (node (node (node (lf 1597579) (lf 9150296712871999160344) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 115462277578785) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 945866985710436422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192074449)) (node (node (lf 42334217707533) (lf 9372026947921477763116) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 765696608443777036) (lf 3288719377) (lf 3288719377)) (lf 16174948497) (lf 1153060609606779068)) (node (node (lf 7674638256168252833928) (lf 725164211529007112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107371) (lf 945866982757646362) (lf 12685107371) (lf 12685107371)) (lf 122610245066955) (lf 3309863)) (node (node (lf 981886983952621706) (lf 747687708901818404) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515681) (lf 137450363338790) (lf 1515681) (lf 1515681)) (lf 1892547) (lf 3473785))) (node (node (node (lf 1171591) (lf 9371657643955939688476) (lf 1171591) (lf 1171591)) (node (lf 8560081976655523119240) (lf 1157560360539963508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5167947789) (lf 130857454616680) (lf 5167947789) (lf 5167947789)) (lf 139104664461493)) (node (node (lf 6346382602072256233604) (lf 8043618184630142189620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12483739828) (lf 137452510609420) (lf 12483739828) (lf 12483739828)) (lf 14564368595) (lf 1056881)) (node (node (lf 10671562887) (lf 1098966828892192776) (lf 10671562887) (lf 10671562887)) (node (lf 4094074925) (lf 1071947981785448484) (lf 4094074925) (lf 4094074925)) (lf 6241820701) (lf 3178821)) (node (node (lf 14966579355) (lf 93469629751334) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 9076743931454231822374) (lf 117111747322053) (lf 117111747322053)) (lf 16577781959) (lf 1144021519950659638))) (node (node (node (lf 92918464454791) (lf 9371765731446508404766) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292621) (lf 8560027915313891016712) (lf 97318390292621) (lf 97318390292621)) (lf 114912858300615) (lf 1684412239320891446)) (node (node (lf 96216999387271) (lf 8043708259921224646714) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 6125057707475405668378) (lf 16443154597) (lf 16443154597)) (lf 14564384979) (lf 3326217)) (node (node (lf 1261056277933719577) (lf 130851279216652) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341883) (lf 9002893903664964468772) (lf 8523341883) (lf 8523341883)) (lf 8523603999) (lf 3293523)) (node (node (lf 160532187643941) (lf 108863060230177) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167279687) (lf 1098987172139008070) (lf 179226167279687) (lf 179226167279687)) (lf 136905372803273) (lf 8855148803294062952464))) (node (node (node (lf 7379454317793767399558) (lf 7600959370658021179432) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403519221903) (lf 1098971776694517768) (lf 131403519221903) (lf 131403519221903)) (lf 5436465229) (lf 9445854497302812360920)) (node (node (lf 26939175854089) (lf 9372081006510169096264) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 891806195043057690) (lf 3825639449) (lf 3825639449)) (lf 8120901657) (lf 3195163)) (node (node (lf 6107160603) (lf 93469294149658) (lf 6107160603) (lf 6107160603)) (node (lf 516145) (lf 9002956954059747770404) (lf 516145) (lf 516145)) (lf 1827033) (lf 3375473)) (node (node (lf 161631833489447) (lf 141303754342518) (lf 161631833489447) (lf 161631833489447)) (node (lf 40136939708425) (lf 134156391891060) (lf 40136939708425) (lf 40136939708425)) (lf 8389238829) (lf 9372062961325334003728)))) (node (node (node (node (lf 11074084997) (lf 8043618169236979400728) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 16778870817) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 8560235114981610897478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445818464106941382832)) (node (node (lf 1207006484530069517) (lf 9150404811357684154414) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703057) (lf 909818393589497868) (lf 7583703057) (lf 7583703057)) (lf 6107619411) (lf 1720445434923302974)) (node (node (lf 12147957893) (lf 93469294002184) (lf 12147957893) (lf 12147957893)) (node (lf 138001394393259) (lf 1107996569343279130) (lf 138001394393259) (lf 138001394393259)) (lf 138003407855819) (lf 3522857)) (node (node (lf 10478164998020239958028) (lf 882795697723179044) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 9002893904764476096550) (lf 2105505) (lf 2105505)) (lf 15638241445) (lf 3416479))) (node (node (node (lf 1630343) (lf 8043618171436002656284) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 909805199181332488) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1126027464285159506) (lf 112713566560397) (lf 112713566560397)) (lf 1135043461982748852)) (node (node (lf 1171471) (lf 8855337975369133785142) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 909818393723715598) (lf 1482805) (lf 1482805)) (lf 14295916741) (lf 2105585)) (node (node (lf 14429659271) (lf 137449759113224) (lf 14429659271) (lf 14429659271)) (node (lf 8389107741) (lf 891806195714146340) (lf 8389107741) (lf 8389107741)) (lf 16980353243) (lf 3293509)) (node (node (lf 270367) (lf 1157533967026012198) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 891820489767960644) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 5829855753602429288464))) (node (node (node (lf 92918464454789) (lf 7896107270340352737310) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390243469) (lf 909818393321062408) (lf 97318390243469) (lf 97318390243469)) (lf 122609439695047) (lf 140204310323383)) (node (node (lf 113811198713999) (lf 9298140900131284402234) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 7748371185964799000602) (lf 16577405111) (lf 16577405111)) (lf 135804116164807) (lf 3293453)) (node (node (lf 1515673) (lf 747686058359308302) (lf 1515673) (lf 1515673)) (node (lf 8523341855) (lf 7748524313849688014884) (lf 8523341855) (lf 8523341855)) (lf 14967070879) (lf 3318163)) (node (node (lf 99517145063557) (lf 13557383329) (lf 99517145063557) (lf 99517145063557)) (node (lf 113812943986823) (lf 127556906205288) (lf 113812943986823) (lf 113812943986823)) (lf 9150666052579048063176) (lf 7822194185559232315408))) (node (node (node (lf 11476770955) (lf 8855364989270316662824) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 909835985507368968) (lf 105015105904783) (lf 105015105904783)) (lf 7583965257) (lf 9445854496202495295672)) (node (node (lf 82209907429036952849072140) (lf 9372026966613175435342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 130853293473818) (lf 8120639513) (lf 8120639513)) (lf 14564384921) (lf 3440925)) (node (node (lf 87421711769739) (lf 1157533966220705818) (lf 87421711769739) (lf 87421711769739)) (node (lf 401441) (lf 1126027461198151716) (lf 401441) (lf 401441)) (lf 1810649) (lf 3195253)) (node (node (lf 127005875314855) (lf 891820489163980868) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 137455463645302) (lf 114912455614661) (lf 114912455614661)) (lf 132507191861423) (lf 6420169582758764707864)))) (node (node (node (node (lf 13221601413) (lf 9372026936926361485336) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 141303217799250) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416439435) (lf 137454927003718) (lf 120410416439435) (lf 120410416439435)) (lf 68727597867061)) (node (node (lf 112710479093899) (lf 8855337970971087274030) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 891806194103533580) (lf 16174686383) (lf 16174686383)) (lf 117661972979906) (lf 140204310388959)) (node (node (lf 14295474309) (lf 891801246032773128) (lf 14295474309) (lf 14295474309)) (node (lf 105015911211163) (lf 1108016360552579098) (lf 105015911211163) (lf 105015911211163)) (lf 9224371956933029675210) (lf 3506485)) (node (node (lf 12684861581) (lf 111061681578020) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 945866983562952742) (lf 1663171) (lf 1663171)) (lf 1099005867796758692) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 9371927859933582409756) (lf 40133852274697) (lf 40133852274697)) (node (lf 837765199746654346) (lf 7305604282303086018568) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8117504253868195217548) (lf 1126034062831419496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298276040562678857908)) (node (node (lf 43433863667727) (lf 9371900852629469298742) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515701) (lf 945849389766295566) (lf 1515701) (lf 1515701)) (lf 16443416773) (lf 3449251)) (node (node (lf 14429905055) (lf 738678858970333196) (lf 14429905055) (lf 14429905055)) (node (lf 16980091067) (lf 130853293555748) (lf 16980091067) (lf 16980091067)) (lf 14832803997) (lf 3227975)) (node (node (lf 1319071) (lf 130853025095718) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 130855038435396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500509225) (lf 8043465042451602014224))) (node (node (node (lf 110512261111941) (lf 7379481348182792060968) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580123788) (lf 9076545756577952743432) (lf 846773498580123788) (lf 846773498580123788)) (lf 122609439694991) (lf 1117028512710705334)) (node (node (lf 7600770206283894702214) (lf 8855365006862502707272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564855) (lf 7305658335394219212826) (lf 1564855) (lf 1564855)) (lf 16577650887) (lf 3260687)) (node (node (lf 1269787) (lf 945844441963970574) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1126008769500200996) (lf 17114325179) (lf 17114325179)) (lf 17114587343) (lf 3490145)) (node (node (lf 1026919682631073957) (lf 115460130480210) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 16778870954) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1024113) (lf 9371765723749927010320))) (node (node (node (lf 13624270987) (lf 9372026945722454507560) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 130855440809992) (lf 131403384938639) (lf 131403384938639)) (lf 14027448521) (lf 139654890217658)) (node (node (lf 97316511015049) (lf 9372026971011221946454) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 909834887203684378) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3195173)) (node (node (lf 120409073885339) (lf 945844442769276954) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 882798996593606694) (lf 1564849) (lf 1564849)) (lf 1777873) (lf 3211639)) (node (node (lf 819750800968704134) (lf 1157559257807093828) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906183) (lf 130855441301572) (lf 128107668906183) (lf 128107668906183)) (lf 140203773255855) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 1597573) (lf 7822131139562495524888) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1157559257941311558) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 137454926987332) (lf 119310502109321) (lf 119310502109321)) (lf 1144045712428351662)) (node (node (lf 1155085) (lf 7527172396562072010796) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 137454926495752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027432081) (lf 1153060609606975708)) (node (node (lf 7674566190327676371080) (lf 725156514947497992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 8560181047596826542106) (lf 16711622825) (lf 16711622825)) (lf 138003542139091) (lf 3162407)) (node (node (lf 981871590655615114) (lf 1157559254988521498) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 130853293572134) (lf 1548449) (lf 1548449)) (lf 9445732885817342951584) (lf 3408249))) (node (node (node (lf 1122439) (lf 8043492070646436053020) (lf 1122439) (lf 1122439)) (node (lf 128105521160329) (lf 141303620681844) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 1098993771356258386) (lf 1679437) (lf 1679437)) (lf 139104933028021)) (node (node (lf 112711552868493) (lf 9372026949020989390894) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 909835985775804428) (lf 16174686377) (lf 16174686377)) (lf 12544308438262711230546) (lf 1056895)) (node (node (lf 116560313417880) (lf 1157552656710696968) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001260044443) (lf 7305658340891777351716) (lf 138001260044443) (lf 138001260044443)) (lf 9224371956382669815962) (lf 3506497)) (node (node (lf 52231030431771) (lf 141303217422372) (lf 52231030431771) (lf 52231030431771)) (node (lf 178125984563269) (lf 137452510822438) (lf 178125984563269) (lf 178125984563269)) (lf 16577847527) (lf 878288798956634136))) (node (node (node (lf 1188989886728896521) (lf 7822194193255813709854) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1417261) (lf 765702105733562376) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 69826975031351)) (node (node (lf 96216999387275) (lf 9372080996614564446262) (lf 96216999387275) (lf 96216999387275)) (node (lf 2007221) (lf 130855440859150) (lf 2007221) (lf 2007221)) (lf 65426781003847) (lf 3211529)) (node (node (lf 117659959230598) (lf 891801246301208588) (lf 117659959230598) (lf 117659959230598)) (node (lf 16980091053) (lf 909834887874773028) (lf 16980091053) (lf 16980091053)) (lf 6376054815) (lf 3539273)) (node (node (lf 1315079681447624741) (lf 141304022745126) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 945864784808132678) (lf 47834058006599) (lf 47834058006599)) (lf 128108608430249) (lf 6198817656675055681552))) (node (node (node (lf 7379382255801213173892) (lf 9150404808059149271080) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524510351) (lf 945849389363642376) (lf 97318524510351) (lf 97318524510351)) (lf 8191291231262545068174) (lf 66528440295481)) (node (node (lf 9346855575561) (lf 9371909869724328706120) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 9076545766473557393434) (lf 16577388711) (lf 16577388711)) (lf 5973385241) (lf 3408153)) (node (node (lf 6107144219) (lf 747686059164614682) (lf 6107144219) (lf 6107144219)) (node (lf 17114325167) (lf 1107996570014367780) (lf 17114325167) (lf 17114325167)) (lf 663585) (lf 3309929)) (node (node (lf 30239724216359) (lf 17248927914) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 137453047726162) (lf 1646665) (lf 1646665)) (lf 8389533773) (lf 9150485859658302554128)))) (node (node (node (node (lf 106661890015364) (lf 9297870665461944008728) (lf 106661890015364) (lf 106661890015364)) (node (lf 57727112224777) (lf 115462278226002) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 1044946177512767558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192074417)) (node (node (lf 42334217805837) (lf 9372080991117006307372) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 765702106001997836) (lf 3288702993) (lf 3288702993)) (lf 1728595) (lf 1153060609204125884)) (node (node (lf 679963) (lf 738678858701897736) (lf 679963) (lf 679963)) (node (lf 12685107355) (lf 1044946174559977498) (lf 12685107355) (lf 12685107355)) (lf 138003676356819) (lf 3326247)) (node (node (lf 1286173) (lf 93469494509601) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 909834888008990758) (lf 2105529) (lf 2105529)) (lf 15436906690) (lf 3187075))) (node (node (node (lf 11208351879) (lf 7379454319987958022172) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 141304023400566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082885) (lf 137454524383336) (lf 114912724082885) (lf 114912724082885)) (lf 139104664330421)) (node (node (lf 7526974222789667537028) (lf 9372026952319524274228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1491124) (lf 1126015364959453196) (lf 1491124) (lf 1491124)) (lf 121510330785989) (lf 2105599)) (node (node (lf 12282224793) (lf 1157559253780561928) (lf 12282224793) (lf 12282224793)) (node (lf 4094074909) (lf 9076545771971115532324) (lf 4094074909) (lf 4094074909)) (lf 8389369885) (lf 3195205)) (node (node (lf 14966579343) (lf 882796797234806822) (lf 14966579343) (lf 14966579343)) (node (lf 125907840344261) (lf 1126015366704283686) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 981891933633462330))) (node (node (node (lf 92919001325703) (lf 8043618172535514284062) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059301) (lf 1125990075923202056) (lf 103915460059301) (lf 103915460059301)) (lf 131405666967755) (lf 140204444672183)) (node (node (lf 113809185431687) (lf 8043735281518988918842) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 765702106941521946) (lf 1499191) (lf 1499191)) (lf 14564384967) (lf 3178765)) (node (node (lf 10330573028833030774792) (lf 1157559254048997388) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 9076680879959936892964) (lf 4228309023) (lf 4228309023)) (lf 14967070935) (lf 3342675)) (node (node (lf 160532187676709) (lf 108863060975686) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167328839) (lf 1107994371393765446) (lf 179226167328839) (lf 179226167328839)) (lf 136905372803241) (lf 7379454313390888255504))) (node (node (node (lf 7379454317793767399556) (lf 7896107275837910876200) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105904807) (lf 1107978975949275144) (lf 105015105904807) (lf 105015105904807)) (lf 7583965263) (lf 9445854497302812360888)) (node (node (lf 44531361898505) (lf 9372026965513663807564) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 111062084173850) (lf 8120639541) (lf 8120639541)) (lf 14564384981) (lf 3277083)) (node (node (lf 50031738740763) (lf 141298653937690) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 1126015366570065956) (lf 516129) (lf 516129)) (lf 1827025) (lf 3457393)) (node (node (lf 161631833538599) (lf 16778608673) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 135255903518838) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735783) (lf 5829873772398985314328)))) (node (node (node (node (lf 13221568645) (lf 7896161310237346398232) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 17249026250) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 1071972173323321414) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1153054011328954544)) (node (node (lf 86321394720907) (lf 9371765740242601426990) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702701) (lf 8560036924712169029644) (lf 11879702701) (lf 11879702701)) (lf 1522266157846528083) (lf 140204578889967)) (node (node (lf 14295441541) (lf 93467616223240) (lf 14295441541) (lf 14295441541)) (node (lf 12819325099) (lf 137452510724122) (lf 12819325099) (lf 12819325099)) (lf 120410684874907) (lf 3506479)) (node (node (lf 10537361549) (lf 1157532867380150308) (lf 10537361549) (lf 10537361549)) (node (lf 9445588753034933305504) (lf 9076680881059448520742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16443547845) (lf 3441021))) (node (node (node (lf 13356032135) (lf 9371783744745506291740) (lf 13356032135) (lf 13356032135)) (node (lf 96218878664843) (lf 6125012661583527231496) (lf 96218878664843) (lf 96218878664843)) (node (lf 121509793849485) (lf 137454927102034) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982617780)) (node (node (lf 25840603766799) (lf 9150485880549023481910) (lf 25840603766799) (lf 25840603766799)) (node (lf 1387172460931514421) (lf 9076545759876487626766) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 16443416787) (lf 3219847)) (node (node (lf 14429905049) (lf 141304022499336) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 111062084255780) (lf 12685107381) (lf 12685107381)) (lf 14832853149) (lf 3342661)) (node (node (lf 270365) (lf 945847192018108454) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 111063829135428) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642313) (lf 6862873421732043227152))) (node (node (node (lf 110510650499205) (lf 9150485867354883948574) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460010125) (lf 7748380183268449107976) (lf 103915460010125) (lf 103915460010125)) (lf 131405532717255) (lf 140204310192311)) (node (node (lf 96217938911371) (lf 9371927876426256826426) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639143) (lf 1125990077131161626) (lf 12416639143) (lf 12416639143)) (lf 14430134471) (lf 3326221)) (node (node (lf 12416393353) (lf 93468018089998) (lf 12416393353) (lf 12416393353)) (node (lf 12819325111) (lf 8560181053094384680996) (lf 12819325111) (lf 12819325111)) (lf 14967038159) (lf 3375457)) (node (node (lf 99517413499013) (lf 17248633002) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 15973564586) (lf 118210990497927) (lf 118210990497927)) (lf 9150666052579048063144) (lf 7379481334988652527632))) (node (node (node (lf 13624254603) (lf 9150512894450206359592) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746027) (lf 1126008767621152776) (lf 131404458746027) (lf 131404458746027)) (lf 5436416017) (lf 139105067032763)) (node (node (lf 82209907429036952849072136) (lf 9372026969911710318676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 1098971777902477338) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3490077)) (node (node (lf 102815008792731) (lf 111061009440794) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 137454926725156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1810641) (lf 3277173)) (node (node (lf 127004935774343) (lf 1157533969039278148) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125765) (lf 909835989533900868) (lf 119310502125765) (lf 119310502125765)) (lf 140203773452495) (lf 7379400274593406222360)))) (node (node (node (node (lf 1351813) (lf 9372080980121890029592) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 141304023105618) (lf 97318121808009) (lf 97318121808009)) (node (lf 981897982156300482) (lf 1126034060549718086) (lf 981897982156300482) (lf 981897982156300482)) (lf 1675407239156768820)) (node (node (lf 112711552835723) (lf 9150485876150976970798) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 111062084059148) (lf 11879686313) (lf 11879686313)) (lf 119860996235458) (lf 9445881521099733975230)) (node (node (lf 14295670941) (lf 1157533965012746248) (lf 14295670941) (lf 14295670941)) (node (lf 138001528610987) (lf 137454926643226) (lf 138001528610987) (lf 138001528610987)) (lf 8191345281055680184474) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 945846092506480676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1044946175365283878) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 9372026939125384740892) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266259734699) (lf 909811796251197448) (lf 102266259734699) (lf 102266259734699)) (node (lf 936861435992506508) (lf 1126035162343063656) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 1215997190170869775) (lf 9371909859828724056118) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12685058213) (lf 137450363142158) (lf 12685058213) (lf 12685058213)) (lf 9003002018649834406084) (lf 3482023)) (node (node (lf 14429905031) (lf 1157515273583230988) (lf 14429905031) (lf 14429905031)) (node (lf 12685058221) (lf 1098971778573565988) (lf 12685058221) (lf 12685058221)) (lf 16980353229) (lf 3260743)) (node (node (lf 1319069) (lf 141303217438758) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 1098986072627380292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621361844068098088) (lf 9150269686876188377104))) (node (node (node (lf 110511187435657) (lf 8855220874082240544808) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 1125991175434846216) (lf 846773498580074636) (lf 846773498580074636)) (lf 131405532717199) (lf 1144050110474928310)) (node (node (lf 7600842263877932630150) (lf 9150512912042392404040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499303) (lf 909818394529021978) (lf 1499303) (lf 1499303)) (lf 9076798002144061571270) (lf 3293455)) (node (node (lf 2080612379) (lf 141303217242126) (lf 2080612379) (lf 2080612379)) (node (lf 12819292335) (lf 945866983428735012) (lf 12819292335) (lf 12819292335)) (lf 14966972575) (lf 3514795)) (node (node (lf 1026915284316102788) (lf 141301338423378) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 1044950573680230482) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 925773) (lf 8043618164838932889616))) (node (node (node (lf 11476885643) (lf 9372062974519473537064) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1098989368880562184) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16174948559) (lf 1144052860663316666)) (node (node (lf 97316510998665) (lf 9372026973210245202010) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 8560172040397571784730) (lf 12416622761) (lf 12416622761)) (lf 14564270233) (lf 3227941)) (node (node (lf 102815008776331) (lf 1044923634571608090) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 891806195848364070) (lf 1564833) (lf 1564833)) (lf 2105561) (lf 3252619)) (node (node (lf 1035927981531660455) (lf 111063962533921) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125705) (lf 137452511068228) (lf 119310502125705) (lf 119310502125705)) (lf 1144046262788341966) (lf 6346391613663047041048))))) (node (node (node (node (node (lf 1138823) (lf 7895918115857467949080) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 137452242346054) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1126034060415500356) (lf 128106595131529) (lf 128106595131529)) (lf 1974385)) (node (node (lf 24740957921293) (lf 7822347323339725979692) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 1126034056388968456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16174948553) (lf 1153060609606975676)) (node (node (lf 7674638256168252850316) (lf 1157502079175065608) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 1071965573300666394) (lf 16711622809) (lf 16711622809)) (lf 121510733439131) (lf 3211559)) (node (node (lf 981886983952629915) (lf 1107974029354909722) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 1098971778707783718) (lf 2105533) (lf 2105533)) (lf 1892581) (lf 3424633))) (node (node (node (lf 11208302727) (lf 9150296715071022415900) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 141303754899574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6241755205) (lf 1108000970611015762) (lf 6241755205) (lf 6241755205)) (lf 136905641205941)) (node (node (lf 112711552835717) (lf 9372062977818008420398) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 1126008767889588236) (lf 16174686353) (lf 16174686353)) (lf 12544308438262711230532) (lf 1056893)) (node (node (lf 116560313385092) (lf 130852689346568) (lf 116560313385092) (lf 116560313385092)) (node (lf 9224227824150619963546) (lf 909818395200110628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810525) (lf 3522881)) (node (node (lf 10551960982613844549646) (lf 1157559255659610148) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521434181) (lf 8560235097389424853030) (lf 178126521434181) (lf 178126521434181)) (lf 16040911047) (lf 963877532842246168))) (node (node (node (lf 1188989886728962057) (lf 7379481342685233922078) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3020201997) (lf 7231862342004387381256) (lf 3020201997) (lf 3020201997)) (lf 1504253957957607438) (lf 1684415537923154006)) (node (node (lf 113809185431691) (lf 7896107285733515526202) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622757) (lf 137452510625806) (lf 12416622757) (lf 12416622757)) (lf 119311441748167) (lf 3227913)) (node (node (lf 117659959279750) (lf 945844441829752844) (lf 117659959279750) (lf 117659959279750)) (node (lf 16980091037) (lf 7748515306650433257508) (lf 16980091037) (lf 16980091037)) (lf 8523604047) (lf 3359055)) (node (node (lf 1315079681447624741) (lf 107763548586017) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 1044943976610463814) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132506789388489) (lf 7379409277394614468624))) (node (node (node (lf 7379454313395251101828) (lf 9371765736944066543656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221931) (lf 1044928581165973512) (lf 131403519221931) (lf 131403519221931)) (lf 8781650092566125297806) (lf 113643749955258445950812216)) (node (node (lf 26939175854093) (lf 9372026963314640552008) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 1125991176642805786) (lf 3825655833) (lf 3825655833)) (lf 8120901705) (lf 3424537)) (node (node (lf 50031738724379) (lf 1157516374034399258) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 137452510806052) (lf 17114325151) (lf 17114325151)) (lf 106390194915959185433296928) (lf 3342697)) (node (node (lf 1324087980348211239) (lf 134151828045857) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 130857454354536) (lf 48933166964805) (lf 48933166964805)) (lf 8389533741) (lf 7600977371862391160848)))) (node (node (node (node (lf 9463472261) (lf 7379517368183718068248) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 15973564449) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 130855441317958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507191877809)) (node (node (lf 1206988891270283277) (lf 7379517380278345973806) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288670225) (lf 909817294077853708) (lf 3288670225) (lf 3288670225)) (lf 50033618231379) (lf 2089087)) (node (node (lf 12147990681) (lf 747686057956655112) (lf 12147990681) (lf 12147990681)) (node (lf 16845873339) (lf 130855440957466) (lf 16845873339) (lf 16845873339)) (lf 138003676356811) (lf 3424553)) (node (node (lf 33537051025421) (lf 93469495533604) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 7748515307749944885286) (lf 1450145) (lf 1450145)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 13355835527) (lf 7379472334386467536924) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 1125976881783472136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 16779165898) (lf 114912724082829) (lf 114912724082829)) (lf 134705544077493)) (node (node (lf 7527046280383705464964) (lf 8043618185729653817398) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523892) (lf 765696608577994766) (lf 1523892) (lf 1523892)) (lf 14832804051) (lf 2105597)) (node (node (lf 14429708441) (lf 1107974028146950152) (lf 14429708441) (lf 14429708441)) (node (lf 8389107765) (lf 1125991177313894436) (lf 8389107765) (lf 8389107765)) (lf 14832853205) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 1157532867514368038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 9076843010646034153510) (lf 112713432342661) (lf 112713432342661)) (lf 15503777959) (lf 1144046259834699888))) (node (node (node (lf 110512261111943) (lf 9371783745845017919518) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 765703205245206536) (lf 95119232770189) (lf 95119232770189)) (lf 114912858300559) (lf 136905775440055)) (node (node (lf 96217938927759) (lf 8855419042361449857082) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639143) (lf 7231862351899992031258) (lf 12416639143) (lf 12416639143)) (lf 122609976631495) (lf 3195149)) (node (node (lf 10330573028833030774792) (lf 725164211931660302) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 1126007669988556836) (lf 8523341879) (lf 8523341879)) (lf 14967070927) (lf 3391829)) (node (node (lf 1315079681447624741) (lf 141300533116998) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 137452242419782) (lf 118211393167559) (lf 118211393167559)) (lf 132506789159081) (lf 9150341744470226436112))) (node (node (node (lf 9597722763) (lf 9150485872852442087464) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 137450363093000) (lf 96218744414351) (lf 96218744414351)) (lf 5436465169) (lf 9445854497302812229816)) (node (node (lf 44533509398537) (lf 9372081008709192351820) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825541145) (lf 945849390571601946) (lf 3825541145) (lf 3825541145)) (lf 14564384969) (lf 3293467)) (node (node (lf 6107389979) (lf 882794047985975322) (lf 6107389979) (lf 6107389979)) (node (lf 499769) (lf 9003056033251550101540) (lf 499769) (lf 499769)) (lf 2105567) (lf 3482023)) (node (node (lf 100617059377319) (lf 16778608801) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 16779165866) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735759) (lf 6198808653873847435288)))) (node (node (node (node (lf 1155205) (lf 9150548914451132366872) (lf 1155205) (lf 1155205)) (node (lf 128104447402149) (lf 1044950573076250706) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 1126015368851767366) (lf 120410416455883) (lf 120410416455883)) (lf 2007157)) (node (node (lf 95117487743115) (lf 8043618181331607306286) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 9076545758776975998988) (lf 11879702697) (lf 11879702697)) (lf 120410953392339) (lf 140204578824415)) (node (node (lf 14295670937) (lf 882794046778015752) (lf 14295670937) (lf 14295670937)) (node (lf 12819325083) (lf 1126027460527063066) (lf 12819325083) (lf 12819325083)) (lf 138003407855771) (lf 3391797)) (node (node (lf 12684861595) (lf 891802896977936420) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 909835987520634918) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3506557))) (node (node (node (lf 1122313) (lf 7527172387765978988572) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 765696608175341576) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 1126034061355024466) (lf 121509793800333) (lf 121509793800333)) (lf 1117027413064843444)) (node (node (lf 43432789811215) (lf 9371846809433940754486) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 882798994982993934) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14564368581) (lf 3350935)) (node (node (lf 12282224775) (lf 725157614727577612) (lf 12282224775) (lf 12282224775)) (node (lf 12685107373) (lf 945849391242690596) (lf 12685107373) (lf 12685107373)) (lf 14832804045) (lf 3162439)) (node (node (lf 270361) (lf 1157540564095877158) (lf 270361) (lf 270361)) (node (lf 125907840311429) (lf 945863685296504900) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642281) (lf 7822104113566684741648))) (node (node (node (lf 92919001325701) (lf 9371927861033094037534) (lf 92919001325701) (lf 92919001325701)) (node (lf 6936768500368374268044) (lf 8560036922513145774088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 113813078204559) (lf 1144050661371723958)) (node (node (lf 113810124955783) (lf 9372026955618059157562) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 765703206453166106) (lf 135802102669479) (lf 135802102669479)) (lf 16577650899) (lf 3162383)) (node (node (lf 14563877001) (lf 882794047180668942) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 9002902910864219226148) (lf 12819325103) (lf 12819325103)) (lf 17114587351) (lf 3408225)) (node (node (lf 125906229502117) (lf 115460130095137) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 134153975971956) (lf 127008023109831) (lf 127008023109831)) (lf 9150666052579047833768) (lf 7527055287578597376016))) (node (node (node (lf 10403045515) (lf 8855401018067335692328) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 945866981549686792) (lf 131403384971407) (lf 131403384971407)) (lf 7583965201) (lf 140204578660539)) (node (node (lf 82209907429036952849055752) (lf 9372081013107238862932) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 1107978977157234714) (lf 12416639145) (lf 12416639145)) (lf 16711885013) (lf 3408159)) (node (node (lf 102814874558603) (lf 111061480194074) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 1126034058268016676) (lf 1564861) (lf 1564861)) (lf 2105565) (lf 3342709)) (node (node (lf 127005875364007) (lf 1044942876494856260) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1126008771647684676) (lf 110514274869385) (lf 110514274869385)) (lf 140203773452463) (lf 7600761203478323494936)))) (node (node (node (node (lf 1613957) (lf 6641539521041959993372) (lf 1613957) (lf 1613957)) (node (lf 101716168319113) (lf 141303217979496) (lf 101716168319113) (lf 101716168319113)) (node (lf 927853687049044106) (lf 1126035160061362246) (lf 927853687049044106) (lf 927853687049044106)) (lf 1675405039931916340)) (node (node (lf 95117487743109) (lf 9150548926545760272430) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 945849389632077836) (lf 11879686289) (lf 11879686289)) (lf 119861130453186) (lf 9445881521099197104318)) (node (node (lf 14295670917) (lf 111061480046600) (lf 14295670917) (lf 14295670917)) (node (lf 12550758555) (lf 1126035157108572186) (lf 12550758555) (lf 12550758555)) (lf 9224371956933029675162) (lf 3408193)) (node (node (lf 1302559) (lf 1157540563961659428) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 130855441055782) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 9372080982320913285148) (lf 40134926082057) (lf 40134926082057)) (node (lf 95669055742090) (lf 8559982879317617229832) (lf 95669055742090) (lf 95669055742090)) (node (lf 990906280989769868) (lf 1126035163148370036) (lf 990906280989769868) (lf 990906280989769868)) (lf 69827109511255)) (node (node (lf 1216014782356914191) (lf 9150666024534118629430) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1548469) (lf 909835985910022158) (lf 1548469) (lf 1548469)) (lf 1761367) (lf 3514795)) (node (node (lf 100066162573446) (lf 747686058225090572) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685058205) (lf 1107978977828323364) (lf 12685058205) (lf 12685058205)) (lf 14832738461) (lf 3293511)) (node (node (lf 1319065) (lf 1098969579348983846) (lf 1319065) (lf 1319065)) (node (lf 8412670170696942895236) (lf 1107993271882137668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621357445551554600) (lf 5829873768000938803216))) (node (node (node (lf 110512261177481) (lf 9150368779262130241576) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 882798994580340744) (lf 1433647) (lf 1433647)) (lf 122609439662223) (lf 2039929)) (node (node (lf 7600842271574581174406) (lf 8855401035659521736776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577388711) (lf 8560036932408750424090) (lf 16577388711) (lf 16577388711)) (lf 8120901719) (lf 3408145)) (node (node (lf 32437673631771) (lf 1157559254183215118) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 1044946175231066148) (lf 12819292319) (lf 12819292319)) (lf 17114587295) (lf 3539297)) (node (node (lf 1026919682362613892) (lf 127554758180897) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 130855977959506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1024077) (lf 7527172381168909221904))) (node (node (node (lf 13624369291) (lf 9372080988917983051816) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 137452510576648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448465) (lf 138555311210682)) (node (node (lf 114908697043081) (lf 9372063014101892137072) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 9076680874462378754074) (lf 12416622745) (lf 12416622745)) (lf 16711884953) (lf 3260709)) (node (node (lf 120409073901723) (lf 1157552657918656538) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 111062084272166) (lf 2105535) (lf 2105535)) (lf 1777825) (lf 3277175)) (node (node (lf 1035923583082487942) (lf 1157540566243360838) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 1071972173189103684) (lf 128106595147913) (lf 128106595147913)) (lf 1144046262788341934) (lf 6641539518842936737816))))))
set_option maxRecDepth 524288 in
private def p22769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2894138809d04b5016e35686b111861acc46086af118a16042be8391071a1b7c2d985b710ce016c20a82310bce17942cc8881117207441d588a90c76186c496405b8d5a016c45c86ad0d66230435785e51189016e35686b311821ac446186df0b6e219c02f87db00c2204402d804f19e633c43d585810aee0e4c1c38cff088610fc1d583ad1a02095c4408087106234160ce8d0380fe003212bc6ad0d66230435888c30b6e219c3578391070e097412b81d10c75340635786ad118a1ac446188bb0c321acc4608391070e25342f3863b1102074412e4cff8d5a1acc46084770d62230c27581b7010a33f607b8cef8dc21aec388c6e702991b7e35686b311821abc46285810aee179c2f28881117233ec3888cef0886021405280a90fb620c40dc82930a5a0ccc67586df0d721bc40c94cfb8d5a1acc46086af118a179445c85e711021ac446187ab07220e341c382f105e60bb46798867102222a40e88cc302260974018809d813a0032388c6ad0d62230c45d86af118a18643888925125a163c31847118d5a1ac446188bb09c61abc46286190d4619a43c586bd0e221e1c35d86e10d6623042f288b90bce22042c0857707220e1c6788ceb088609741d6840703862884107863b03a2219a675c085014a1f6c0dc8cea99f30f2c67bc3a719eb315c39b4cf385e20bcc4338061102133c6148829310ce017c3ed4cef8d5a1acc46086af118a0eac676c5e5117133ae23b80f68f231e4c3c84ce98b020e4c1c88ce898bf317c2ea4ce9814a042a673c3a919cb1cd44fdc7030399270663e81ea934f1c044c2c7530e6522562e2858c84af1abc35688c50d62230c45d86190d6623042da88b70b6e219c0278061112a095c09348b180ee313a44ac6ad0f562254458807d001a281435685810afa2612458c895140a1ab43d585810afa0e4c458879900f200344c2c011003e24b44fd840d07d622da458c985129a1ab42bb83870726067441885810722212c09f815f02a222c408589c10fb601e404380d90466220244ac94d0d5a1eac2c0857707260e441c38ce5130a067441889a7001a01e44af8799020e212c3ed815f010e02d44588881046622524d3cce5129a1ab42bb83870726067441885810722000c008801f021627043ed8089117210ec22b80dd04de269a672c6ad0d66230435788c50f560e441c385e71102097412d801d19c701f400649c192be1ab42c08393072224b408480e50fb5269e00e89c10d5a0e441c689a7002224b4113820710cd338619182b098b7165c62d4cdf85c2195a66ec5a50bf9336e35786ad0cf533662d38cc099af06a40c24cd580e20032669c1e919a3011438286c38f1a1b0a63ac6af0d5a19e428b8c788e1b1c3463a83ca999f13546604ccd80663302665c07700193326190867a998f1ab42ad858482f314d40bc819c82fb0d640be81ae998b17343394cc3853a07441134cc187320f8a659c4811965328e65181928f3708bc116829d0f35329e2b786ad194d1e661bf856f035d1d560bb800c8d23159c34887990ea932fe38b82b6997b06f419c8355072932ee2c981de99730a5412d4cb387561032428c39708f6153c65988510b0a105c27a83c08c2b1acc2438614996f07c41134cb58d661852659c52f0a620f02655c41708c9226638f837490a311ec6558584908f214405c80b7108d214642880b5113132c611382310b46080a657c397077d32b60e8823099570fd42324ca987320f4c0064ca78bfe11a2652c07101551d7e360875e9947159c37887930ead32860de853f015206723adc6bf0eb6159a3cdc59703c11e663cd87988de708bc01a841289f713ec338436f89c614ac253874f0ea21ae435d87850de619a41b78192993f16441df493d86320b6415845d18ba219ca406c80d0c36202a49dc93d12760e5212bc29d067a074412b4c9d83260adc37987890e31326e2d1858c993300d40064c97858e084c0ef4c89872e322264ac60d0c01324e160812099230d5c193476d86661db2647c5a50b191b663be86d8991b0e6c2114c8b8d2a169432e476f8642090a1edc39907b51db6353852d06ea064c38f87930de11c8e355860906ea1db43b78722991312cc24e476b80e6093c05547478ed61e6c3a34c878b0215dc012800d002a003c2214c8587220e1c010801b04b9320e2c08393072202940834c818ea61cfa63cc6af0d5a19ec1908c7912d931fe0f481cb18fb1be43824c7b82a2048a63cc6af0d5a19ec1908c7913a9318e0378c6298f3043463c48f98d661ac447c4c798d5e1ab433c85130cf60c844ee46b78d6e1c3263bc70d079a31d635b874098e71354019814698e300540064c6f803a003245fc6b30d6216e42dd88be91f316e42dd88f898db005462447038d6e1c0a635c39b0b19260e4c18a1a98d30e6c00d84330781260e0868982823f047c0064c67804a00323a5c7530e95319610481ca98c7006c0064c61803a04a262fc5870d661ac42c0857d0b4210342ec46f98f1a1be2366c78d0d9931762cf8a26914f19144534c5b8d621abc628c2c30c6526564ca820913f11ad635a870718a20ac262cc06f005e003262bc78d0e55315610281e898a71ad43838c51859a07b2627c02b0019313635886af058a18ca625c06f1893008c0064c478f1e1ce2622c78f0e0d310e35986ad04e217fa620c3cf0815) (q (ReplayFast.packedGroup 6 0x27d41f689f88f171acc356878b0b6a1e4a3c5c6b30d5a212c473477b87220e3465646f38aee0e4c1c38d050245179637387890eb10eb625081228347020400640f38f1e1dea025c04b0b123132065c2dd0559012e0d180cb0022012c31d8c5b01e60dba1d0c1510289068e1cb81a2819718ec06583ad0bca18c42be8581081a0e82318c05b07de20c22f2c0cb075a15f42c0840d0c7624644fa89f907da0e821d6c57d0b02103435986b10d5e163c0548c510c610e8635986af0d5a219c475436f8d661abc356878b0f362402165c0750019032e37983990096185c31d86b10d5e1ab435185810afa10541d68811019620741658113022e1f6c2f2890311d620fc3f588f70b6a06d404283a106dd207635886af0d5a18d408a87870fb617942f480f311191f6e35986af0d5a24043c580f381e600323c9c5bb10f51e1e2cb81de81970e441c686b10d5e032c11843ad873215dc1c98391071a0e1c1d68231059600742cb81e1001a048404c825b00fa06721d6c5810afa105435886af0d5a1eac2f2890311d6207443f85b50f25012e00481a3004a1e1c0258811075a18ec1c8838d0fb600c411747db8b0215f420a87da909716dc43848118d621abc088810f0c691e1e3c3804a875b00cc35786ad0d62240c35989010b0215f42068787109623aa025c025075a00240d186b10d5e012c065c2cb0b2e18ca025c007000218ec02580ad0fd5012e35786ad0d62240c35989010b0215f41c983910096042443f802f019603342db840d0c0602a450f47eb8d5e1ab4359890107220e1c12e879b8bd222321d6c0090346000431d86b30d621ab42c0839307220e343cd812900620b2c0128227006600ac08483ad1102179447f479b8012068c31d8811004a1e6a3c5c6b30d5a1e2a3cdc03100021ac4357858107260e44019802b02121e6c2c786328f3715f42c0840d0d621ab41c6879b110223a443e87eb007a016a440c57d0b02103435986ad1102016c425887b007a1fa2440c6b30d5a219e2f288e6902300240d1863b059618bc08b802500622042425c5b500b627e4418c3eb1405204635986b10b0215f41c8838d044e204462f841490230e341c882270fb717943d5c6b30d6202a435688ff103621ec47385bb0f2700fc492478b8bca17ae2f5888a8f0f163c35886af075a047431946318d661ac42c0857d07220e34113840d0b46174a0d1c4bb0c61012e2c0839307220e3402581a3044d1d1620383bc8e870ea4389c9a703951bce2c78c4c8dbf01e462446c1836a3272027c5810afa0e441c6804f0de51af61928c788c771ab435988ed0d5e176c47745d98d5e1ab466443f1805a0032197c6f10f261b920d1c02d021103ce1c8838704ba01cc12c40a98bb2161c2eb405b923a24641f48924809b1ab435988c10d5e23140d186ad0d66230435788c519da1ab435888c3009a204417981b700b622dc27386b3118202a407980a50fb60a4c6778cea81e702a435686b111861abc46280f30c3622a4026881105e61acc460805b116e16d427384730b0215dc1c88387088609741cf81c303a20fc443387450522083c360871281e71ab435888c3009a204417986b31182016c45b85b509ce11cc35788c50d4616042bb86690bca1e2c45c86bd0e8602a41f880f3073e110a054c6ad009a204402d88b7006e00ec67487da809b013435686b311821ac4461805b116e16d427386af118a1a8c1c883870dbe18ec08b8111115220c419782ed0cd202a43c2825d0d72070c65f463b809a1ab435888c30d5e18ec46246df8d5a1acc46086af0346231231dc61b022e22a20d1c5e7110103ce04286ad0d66230435888c300b622dc2da84e708e61a8c17986690f0e1aec05481b70dc220c405187db052603da054c0850d5a1acc46086b11186016c45b85b509ce1abc46280f30bca1f6c05288b8809b1ab435988c10d62230c02d88b70b6a1abc46287ab11761864026801f077e327c2ca8a20809b1abc35688c50d62230c45d86b31182016c45b85b50f5616042bb838d0bca22e421c844300ea02142f38881014a029c05487db1062068c17882f305da219c40888a9001a01340188cc280b71ab435988c10d5e231402d8cec8c63165404ec01f0781016e02d80370d5a1eac2c0857d0aee02741d58cb30872110c03a83d5802e0f5204ec6ad0d66230435888c3013a219c2db82f100b600dc35788c50f561a8c2c0857d0aee22ec30c84e30a5219a43c286b90e9e179c44084a7073e10e4221840d00ea029c1eac03300190eb62c786b10d5e18c212bc0170019027602d80370d5a1ac446186b311821abc46287ab0b0215f42bb838d0bce33ec4408ce90fb6027421c8443082a103403a8085014e02a42d9883104ae03cc30d88a91932330a12bc6ad0d62230c3d584df117a0f5400640f38d5e1ab446283330a5a1acc4608477052606e435888c30d460e4c07941a38d5e1ab446283330a5a1acc4608477052606e435888c30d460e4c30c84e301e719a43c287870d721aec37886e10eb20644079856702b6068c05987991095027635686af118a33ec35888c30d460e7c1d588bb0c32138c294809d0b6619a43c286b90e9e129a04ec6af0d5a23141d588bb0d62230c30c83af075a1acc460805b006e179c44087ab0b0215f41c8838d070e104c118822f006a07442d782030c76) (ReplayFast.packedGroup 6 0x1b4000806a829f06d4177814e8bcb0a7c08345d38aa21a822e2c893114e227a208c2db05620d6409f440f881e15ec208456188f232aa2a2c4810a621612273c6ab0c11138e244810689bf00542c88744894f13bc2aa847b0b0911d601580d888e3007465d443f873a12d424e43e385e613ac2b385e502950efe38681ea86e309bc121436f8582032a1b5c01700e600321b4c2dd028d0d2600b8126865f054403142ed886601d405642e98eba1b8a0a6c1b702990ade012805a851b007c1df41a7802200320c9c113001906362c7859f0b1905b6038825682cf007c006413389aa0502096c3990b0215f41f183dd01df168420a40ed87ee01a2073c0e7107620d40b6882a81cf039c427816111a903a616282ae81cf059c0af885680c316542c6404f83ca26e2025c04b004a0e1c027857707261ab43598061107a012c008819d0f5e03bc006404b81d2013c02580e71299012e025804f0aee1abc358858101da18d425d844281db1ab43598061107a013c2bb80ed1022012c3d78581023a04b401986f3087d04b635986ad009e15dc030883d023a23d419780ed0d6223fc408881b05e613ac02580e90f5e1a8c2c0857d08860e7c2ca84a7077e1d3c20986b90b661e1433440ed8d621abc08c811b0c69039e02586ad0d6616041c88393009e042c3f480e90aee24b4072895f01ce007c22140e78d5a1acc1c9804f0aee0e1c030883d033a01dc3d78c4e8097013c1c986ad0d66012c074894d0b020e4408587e9125a03944af80e701d903a635686b300c220f435789010d6223fc30c861b0265039e2bb804f070e0e4c35686b300c220f40ce80770f5e0e4412e801d189d018603086b90de2039c35686b3009e0e1c1c880e904ba222c2bb8581025a10fc3d78393010e091c3f4899102160204643412d81d2013c1c883870c7609741b7412b80f20032077c5810aee0e441c3807d00fe096c21f80ed86de18ea074c1c300c21ae438b86af0d5a1acc48083330d6223fc07482c1115903ae03d800c81d3186c17682b681cf1ab435986af12020ccc29681b50325018635686b3036a1ac447f86e500c2206c27582f30295018602786ad0d6616041c9839100c21fa40a8810a80c31ab435886b311fe03ac47d84df0eae1bdc35789010a5a06d402786a300c20da4174804d025a054442c85450ace069c07680e9120d01863c286ad0d66018445686b111fe03ac47d84df01ce1c7c3578901066606d435183750d7e199c321804d025a21641a482a911ad039e35986ad06e20a3c146887b11161ab435886b311fe1a8c35f815101ce19a2075c6ad0d66018445687850e3e1abc4808333036a013c35888ff0d4616041c98391025e04d442c804d05d20d341ba86bf02a2045c08588f50fd2138c147828d0cd221ec44580e78b661dea030c71f0dee1b9435786ad0d66240419981b5009e1ac447f86a30b020e4c1c882ed01de206c095856109be23ec097813510b201341a68375034e02cc08387e900c21acc356836b01ce069c097885880c31ab435986b111fe04ac27388e709be23ec2b086e501de206c176871f0dee1abc4808333036a013c351812f026a2164026834d06ea069c14780eb10f60184483412b8d5a1ac435988ff05da1abc480861b0d461e1433486e501de206c09585b30d5a1ac435988ff05da1abc480861b05660ccc296818d009e1a8c2c0839307220e340a8810b0fd2022431d84710f1608c40e182b70e321aec3ca868288e316042be8415003e0eac094412b8b661ab435886b311fe0bb435789010c360ccc296804f07220e3436081510386241c118820d10f503be17681b509d6052a027c6af0d5a1acc48086b111fe0214077881b036e13ac179812b0d5a1acc00b804f0f5e17ac006432f8d5e1ab435989010a5a14a441e811d11e907c63c486e6825720f42968631065e052a078c72106e9013e027802b0b020e4c1c880250211013e01280f10d5a1acc3f480ef103616041c8838d0066013c473803b005624a4238822f03e207d4653812a88e31acc35886ad07220e342ce85d30b2632dc2ff404f80561acc07880330afa1604206804f0b8a001c000856f07220e341bf812b08ca329c21981f104fa02bc1278226825703c435686b30fd223cc09588a50c0602e44ae412b8d661ab41c8837f03e217f414240f18d5a1acc3f48007000203bc40d81b7010a21ec01c828f004a1eac23886bb0dc203dc078846f016623cc654812a88e300e435686b10d6623fc17984eb036e1c420c8c1b719f904ce47a811d115904ae35686b30b020e441c981090fd215f42b7846f08ea11c447988e70c761194219840c81df021435786ad0d66240435888ff0d4616041c98391032204ac0128131026600ac3c98859009a196447d8109107a06cc174834d09be151432187e90a5a0ccc3b68ca301de24c20c8c085002e1acc35687af07260034037807100ea17ac3cc883d10b2064435fc6af0d5a1acc48086b111fe186430d88f5022e22b20c8c6af0d5a1acc48083330a5a06d4351879b03221bd435f87970d051e6e35686b30aee15bc0b088fd18f214823c9c6af0d5a1acc48086b111fe044440888f50c321ab435886b311fe04c4099804d0cb223ec3218a2a8bd71abc35686b31202026c04c85eb0c751ba63ae86e887e301ec1f846318666064a02dc63100b6))) (q (ReplayFast.packedGroup 6 0xa142fc804d18ea1bd402582830b4e0e4c3cc85eb0b1615dc2b781db093e18fc290841f0e4202cc2f5858b0d620e4c2c08391190e04241ec83c514110f6642a80b70fc90a0e35986e5050616ec2db88da85071acc35888f10b722372096c5c503b5013e027812d0b4e16ac513412d809e04b42ce8c5c825b0a0c09682e10b6104b6027812c8763082c0f54283809a013c35886ad025a1d142d8412d809a31d42d28a2c809f013c02684d5006617ac12187210166162c1c9831f0f3204b402685eb0b160f5c1ec86450935074e28a8422809f013c2ce806b809a31d4514404f809e18f42d8806b0dea16d2027c5d90d7e013c2d389bd07261c8405985eb04860c7c3cc804d009e169c11f858b143e074c01984d5025b050400683dd093601641d8812c83a71c842d380b30bd6162c35883d107b2074c025800d0c7e1b9c141820b041224a400989a48eff0134391c6af0d5a144c33c404f8bb2013c4e247198ed21dfa027c5d9009e288a035c5d91445013e1c98721016617ac121831f0f32013435986ad0c7a16c4301823f0b161ac42c0856f072201ac25f849b093e158437a804b0f2e18fc32280250212016c0274645801a04540a045c58c8a1bda141c843016a1f3a035c721016618f42d885eb0b16161c35886af05061bd42e282cd026a0aa409e8633001a1b9c0358c8500b6013c3308a05125a1c1e10583be8dcf0e4c2c08391013e041a2e2c04b0e4202cc35883930b020e4437b81e50c82210c05a87cf0212009437342838dea076a026c04d0b4e279402685a703eb176451441d38b4e16841e883d703b6287a026c04d0b5a1c1c2e28721009a16a42b780b30afa16b426e839106fe1c1c141871903ea07cc0e947198bd6162c2b785810e4202cc2d484691422107c2d18a1f0afa076c20987190e3f009c00647198b0215f41d7840a8e0f176402685a9145116d635885b48dcb1acc35886e48b8b17144f546f18a3219e215bca09056e28b228dc6f11385013602685a513ca1c84059837f072201342d282850ade160423485eb0aee1764121831f0a3e3234508404d809a146c4f545b58e321c7c42f85b510b5146e02685d91459013602689e5009a15f42b784dd0b3a1bd419485c50a351bc64d984c5136d17164ee84c5139d146e0ed89e0865317ac2c58391071a08a4378822e83b71ac42e28792809b1764514804d0b3a0ca414881db06970b0415741db8b0e0e441c68233055207840ed8013045d0ca62ce804d0e4202cc2f5858b0b0e1acc35685810aee15bc1c8838d047e090c3b78603049e0c7c232851f0842110c01083290552319c11781de86530134148c2c1055901362b78721016617ac2bb839106fe013414285f905220904190831f0a3e1f22148c3910e4202cc1bf804d050a16742fc825f0afa15bc26e85eb0b1615dc122823319b60ac416686f5055e0acc3eb851b083e320c14887af07220e3411485c513722684178c1ed0e0e1e3c37d81cc85230e441c682290d620a4419484c51366280c178899886530e441c682290d6228644db899f05e3012c104878485231acc35886af0d5a236447288df11c6238443688c70fc611b42db82f105220d2c19481b90e451f5e2f587c9991a28523d7ca09056f131450e404d8bd608fc121876f063e013415482b70d7f16745144057804a319c02b8140856f1c84059856f0aee147c2f5858b0d661ab42c08391070e16c430184650842328415b80a704b9171635885c511f21afa15bc5eb0b1600340988120809f215444e80b50fc901362f5876f04860c7c11f804d0b3a260a026c57d0ade137402683930e4202cc3cc86b30d5a16042d8860308ca013c0008146809f17ac2c5856f0aee147c21087af070e328439080b319060e441c68229001a1f5c02786f70e9d013e15b86b10d5a1f24025804f10e11f5e1c8838705da09723d7c5810afa102c1d587ae8f93190432288e08f5f161c1c8838718d209723d5c09f04b91e4e2e288e10b6e21b2390c7210d5e1ab466487928f370c7c38847938e421e4c4b047978b16161c64283bc8f2b3114396479394521acc35682770c06117450a47398f1e1ce41e6478b822e050a3c2c63f10dd1dee4ff810d12e51db64db810d12cd1c6635986b10e31073e10481ce8e8b135c32c472193e21ab435787450cf5171635985c483a7162c2f5800d07220e3415681fb03a61c823a7ca19021a25fa3a2c32318f1171643b88f911bd012e35886ad00961e2c2e285b911d11c860088cb08e3f16dc2dc889c8e33228c42e85bb11351c5e28a849e8e230b84158470d85ba0ac237bc6b30d621bdc45f88b30b6e22d237bc6b30d62218c43285b510c11bd62d3859d0bd6162c2c0857d0816104c379c01518cd1bc60098c668dcf162c2f58113801a0ab4089813e8dcb21cc43a85b510d5171635886ad0f1621f2026c6b10d5a171402686410c7e2242026c6ad0d621714026864311411b8e01581a901c11b0663b81ec8d7f16d443c46bb80320772333c00f18cd18c62c5858700360ef22f5c6670c61119e2c0856f0bd6119a35cc3e907491a8e10a81dc8cd31f5c3f380bb0f91199e35686af1992020450a463b858231822f5c5810ade17ac2d384648c63275403d86190d5e1ab420d867913e118662f589e48c13211c3f045eb8d661ab41c8837f0c0617f42d4827c80db) (q (ReplayFast.packedGroup 6 0x1b5439a477f840e07223bec01f07791dee2ce8775872e16442c6477182a20044034476d87d20f2a399c7330d251dae1f683ca8ed30fbc51d4763842a076230fc6610c3d1d8618782ae8e531664394475f859207823aec0e501251d6615986368eaf0fac1e5475388fa0a9465a4751841a07223a7c10d16091d2612f86070c011d1616e8ce080c30e5c030473f821a2b6a399c75b0f391cae19182ae8e5300840f0472780e206540c4472587ee00a40324721832a005c09443e3836e0f8a38ec04d194d053e272814e81db005407646b18d6233122e8c6b10ba11a4e352869281ef06e407b414b836e052a341c6a70d051c5e3ae87488dab1c7436a46cb8e3a1b2a377c7530ddd1b4e3a986d28d931d4c364470f8f121d4237bc7690ee91bb63b486ec8da31df436846f58f1e1d8a362c78f0d891bc63c687708dcf1e343b045678eb2159a372c7570acd0dd639283748dc71acc02686ad0bf91b761cb8c6281eb06e407a45618a9e15822e9c6ad0ba513ee35884fa8bcb07042f244e38382138a176c01b05d902761cb809c8d7f00cc66746a189ea32ca0bcc1bd02f105f60dd817c8d3f0bf4661469d80321daa346c397193d1a2e00e8c9682170704085410583820412081c1c1020504260e08108877b0e5c1de41078382041a0cec1bd0339107e1cd841e8c271acc30946118d6618421ddc39707750f061cb83c089370e7424d4499873a12621f0c39907c10f761cc83dc87bf0e641ef449d873a127220ec39b083910861cd84208d131abc34646738d6219ca343c6ad0d4119c635886708cdf1ac4337466d8d6219b2335c6b10cd506be0dd81ae8d0b1ab434f464b8d5a1a72320c6af0d1518fe35786888c331abc34345eb8d5e1a1226fc39709bd175e0408c8c874300941d045d58f121c3a2ddc4450c0116e61ba85670ebe1c9a2dbc3750e521c9a2dac5a708c200bc660457d841207aa143c0770dc50a06140837b050d146e25083a6893f008c0d344678792108e62386fa87b3005c221437180f20dc21e3c07d063e090a1d1c39d093d0da60188368872733d41e5438d84de00b41014329863e0ac2025c04b03e90ade67b83c8851b33d41d24283859a0ab20fcc04d0b19016e35786ad0de1012e02d879b0095076e1f481c789460e9a02dc6ad009a1acc2fe85ff04ee310c2b781c70b021194040839b00b5071e02686ad0d6617fc13b8c43038e012c2c085fd0ade1194040839b063e076c28a82b1093e04ec0c541db937216042be856f07220e3426e851b00ae08bc20981da838f013435686b30bfe09dc2c085fd0ade1194040839b1886071c02dc05b0b19071e2c086ad009a1acc2fe856f0bfe09dc232808100960c7c12085d904be1114122839b009a163415882af059a0acc0eb81f91406266410481ed18fa071a0fcc2b1059a0e6c36084bf0e2e0ada035c7530db9012e02685810d5a1acc2fe856f0bfe09dc232839b0b1a0204621804b00b7164c2c88057009f013435986b10b0215f41c8838d044e10342eb404b809a176462189c50b021ab402686b30bfa15bc2ff827708ca0e6c2c6804f0096016c31782c10b35016e2ec8a09009a1ab435985ff04ee097c15682cd03da1c2c3a9873f0bfa16042b7846501020e6c02584450792016c02bc01118cd012e02584b3009f013435686b30bfe09dc2c085fd0ade1194040839b1886097c025858d00ae126c25f806b009e07de16082c50b35013e02686ad0d6617fc2fe85d904be111415682cd009d01ae00f85810afa319c20983ba80af16042b78465073611142128561093e127425f84a10766015c4d989b9135e0f341f4873718ae0e8a02bc4a1097e015c15682cd03da1b0438589f50ea61ccc1d4405789420acc08f82c1004a016c02b83c7140626644fa82090e85015e39b873f0f1a1d4c395870b074626540f4404b809a1ac43568cdf0b021ab402686b30bfa15bc2ff827708ca02041cd85770bb2147c21083930f32310c2be8391071a1374025806b00ae089c096c5930b1901ae02686b30d6216042be85d70baa1644643840c8097013462186ad0d6617f422285ff072609dc3cc85d9145a15f42b784dd00961db4166825f03da1c2c3a9873f056e01aa025c5810afa0e441c68147004a08bc209874f025a012a035c3cd0ef50136026806a83a70044113404d809a16742d48328809f1b04504404d809a1c840598619009a1c8405984670efe013a089c11b0019013e4f8804d809e16a42d18a1f009e013414685af0ade160439080b30b5211a42f5858b072628440e98799050607dc0fc811285070e4c39080b30b1617ac026804f0b5e15bc2c085a908d20a0c50881d30f32107c359823f0b6a320c05c80bb0f961f1c2dc87c4851b16bc2d185eb0b1616042be840b0826009c638404f809e17644e2404f809a31d439080b306fe0e4402782850b4a28b40268c750e4202cc1bf8391009e0a142ce8a23009a1c84059837f0722013c14285f90bd6162c14681d30b750a362db84bf0e4202cc1bf8391009e0a142fc804d18ea1bd414185a707261e6412f85eb0b1616ec20f8423190e125c14682cd03da1c2c3a9873f07b228222e2c6610c950f661e583ed12690a3635885870b021c8405983930722042402585a70b3a162c37b864107b20a3402d45bb809a31d450a45b78e4202cc1bf8391009e) (ReplayFast.packedGroup 6 0x85c2c98233107607f4000835503be0bd41ca4613849e1aea23ec47d0c2608fc1248cb48d7708fc12088390d75034e14c80d3020d26ce1278442935f154433b864a934f0d941ad804e934b0d741aa804e932b156c1b0864a853717f4302829b196925ce4a685d707be3304481c54d120521ce2ac88728d77006412786bb12e626540f049a180fa0902372c6e50d05267e12f823e932b0cd44ca4999870e08fc1ab8995852e0e524c8c6c50e5a0e9a4c1c1e105fa07724bfc013043e077a4b9c24f00321aec17e81e092db03940224961802608544b04967805a16a413d820292c3077419e81de92bf136c0a2495d806a33024a6c081083d252635182150883161c100443d888215d421e476380261d8a49ac6570cba13c433946cb8d961cd2498c3eb074924b6181813e8433009c10c81fa90eb16bc43a492991c21702492c54f0aaa0e8a47ec07904de00b42d488fd06e1247628983a29233090c19b823e920f16a4302490389de1512480c5af006a07fc47d824291ff10c41fa858491fb07fc47dc23f11f30d5447bc2f711e9237e12188f5047d05f613885a911f2237c1ac817d047e00c410181ff05aa23d246fc2710b5223e446f824306be23da47cc55d0abe181247bc07d035d23d614e8337072923ce0fd8355048523be0e081bf004e004c47741f5837606fc0fa48f1837606f418f818291df085403148e9838206ec47448ed803a06f40df8c9291d70c8428f48e984de0362449c5ab1125239e00f812291cb06f40df81228c2711f42f9829b0c25238e1f485bf07922386640876491bf09c42d48243000e080a46ec02519a9236e27688d98aaa161242fc2e110be19623a9c5ff0c0a1d4c0ff48d782920b340a248d58a2610823d5c29f0f55234e6228c470796190c0f548c78ca21302417c4f10ce11f462ce878e8cab135c24d45d1860a1742046c55706c21954325408b848608fc19b829f04b902260458089011a1f42045c82f01161f0a454c20b0b8222a40f548958b922252462c78f0d11230e0cd88c1802e0482449c033112522862ac817c90bb13fc33948518a26127241cc073047e0d5c120481d8a6214dc24e40b1816202b414f81088097012c42e47c9809620723bbc04b0f9115160258544894f012c25347238096214238ec04b197916160258584872b012c1ca4713804e31ba371c425088a107a35ec62113f61dda359c713074d1abe22283c88aef085410041f988ae3232025c577009607e2348c54b06a61a42356c4970a3918be19282408bb3082c0f44581859a0efa2bbc9d50bb228522b7c8d302be20e2025c04b0d5a1abc2b7867b142915be025856f0d7a27522b7c04b142907d616e813e80b700d4100404d930a0e9a025c1f51142012c026810d12da016c4f843b98bc60ea20fac1f513c901360268a1b1142012c4ee4391840e0efa1c3c0810481013e0408242809b013c02686bf00961b8a089c0750866107a027c04f070e044a027c5890746126c20d8387001a0ee4027837f896a126a027c5890746106c1c3800d0a2a126c2b7837f0c8a00740088115035e166c0a2845705ba013a1c3c6b30b0200cc015803100960e4438e41138b12044c1c388c1022e230c0c94387822613540258723009a1acc356838706fe15dc317849d0a2a0c9c15882dd072217fc02589e4822713540258723070e0dfc15782ad064e04ec03f81128aef0b042bb48c3883612722bbc04b0e4616242c08577070e0dfc2cd88c305ba0ac4193851502da01fc22184209187012c2c486b30b020e44027871d00f6015a371c6e313c923062c48387003e12cc006849d024601d40bc48bf84b202aa45ec03507c11aee12786ba9177009c009821500d11a8e00986a2917300cc1ef48b7897632ba45ac20903d11b0622286c0916708240e488ad98fa07a2454c6b70ecd229e16688a585660ab21c8c04d0d661ab41c8837f04fe09f422e85fc8c8f19843234113873614540c281130939228e67283a49143013435986ad08aa17f244fc3990052069a44ec0110dbd1b963c886e4906320c42e0489b80fa0c94121489389b63302448c9c10391037e09d80de911b1b2c3a046e1842a223207ac0f505e613ac37081f1029907e61cd81f8911b009c0ff428d87d20a32445ccf507910a3614683c891030bec338487f800e000c0838105054601a243ec19d067e049a43dc53b10f30ce40ce48778a5e148243ac035040521ce1b181ae90e313d427683da8b7b19842de486d85ba07ea433c4bf10cb128424d48638a2e0e8a42fc6770561217619e829507291fae2d383de8e8f1a0433d85330fd5139e4a4894707291126224874709cd216e33085c08c3b198430e485998aa077242bc4831969215615e87609077168c41d484f82a2049a425c3eb147d210e26283ca907f0e5c2c6483d88fa0f7a41dc21703fd20d616182ac90630f9425f83e0903b135435f83e108f62072415c00f020d20761f083a307f61f2240dc67f0cf60d842e948118d0219e419d86888fd70d0434444c185f619ba1f3c3e709820f2a3f4c4bf07951f9e26a83a28fcb145c24e47e1895e12723edc39d0faf16742c647cf873a16323e4c5050a1a16123d7c67f0d120ddc343479b895a12723ccc4b309351e5e36280428f270434567478f8b1e16323c6c4070d191e26102803103fd1e160868b068dab)))) (q (q (ReplayFast.packedGroup 6 0x1f22220c215088114b62cb87868a5702044cc452587e623fa045c0810115148e480887487c71aa41f144eb85ee27fa274c00f11b9139613688f288df00b4637422d8b2a007c45b422b845a0e24115437591fa259a1b3c02712910d4e03c88e882fb06ec0be435184e2241a076c02901d90c1618286b0831f00c40c7416986b605a21a6c4f718bd0cce03c8c5a826700cc099433180f624da196c5af12b90bce2d08a0885df0d9c2af42eb8b5e22f2174c07d11e10b9e183885c852713c4463428f80fa18ba145c35b135d08c646985c0841f0fbc1d341e788fe041a0e8c0810841069650a82ac834314942b485228323001c0a883a1114204fa0c7c5ad05ca080a0c6c2e1055905be14b835d03de09f20b5c587085a0ef423d841e82d319dc2a8868482cb06ec0df80010281058e03a8420829f134c1d1414d88ba323207bc4b1093903d62c1857907360e5c21c40f1870a0e3c476825881cf26141d683a8807300e40dd81bd030e039c078898112d6175c2fd804e81e306ec0de8187007225da073c681007206ec0de8187131100e6073816f0071039e01c81bb037a039c0b2882081cf05ac01cc1bb037a058c4268039119e03c41a9835101ce05a444b40f1837a058c41981bb109a1eb42c1838f0072233c3088cb501ea15bc199852d037e204c07888d109d60bcc07b81c10fba06c40a680e70a961a4c3ce879f0eb616dc237828b119617cc44b414d8b060e3c30881c10fba06ec42681b102d217bc44b88cb0516152423785b881eb0e142bc87d10d1100e60df8163102603c446884eb05e603dc3d681bd106607043ee81bb109a0e2c0d883850af20e3c1498477029a15bc34480f5029e0cb4198818f1156220c0c8862b006e00e443481d10d3e326c11840f58f5a06fc40981c10fba06ec42681bd06a606841a8834d01ce03d444b88af031a00dc01c89f910d1053e14981e6829b0a4c27582f3066605340d281e682971ba40a5414d8a5a11dc1f140f181ee058c3d681bf102606f441981c10fba06ec426857f071606c41c28579104a03c417782e705d621a445788ab0b9a193446780e708ee152c0a686890cde17442b7863d119214b42748690829b06fc40981bd106606ec42681b10c2e18a431288cd0ade14ac27286e481ef058c3d681bb109a06f41c285830af20e3c35586a50d4e233c073856f0c2232d42f688c481e3058c6308825051e06fc40981bd106607043ee81bb109a15fc1c581b1070a15e41c78375113203c417486e9029a1e442ea88c90d0621a401c814f119a188c34486730ade16cc2e5820f119e070c23b85e701ee220c042825c8d07058c6308825051e1a0a630c7ad037621340de8353069a039c32688ae904b06f40b18833037621341c28579065a0ccc45588250add1a0e0df8813037a20cc0e087dd037621342bf81b106ea22643748791029a23242e88623119a13940a5414d8dd213a40a646238c2e188c2b7852d0d050a3e0e087dd051e0a4c43485cd119d209631286888c9b15fc2b8838b06fa19343388c61098105a62c1838f0be218420a6c03b0299058e0b18168831b15c41be818d18c105a60dd81bd02d220922e6c583071e173465a4c838062080245fc38f070a06f40e088be98fb0a5412e4c79861a0aba63ac30b055d31c62c58023199501760da81b903661efc02e882298df09bc0ff4c638a6a0672630c7d10d0d317e18086290ce5317614f810a98b709dc1214c5599b2240c3f5462187c211ec66045e18bc21882628c42108f23232626c6f50df5312e18f834a9893000c66b4c43863e0e1a2afc55f0c9509ce00986de84cb09cc132839491ef0abc17a82b081df15ac2b68cc101de0f723c3c35503c223dc3c348db88f220741d188db09392b3e25584cb093128ee0078c4a945b167c3ba4a2b848e0722514cc7d03d9289e34a8cdc944b0b0c3c34a238b5209c43004a21897e050250fc13f028600cc26e4a1d8056036a4a1c5830af21dd4221493b92420fb450b4937838206ec017845701b522b61f2806490c3081c456877e83e325c41f5890a826706ec0df813283a7005c0e941e7829607c407841d383a600040fa41d3803e250c000838b038206ec1c2838f06fa06fc49f81d300da241400e893b040e1f344208861126e286c0f34937837a06fc3858705130a1be41d381cb09420acc09248618002000c0e081bb126d203e0e081bf10c2203c01c87d894370b3409f493784be02d406c893683a70e2c1c7801d03a528661f783e91235034e23f80d2942b0bf417a820094230fbc33083a713ba1702238c2c108e11ab6297854d0d5928261ff802907bd2816031806909121792501c2ad066a0ac24ffc38907020bd412d81d893f701a403184ef091216124fcc2f7052e07bc11749f593ea0ac41ac81af13e313444f849f586be04ec0d789f18aa60e8a318c4330c6127ae27a84ed07c1279629a851e93c3094c12a839493bb26143b2483d80f6115c20f46158c2a20f465a49d58b5a16324e7c45d083d0b8e01882e304052716100835d05ea012a45dc59903bd1106013801311760bfc17c844103bd22ee03184e31175270e30c86890ad214cc3438680937b0d9c2af81ae8c8314cc32049b9847e000c00389b903fd1d4e2d487529373161c0ee46bb84921aea4dbc2170b26000c00381dd046a20ea35dc24d0b46) (q (ReplayFast.packedGroup 6 0x1ecc07f8776903f06d40d9881e98f306cc0da82af159f21ec40fc52d103d20a61578011073a04ec4fa849b147621ec413c151024101261ce8acf055e31e43958049087e0e8c24e87e113ce0a4c31f813b0c3706d40d9880d0222207c414861b104d20360db81b3101a1ffa567c1870ddf145c4f6418785520e8c24e811d0276061a028c1b7036a06e40d987ed00a21efa296c2b3055a0abc1ce852d1222004437788e305a205444c68127024212bc19c81770e3a067410e825303b114b615982ad059a0abc0d886ef031a0b744c689e91352007447c852d0b32164c4f389c713be19841f788a8830304c40064049802206d40dc81b3030205ec0bf800d024201243df46ef85660ab416682af073a06dc0dc82dd135232ec0f5870b0d921bbc0208911196e0ab41578309036e06d40d881b9036625a40b88501002205441d1849d19322b3c3f081210276161443d80ff0f6532ee1598205040e24440128cb711c600440a8812100c6049c04a887a996f1cac4f648e380ae2442146c209051a17a4471443585ea10d242cc00110b11f7617a88330fba1dba63ac073067a31d2169c2d305760ab2659c27905c532b63648985008e0e9c0a48cab8942049a654c025002205445024c8385ca320a653c121024e14ec0ce4ca38b42163247cc2ad055e077c47c81e098ff081c63f4ca18202088c204806c993f05fc4fa495d84ea257264ec081062a09b412148bb804222ea64cc4d107450b6616c81fa8f231a4c3c84c93810208fa32ac65509ae0b843c5818c8343324c0d04c95859e00c464a82ac992f00cc35348d180fa23440c14c9585a20bfc09f4c938a3e14c44a64c878c0a180c2ce8cb4990b0d7c15842bd857a0aba4dcc211137131be01681fa85df06341774c6186160aaa2a0c541033921b6018886c98bf01f46334c5b854e041a62cc3150642192a4dcc24904c626e2628c52d055d02c6056847f019a02c22f6c5ed08411e4627687909207240c6574a0998a2331c64649038782240c24e49ff8a9e1612462c2cd07410886110847081af035c0c5439187d60e42272c02709c9114e03a84528a9700cc2a54217804e085a2bbc5ad0aed17ce04085f288830e2422040098b2600223afc01d0ebd22662d48898916f007445b47ad80e61eb22afc0730abd1c9600a87248e1f01fc38745df80fe23121fdc5a107f517462d085de86eb16ac2e8435386ea00b41a941f5806207d24e2c07f01022b5a4e1c39b005e03aa1edc4fd07b526be0ca818283470e6c0d1499f873231624ccc0750d4d259e13885a903fd11f623e85fe92bb099c1ca4615854a18524a4c08d0ea51e563ca820e926f0fbc106896c925b082444848ef8102161c13b845d047e18044a682a110ad1e1e22a8cd883bb00b41a981dc8c27168c10d878688df01cc30941dd80f211ba004c005001207721f8c39b07e122f61f481c9839232044c288bc89cb258447782150d46092427248b3848a22ca426c2b3109924961f48209077d13962728394809b0fa402681c883bb168c0ee41c98e021c2c0e449078b3e31aa480c6b7039123fe3b285c091fb0a8c114468b8ebe1a2c1ca48fb88560e92479c8330ede091412f88b291e31c2c0f5483b833a04923acc65f0eb11d7e126875e842f23bc10b452384e2148a0ccc19901610a5612781e0842f258437082150d4608040ef829506ba28541ca41dd9076085c0ef89c503b923a61ad868691bb161c26d865a91b703f41ca48d991aa0732228c45f08a21612387c5190841072610481c88c5718ac33d434598fa0d1433d444b88a6143c284844a88a732342298420894b1c3c25248d58da61c02468c3430481233e15181e6919b2ce42cc8bb8919710ac35c48c984e2063a463c22f03b1231628c8c8c91170fac44540e381c6019a45ec3c90dc61ae22f9c58708ba0ccc13b8c8d0cee18120e4c1c90be622d22bbc2df0aed22de10f82c703b122be15981ca88df161c137838d08de23ec1b8488b911624c2455c3eb07911abe62386ae9143270c40d489984e2080a44bc54f10ed220e0ca8122889701d421785850896107a43ac587192921a618a82b106ba090a19ec30b067a090242ecc8d083e1534298851e88a7114c2174673860219ca055c1bd038202aa426c205039517c62f880a890670c841204825848a0e1a410c07300ad1896039862490270acc2e546ab8b0e1aaa3eec35d00951f261f586b28f5b005c0cd825101551e7e23d80a8886b0d541ca442f885e10d23cec3550f39131e2c384c68f3b0d5c43a44c7898e27ac24d4791991a314446c42d580620b5449682008f0f009c100475b837e06f409046e985ca0802372c60b090202a235ec5330bd51ac649284648d571a5432b46a984e207fa353c455191a315420f46a587d60e9a1fdc03307f613341f046938a5e14dc2104691899612ac24d468580ea1134217841e8d071b0c39b83ca8c9b04d4156462f874e33d4421462987d633e2312c5890ccd188e19082ae8bf7081c3bf81e90be709144cf45ef8a2623542f6c8db1919179e27b849a8bc314bc2c245df80520ffc1f045d5863e0aba2e8c4db00660f822e6c795074d172e2e583a90e6a1cc438186f70bc207322e5c5e30bbe1af22dcc491074d16de166865f0cb515be1f582070d6510d621a858487b713cc1ed455f8496099c11f454b8b42) (ReplayFast.packedGroup 6 0x6ec3ec888f016a2122392c8ed1339179e01581c1037611d42f380da8ba707040dd87cd016e2102044c1c1037e174a043c1c1037a022441b87df010e221238fc1bd037e12cc47342ed92b624844da83c30afe15c41c581c1037606f42c1838f142e24ec209822f04161f3442080e5016e251c43582ed08c91c5e25187c88e2b081c4b146c180221ad60e081bf00c60194343c20507ca0efa2f4c1c1037e00540318065080e17a233ec025028119ce49784d71241194e0018571037606f42bc803903061472304c1bb037e194a296c6090a5a27ca329c2e1027d18fe1f686198cc222a2304c52d13ee0fb448b45e9871607041c781bf040a08bc45683be8bcf097c36045d3804a01922b1c965087304344da40f1821a2672053c0f1014e10e42b180110345158e01280a6882f004438f40a781e20e7c2c1857913660e141c780a704b90eb6420815d105908de0e081bb1439039e2b8837d06421dbc2c6867b056217dc2b140a7887208dc20b80f101020e6c1cf85830af226cc21280a7001a00cc040839b001a00ac2f48583073e15fc20680e70bce174c1d645e7932e25441f5893109f21cb412f82330d690eb60de81bf040e0eb43a140e7848a06f40df890d0bce0acc0e680e70e01179e2f382ae8bd302041cd800d0c1202041cd800d048a00c44d889310e6a1c0c4c581cd0ba70acc3ad45d18ae206ec2c1838f009e321c33b828b0caa068221cc39f0b0615e421c423781e200e411b85d1014e174c2f446098062243a2f4c0390bcf0c8449945d3884a0e6c00685d70066111401c888b0642281a2e8c0f1073e160c2bc89b3070a0e3c12e45658ae2160c2d0859d08d1158e329868689f307040dd84f881d70e6c075452d9432248c1f58a0089f3211c27c87d501761f1a27cc1c10376182212cc385071e0962249c4b709721612247c03312bd03ae01180ea888f0d6c19343c585720ab20f9c1f305590dce25d85950c6d0db6158803106f60d5c208886d02a232c21afc3e919f10d1e1ac8c8484c3186434485050a72127211dc671105e179a0d8c201052e080a0d3c6870ba6155c1d1417589e613e424d417389e219ca07ec4ef188103b61af814481a700ac0a240cf804a04fa051c39b1a05022e0b981ae80bf0044653404980920544045807d00e601e405180cf036606dc0dc87b3012a2024003800300be21fc2ba8485033a200c1a185e90ff9017e0d981b703721ecc04a880900be138c50283830ffa067429f85e91005033e0518049011601e4039807d0102000c0a8835f137a06bc2b4855310fa067443d83470cfa284a051c049011601e4039807d010205440db81b5037206cc3f687b106be26f40d780950ada157408382990c06283a045c1510aca0dcc1b68563036e06d40dc848f01461ec404580b3019e03443f987f704c21c5438b84468117022c0da81b70372054405187b10f46123c024813b0ff20094274800d002601543fa80d301fa121423f894d01da1fda069c1b5036e06e43d8817f06221eac0ba80d3047d05d60da81b70fea1fe43fb85d701d903f608385e5053208ea045c1b5036e06e40a880a30f621e8c247808b01f203f4296408b891e04ec0da81b70372054405187b10f460d7c024808b137a06bc04a852d004a157414f8299001a1fc430180131296091c4d1408b836a06dc3fc81b90f621e8c01180cf01a209cc36f808b0fee01543fa80ed87ba0f144fe40a38022028c0d3848f06be054402481b102ea03b419c819d194e15a421a80fb035d05d624780a30276069c1af8151036e03e407e81af0a5a154c1cd839d0f4e1ea42498a0a8147069c2478151009206c40ba801101da028c12040ed86be090c14c80cf09c6009403482f701d9069e0a88025036e06e43d081a68a5b0d7c0d780250ada20ac006448f836e05440d987a500ad0cfe3aa887a83570a6411f40ed8486090414c8343072902562458c5a8093054404a80ed004a01244eb81b7036604344b482c502420abc0ba87a50ea904461618c5082030d0c1ca829d022103b601b80ec812b00dc04a80ed80060014471409593ce01244eb80ed0942128c4e38151024e048c1cb82f5067e1e344ef809505c227a204ac151036e06e40d9863d0cda198440587bd0276015c40b809502f2123c40c40ed85ba26a4012804913ae06dc0da81b103660b8416882db13d206ac080815105820afc4c68395054601a41f280ed0276201408e87ec81db0acc0db81b501da272c26287f9023a2052076c5d101da277c4e382090d6506ae0a882e113d2009402489d7036e06d40dc81b300ca1ec43d987b709ea04ec29d84bd0f721c9426289ca82030b8416d82d113ce009402489d70362054409381210a5a14ec3ff8395033a0404151872b00d218fc27a84c10b0a06ac40647ff832e04344b4461b853e0a8c0ec452d9186236a088c29f00c503fe03a80568093012407f82bb057e04440a8852d023a318c24e452d836e06d40d881b903661fb43d8835f13ea03ec1ca4111873a06dc0da81b3147627d4088829382a21fb2088c39d036e06e40d98037021e1ecc04a88e281ff0044427804910520abc1aa81b5036612d44f380ff07460a4c30d833b159e06dc0d9881f022214b43ff481f802206d40d881b9036604843df815911b503fe1578c79103e12ac0db81b1037206cc19c8111064e))) (q (ReplayFast.packedGroup 6 0x74e1c781f50716050c01b88ed044e029c2bf8571037606f42c181bf03a600ac3048141010e26c44cb84dd040e1c7c20683ac810f036c03c802b0732021a0e9c0a712b204cc13f4087810e00320a1c0a70afe15c40dd81bf0286246c01286090282137438f857f0ae2009430481bf0376050426e839d0add050e09981e50006227c0a180da810f000c0dd81bf00660504099839901b607042c18579046e11d41e783d703a60cc43298233010e16341db843a83cb06fc0dd8033027e04cc06d82e90ae215e40d1851d0f4200e20a1c2e9016b242c0868920814f02d42b181bb037e029c166813f028612fc1e5873718ae00042bf8571143e033c38f88e50a36245a05ac1bf0ac615fc2b881bb014e0b3450f81f5027e050c25f83cb0e6e315c37c82ad05660004476871f11ca128405a83a70e2a26b205ac3a7132502ae476871f1325029e0fa83c301b6029c055895300f208dc1ec845d137502ae1c781f50716079401b80a711da089c1e185830afe18f44da871f081a203c1ce80ab01b607040dd81bd016a04f41b585e9127d02d605381f50c7a26d438f89ad11da262c0b2849b0eb6128425a82b30b9626fa053c1e50c7a06ec0df80b5097e05940a0802b014e256c24d84a10eb60acc3d140a7837e06ec05a84bf028200ac00381e5006e18f40fa838f06fa13e43a083c9088a029c2e882850ef61c7c17645d18c7a036c17485710af21dbc38f851f191a2832053c1e50c7a02d425f84f90e820f240df81bb0282001c0a18165006e0f0c2bf8583081a111401b81f501b60e2c1c788ed0eb6089c15485d30482081c4cd8993014e107a27cc1bf03760504003814302ca036c17485710af21adc0f681eb04be081c3b78725074614843d0804e816b079401b863d078615fc2c183cb077e1d0410386b703da13e42e880b5081a1c7c39240b5838206ec3f180b510a517462f387a912b513e60f285e70ac60f0c2bf857109ba1ea42bf83c30ae2158c26e83cb0e821adc0f6825f03ca0efc2f380370156036c0e081bb037a160c2e8813d0e3e103427c86b10346074c2f4c0e50f8605743e345d1840a079401b83c30afe160c407871f0819079631e8563078607d42bf81bb0b0606fc2e8839d0bd207940a180cf097e243c1e58741124e1adc0f6825f0e86104c3bd840c8bd30f0c2b1863d0ba207d40dd81bf0bd22424487802b1442179a2f4c39d002206fc0dd8025028212fc0fa80db0dbe1ad44a945d18afe15c40dd81bf09ba19f449041e5837606fc0f284bf02ca050424d8025094223b438f875b096a243448b82b30b9624aa0f2c1f501b60f2c3a086b703ca001c0008025121e07b412f87a1048507961e5873718ae036c1b581e48adf00442bf81c10b0606fc0448063112a102a0f2c3c30afe0e142c18579071e079448288ed0e3e09742068443010d07960fa871f03ca23ec360893e83cb1b044d640c18102015a055c1f501b60ba40dd81bf12ca02ac4858025019e050416684bf0bd20f2c35a896f0e6e003c62b88fb127102ae31e80db05d225ec05584bf12ee24744c440ab837606fc06082cd0156001c09f40c181b60ba40fa856f12c902ae06d82e903ea25942f3894f07961d0435b873b0db21cdc37c86c3037606fc16682ad027e0ac41598001015624e407280450416081c0f2897d12c603042c9844510b225dc4c082330ba2175a2f3c0db037606fc01580791436179a31ec563078607d406d82e90afe15c40dd81bf091a137450f8141059a009408689651216261c262856f8c5a0efa2b1c0db05d206ec0df863d05c2050c0678563121604343394563837619542b785630e6e1be40c6869d056623b44ce8715840e072a34ec1bb0caa036c2b785630e6e1be4361860900560004003818d05660ba4086894f015624e407280450c5b23b438a40ab81b60ba40e081bd0d3a02ac4b182450ea9158e0fa80db05d2158a2b7c1bb05c206fc3f481428acb0204234c39b00ad118e1cc803306d50f6606d8571038206ec2c18079046e11d413b846284ff04344ad425980061e8206dc0db13a50616008808881b723b42b7803906fa0e140dd81bd04fe001c0c283270b06036c0198571191a11a42b285f50cf215e4000842104b202ac221857f004a0e6c1ec84130b0e32bc408862d0716169433883728acb160c1cd827f000e00042b784210af2096405584430b1a0ecc47243d98aca0f6445f894284ff15bc01c81bb037e04fc154827f00061d6a1ecc56502590ed639e87190b8909fe2b781bb037e0504304839b0afe15c42c18579001a1084646827f08aa137424e83b507b109fe2b781bb084232341cd800d037e050406d85710b0615e423483d70b1a0edc1ec40db838206ec1c7837d005601ec23a80db08ba07d413f456f93a60e141be878d026614542898327056227343d387a5004a04f42b747a991da1c7c4a8839112ad1e963c687a70f4a274c09989cd0f5214541be83850a260c9c15882cd122623b438f898f072227223d4c7a70f4a1e344e981330a2614541be8385064e0ac416686c113991e9e0fa89aa8f4b07d44e9878d037604cc4e681bf097e050401289ab0adf14541be83850a260c9c15789130e3e126c25082b3139215bc476898e8f4723b438f89510ade255a3d0c2a90eb51e364e989d9021a25ac28c89ee8eab081c0e247438382) (q (ReplayFast.packedGroup 6 0x21f4091457184e2252444c454b8a2a01fc2a5439387d20e4c465456f83d202e40224567832a02c2099c1330745158e1a4883a8ac30aa431544658a9e00042b083bb08f6119424d850302c1152e1d6849c8a8b05fc4fa86548a5b01f4670838b0ba914ae15282f7028511b634a85fe889311b422441af86321a041b082b080df01c403781ae89d30d540df4111822220d222fc33702860c7412d440388061a32206c4e9035d03be206845f01dd11fe23f8acc8a4b312445845238a6e1476240814c820f1214083451b9666091c54d414b82961c6a283c33506ae050a06fc46101be16d227cc249038207621e9c3d308f6104a273c5a70d7d137623d814c898f125c31c44a78ab21372252c559019d03b607681ae89271424210447f848e2a2a1aec4a50acd0ca600f84b307a1061e28b8ce1030e1caa171c07d0652175418f83c7057609041ae804a85ab09c41a9817d0b52090c11f81ff05c60b540df43438a9e03ba196c5af065a18842a7814c8133001c00181511952025e04b806280bf000c0a8812101320d0c02f4475805606a40a0417f8caa135c388817f074511be09a8ca688a70c7c027804b1885114625084bf06bd0fee2d080330d7e1f9c26a81ab07f6153c21d86210a0e0532188c31111a1112e0a881408877126c44b83a2887312c41e8437b87020bf465340d18aba034423f81af06f604240128151082110d6575810d178910be0868b3687a30f4424d43d985620ab43ce833502850f5e1058a10807300e447c4111807204421e8c03912050f3e01c895c876f00e424943ad80721e421cac03914110e3e01c85ec871700e43ee4385807210d21bec039192d040601c8100801300e4004436b80721a2a198c0390a450bc601c846e85db00e422842e98072112a13fc03908a5099601c85ee84b300e4217423780722662119c0390d4d07d601c8c5483e300e44f041ed807227ea0eac03904c9074e01c86ba838b00e446f41c1807214aa0dfc03911e906f601c8524837700e44b9404b8072012a0d5c0390a95061601c877682cb00e42a241618072129a0afc0390e45053601c8584828700e41ca4133806600e42c38cc10a9e188424d84c70bc104b603d814c820f029462e40f5820e17940d540e7807200541fb84d507ba0f842c380e7195e1f9c40e8479095227fa078c8d50eb9039e2c383d10779036e00a80ea816b001c03240ad896a0b1431c40ab8e0622ba053c07b139d022600880ea810f0044091403f84e208fa01ec7010efd00ee19082b0807300ec06d82e9037606fc01c82e10caa033c05a4039807a036c174803f064200e415882cd014e022405580ad0ede021c12f8a28815b00ec06d8081123d02ae2b8857907360e7428e408783ea029c06d8321055e20cc34f82450ede0acc01e803b070a15e41c7837d001a00ac14280871246073c48681d7144a1a24073408783ea029c06d8321055e20cc34f876f010e0f942bf838b0fa219bc2f88746811300f401d803f014e036c19082b1059a0abc159800310661dbc12281d504be0bc4486403f8076021c1f2803f02ca0224499403f807600fc0128932807f12fc04383e5007e061401d80db0afe06f42bc81bf120a005c1b5875b02460e5c1ce82c5097900fe0dd81bf027e00fc04280db059a00f41c2838f015607b412f88ed04ba08fc12c823c8157021406d803b010e0ba43858c81014e242c086892102661c7c48d852d079a16742228943129a247a053c08707ca061201fc03b010e0f940c28926807b00ec04383e503ea0614487403b83ea036c174803b12ca029c01f803c814f07d406d82e90076259401b808707160e3c47680a6807f021c0fa81330e3e26c41f589ac8077036c174803b015618b401f40ab806e021c06d82e9026625c40f883ed12de25f43bd8980807f00ec01b808701b60ba42bf8571037606fc056897103e20fb44b7897d0b2202ac01f8a1f120e25da01fc0db05d225ec16682e103d6261c3858705098a1d2c37c803e8157036c17480aa815b036c17481bb037e00cc0a0813f097e0b340f5870b0e0a1d2c37c803f0157140401c8321131100fe06d82e912f606f40df8495094223b409288e512c60acc15481c5104a194a01dc037010e02ac099803d00760e640fa838b071e089c11785a1025900f604380db05d215c40e081bb037a15e40df803d007e1ec43d9816102be1eec47587b48157021c06d82e90ae207040dd81bd0af206fc05680f1007a00fc3d887b302c2057c3dd87b50642147c05588ed132d02ae04383eb015503c61c781f5071600dc07888ed044d03c601d8086815b021c103838f03ea0e2c01b81c3014f089c01dc1bb037a06fc053803b0fde05743fd40a7838206ec0de8232810f07d406d82e9071607040dd81bd071e06fc0538143006e23b4113808700e6005c09180ad01ea0dac01989711362265c35082070759021e1c781f50716050c01b88ed044e029c0e081bb037a021c0e980f1128a26c44cb80e5040e08ce3e0815d0f8903c60e9838b070a0e3c1be813301e2043427340f1810e050c07281bb037e00cc09f82cd0266074c47681f501e210e40f2c20703c903c609980f083cb33440f541d38286021c47680a703ea036c17481bb037e25944b8893912c600cc0728207027e011416686c911e1021e05380db05d2074c4b88087129d) (ReplayFast.packedGroup 6 0xa6e2b6829a85570c7c15545078e6a1c0c3968c4509ff07ac263c8a7039506560ca8ca48933054405a44398b2a10e205ac00301690a6e22c829a854b0a94114414181da0502183c4ff060e19c224bc2070412299a245c00702890f8659b8b3d09462cc21e0c6750c810a9e24582a7196a167430843ad80620b741014309885a0532172c2090ba90a4e158865b0cb216940b44203855a06d415841b9894633e20dbc135024204940018497075906d60d88203142a141a087c335006a16bc3ce81b1021d06ce2c8832882f70afc3b04171832a230209ec49702f60492098c07b04c9047e256814c823b007c2cc82c10cfa0ab2087ca150285039e33a84c6819f069c33c40918b0e18da028c3e90b6a1db2021c44f083d010606a89d700a2126c02083e50122271c0678911036e06e425086b4808301044e5803301aa275c04889c7019e244402881b703720f842d0849b13be12841f7820f0d96010a067c0510e49032601480e6812304f406a89d70936014602089cb01aa13544eb4049897e0e82020c9d10082271c06a89d7036e06e4024891107d6010c36286c30e5a1cdc2e8404981aa275c024894100ea0e74333404980a225540248091122200441724091897e010404889c6817f0544067409187d604c2024c05112aa03544eb849b0746140402486ef12d1012606a89d7073a06dc0da81b90366012408e811701221fb406187b0809301044e381b7036a06e40d982ad055e0124184891102e20fac3cb86ea8123047408b811f0f6203243f64051812201044e380bf088a014425089d101aa275c0da81b9092e043c20e4147858200e2048c1b9036602cc4e88051028e02fc2228091017a097c4f1808501aa275c0da891d13ea0a4c15682b1066a111c43d8603012a1efa149c041138e06dc0dc82cd009224441f58369008626a436481e50d4e2632048c96901aa275c0da81b903661b5c36d86cd0dda0244212841d083e27d42808497000e05c40a08309022e0aba05fc041138e06e40d980bf0db21cec1e688ab097e1c94488414780a2274406a89d70a2a01fc1d683a2821f109404886d50751014602089c713a203544eb805107d624440a380490166021406a89d7036e06d40d9849d13ea0ab4158833518c60a4a028c05113a202cc04280d513ae06dc0da81b3078212744fa8503104620040ce810f06720aba1e0c0d513ae051e28a849c80bb13bc24d405180a20f9402089c7036e06e448880430d8a1cb4329405180920f94059808501aa275c24e82ad0562051c19a8c9f18c601740288122828f03544eb86ef0939010609e8041002a01240a389410ace0f042128caf080a0f9406a89d7036a06e404886cf188e0f2c25f849913a2142c0b24567836a06e42cc898d048e023c36886fd114a0732172c0eb13a1051e06a89d713da1a2c4e8404181aa275c48881470b2216644ef898d041a010425f8798828f03544eb8147128212cc00d80d507a2275a0a3c911036e06d40dc814707ca010c36386d10122109409e809c828f04f400f8cae827b035425989d6826306dc0dc83cb111a010a06ac683138e007c06a81b70366051c086896913a2028c09b813d0262201a0c7c567083d051e08686c112d101060db81b90ed6223402040d58dc6272c26289e90e3616b401886e9040a063c12f82e5097e1a0c4e38397036e06e40d9801f0742051c006891101aa255405e86d70d86010238dc6e3139613144f481b7037226a438d898d0e7a244410380410d8a1bec38f473d897e1c9602483a08e4700ac36e471f83960acc0c6471b8dc6272c262869f13d11b8e34189c7021a25a400f80330dc51aee29b814c8d0704344b486830d76272a371c0a313a11aee4e8807f06fa278a341c1b703721b8c48883eb0d76010c24886828dc704344b480490d8333844f646bb836e06e41f586b59322010a29dc2c5031912f629d84bc8d630b1415646a78e160b341d889df0b260e6c3eb89e28d3f0b040c6427984f21d4c1b0820285af16b410982d703f90f161f48842859f0b3c1e241f980f607e2229c2bb08a518861d1849b198218842a7852f13d605322a0c33902f61502174c07505d10e1619a83848d3b153c23c814c86cb28dc57583ed15e10d6e124814306b60d9412140098b26002464d468d8732328a345c07504c919f61aa81e103be0bdc0df467384d207ea236c5a508d903fe1cd80fe8c9f161c20f8c8d10ae14c42fe828b0d3619dc28f45c386420e1e15783870561132624e849b0a0613240a644fb85f6193c27d41778b2a18e41cb801f024e0abc1568129067615040bb818089f7170c27d4653885624c213ec297044e0de413e463d852e09f41bc822e8377169c22a81ba870f0bd40278387134a012a316c2db062a0aaa315c01d0ebe077c0f0829d0285016e2d7805a8c13260c1e7823e88cf0fb42338750884f0fa4385870519021b244c286e707920f2c02386b90b8211ac2a1842707c517c644680468bdf17bc1f4884a8bdf1da458245ed804a1dc22f2c025002205442f245e98eae33d449845e7810209922f2c06900c6122420545e18a2632222eac9c10395174e64089850ba30f2c2dac4bf10ca0e9a09cc1390315161603e87e50a2e0c9408d81888b0710ac12388a28aff32044c283c90dc60e922b3c0010acd152e28a854b074504ce26a81328af3))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e63b81ea84070b7c2d680310405132608b814489032cdc3f38b3288ab27c443b444f8bd61af43cd44498992142c24e4443883a11343134161803e1e642598161077510862278652882b13543cc405d89ea0172151c5030f35042e4a6815f03a1028620f8421089a04ba029c2a3090a0284029810a881700bc1ee42cb803e04a213fc4810815047e276811e8383006c16541bf837e0e1a087c5690ada15ac2a6855504fe043a0dfc68306160c540df81c0880332740a143f982860f3c3078600869b20441a687ae87e710040a643e1861212b431b84dd07790f6e0de83da87bf16843c7430988620c221edc4d306990eae2a685550839010e03d804286fb0b3401d432d829a061464c41bb8b5e126c19683a2816f06f40868033037602dc1be833580fe2be2144c2070ce9096e0868ae8846f043458042338b9e18520dec0b706fa06f40408be483ef091c54f41f58bb21d2408241bd88aa139a097c50b0b3d043e0a684430a9a107205bc4550b4e0e6c1ed80b7083e1074003850f0a120f7c3c384ef029a0fcc1fc81f70b19041610585be816f147c21283db08aa177c11985a70c220e6c01988b9199a1364266851d046e06ec0fa8481075606f429f853d082a1e3c33c812305fe169c45c8ccd026a04bc26684150cfe1a642d985a7117204141f286bf05660f0c19a810f04b6050c144860d058202dc5db83a50e6a1c0c5c08a650e2a2cda05bc0b708920f844518a9911b22adc3ae8a5e88930f841238aa109462a6205bc0b7021a11fa05bc8450fa622244438549016e112228fc4550466169c014823707be1e1c277848107ee0eac28f814d0a7e31ea28fc56908850f6e3b083da8a3b22e466684d90a390eae2d383df0756147a1edc0330b4e08cc1ed845510e20ba43c385df0c9a329a28fc5a707be120429b84428467000c000823287b711542ef812702520f6c174819d18c614fc20e425b9972096c1508600842308441098142850f0c540a140e180f6029c096845d0a620a1c07081ad0a3d0d8618c82b1055e0d842b087468dd70b8c2e1851e8ab7161c2ff86010ab6192a10ec01304920872320c6830c81098e13186e98616050a196c03506590ed61da876c8dc71c0c35b8209098f131c2be432b87ca17b215ac01102a2022a0a5c3ef076222442ea870b06561b2415a814b008d02ae45485c1059a1d9c05582ac810f054404346db841a2842233c2e108cd1b662bb86d788461daa317c4a30c5d1b5610683ed12521daa367c151194d123e040838e86f3062433c408b8b0e123a034c151004a126403482a3018608a41bc82fd0116048225ec5890e25123e093812113d612f2233c48f05ce2372146c28d08cd0dd61f283748d9b0044162884e8d9717b424c86c785a223f2360c4a119f118d624e858f055e0f0431a46678412138e1f48507074d0a6610484ff0a0e01463a08050818b001c001806900c6031414c84e2861f0ddc1c1830f0ccd062613083410ec105de16281768233000c191872b0a3204640c446b5838a0c541b846a7811a265466046a180fe09922f2c6910bc90cfe00380030b120b0409382af067e048234ec7010e1617ea27fc6b70e0613fa349c03105ba13ca328c2b3019518d624d82ad0c6a0bec328823a82e716242c3818d05c205ca279c58704050a4e279829281c300ac070468385ee19f617e82ac8ceb10ac12380f1145519ce039824f007d19c617c82ff0559195e03889ae85970e6c16543d987de25b20d8c4b3096a166a0d2c035036206941ec41738d2a322c64781730cad199e158867f055e0d0417a81428cbb05ec0a1865b85760b4415646598d2613d4329c45b0299190611181428c6710cc053462788b205322f8c7031201167e281814c89ef18cc31c84f71101157633088310b8913a610583ef1959136e01484db1126112c0a8855d01d908c637a8230844f081c2ea41ef852e07bc11340ef88e60eac350802f01dd0cb629789eb065911c600e859305820d2c23882ad09d207822bbc20d039505ce313817281df15b4077436d85b60db22b3c59f055909e62d4827886b709341ad44f9871213e22a3c02f025502c600380b0828f00740a34177897605da196c0350659037e01780de86d700741b545158a2a32220cac0170329112e012844a88f70e6c64740fd88f603f21b9c2c506e50af618582bc842f004c10b4529804e15da274c2f709d1148e230856687830cec1e044e18a621a72239c4f50a450f362d48cb282fb0d4c0be40d581aa275a1b5c9b906d50d3e2e2861f0cc216f430e86470b8211cc294834f09c20f342a387328b570fb410585f10ed5167e015849b13ea1e2a0b3c39702cd12261568117027d0196075839b001a019403a887e820b1224082438b848e1dfa140c281053220e4142435789460d7a1a6c55711d1012e1ab804a852714c42a6814c82d30b8438884d702d20ab41d1849b052619742cf834c867b0bd4154833d079e090a18bc03b061b0e2c3114269873216ac2c6419785ba00c403b81a9192a060c1588317028619cc13482a301b1060e0cb830d030504f61bf82c5055a04d416282af06fe12d421f8125069204f429a88788c6f144c20e461180f600bc11945d1813a1df423d83b683e3050c0f8821d843a076218ec31d028516d618f8386820f09dc03c823f020e03722b3c02f0fd5) (q (ReplayFast.packedGroup 6 0x692068c5ad1905026e26287568117022c04d809d823a0d2a04dc09d05c2026c0458397002a319c388819100f22bb204dcad1013a06341598a3d15ba081c045809b03961bec62386f502962c340688b0307da0f242df84450c0e2c545138b0e81a3119c134409d8116034404e8015072e319c160805f0e51049e1f2884281a32b7456880d1161a0824045809d002a2c4c1cb802112ea25e4633815103ce2c0c2628127162203cc159822107ca1b2c1564221845e210a079c1cb0df61bfc62386f501e61bdc1a7412789760b1409341e787ee079a068c09d0116101c068409d813a0882148c4c507da1dac117c8e110b5027604e808b058222ec394829d045e0bdc1484359858218b4315409d8116166404e42f380f2313a110c08b147a2b4456e820700422c4c04d8b1102962c34330822105660d5c1798b0286af131436a42f396222c4c5868add00660ab416681eb0e0a1c2437387190a7e1572110c5770df61bfc37a86f70b7a176c30e414b811604862c8809d872e1f5c587409b803e0e5c2ca86b1058a03a425d812702520ce404e809b0301022e04580c78d3e2bec56882e1004214ec58884a310260ab2045cb1302962bec01081211622031c1108b0d01162c0c112c4c506ad022e0108013091a0e64014800d0052004c160815101161372063c12116222c4c57d8add00422b440638b0d041206d411283e9160508960108afb15a22c3456e8209036a0f940a5889f03cf12642f686c7113e00441d080bf09b201a20dac1c713ba216a063cafb004204845888b130296031c581862f07ca034606885ed05b6088c32e8b1481a317b415680bf044a088c15f814306b20ac2063cafb162200840a582f307fe227c2f6815101a21264112822305b6031c28f814303ce0acc46140d1913e02fc06884988243052c0908ad100260442090c37515f62b7409081b516190dd61ba814a836b08242b081b482432c4c0a58afb02420dd625086cc8243163c358868d160600842628cf907ca0b4400882c502a217b4074812104461c720a5c14b15f62b741c88b1105c228f41ba829115a10dd617082070042128c15682b30e2e1acc1ba8b02872314ec0a5ca3d15ba2c4c57d814b15a200841c88b1109460f5c5868593076a1a34581439182962b4400e81108297052c1c88b10876b0fac3174391840e008425185cb05660ab416681b5912207ac38589850771052e1038617036a2c0c28e8b0d07de02ac3328663162a2bb41be814a836b0084262856880df07ac453871480432c2c0108391036a0e740098c67028e0d2c1d0844b02a20cfc1aa89f100dd06d6585802102d2008458583a307222c4c1da8b0d07a22c440da836f15b910262c38146836b14f45818a3d07da06d430c43d18b2e0b0c41a82af078213da1dac47107232c2c010839102d30e8c24d816905c21954645845487230e440108b0b09360f4458983b516222c2c010849b094214f45818261161a0fa41d387310dee194430f43d189662bea1c8cad116262b741c880210a7a2c0c585849b09421024586820909662bec1e884cc88132b445898add07220f442048205044a088c2ea82b3055a0abc38e8011104d1026589839100422c2c2f6849b074614bc204805d029a154c22543d1804223121dacb0b00420dfa1c8c53d160600845858a3d040e06d40f5870b130a126c1c884a1161a15241f68afb0c32140a1c8c0210a7a2c0c585849b09421a942d941b580422c2c1668567093613241564021836a00821b3c6d50eb21b620dac2dd03690d1e42d8c4d039506d615682c10369012e10a802706ce012c0fd41b595a20ac415682b3004212fc29e8b03036a0084130c5a3075906d658686d9147a009c0da80b58b522c3a010c261016a2c3456e84bf16161734585853d16060d1c568802102222c441da85c515f61de42cc86f107a200e425082b30c3d00860098021147a2bec1f78706868f2c2c29e8b03041224942be83bf15f61c241f68719147a171400a84391621098658585cd016a2c345858add059a0d1c41a8b110a7a2c0c25f82ad07222bec2cc802107a21ab425082b31406187c3b980f30c8e1a3c130867916290d1e58585cd097e02d458682cd16162b7429e8b03055a0e4457d8ad10412108c58886610daa134451e839d002a319c50184b3191231ec05f8179068e01ba211cb0b055a0acc29e8b030b2a12c41e8801503961b5c51e439185661db439b86f918ca0b0456840b5816a2bec0d98b0a816b11c45688add0b3e2c4429e8b03097e2c2c05a8391147a2c3c21184a1095e172c15982ad055e0d540618b1488472c2c24e854d0022108c290853518f5108e585849d0fb614141b080c389960cb432e8151194102d6585859f162212fc16682ad0566132c05a849d0942172a05ac53d16062c2c16682ad0566108c51e82b1073a2c54282832d00ae054405f81910812030c05a44238eae108c38a459f8b3e167458745cf80f20c5a2e6c4d7162516ce0d98afa8b3f2c2c2b5c58f0f9d15a61c88561859a1ac22aac587065115263ca83b08a7b14f429fc5a7161d0bb617683dc8a7b2c2c298c4d50066188228fc4a30b9514762c7868c8a0712c458844e7858e25fa26ec05f03c1134e0b98c8e880b0e8c228849c87e710141f941b5836a0ab2266c1eb07d2173223cc4790d75026e29f809b0339) (ReplayFast.packedGroup 6 0x58c5f080ab097e198432f885f17c50796380870b098d06de086806702be05e43458bb682f30434033810f0d1601d405a80f781fe2992033c5c300ce03dc0b9c07b07360c1207bc06700f6043c1cd8131021a127c5db8a65016b081c1f5857f00df1c04385806e80cf170c03380b5156e04342f08aba816b06dc05a810d0bc22a7a05ac1b702f2043c08680b501ee15140b98bde81ef0f0c1cd81a703ca004407b41a78b2a144c1b08379123a21440d384ed076503de0f18bdd034a07dc19c40b5821e05e40db810d0736056c63580b5191e15145ef40b58786078c2d880b503ca144c07b834c83cb125c5ee8be314ca03941f683bf03ca07bc02240b583c616c41cd801504fa2f740bd8151034a02d4653427d88720d320dbc17900ce043c1e181e3177204345db8513071e0e8c24e84bf09da0efc52f827f1775064624c8056823f10b429b811e82f305e40868067032216443bd8bdf04ca247442884a9000613441f0419183c60e6c5db8513123a214421f84ab0fc215140d784d117760c0419684430cba11e43eb86e504fa21d208fc51301ee2474094811e82f3043403381790b221dec1948bde82f30ffc5db41298aae2042033c5c300ce043c0868179021e019c094810d036e0d7c0e5819117bd0d7e0e583eb040e2f8c54f8bdd07b2109c1d883bf03df1b2432188fe836f0434532891d10a212fc250835f14cd05e651881cb157504a60878067021a056c0bc81290a8a29920bcc10f02b606dc094c20707d613fc3a0873507920e9c1d284450942109420f841d000614240bd857902f20524094804705661b1437d87148397247442884bf094218a20dbc067021a0e6c0ad81cb036e1f5c532851304ca27d448e88510fc20d841bc800709da1a5c1808443029a106432e84890dca0e240f78874836f05ec532851304ca27d448e88510fc206bc003819d034e06dc34041cb94ca12d442840678aca019a0c8c17308f5019e033810d0736064408781e3082624741328851097e000c25081cb19f1104e0ad8be317ba08241f4801107b605ec0a88be10657329c159834680cf019c1cd819180ae0b840c88710861f05ec008802500ae05442088ca70cba0acc11181cd0bda031437d83e50d5e21d2067c7e10185019e086810f0736056c0678c6b0f1e104c195851306f20d8448e826510a21a5c18784ed0006001c25086410602019c1f28473056e111431b432b953e00440bd802502a21044653865d0566088c195858288272f7c289837906c2069a067c10d02b616740548bdf0a2606240d780ce87ff144c48e87e1035e030a054c01107b5019e03380950151043e086810e87eb006c21983f5096e0eea140c281047d0f6e0bd82c50d9d057e00d84330226058c2c8815f07790eae1cd83fe82d705ac2c38631003610cc089815f02c505ae03a85870c6231a4089816b0cb1043e08783ab07b6170c2d38bde87b70eac2098c1307b61052209c3ab0826043a20ac8f31789104e2ce8c1487b702045e243ab8a261f9c0878513093a12d428983a3093a13b4250838f091e161c0f18bc9179616943ed834d179a2f1c5d986db04fe29821a6c34d0a260e8c24e84ed071e000c2c383e10d2e20421a6c513093a207429c86370bea19e213fc0030fc2052c13f8442836f122415481b683d70eac1f041b18a261f9a0a7c851123a144c0a784cf0699043e0878413016e07aa087c39b03621e3c2898775123a214420a80b7021e053c1a6c34d0a7219fc1ed8678882b1a2c2f3851b10a21284132800700062474098815b15362ecc2158ce7056627d4244817b08dd06c60d880b70a6207ae2e18bde836306c40f584138b862f121ffc5f30b1907ae13288510bce1a2c09880071536056c4fa820907fe1bec62281eb059a12221ffc20914550ece1d984ad088506c61ff8c1318d606c442843ff816e14c461843bf84120fb436c88a7077d0fde12283ef80f209dc11f43d187a22c6c2d48ae4869f0d3c57085af160d0126166804887a316b42d28ae0877300540c643a1864203a21c8c0cb109a21b21bac073062d0d5e190870c869f16a42d38ada86730b34496430d802e313a182c01f189d0c0633784c106020ab2175c6d70ea108ce00b8cac806b00d42b886a9113209c417582330d4e17fa134c5050fc108be16284b50c69016e166805a8437081c283893082d3135c0b441fd888a222a0f3c1891991022e045803a8243105409041cb87ca052a0d2cc67017e0e840a584ef094d0636633814b8d9602fc1d0855900d1048600f84b31912126c26584d10a4215d440e8535077631ec20940b5859a02d2063c0c7007504761938339104d031e1668321055e02d615982e481171634005830c80b70acc1134021811602d40a580210116016c58a80090d62320c10989350d2a2c3a02dc05b15f600842cc883e80b7016c589402182960474063839701162c5401085ad13aa2bb45878c8b0d5609c423684f1060a07f2010c08b016a04745888121161a2c4c3308ad1018e0e5c0458021031a2c0c1ab8a3d004e13cc2c6418d834a022a090c121018d047604580c7016a0182063c0c7162604740a5c2dd0115047657d805b8116008402d86b116220474581862f076a0fa451e821b1619051609f88730289016e045802100b62c0c3588b110c5e0ed41f48a3d0c262c3208ec08b0b5e))) (q (ReplayFast.packedGroup 6 0x2a20a7c0a900ce1cac15982c50a3e29f2054c00b029e02a403c80d68153053c2c883290151053e00585cf029e019c5da414f8016173c0a781a700ce05dc01e8a6280df081c037414f8016173c054c14f015106ae1ce849e82ef05dc00541a78016173c0a7806717a206ac5e1419b8e462a720c6c39718d905de015801102a2104432e822301f6018a0a7c0670297043401041398b221f5a080cbc3113e298a067c32500fa0e7428b80cf10c5030e192889b0e4e195c28883630819002e06180670016008467082cd0e560acc29682e517a5033e2c280ce81cf0e5c37940c380ce002c01081870185033e09c800c8187019c00580210a5a2f44033800b004214b4191872b17aa1dec5da82b301d2147c5eb40bb8cc21b52005c00b0176019c10380cf1571002e005815b00ce27d413480e70176030c0808a328187056c4fa80c3146503b633388670ed9039e05d800b00ce2afc29885a71589031e21f837f045e03a416280e68177019c00580ed0296031c103815b03c627d40a7822b019e02ec259849b097e0efc5e940bb8786103c1038bb517a60fac213828d108202ec45a414f840e033c0d98bb5007b0fac10d85d30bc600f2063c14f14f2031c531414f84d20e740ad817b0d2205a41968a7b0fa21f6c2ce860b06020d8432e838914c6033c1fc82050f3d052e076800b00ce052c0bb814e819f188c067803a82ef05dc08f815b13ea04cc26a8c730652126c16684a1185615245fd4177981a031c5e1414f94e614c42d38a7a8297052c0a783fb0fb6081c0d98bf506c219d432e8aa50abe2f0a0a7c3fb181d052e1fd8a72823f169c29840f780220632076c00b04d2056c4fa80ed01ee04061ce81e3089604041dc84d107e504661f983b8820300441e1839d03c6112c02b80bf0bca12fc0a582cd0d0d03b6076800b02b627d418b83210076000c00382db04d2112c0a8865d09a207b414b829d047903b6080800b0052056c3f384d502a2043c28680ec821f1354225410180ce2f0a07bc15b13ea030e134802502a21044061844a81e30dcc358822d09f60182049c67b0a661a22005c09300ce043400540e384120792005c00b1842031c5e840db86422f42005c15b184616745e88317064200ec045800b00e60abc1668aa90566091c113830f14ed024e086809306ea02a60338bd081270434049806701b62aa41238c21015224b206dc3970b221f5c611409380ce024c0868bf8819b0f3c11e409380ce024c0868aa9021a019c561806702b6043406640cf859a0acc2ea40cd885605ec01980af14ee227c00884db02a2020c1ed8411194e0c8401d8c250cba228415982bb0b96099c250823d020231ea05ac033056902a61be8bd08127019c0868c0a80cf024c345809300ce02d405485e10a2603342478b30819b144c2f383a3093a114459c40a98126144c03380a90bce120205ac0670126144c05480cd016a0e8c24e826509da000c067811f0b2207aa067c09300ce179c5468b310a2606bc1d184bf0bce10ac2f480cf148903361cd81bd07be053a05ac5c31665024e03380a901ee062c569406781261a2c03380a9031602d2049c18b012502be12380f10715024e0498067015202d428983a3093a099413f84cb09ae134400181a707c1024e0c580af00ce02a414080b50a2609942f383a3093a072c0018007097e12840db81af0cce2bc467c847f07ca10ac1d48ce70e5e0acc36887610126190407140b58b862bba057c18b00ce02a413e85c303622bba054c18b015207dc2e18acc815302a403a81f7016a10cc00d811302c6124c222850f023205dc08780db0ba212dc36e8591077602c406683e509fa066c05783c90ac6091439b82b30df21dfc0e78a3e82ef02a405a80ff02be07dc0db82070b8602a405a80ff03ee04641e1801b02d6018457a836515e208840bb8af2836f170c51b4177873605ce2698af6823306dc13e40b583ee02a408c807504fe03fc2e180b5146d046603a839b07aa09f2054c1f70152170c0c58acc81af00ac0b340a981ae05cc05441078056041a06bc0a902ee14642ef807b0736046419180d71995016e395805b19c105de0bb80a903ee01ec1cd849f0b8628dc05a827e82ef02a40fb827d0c22170c57940a9831602a40fb82808153062c2e180a880cb009403240a985d20a2405483c303ee0e6c0f18af102ee082457a830504422bdc2698af2860b007c1f2836502961bca174c28903ee1dec5794065803e101c0a884df085a0192144c5c3031602a40fb827f05122bc4333849107250a260fb80a907362bcc3eb847f0856086c1878a36815302a40c5c07f031502a605481f704fa00cc05b81f7003e068c57942818b862a2a13ec5c315d502a60fb80a904fa0a0403f827e8503062c13f427d83ee09f4040807f15d602dc579427d83ee09f40c5c519073604646708323001a04dc0c5427d84fa170c5458289146d02a60fb846900fe0204574808100fe000c0a8817b0152329c57a82b30a3d09fe2e18ae884fb170c55741f7891a03da082c3ed0209041e22e8107014d07be1fe8164836f0fd4174417987d615fa07bc5c3085e019e03380f7073601d4186410f80ea043c20f8c8d0a1e0962087c07508b6108412c8492814b029414040f78b86019c0db810d021e05e43458017176e2f7407b843302d6018410483ed077e) (q (ReplayFast.packedGroup 6 0x6fc04081178d220c0405086e5025d032e0db81a9006306dc08c8031030e152c0fc4031823227d40188117019605145fd82dd14060ac4130814f0e060144615414f829e32441c840cb86ae098416e80cb06d22f9c15984bf0db202fc5344031836e00c20a7c2dd192a07d41c8414584c20482018c11900b200c46074117823200c60188116823306dc0a28119184505160a28119037505160fb8119836e04645ef80318b6a00c208cc1b7023100c601882dd070e032c0a281a105fa07ea08cc203029e04641cd810d03822fb4579807f05ba105c3588a69076a2faa0e0c10d0736020420b85b51636290416e83b50d622c620d0c1a105ba00c40408c9d028a07140fd414f813e2f240d08784823306dc08c8bff0232053c0e0814b03f306845ed41c186ae1d1412d414f8232053c0db8bfe829f06dc08c8c050b86062c12d4119836e07045ef81c10232308a0a2c2dd0062053c17f8144838306dc0fc81c117a906ee0dd8bda838307e40e08bee83f304640fbc1a1029507d60a782b080a31cd402841f3996a288a029c4b3000e322423281750a16014a0f7ccab074d07ae39a874107d216e41e54129895a144c48e81290319043e087838e827f214409f891c83cb2a0c1f58c0283ab00c416a418f80ea063a0e7c0b10a9e27920b7c16f0c01070e2d487ce832f070c13780790ede065a0e1c1b717be06dc0cb81bb032e07060c581bd821a2bca0ddc745029506de2d483ac832f065c0538be4832f065c053810d15f106ce0868b1c805b00b41f841b189420d9a053c07904de0b74436838d03e60bf435a402d8b5201ec22e827b005a029a029c309083d00b601680dd00a607fa0d0c31f0e1903ce03c802f08ae07e441e885d0342102c07983af138506b61ce8132822b020400f84b302ce0a8c64484650a16044c08a41a996c22cec040831716e906961e38c7d18850466040811882d702041bb8383050a246209fc4bf0d81045e01882dd0196152c4fa813f022e214416e80cb0562280c15d816b064d05a6033818b1595047e2ef870f088a109444541198062059a056c00704c901860308b5101532c940338b5a80c302a403080ad02322cd2063c2e3029502b65af8b4516c20fa459a8b67062e00ec31185cf064201cc17a80c702f62d8c1e780ad05b608f45b2823b0cba0a746548661164e2d7c11581a5149101860548b61166a018408ccb5d00b62d9a030c397164e2d7c5b383210aaa00ec31185cf00c20b343a38ab102d22d8c34786970d2a19fc5b285050cc219243c0878319021b2435b811f023229220ccc20b052102a60548b210b862cba054c067035202a45b68b4101930b8c064418387a60eea09bc081078e310c13a8c7d08a6060c09b82aa824723dc1e740a98246019c5a0848f070e0f04054412380ce048c5b98b41037e02045a783e916ee0e6c2cd847b16f2198434880570602103c0cc8a4c8247019c5a0854b01020e1c2478315061606b463183290966007c0b381230b0e23bc24d84650ce20fe4149841e835b18cc0e08113096611920d4cb2b00ce2dd20d2c40f0333082c437415780220692099c07b189d047e1f6820b0ade0f2208ac94d0af205d4184410f825e12ac22440ef8736020437940c9821a2b5203bc07f01cd006e00d8071086e0662020c1d50081016608a802f09aa126c02c8457107a047c07783dc80b3135424d8115005e0e6403b80590a62168426a849b074604cc08a802f02ad016626a83a3093614bc099811501920164087411f89aa0454017845703f2047c41e4157824203cc43b405989aa04540178399116211d40ab805905d9043e43b81ad021d01de0d480770c8904ce08a85cf09aa06c40dd8b7f001604cc59a41418e160ec200cc019052904560998114823f0f7428581ee822b045408f8141035f02dc5f74115823e0b8c0198115034505060d8811f823e2d8426a81bb173e002c617411580060e3c285800109aa126c08a8140826704cc0a341a7849e329a087c4d500661f9c24d8877021e03ca0cdc9b9057a050a01ac5af0069063625483e082ff12a41d9410b82160ef20bbc30306f505ae1b7836c82d30624227414f84da098a077c4f501dd04061c184f881e715341a140b1800202c2076c4bd09c9038e00d816a815b05fc0b4400d873a0032054c22f0159002e0e1800a813f16bc1d6405b8a5a052a02ac5a70732151c230852300f209dc017860101ba08fc2438055013e3172020c0790485002e0bb805b029e0a64033800b0b9e0104054819b176902a60a7820900ce061c0b4800b0056173c1ce80a9010a038c64086c901da05ec0638269033a0404259801f09360b2c63d84bf05660efc535891501e629b2080c20903c62efc5de818d0202297a0c6c209077e0fb430c84bf11ae011a02dc05b00ce002c2e78bd0820300440a8810101ed05de02d800b00ce173c5e88bc3023e2f520a7c0670152002c2e78bd281af1c2c3b281f480b7002c2e780d700b6019c0a78bb501c632043b684910ccd053e054806717a5016e02d85cf0015046e03b818c82030f9419540d7801600ac033816700ee052a02dc0d700ce016c0a540d78016019c086802100ee0402054c0a90a5a02a400580d7073a145c3f288b10236149206bc00b015201dc06b8177029e02a402d8a5e829f05dc054814f00b629920a7c14f00b6) (ReplayFast.packedGroup 6 0x312c028801d0146164c15782ad062a0c2c653867102860404124821d03b227e429582e10ab630ba051c033012f312c1ac8071803a0b1c0bb81de80cb00741c08159034e22da019c033003e01445e0405f80e20c9a019c03300a22f92019c06500be02dc00e8033014606f202fc06500be01445e7869f003a04440288bf114de0ed45f9405f85820e6c00e805f18ce03fc0a8833f03c1017e1cd805700fe017a049c01d07060e041648255118d020e1f58a6680e30b041568589003a01c40c0817080cb2f6c028c06500a21a2c48e8265028e0b04326833e80a3019400e801f028e0b041a5817b0c460c640418bb500b22f0c15682cd0b262f4c028809314c5014602883b081270b440f8408380ca0d2c18c82c1055a188c0a385930b0e061c0bd801d04d2016400f8ca7033a13ac0ba863b028612845e18bd5176a2f4c1f48405056e061433b84450c1e17f203ac699005d01961a58321010601941a5809701060c845ef82c1055a0b340a3859306960c64190872b02f62f745e280750e160ec453280ff05821cac0bd809280eb007c5db859317ba0fa400e8c81130a13a41e488cb14ca111454f807503e20e2432740978106036c1a5408381060c841a5408381de02c41a5831905820ab400e817b0106267c4e184eb0286186c5ea826b01bd020e16082ad059a051c2c9834b06321cac00e811102f6007c08280f1010602dc05a8a6881070b0400e8a630052227c04181f1116e19c410f809681e303c40a0410597a602dc5f340f189d207b2077c2c10e5610d40a385930b120b0439580b1003a04440868af115ea2bcc1f481b9098a05ca058c0b1003e2eec05b8bb4816302c400e801f032e2ed2058c69f003e051c5da818b058205ec05880ff012502c600f8bb3177e131416082ad059a0d2c18c817b176a062c5dd85930b0e00740f180b10cba094c0ec82050c7a14ac2dd82de8163164c00e801f194e04340a48aff15fa28e426285aa81270074367406597a202dc5ef404188be0102021c07f0afd00be0498680803f010c005809d0152007c1cb8065005e04ac021809d015f019c0058b3480cb027403280430016048a032c043001602740f1813880a7046c0a54043808602bc5ed404380ca12cc24d849d0a9a007c1518515016215e40298175008604ba058c2a30161014e03285150652016415184b30936161c24e854d015e007c2bc805302ea059c097830908360eec09a848714060ac422385fd17dd02c62198161022502be00f839705e6019419482e30b22016408a812080870c240214065813a01941cb801f05e607e409980f1016207e403281e701de02bc212813681e3079c0fc80650162057c00f85910216109407780af95922a040578aac81df019407781f8816303c40fc80650102007c1cb8c67003e07e40cb81f900ca041400f81a303c605ac05881a5036504de00f81a303a225342a786eb0ae612e40c140b18866044c0b180b10a9e14d4375410580ca007c0fc8081072e319c03281f9020a16d40e7410580ca079c0fc81370102053400f8207024e06bc34e87410e9a1d9c364814f03ea0fb43b58105079201142e08047098611dc222814907c6044c2938578829f128425b84b9029e080c28085d703a2116423c414f81020b4c0a785a505c224d43758394829b02dc53a8127021a2c2209bc01f0346041c04083970b22167451681a9021604dc2128431029a11642eb85010aa218140fd84a10af2054c0c083cf057e31820fdc1fb0102080c3a681af039d080e24a810d098a2c7a0fdc107016e29d456080af154d07e66178c2903f6079c03281f9029507fe03e814a83f7019400f839703f6043462f802083f71dec03281e703f629e20fec0ab00ad07ee093814a83f301f41e3831f04be22cc12041cf821a290a034c0690d9602fa0d7c7030d6e17ea093c07d078e0c7c12f8241048a2182055c6cb02ad01965f281cf03ce06bc5ed8065179e02ac086807715f102ae07881270b0e125c5f48bf114de2a8c1f683bf0522091c49680ab097e16dc5f941cf97b604ce03a839704ae03fc219811302c6063c0e7406583ce2f6c0fb8be50b2207e40328127803e0e5c0998a6f157a2a8c057838b17de109437d847b0efa311c0938bf283f306a45f741f7835e2f3a0fac10d162d06be0d78bda81af111406b41ed821a2bc20f3c09d003e0e5c054813316cd071636f810683830f3c30141bb879e01f4304824304920c6c0a140f380b203ca00dc5750035066e167819a835318cc0af4197873604ca00bc0171105062622080ca82d3065c0654069800601a205ac0590169048e0338b5081930c7c09183c6815302a406580c9035203240658189164e04340b441898192019c0c48b3483532ca40d0c06716b9062603380c682730e5c0d483c3027201820a7c5a50d360a6a064cb41015203245b6414d803e10b421883b70806053208ac5150229046622c85d6815306a405480cb00b21dec03040a98232053c06580590151053e02c8b510233032c08c814f00ce179c590414f968a04640658b35019e06a402c839d00c227d401d8321062e188c2ce878f0fb6000c003807305ea079c0c48361151e1a5c33f842b0a0a05ec32e83cf028a21d40fe8a48828b112c0a8864103d904662a2811880a31adc0284119819606a402c8b4100c216742b58b67091e)))) (q (q (ReplayFast.packedGroup 6 0xe9c2a18048809b169c04b80330072002c0878c168087002c60b800b155a002c021810f17c9010e1f4820917a201cc02685f109421d9c2e08119184e234c37d40398066025c01c8019034100e604b801916da00ce01980970032169402180a9167e00e4063404380c200cc04b801d0b4a1674005809117b230f42c383e9001603a435882c5059a13dc1aa857d06760c9c021870a8123025c0058061006616942ce8091187a07fc2f881ea8123025c0058061006616942ce810f1879018601980970032169c2d28b590016307a019c5a7012e00cc07880c70b4e007404b803301e200e400c80a90b4e16740308561010217c439a85a50b3a161c172892d056609141208c930bf225342eb8425075212840488639060e0d242a0812480c30b8c3a74033812e006400e85a70b3a16a4262803307d20f1467c873709421be437380610233319410482b30b82197c0484033812e006400e859d0b1600cc08c81018016040208cc58b0b3a007404b803305c616740fa403383da00645e98b39098a01fc02b86b10066125c2c0410b803204062e780a88117022c04b40f78b4e16742d4806081e30064599800b179d03862d285a917120b8c1e84097813616a4086809700420b8c5bf40c1869e0b8c5be40978136043400e85a70b4a16742d4858b0b0e271404b8b7d16f62e245c184c507d2102402b8cf9164206c452740978136007401c810d0b4e16942ce85a90b16161c1718ad915ca2b7c56d84c507d2015c04b8cf9146a06c4054409b8b522e045cd85c317590126235842906b900e613b83330202038200ec5a9009200745cd85a90b4e012400e8b8f0b3a00e420785a9175200e452a85a7173216745d385a51756161c0a3822b00c2083408c40398b5200e45c040698a6a21f201cc58b018100762d4804901ee00745bd85a9171a16a45c985870072025c5914039810216a42d28b95098a16745c8858b017603c200ec5a50b3a16a42c5858700d2042c00e811b05e204745d78b2d03b61cd4410870314b61d4408682451746310c1e8401d8b5216742d280690216128c00e80390b4a16742d48baf03b61cb439a86c50e06026c52d8011004a068c5d1409b8b4a16742d48baf126e1d441fb8ab4803b161c2d485a500d2042c00e83eb038e1cb4623809b012e2cb200ec5870b521694034810b02422cb452d801d0ebe139c0dd810d15c904862d4859d0b4a04762518039844a00e208dca95044a2a5a085c5a9021a0b8c57140698b522e1c2d2859d0b52128c0858039975e13142c58cf907ca0fac52b801100ae01a41608038821716942d48225171103de2d480490b4e2df42d485a705c61cfa024c5a70032012407b8b4300162fda07bc049003203dc5a5800b180d03de024859d003203dc5a4800b180503de2c585a50092042c00c80f701522d340cc8a470022008c665879281ef01242d2800b18120824005858b0b521674024810b0032066411083e501ee29c2085c01901572d1c0058c008093006402480ab16d6002c61b406982a201a436584a5091502ae02485a7003202ac5ab800b183902ae00c85a70b4a16742d4858b01562ddc0338b62815702ac00c800b187e131449283bf059a055c54340ab80322dbc0058c3a809302ac02484a30116082427185a70b4a16742d4858b0412002c2518019183e0f5c0da83e503fa29d2045c5a70b3a16a400c80608093167400c80ab0b4e16942d4810b009208ac2078061001608240458c3902330fa4330885b10de1d94335866d05ce13c42bf82fb0915022e10483e9184e022c4538346809300441f480190092309c5ae8661041217041a3876502a20acc4c281ee8093006403380491871043e1f480810391012600c801101d602a410483e910b61d943b38c810d6e1db4024857c821700642d38b53020b002c60b40ab803216740558b69001630ca055c0190b4e16740558b5500163062055c0190b3a16940558b71001630f2055c59d0b4a169c2d4858b076a042c0558a790946131467c810d0bde01fc08240ab876a042c2c584a3098a33e41f2801901560412085c0190152292c0088c7101d6052a082c00b00ae079201cc5870071028e64986030542028a080c081020e117409682770756008c33b8603054e0372078c05714a1037e2af80de81df0e1c185808110d21694169810f089a0fe206fc3ef066609441434041849a0102066c1070026033206dc50b023103361cd81c481271664028408b984e3094610863f14ed00be15e8321005e022c15782b903ae0332017c321057a00bc2fb8623047a0ae4124807580ea050a041c8a10561019618f89a080bf0c6416d82b080a310e409488508007000c132403387d2020a00cc34b05820ab41aa80190066312c10e80650dd100ce00c834b05820ab41aa8051003a0474019805101bd0066019834b05820ab41aa81470b0e01441ce801d00be312c00c830b194e0be409a8143074604041708181051610ec11c8605185d017e1a582c1055a0d540a3859300a2078c06d809300bd036e0288033028e0d2c16082ad06aa078c00e859309d6036c19380df8a962f6a06dc383066e231a05acbfd020e3012058cc11020e306a051c94d190e120c3014097803a0b0400c8096806700cc00e82c10146006600c824f00e631d42c981d9107208fc15682f703e227e2051c2c10066) (q (ReplayFast.packedGroup 6 0x2d9c640806e800b00041f5801916ce081c05c80450d9201ba000c027000a001c5d28019000230bc01180a9005229fc00a801f17fa0094614839d13ea0a640088c2c804b001401540118fae0104008802502a21894225841100661344257814480830c2c15f82ae80670544008849d00d2021a015c023029500a60138005002a304402c839914fe30a4014801119c6052a009caa700b22ab2003c01500a600140138c2f04e2004c00389b712ce09e4108824d061608f2009c015004e00140ea8c2e801f014c01f82710486074c2d4847d06a1001600a8081001e004c029824f05e200fc25e80048027003c01580ff00ad003e0158013001e015a009c033002a020401381691372004c002803f04e20104027856d08b2074c0f94013842a12f4076801303be062417a826f18dd015e0138a5c8083020402f85a9007e09c402781d30082269c1ad82d70c9500ce0158027002a0e1c18a803300c2066c5d84033802a00ac01381b700ae00cc52e4057802a033400040338102036c1c3838f037e0c2c019857b089a02840b28485090601b42a2815518b20702019c081071e03d409781bf00ba05d4036402b8032000401580b7004e02a400a80810736007c02b8a7500e200cc0318a808067005401980810736015c00c80010056157c34281090f5a009c08680c9148500ce00c803280e3020453888bd150500ce01580b7002a02041cd80010152009c0198057145e29d421588bd150616740388a810f1e2a1c08684a31486172c1d483c705661cb412f8c53055501c60158027002a02041cd8057000202a405b8a75117a2a0c031c59d0ad60204077838f037e045a019c01501020e6c0138057006500ae015800480c3005402980610aca2962015c0150aca0182011c2e30029003e2b28014800b009c5424001802a009c0008005020e2a12006c5b501e5001600a800107362272000c027002a01840008005001e2aaa002c02714fd0006013801500c20ccc18f8023010a0fbc122830b04ee015403c8c1116ce0974150829f001a000400280dd01b2111401582b303260cf40e680d30df612fc39c402b85de17fc156801d027610ea006c01506660c7c010801500f2009c015800d021a2a02011c085002a0184199830b07de008c12e80fb053a00441974061804e30ba007c02301be003c07c82d102aa19f40314041810211f4051402f8032019a013c0150b86009c0308019002a01045298013022200ba020c06100ee009e038801503aa018400a8041004e29ea038c01500c20104013800700e2084c4b38a7a80e3005403089b7000e010401389b900e201ec11e824d14f609e40a1407b802a09c453d407186260c72013c9b9042a009c4b3807100e6062403d85870dc2080413682350472050c3b1834101a2206a03dc07100e6062410a802713721a8c4b0823505b2050a038c4bd01da0bc40c4404180c2005403c807113720d4c0ee826f06e20bc411f804114f608641c2897e80e30054030801900ee0fbc13b824f0492010444d8a5304e61624038407780322e7a030c01500c201dc2e780cb173d01de080801480c30054080801500c20c8418b82b1055e0bd419983a102f60f3c03a823d053a0262030c01514a6017e1a980ca802b005402f8019015d017e5ed8bef00f6017c03b8a6f00c216741ce815b01fe015c0a889f50fae112c05f808d010617242e380c50bfd020e0c885ed012a233c0b7407b80ee01ec0d58a6e80bf01dc02c805f002a00640418b7518360a645f3408380ee016402f80150032020c5228a610532299a041c07700be00541ce801118ce152c00880eb13ea0e7c02c801903c6179422580bf0d0608a415282970d96023407e860280ef2f945ed8a6f021a018619a846880bf0054025c01f1781005600a805f00962fbc2d4802d01960184349821680c329bc025c015036e00540308a690196085400982cf0a52289449e885501061a4c0ef82a90095018602f8015005a29a4098816900260fc202fc01500a306dc5ea4015970a293c5bf8015170201842344015811202dc5be801516f62e2c35080ad123a000c34584bf15220e4c5c1826902f627d402f84d1028900565bf8077170200545c5851300a205fc24e407796fe043403b8ad681172b5c0868b8080c304344e24053814e032a026c169164100e600f8c008067007c538401d803a007c2d485a7007200cc08680c0807300e4019810d01c100e600e803901c601842d4859d0066013401c818b0b520b8c5c5404d821a131456f8a89048e0bac51a89c501cd00e62d4859d173a16a42d285a7003a00cc01c806100a62e5c2c38ba3009a043401085a90b162e945bf828f064a226c06185f70689014e2d485a7172e01842d4859d006600742d2858717462e74029804c80c300e407b404d898a294c05d8ba109760d9a024c10d15ad010e01782c30c4500e604e801c8067026c00f801d812e006400e80ab003a025c019808b00162f02019c2e3003a025c00c803302162d3a019c01d012e002c11b401d812e16740198039001630cc01c80970b4a169c019801d0086002c60b86e30ece1cd410483e9074e170461384a111a61bec08c4043809a16942d3801d012e00cc01c8043020a0fa41048be30092319411886fa8093276c06a86170566012438582830af901261f48c81130a1db41f383c90d72) (ReplayFast.packedGroup 5 0x128412580170e420acc17f8c7f0286097c18d804e801b006400280670006000401b800c8023006400280670016000400180370022003600680b080230064002800303c605ac0d280050002000c01b84330226006c0e8854f0dd5002e0058003000a000404080070d3a05e400c8067021a00e2005c001000a000c04080070d3a05e400c80670012007c5804009824e0002003c019000a019c0018001006e2dd408380a88007001400380b70012000c0788b7c80070024005800300962e2a001c00b0012000c003859d000a00bc3ba8b7a801700041f580090006001c2ce800507361e3c0058b8b17e200645a08207007a2f9428381c6801700041f58009000a04fc000802f023e022a004c003000e00140168008800f000c1308006801300240654007800a002c5f740038006001c5e4809f000e001400181f7001700bc5c24007800a000c0fb80b7005e06dc5be400380062fa40038b8b00322d0400083ed17de00140058be5003a043457c807f003e2f040bc80d70519002e0038b8b00322d0400f82991781001e0db8bee80070014017800317ce06dc5c140038006001c1b78168800f000c002802f07362e1400e800b16f6001c2c6400b800a00bc0018b810002047c0244007800a00bc5c28003170200041cd85950b322e1c026820d0522134c5c44003800a00bc0008513000606b4428891d094212fc268800b0ed61cdc62b820f000e2dec0c6817f1709001e00280cb000e06dc5dd400b800a000c0d6802f00022f9c5c181c30062072c46640078006024a002c00b000a001c5bf400b80a20016002800b0086001c5cf836f0017002c0298007000a016c5cd400b8002014c0038b27173e0014067802106420c5c01d8623066601cc15982f5156627d4549824701ca073438086d3074205ec3ae808f079e01d42ee815d047a0a8414f87ca800f001400c800b166a00640804005985e2f6c0028c11000e2e940298331136e232401a4007800a304402c800700420434614400780322d9c0008c2f17b600146088055158e01f423183c700ca1a74555825f18fa01ac07280bd033e0c42002c005174a001c5fe8c2f17b6014c2cc83cd06d5001e0028c2f17b62e940038353158d001e1cf8bdb185e00140008ba500a619cc21e827102fa26e401b80b302062aac21580e5000e11143344007800203945ed8c2f04e216a41f588ab0e6e1b0c3c48044800b007c5fe8007000a2b1a003c00107d600645b38207185e2f6c03c83ef0d3a091464086c911221d5c02382cd097e052406940058002007c5fe83eb00322d9c10380071156001463f8cd303d20acc072870b04662aaa003c0010032))) (q (ReplayFast.packedGroup 3 0x14a000c007000a000c0408001006e2ec4083810d175a151402080db070e123c62c869101421384051865b079d001e00f80010006001404080070d3a002c0bc8009040e00640338037180a02d42a28063027a30246018c0707da17c43b3885a8017002402c8019000a019c0018001006e02c4560848d000e081c0408c1b01b604545fb86910cea028412c80128013006400280670016003405b8c170016001400680b70032019c0018007021a0024584400d800a00640338c350366006400280670016000c0f18011180a00340b581a50006078c002816b00020204003869d130a0e6c01b816d031e109405283a9032a) (q (ReplayFast.packedGroup 1 0x140058003001200041718ae68017001c00180051762014c4dc82bd059e1002004c0530102002a000c0090001002e01f800f059e0d6a004c00306de) (ReplayFast.packedGroup 0 0x1000a170c0014001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22769 : (runProg 6 (evenMask 217) (s22769,get4 s22769 0) p22769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u117 := (R u53 Z2681 53)
  have u55 := (R u54 (R u53 (R u49 Z2682 49) 53) 54)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u21 := (R u54 (R u53 (R u49 Z2688 49) 53) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s22769 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4927,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z6578,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1857,(R Z7753 u61 61),Z1857,Z1857⟩,(R Z2836 u117 117)⟩,⟨⟨(R u65 Z239 65),Z5453,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1197,(R Z6868 u61 61),Z1197,Z1197⟩,(R u112 Z2067 112),(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z398,Z5871,Z398,Z398⟩,⟨(R u96 Z1452 96),(R Z7452 u61 61),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2295,Z3495⟩,⟨⟨Z664,(R Z6334 u55 55),Z664,Z664⟩,⟨(R u96 Z1648 96),(R Z7571 u21 21),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2484 112),Z3856⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z6664,Z1031,Z1031⟩,⟨(R Z1922 u117 117),(R Z7797 u37 37),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z286,Z5576,Z286,Z286⟩,⟨(R u96 Z1242 96),(R Z6979 u21 21),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2136,Z3262⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z6002,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1510 89),(R Z7489 u21 21),(R u89 Z1510 89),(R u89 Z1510 89)⟩,Z2345,Z3616⟩,⟨⟨Z738,Z6380,Z738,Z738⟩,⟨Z1723,(R Z7609 u37 37),Z1723,Z1723⟩,(R u113 Z2604 113),Z3976⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5198,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1093 u81 81) u117 117),(R Z6789 u55 55),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,(R Z1975 u118 118),Z3006⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5704,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z7144 u61 61),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,Z2197,Z3339⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R Z6053 u21 21),(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1558 96),(R (R Z7511 u21 21) u61 61),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2390 112),Z3651⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6440,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1763,(R (R Z7651 u21 21) u61 61),Z1763,Z1763⟩,(R (R Z2652 u50 50) u51 51),Z4752⟩⟩,⟨⟨⟨Z187,Z5353,Z187,Z187⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z6820 u21 21),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,Z2022,Z3054⟩,⟨⟨Z352,Z5776,Z352,Z352⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z7419 u55 55),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u48 Z2253 48),Z3394⟩,⟨⟨Z622,(R Z6168 u61 61),Z622,Z622⟩,⟨(R u96 Z1605 96),(R (R Z7542 u37 37) u55 55),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2457 48),Z3793⟩,⟨⟨(R Z934 u81 81),(R Z6472 u21 21),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,(R Z7670 u21 21),Z1815,Z1815⟩,(R u54 (R u53 Z2743 53) 54),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4933,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z6600 u61 61),Z993,Z993⟩,⟨Z1863,(R Z7768 u61 61),Z1863,Z1863⟩,(R Z2865 u55 55)⟩,⟨⟨Z262,Z5490,Z262,Z262⟩,⟨Z1201,Z6933,Z1201,Z1201⟩,(R u112 Z2074 112),Z3207⟩,⟨⟨Z404,Z5958,Z404,Z404⟩,⟨Z1466,(R Z7460 u61 61),Z1466,Z1466⟩,Z2329,Z3503⟩,⟨⟨(R Z669 u73 73),(R Z6346 u61 61),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1652 96),(R Z7576 u21 21),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2509 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5071,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R (R Z6700 u55 55) u61 61),Z1037,Z1037⟩,⟨Z1942,(R (R Z7802 u37 37) u61 61),Z1942,Z1942⟩,Z2988⟩,⟨⟨Z293,Z5597,Z293,Z293⟩,⟨(R u89 Z1281 89),(R Z7009 u37 37),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2164,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z6016 u55 55),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z7494,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2360 48),Z3620⟩,⟨⟨(R u75 Z761 75),(R Z6401 u21 21),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7615,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2614 113),Z4104⟩⟩,⟨⟨⟨Z172,Z5248,Z172,Z172⟩,⟨Z1122,(R Z6798 u37 37),Z1122,Z1122⟩,(R Z2002 u55 55),(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z331,Z5712,Z331,Z331⟩,⟨(R u74 Z1350 74),(R Z7157 u61 61),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2218,Z3357⟩,⟨⟨Z565,Z6076,Z565,Z565⟩,⟨(R u32 Z1575 32),Z7525,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2410 48),Z3686⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6454 u21 21),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7656 u21 21) u55 55),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2670,Z4775⟩⟩,⟨⟨⟨Z191,Z5368,Z191,Z191⟩,⟨Z1180,(R (R Z6825 u21 21) u55 55),Z1180,Z1180⟩,Z2028,Z3078⟩,⟨⟨Z357,Z5787,Z357,Z357⟩,⟨(R u32 Z1420 32),(R Z7424 u21 21),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2260 48),Z3437⟩,⟨⟨(R u9 Z630 9),(R Z6301 u21 21),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1628 32),Z7546,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2472 112),Z3823⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6485 u21 21),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,(R (R Z7677 u21 21) u61 61),Z1821,Z1821⟩,(R u54 Z2750 54),Z4900⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5001,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,(R (R Z6616 u37 37) u55 55),Z1016,Z1016⟩,⟨Z1868,(R (R Z7775 u37 37) u61 61),Z1868,Z1868⟩,(R Z2890 u118 118)⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z5526,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),(R Z6959 u21 21),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u9 Z2087 9),(R Z3234 u61 61)⟩,⟨⟨(R u74 Z498 74),(R Z5981 u21 21),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1500,(R Z7465 u37 37),Z1500,Z1500⟩,Z2337,Z3512⟩,⟨⟨Z695,(R Z6356 u21 21),Z695,Z695⟩,⟨(R u96 Z1656 96),Z7591,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2551 113),Z3874⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5137,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1041,(R Z6736 u21 21),Z1041,Z1041⟩,⟨Z1955,(R Z7819 u55 55),Z1955,Z1955⟩,(R Z2993 u121 121)⟩,⟨⟨Z298,Z5662,Z298,Z298⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7087 u37 37),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2170,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z546 75),Z6024,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1533 32),(R Z7502 u21 21),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2376 112),Z3637⟩,⟨⟨Z777,Z6414,Z777,Z777⟩,⟨Z1753,(R (R Z7629 u55 55) u61 61),Z1753,Z1753⟩,Z2626,Z4733⟩⟩,⟨⟨⟨Z178,Z5269,Z178,Z178⟩,⟨Z1129,Z6808,Z1129,Z1129⟩,Z2010,Z3035⟩,⟨⟨Z335,Z5744,Z335,Z335⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z7403 u37 37),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u75 Z2228 75),Z3375⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z6114,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1580 32),(R Z7531 u37 37),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2430 112),Z3710⟩,⟨⟨Z920,(R (R Z6461 u21 21) u37 37),Z920,Z920⟩,⟨Z1797,(R (R Z7660 u21 21) u37 37),Z1797,Z1797⟩,Z2674,Z4803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5381,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,(R Z6847 u61 61),Z1187,Z1187⟩,(R u48 Z2045 48),Z3103⟩,⟨⟨Z374,Z5832,Z374,Z374⟩,⟨(R u32 Z1431 32),(R Z7428 u21 21),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2274 112),Z3452⟩,⟨⟨(R Z642 u5 5),Z6314,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u32 Z1636 32),Z7555,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2476 112),Z3842⟩,⟨⟨Z968,(R (R Z6492 u21 21) u61 61),Z968,Z968⟩,⟨Z1844,(R (R Z7686 u21 21) u61 61),Z1844,Z1844⟩,Z2822,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5048,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6632,Z1023,Z1023⟩,⟨Z1901,(R Z7786 u61 61),Z1901,Z1901⟩,Z2958⟩,⟨⟨Z281,Z5543,Z281,Z281⟩,⟨(R u96 Z1235 96),(R Z6972 u21 21),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2130 u121 121),Z3252⟩,⟨⟨(R u74 Z502 74),Z5992,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1505 89),(R Z7483 u55 55),(R u89 Z1505 89),(R u89 Z1505 89)⟩,Z2341,Z3566⟩,⟨⟨Z706,Z6368,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3880⟩⟩,⟨⟨⟨Z158,Z5185,Z158,Z158⟩,⟨Z1082,Z6783,Z1082,Z1082⟩,⟨(R Z1971 u118 118),(R Z7832 u61 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2997 u121 121)⟩,⟨⟨Z310,Z5679,Z310,Z310⟩,⟨(R u89 Z1335 89),(R (R Z7110 u21 21) u37 37),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u74 Z2180 74),Z3331⟩,⟨⟨(R u75 Z556 75),Z6042,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1548 96),(R Z7506 u21 21),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2386 112),Z3644⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6428,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1758,(R Z7646 u21 21),Z1758,Z1758⟩,Z2647,Z4745⟩⟩,⟨⟨⟨Z182,Z5309,Z182,Z182⟩,⟨(R Z1143 u118 118),(R Z6814 u55 55),(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z2017,(R Z3048 u121 121)⟩,⟨⟨Z347,Z5762,Z347,Z347⟩,⟨(R u89 Z1397 89),Z7413,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u75 Z2233 75),Z3385⟩,⟨⟨(R u74 Z605 74),Z6134,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1601 96),Z7537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2434 112),Z3760⟩,⟨⟨(R Z930 u81 81),(R Z6466 u21 21),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1810,(R (R Z7665 u21 21) u37 37),Z1810,Z1810⟩,Z2680,Z4839⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5405,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z6857 u37 37),Z1192,Z1192⟩,(R u112 Z2058 112),(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z380,Z5857,Z380,Z380⟩,⟨(R u96 Z1445 96),(R (R Z7433 u21 21) u61 61),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2281 112),Z3488⟩,⟨⟨Z653,(R Z6319 u37 37),Z653,Z653⟩,⟨(R u96 Z1644 96),(R Z7566 u61 61),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2480 112),Z3850⟩,⟨⟨Z981,Z6548,Z981,Z981⟩,⟨Z1850,(R Z7741 u37 37),Z1850,Z1850⟩,Z2832,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4928,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u81 81),Z6580,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1858,(R Z7758 u61 61),Z1858,Z1858⟩,(R Z2837 u117 117)⟩,⟨⟨Z244,Z5459,Z244,Z244⟩,⟨Z1198,(R Z6873 u61 61),Z1198,Z1198⟩,(R u112 Z2070 112),(R Z3181 u61 61)⟩,⟨⟨Z400,Z5872,Z400,Z400⟩,⟨(R u96 Z1456 96),(R Z7453 u37 37),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2326,Z3496⟩,⟨⟨(R Z665 u73 73),(R Z6336 u55 55),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1649 96),(R Z7572 u21 21),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2485 112),Z3857⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5063,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,(R Z6672 u61 61),Z1034,Z1034⟩,⟨(R Z1923 u117 117),(R (R Z7799 u37 37) u55 55),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2984⟩,⟨⟨Z287,Z5581,Z287,Z287⟩,⟨(R u96 Z1244 96),(R (R Z6981 u21 21) u61 61),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2144,Z3264⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z6006,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z7491,(R u89 Z1511 89),(R u89 Z1511 89)⟩,Z2346,Z3617⟩,⟨⟨Z739,(R Z6385 u55 55),Z739,Z739⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7610 u37 37),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2605 113),Z4052⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5205,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6792 u61 61),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R Z1976 u118 118),Z3009⟩,⟨⟨Z328,Z5706,Z328,Z328⟩,⟨(R u89 Z1342 89),(R Z7145 u37 37),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2200,Z3351⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6062,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z7522,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2406 48),Z3656⟩,⟨⟨Z883,Z6444,Z883,Z883⟩,⟨Z1765,(R (R Z7652 u21 21) u37 37),Z1765,Z1765⟩,Z2662,Z4758⟩⟩,⟨⟨⟨Z188,Z5359,Z188,Z188⟩,⟨Z1175,(R (R Z6821 u21 21) u37 37),Z1175,Z1175⟩,Z2024,Z3060⟩,⟨⟨Z353,Z5777,Z353,Z353⟩,⟨(R u75 Z1403 75),Z7420,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2254 48),Z3397⟩,⟨⟨(R u9 Z624 9),Z6294,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1606 96),(R Z7543 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2460 48),Z3794⟩,⟨⟨Z936,(R (R Z6477 u21 21) u55 55),Z936,Z936⟩,⟨Z1817,(R Z7671 u21 21),Z1817,Z1817⟩,(R u54 (R u53 Z2744 53) 54),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4934,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R Z6601 u37 37),Z999,Z999⟩,⟨Z1865,(R Z7769 u37 37),Z1865,Z1865⟩,Z2872⟩,⟨⟨Z263,Z5505,Z263,Z263⟩,⟨(R u32 Z1209 32),(R Z6934 u21 21),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2076 112),(R Z3208 u118 118)⟩,⟨⟨Z405,Z5970,Z405,Z405⟩,⟨(R u89 Z1497 89),(R Z7461 u37 37),(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2332,Z3505⟩,⟨⟨(R Z670 u73 73),Z6350,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1653 96),(R (R Z7577 u21 21) u61 61),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2513 113),Z3862⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5072,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1038,Z6704,Z1038,Z1038⟩,⟨(R u54 Z1943 54),(R (R Z7804 u37 37) u55 55),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2990⟩,⟨⟨Z294,Z5603,Z294,Z294⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7015 u37 37) u61 61),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u74 Z2166 74),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 Z543 75),Z6018,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1530 32),(R Z7497 u55 55),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2361 48),Z3632⟩,⟨⟨(R u75 Z763 75),(R Z6402 u21 21),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1749,Z7616,Z1749,Z1749⟩,(R u113 Z2615 113),Z4512⟩⟩,⟨⟨⟨Z173,Z5257,Z173,Z173⟩,⟨Z1124,Z6800,Z1124,Z1124⟩,Z2004,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z332,Z5727,Z332,Z332⟩,⟨(R u74 Z1353 74),Z7398,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u75 Z2219 75),Z3359⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z6085 u55 55),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1576 32),Z7528,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2411 48),Z3704⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6457 u21 21),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7657 u21 21),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2671,Z4780⟩⟩,⟨⟨⟨Z192,Z5374,Z192,Z192⟩,⟨Z1184,(R Z6826 u21 21),Z1184,Z1184⟩,(R u48 Z2032 48),Z3099⟩,⟨⟨Z359,Z5788,Z359,Z359⟩,⟨(R u32 Z1425 32),(R Z7425 u21 21),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2261 48),Z3443⟩,⟨⟨(R u9 Z631 9),(R Z6302 u21 21),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1629 32),Z7549,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2473 112),Z3826⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6488 u21 21),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R (R Z7682 u21 21) u55 55),Z1822,Z1822⟩,(R u54 Z2754 54),Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5007,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R (R Z6625 u37 37) u61 61),Z1017,Z1017⟩,⟨Z1869,Z7776,Z1869,Z1869⟩,Z2891⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z5529,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),(R Z6963 u37 37),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u9 Z2096 9),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u74 Z499 74),(R Z5982 u21 21),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1501,(R Z7466 u37 37),Z1501,Z1501⟩,Z2338,Z3515⟩,⟨⟨(R Z697 u10 10),Z6362,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),Z7594,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2552 113),Z3875⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5143,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1070,(R Z6740 u37 37),Z1070,Z1070⟩,⟨Z1957,(R Z7822 u61 61),Z1957,Z1957⟩,(R Z2994 u121 121)⟩,⟨⟨Z300,Z5668,Z300,Z300⟩,⟨Z1307,(R Z7099 u37 37),Z1307,Z1307⟩,(R u74 Z2171 74),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z547 75),(R Z6026 u61 61),(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1535 32),(R Z7503 u21 21),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2377 112),Z3639⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6416,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,(R Z7643 u21 21),Z1755,Z1755⟩,Z2628,Z4734⟩⟩,⟨⟨⟨Z179,Z5271,Z179,Z179⟩,⟨Z1133,(R Z6810 u37 37),Z1133,Z1133⟩,Z2014,Z3043⟩,⟨⟨Z336,Z5745,Z336,Z336⟩,⟨(R u89 Z1390 89),Z7404,(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2229,Z3378⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z6118,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1582 32),Z7532,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2431 112),Z3756⟩,⟨⟨Z923,(R (R Z6462 u21 21) u37 37),Z923,Z923⟩,⟨Z1798,(R (R Z7661 u21 21) u37 37),Z1798,Z1798⟩,Z2675,Z4806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5393,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R Z6848 u37 37),Z1188,Z1188⟩,(R u48 Z2047 48),Z3104⟩,⟨⟨Z377,Z5834,Z377,Z377⟩,⟨(R u32 Z1432 32),(R (R Z7430 u21 21) u55 55),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2275 112),Z3454⟩,⟨⟨Z646,Z6316,Z646,Z646⟩,⟨(R u32 Z1639 32),(R Z7556 u61 61),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2477 112),Z3843⟩,⟨⟨Z971,Z6534,Z971,Z971⟩,⟨Z1845,(R (R Z7687 u21 21) u61 61),Z1845,Z1845⟩,Z2823,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5053,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R Z6640 u55 55),Z1025,Z1025⟩,⟨Z1912,(R (R Z7793 u55 55) u61 61),Z1912,Z1912⟩,Z2959⟩,⟨⟨Z282,Z5547,Z282,Z282⟩,⟨(R u96 Z1236 96),(R Z6973 u21 21),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2133 u73 73) u121 121),Z3254⟩,⟨⟨(R u74 Z503 74),Z5994,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1506,(R Z7484 u55 55),Z1506,Z1506⟩,Z2342,Z3569⟩,⟨⟨(R u74 Z714 74),(R Z6370 u37 37),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7605 u37 37),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2574 u118 118),Z3881⟩⟩,⟨⟨⟨Z159,Z5186,Z159,Z159⟩,⟨(R Z1089 u81 81),Z6784,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1972,(R Z7841 u61 61),Z1972,Z1972⟩,Z2998⟩,⟨⟨Z320,Z5692,Z320,Z320⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z7111 u21 21),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u74 Z2182 74),Z3333⟩,⟨⟨(R u75 Z557 75),Z6046,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1549 96),(R (R Z7508 u21 21) u55 55),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2387 112),Z3645⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6434 u55 55),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,(R (R Z7648 u21 21) u55 55),Z1760,Z1760⟩,Z2648,Z4746⟩⟩,⟨⟨⟨Z183,Z5330,Z183,Z183⟩,⟨(R Z1145 u118 118),Z6816,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2018,(R Z3049 u121 121)⟩,⟨⟨Z348,Z5764,Z348,Z348⟩,⟨(R u89 (R u75 Z1398 75) 89),Z7414,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u75 Z2235 75),Z3386⟩,⟨⟨Z618,Z6142,Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z7538 u61 61),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2435 112),Z3762⟩,⟨⟨(R Z931 u81 81),(R Z6467 u21 21),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,(R (R (R Z7666 u21 21) u37 37) u61 61),Z1812,Z1812⟩,(R u54 (R u53 Z2736 53) 54),Z4848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5414,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z6859 u37 37) u55 55),Z1193,Z1193⟩,(R u112 Z2061 112),(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z385,Z5859,Z385,Z385⟩,⟨(R u96 Z1446 96),(R Z7445 u37 37),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2285 112),Z3489⟩,⟨⟨Z654,Z6322,Z654,Z654⟩,⟨(R u96 Z1645 96),(R Z7568 u21 21),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2481 112),Z3852⟩,⟨⟨(R Z983 u81 81),Z6560,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1852,(R (R Z7744 u37 37) u55 55),Z1852,Z1852⟩,Z2833,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4930,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z6592,Z989,Z989⟩,⟨Z1859,(R (R Z7765 u55 55) u61 61),Z1859,Z1859⟩,(R Z2839 u117 117)⟩,⟨⟨Z247,Z5464,Z247,Z247⟩,⟨Z1199,(R (R Z6880 u55 55) u61 61),Z1199,Z1199⟩,(R u112 Z2071 112),(R Z3205 u118 118)⟩,⟨⟨Z401,Z5954,Z401,Z401⟩,⟨(R u96 Z1457 96),Z7455,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2327,Z3498⟩,⟨⟨(R Z666 u73 73),Z6340,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),(R (R Z7574 u21 21) u55 55),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2487 112),Z3859⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5068,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1035,(R Z6692 u55 55),Z1035,Z1035⟩,⟨Z1924,(R Z7800 u37 37),Z1924,Z1924⟩,Z2985⟩,⟨⟨Z289,Z5583,Z289,Z289⟩,⟨(R u96 Z1245 96),(R Z7001 u37 37),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2159 u10 10),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z6008,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1512,Z7492,Z1512,Z1512⟩,Z2347,Z3618⟩,⟨⟨Z740,(R Z6388 u55 55),Z740,Z740⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7611 u37 37) u61 61),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2612 113),Z4056⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5215,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,(R Z6794 u21 21),Z1095,Z1095⟩,Z1977,Z3018⟩,⟨⟨Z329,Z5707,Z329,Z329⟩,⟨(R u89 (R u74 Z1343 74) 89),(R (R Z7148 u37 37) u55 55),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,Z2203,Z3352⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z6066,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1560 96),(R Z7523 u37 37),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2408 48),Z3660⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6448 u61 61),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1770,(R Z7653 u21 21),Z1770,Z1770⟩,Z2664,Z4768⟩⟩,⟨⟨⟨Z189,Z5360,Z189,Z189⟩,⟨Z1177,(R Z6822 u21 21),Z1177,Z1177⟩,Z2025,Z3061⟩,⟨⟨Z354,Z5778,Z354,Z354⟩,⟨(R u75 Z1406 75),Z7421,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2255 48),Z3433⟩,⟨⟨(R u9 Z625 9),Z6298,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1607 96),(R Z7544 u37 37),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2469 48),Z3799⟩,⟨⟨Z941,(R (R Z6480 u21 21) u55 55),Z941,Z941⟩,⟨Z1818,(R (R Z7672 u21 21) u61 61),Z1818,Z1818⟩,(R u54 Z2748 54),Z4865⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4935,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1005,(R Z6602 u37 37),Z1005,Z1005⟩,⟨Z1866,(R Z7770 u37 37),Z1866,Z1866⟩,Z2873⟩,⟨⟨Z267,Z5508,Z267,Z267⟩,⟨(R u32 Z1215 32),(R Z6947 u21 21),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2083,(R Z3210 u118 118)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5974,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1498 89),(R Z7462 u37 37),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2333,Z3506⟩,⟨⟨Z671,(R Z6353 u21 21),Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z7589 u37 37),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,(R Z6712 u61 61),Z1039,Z1039⟩,⟨Z1951,(R (R Z7807 u37 37) u61 61),Z1951,Z1951⟩,Z2991⟩,⟨⟨Z295,Z5649,Z295,Z295⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7021 u61 61),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2167,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 Z544 75),Z6020,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1531 32),Z7499,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2364 48),Z3633⟩,⟨⟨(R u75 Z768 75),Z6410,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1750,(R Z7617 u61 61),Z1750,Z1750⟩,(R u113 Z2616 113),Z4536⟩⟩,⟨⟨⟨Z175,Z5263,Z175,Z175⟩,⟨Z1126,(R Z6805 u61 61),Z1126,Z1126⟩,Z2006,Z3032⟩,⟨⟨Z333,Z5733,Z333,Z333⟩,⟨Z1360,(R Z7399 u21 21),Z1360,Z1360⟩,(R u75 Z2224 75),Z3372⟩,⟨⟨(R Z590 u11 11),Z6092,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1578 32),Z7529,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2428 112),Z3706⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6458 u21 21),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7658 u21 21),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2672,Z4789⟩⟩,⟨⟨⟨Z193,Z5376,Z193,Z193⟩,⟨Z1185,(R Z6827 u21 21),Z1185,Z1185⟩,(R u48 Z2038 48),Z3100⟩,⟨⟨Z360,Z5813,Z360,Z360⟩,⟨(R u32 Z1426 32),(R (R Z7426 u21 21) u37 37),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2269 112),Z3446⟩,⟨⟨Z634,(R Z6304 u21 21),Z634,Z634⟩,⟨(R u32 Z1630 32),(R Z7551 u61 61),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2474 112),Z3829⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6489 u21 21) u61 61),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R (R Z7683 u21 21) u55 55),Z1828,Z1828⟩,Z2818,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z6628 u37 37) u61 61),Z1018,Z1018⟩,⟨Z1870,(R Z7778 u55 55),Z1870,Z1870⟩,(R Z2892 u118 118)⟩,⟨⟨Z275,Z5531,Z275,Z275⟩,⟨(R u96 Z1229 96),Z6965,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2104 u33 33) u57 57),Z3248⟩,⟨⟨(R u74 Z500 74),(R Z5983 u21 21),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u89 Z1503 89),(R (R Z7467 u37 37) u61 61),(R u89 Z1503 89),(R u89 Z1503 89)⟩,Z2339,Z3542⟩,⟨⟨(R u74 Z702 74),Z6364,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1658 96),Z7595,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2556 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5147,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,Z6780,Z1071,Z1071⟩,⟨Z1959,(R (R Z7829 u55 55) u61 61),Z1959,Z1959⟩,(R Z2995 u121 121)⟩,⟨⟨Z308,Z5669,Z308,Z308⟩,⟨(R (R Z1330 u10 10) u25 25),Z7105,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u74 Z2172 74),Z3320⟩,⟨⟨(R u75 Z548 75),(R Z6028 u61 61),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),(R (R Z7504 u21 21) u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2378 112),Z3641⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6422,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,(R (R Z7644 u21 21) u37 37),Z1756,Z1756⟩,Z2645,Z4740⟩⟩,⟨⟨⟨Z180,Z5274,Z180,Z180⟩,⟨Z1138,Z6811,Z1138,Z1138⟩,Z2015,Z3044⟩,⟨⟨Z340,Z5746,Z340,Z340⟩,⟨(R u75 Z1394 75),(R Z7410 u61 61),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u75 Z2230 75),Z3380⟩,⟨⟨(R u75 Z599 75),(R Z6121 u21 21),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1599 96),Z7533,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2432 112),Z3758⟩,⟨⟨Z926,(R (R Z6464 u21 21) u37 37),Z926,Z926⟩,⟨Z1800,(R (R (R Z7663 u21 21) u37 37) u55 55),Z1800,Z1800⟩,Z2676,Z4816⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5394,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,(R Z6855 u61 61),Z1189,Z1189⟩,(R u48 Z2048 48),Z3141⟩,⟨⟨Z378,Z5849,Z378,Z378⟩,⟨(R u96 Z1440 96),(R Z7431 u21 21),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2279 112),Z3456⟩,⟨⟨Z647,(R Z6317 u37 37),Z647,Z647⟩,⟨(R u32 Z1642 32),(R (R Z7563 u55 55) u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2478 112),Z3847⟩,⟨⟨Z972,Z6536,Z972,Z972⟩,⟨Z1846,(R Z7733 u37 37),Z1846,Z1846⟩,Z2830,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5056,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1027,(R Z6652 u61 61),Z1027,Z1027⟩,⟨(R Z1918 u117 117),(R Z7795 u61 61),(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z283,Z5548,Z283,Z283⟩,⟨(R u96 Z1238 96),(R (R Z6974 u21 21) u37 37),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2134 u73 73) u121 121),Z3260⟩,⟨⟨(R u74 Z504 74),Z5996,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1507,(R (R Z7485 u55 55) u61 61),Z1507,Z1507⟩,Z2343,Z3613⟩,⟨⟨Z721,Z6374,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7606 u37 37),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),Z3885⟩⟩,⟨⟨⟨Z160,Z5189,Z160,Z160⟩,⟨(R (R Z1090 u81 81) u117 117),(R Z6785 u37 37),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1973 u118 118),(R Z7842 u61 61),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2999⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5697,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),(R (R Z7117 u21 21) u61 61),(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2183,Z3335⟩,⟨⟨(R u75 Z558 75),Z6048,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1556 96),(R Z7509 u21 21),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2388 112),Z3647⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6436 u55 55),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1761,(R Z7649 u21 21),Z1761,Z1761⟩,(R (R Z2650 u50 50) u51 51),Z4748⟩⟩,⟨⟨⟨Z185,Z5336,Z185,Z185⟩,⟨(R Z1147 u118 118),(R Z6817 u61 61),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2019,(R Z3051 u121 121)⟩,⟨⟨Z349,Z5765,Z349,Z349⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z7415 u37 37),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,Z2236,Z3388⟩,⟨⟨(R u9 Z619 9),(R Z6156 u55 55),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1603 96),(R Z7539 u37 37),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2436 112),Z3763⟩,⟨⟨(R Z932 u81 81),(R Z6468 u21 21),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,(R Z7667 u21 21),Z1813,Z1813⟩,(R u54 (R u53 Z2737 53) 54),Z4854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5416,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1195,(R Z6860 u37 37),Z1195,Z1195⟩,(R u112 Z2064 112),(R Z3154 u121 121)⟩,⟨⟨Z391,Z5865,Z391,Z391⟩,⟨(R u96 Z1450 96),Z7447,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2286 112),Z3491⟩,⟨⟨Z658,Z6326,Z658,Z658⟩,⟨(R u96 Z1646 96),(R Z7569 u21 21),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2482 112),Z3854⟩,⟨⟨(R Z984 u81 81),(R Z6569 u37 37),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1853,(R (R Z7747 u37 37) u61 61),Z1853,Z1853⟩,(R Z2834 u117 117),Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R Z6598 u61 61),Z992,Z992⟩,⟨Z1860,(R Z7767 u61 61),Z1860,Z1860⟩,Z2840⟩,⟨⟨Z261,Z5481,Z261,Z261⟩,⟨Z1200,(R Z6882 u61 61),Z1200,Z1200⟩,(R u112 Z2073 112),(R Z3206 u118 118)⟩,⟨⟨Z403,Z5956,Z403,Z403⟩,⟨(R u96 Z1458 96),(R Z7457 u55 55),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2328,Z3500⟩,⟨⟨(R Z667 u73 73),Z6342,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),(R Z7575 u21 21),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2506 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5070,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,(R Z6696 u55 55),Z1036,Z1036⟩,⟨(R u54 Z1941 54),(R Z7801 u37 37),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2987⟩,⟨⟨Z292,Z5585,Z292,Z292⟩,⟨(R u96 Z1247 96),(R Z7008 u61 61),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2162 u10 10),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z6014 u55 55),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1516,(R Z7493 u37 37),Z1516,Z1516⟩,Z2348,Z3619⟩,⟨⟨(R Z749 u11 11),Z6392,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7612,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2613 113),Z4100⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5225,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u54 Z1114 54),Z6796,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R (R Z2001 u37 37) u55 55),(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z330,Z5711,Z330,Z330⟩,⟨(R u74 Z1347 74),(R (R Z7151 u37 37) u61 61),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2217,Z3353⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z6074,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z7524,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2409 48),Z3680⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6453 u21 21),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7654 u21 21),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2666,Z4774⟩⟩,⟨⟨⟨Z190,Z5362,Z190,Z190⟩,⟨Z1178,(R Z6823 u21 21),Z1178,Z1178⟩,Z2027,Z3075⟩,⟨⟨Z356,Z5785,Z356,Z356⟩,⟨(R u32 Z1419 32),(R Z7422 u61 61),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2259 48),Z3434⟩,⟨⟨Z628,Z6300,Z628,Z628⟩,⟨(R u96 Z1608 96),(R (R Z7545 u37 37) u61 61),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2471 48),Z3800⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6481 u21 21),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1820,(R (R Z7674 u21 21) u55 55),Z1820,Z1820⟩,(R u54 Z2749 54),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4992,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,(R (R Z6613 u37 37) u55 55),Z1015,Z1015⟩,⟨Z1867,(R (R Z7772 u37 37) u55 55),Z1867,Z1867⟩,Z2876⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z5522,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),(R Z6951 u37 37),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2084,Z3211⟩,⟨⟨(R u74 Z497 74),Z5978,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1499 89),(R (R Z7464 u37 37) u55 55),(R u89 Z1499 89),(R u89 Z1499 89)⟩,Z2335,Z3510⟩,⟨⟨Z679,(R Z6354 u21 21),Z679,Z679⟩,⟨(R u96 Z1655 96),Z7590,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5092,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,(R Z6730 u61 61),Z1040,Z1040⟩,⟨Z1954,(R (R (R Z7814 u37 37) u55 55) u61 61),Z1954,Z1954⟩,Z2992⟩,⟨⟨Z296,Z5658,Z296,Z296⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7070 u21 21),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u74 Z2169 74),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 Z545 75),Z6022,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1532 32),(R Z7500 u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2375 112),Z3635⟩,⟨⟨Z774,Z6412,Z774,Z774⟩,⟨Z1751,Z7621,Z1751,Z1751⟩,(R u113 Z2617 113),Z4720⟩⟩,⟨⟨⟨Z177,Z5267,Z177,Z177⟩,⟨Z1127,(R Z6806 u21 21),Z1127,Z1127⟩,Z2007,Z3034⟩,⟨⟨Z334,Z5743,Z334,Z334⟩,⟨(R u89 Z1388 89),Z7401,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2226,Z3373⟩,⟨⟨(R Z591 u10 10),Z6110,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),(R Z7530 u61 61),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2429 112),Z3708⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R Z6460 u21 21),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1796,(R (R Z7659 u21 21) u61 61),Z1796,Z1796⟩,Z2673,Z4796⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5379,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R (R Z6828 u21 21) u61 61),Z1186,Z1186⟩,(R u48 Z2039 48),Z3101⟩,⟨⟨Z372,Z5816,Z372,Z372⟩,⟨(R u32 Z1430 32),(R Z7427 u21 21),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2273 112),Z3447⟩,⟨⟨(R u9 Z637 9),Z6310,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1632 32),Z7554,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2475 112),Z3830⟩,⟨⟨Z967,(R (R Z6490 u21 21) u61 61),Z967,Z967⟩,⟨Z1834,(R (R (R Z7684 u21 21) u55 55) u61 61),Z1834,Z1834⟩,Z2821,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5044,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1019,Z6630,Z1019,Z1019⟩,⟨Z1899,(R Z7781 u61 61),Z1899,Z1899⟩,Z2946⟩,⟨⟨Z276,Z5537,Z276,Z276⟩,⟨(R u96 Z1232 96),Z6969,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2110,Z3251⟩,⟨⟨(R u74 Z501 74),Z5990,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1504 89),(R Z7478 u61 61),(R u89 Z1504 89),(R u89 Z1504 89)⟩,Z2340,Z3564⟩,⟨⟨(R u74 Z703 74),Z6366,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7597 u37 37),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3878⟩⟩,⟨⟨⟨Z141,Z5148,Z141,Z141⟩,⟨Z1076,(R Z6781 u21 21),Z1076,Z1076⟩,⟨Z1968,(R Z7831 u61 61),Z1968,Z1968⟩,(R Z2996 u121 121)⟩,⟨⟨Z309,Z5671,Z309,Z309⟩,⟨(R Z1333 u10 10),(R Z7108 u21 21),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u74 Z2177 74),Z3328⟩,⟨⟨(R u75 Z555 75),Z6030,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1547 96),(R Z7505 u21 21),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2385 112),Z3642⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6424,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1757,(R Z7645 u21 21),Z1757,Z1757⟩,Z2646,Z4744⟩⟩,⟨⟨⟨Z181,Z5306,Z181,Z181⟩,⟨Z1142,Z6812,Z1142,Z1142⟩,Z2016,(R Z3047 u121 121)⟩,⟨⟨Z344,Z5749,Z344,Z344⟩,⟨Z1395,(R Z7411 u21 21),Z1395,Z1395⟩,(R u75 Z2231 75),Z3382⟩,⟨⟨(R u75 Z600 75),Z6130,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1600 96),Z7536,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2433 112),Z3759⟩,⟨⟨Z927,(R Z6465 u21 21),Z927,Z927⟩,⟨Z1808,(R (R Z7664 u21 21) u37 37),Z1808,Z1808⟩,Z2679,Z4817⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5404,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R Z6856 u37 37),Z1190,Z1190⟩,(R u48 Z2050 48),Z3147⟩,⟨⟨Z379,Z5852,Z379,Z379⟩,⟨(R u96 Z1444 96),(R Z7432 u21 21),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2280 112),Z3462⟩,⟨⟨Z652,(R Z6318 u37 37),Z652,Z652⟩,⟨(R u96 Z1643 96),(R Z7565 u61 61),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2479 112),Z3849⟩,⟨⟨Z980,Z6546,Z980,Z980⟩,⟨Z1848,(R Z7740 u61 61),Z1848,Z1848⟩,Z2831,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5060,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1029,(R Z6660 u55 55),Z1029,Z1029⟩,⟨(R Z1920 u117 117),(R Z7796 u61 61),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z285,Z5574,Z285,Z285⟩,⟨(R u96 Z1241 96),(R Z6975 u21 21),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2135 u73 73) u121 121),Z3261⟩,⟨⟨(R u74 Z505 74),(R Z5998 u37 37),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1509 89),(R Z7488 u61 61),(R u89 Z1509 89),(R u89 Z1509 89)⟩,Z2344,Z3615⟩,⟨⟨Z724,Z6376,Z724,Z724⟩,⟨Z1712,(R (R Z7608 u37 37) u55 55),Z1712,Z1712⟩,(R u113 Z2603 113),Z3886⟩⟩,⟨⟨⟨Z161,Z5192,Z161,Z161⟩,⟨(R (R Z1091 u81 81) u117 117),Z6787,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1974 u118 118),(R Z7852 u61 61),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3005⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5702,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z7137 u37 37),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,Z2189,Z3337⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z6050,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1557 96),(R Z7510 u21 21),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2389 112),Z3649⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6438,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1762,(R Z7650 u21 21),Z1762,Z1762⟩,(R (R Z2651 u50 50) u51 51),Z4751⟩⟩,⟨⟨⟨Z186,Z5337,Z186,Z186⟩,⟨Z1148,(R Z6819 u21 21),Z1148,Z1148⟩,Z2021,Z3052⟩,⟨⟨Z351,Z5775,Z351,Z351⟩,⟨(R u89 Z1401 89),Z7417,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2248 48),Z3393⟩,⟨⟨Z621,Z6160,Z621,Z621⟩,⟨(R u96 Z1604 96),(R Z7540 u37 37),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2437 112),Z3764⟩,⟨⟨(R Z933 u81 81),(R Z6469 u21 21),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,(R (R Z7669 u21 21) u55 55),Z1814,Z1814⟩,(R u54 (R u53 Z2742 53) 54),Z4859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5417,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1196,(R (R Z6862 u37 37) u61 61),Z1196,Z1196⟩,(R u112 Z2065 112),(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z392,Z5870,Z392,Z392⟩,⟨(R u96 Z1451 96),Z7451,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2287 112),Z3493⟩,⟨⟨Z660,Z6328,Z660,Z660⟩,⟨(R u96 Z1647 96),(R (R Z7570 u21 21) u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2483 112),Z3855⟩,⟨⟨(R Z985 u81 81),Z6576,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1854,(R Z7750 u55 55),Z1854,Z1854⟩,(R Z2835 u117 117),Z4924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22769 ok22769)
