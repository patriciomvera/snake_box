import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s19741 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 9150666037728258162766) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 8560199055398266290190) (lf 1466419) (lf 1466419)) (lf 140752388227232) (lf 3440993)) (node (node (lf 9346855575561) (lf 141302814277700) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109979) (lf 9224443978236673507354) (lf 138001260109979) (lf 138001260109979)) (lf 8855504637150434525356) (lf 1116982327987077144)) (node (node (lf 1351843) (lf 9224119709167897591816) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 8560199068592405823526) (lf 5302198343) (lf 5302198343)) (lf 17114833147) (lf 98966985949236)) (node (node (lf 97318390292645) (lf 8560054939110678544396) (lf 97318390292645) (lf 97318390292645)) (lf 8781650092566125297806) (lf 3293467) (lf 9297942731852075089960))) (node (node (node (lf 40134926082057) (lf 1157522970164740108) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058213) (lf 1044926379994693652) (lf 12685058213) (lf 12685058213)) (lf 15638257863) (lf 3252619)) (node (node (lf 151736094523413) (lf 5239505895649074839560) (lf 151736094523413) (lf 151736094523413)) (node (lf 12685107381) (lf 801730898189238308) (lf 12685107381) (lf 12685107381)) (lf 9372026984762366017742) (lf 774708756708950046)) (node (node (lf 1368103) (lf 1125974681821151240) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1044928579018194986) (lf 128107132035209) (lf 128107132035209)) (lf 2089087) (lf 1144016570873266234)) (node (node (lf 8707655931444491223180) (lf 9224263826554996965388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16174948557) (lf 3326245) (lf 9298239969427482083368))) (node (node (node (lf 24740957921293) (lf 1157522971104264218) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 9224110711864247484442) (lf 3825655849) (lf 3825655849)) (lf 136905372803273) (lf 3383707)) (node (node (lf 155035032076315) (lf 639585918440816648) (lf 155035032076315) (lf 155035032076315)) (node (lf 4228243487) (lf 8707773020082839044132) (lf 4228243487) (lf 4228243487)) (lf 132507057660081) (lf 900812295390167080)) (node (node (lf 97318121824421) (lf 8707502790911056789516) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 1071954575231582258) (lf 42336231399437) (lf 42336231399437)) (lf 2105599) (lf 1117005968225271886)) (node (node (lf 131403384971431) (lf 7453223274187839537166) (lf 131403384971431) (lf 131403384971431)) (lf 2056415) (lf 3391797) (lf 8855364992568851546158))) (node (node (node (lf 918828892453707908) (lf 1157562554328760358) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33539064487979) (lf 8781415875692177211418) (lf 33539064487979) (lf 33539064487979)) (lf 16040943787) (lf 918823943845543952)) (node (node (lf 10551960982613844549658) (lf 6272631650169745866760) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564849) (lf 7453286337776762372134) (lf 1564849) (lf 1564849)) (lf 16711999671) (lf 1135001675037114412)) (node (node (lf 163830319906859) (lf 8707601870102859120652) (lf 163830319906859) (lf 163830319906859)) (node (lf 61028197523471) (lf 8707773038774536716358) (lf 61028197523471) (lf 61028197523471)) (lf 3326221) (lf 9371864807339775852568)) (node (node (lf 3288702993) (lf 8560054940210190172174) (lf 3288702993) (lf 3288702993)) (lf 8523604047) (lf 3342661) (lf 9371864826031473524794)))) (node (node (node (node (lf 11074117765) (lf 9372081028500401651824) (lf 11074117765) (lf 11074117765)) (node (lf 102816619602099) (lf 8781713106670514438158) (lf 102816619602099) (lf 102816619602099)) (lf 1925351) (lf 3178861)) (node (node (lf 79724190736521) (lf 1157536168196784198) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029082) (lf 7305658340891777351716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1957999) (lf 783715955829489692)) (node (node (lf 1351717) (lf 7453250292487068925960) (lf 1351717) (lf 1351717)) (node (lf 15436677319) (lf 8707908129171172032550) (lf 15436677319) (lf 15436677319)) (lf 17114816699) (lf 837769597188259894)) (node (node (lf 130303739125925) (lf 801717704049704972) (lf 130303739125925) (lf 130303739125925)) (lf 5436465225) (lf 3490077) (lf 9150404808059149271080))) (node (node (node (lf 92919001325701) (lf 1157518572252381198) (lf 92919001325701) (lf 92919001325701)) (node (lf 1396149973036711974) (lf 891810587452260372) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 16040911015) (lf 3449251)) (node (node (lf 1491096) (lf 6567671468958578475016) (lf 1491096) (lf 1491096)) (node (lf 12685058221) (lf 8707664933691781955620) (lf 12685058221) (lf 12685058221)) (lf 9372026984762097385646) (lf 900809546275553310)) (node (node (lf 100617059377319) (lf 8781541966586139164680) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747592) (lf 8707755008982864412714) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114816751) (lf 1080973872671359048)) (node (node (lf 1433647) (lf 8781695091172493295628) (lf 1433647) (lf 1433647)) (lf 16174948497) (lf 3408169) (lf 8855220876281263800364))) (node (node (node (lf 1207006483456327693) (lf 1157533966891794468) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639529) (lf 7305658335394219212826) (lf 8120639529) (lf 8120639529)) (lf 9150666052579048063176) (lf 3506559)) (node (node (lf 12550660251) (lf 8707502788712033533960) (lf 12550660251) (lf 12550660251)) (node (lf 12819325103) (lf 9224434976534976888868) (lf 12819325103) (lf 12819325103)) (lf 9445818464107209818288) (lf 1080956280485314600)) (node (node (lf 97318121808009) (lf 6125012663782550487052) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 8781541989675883348018) (lf 130306155323595) (lf 130306155323595)) (lf 3187075) (lf 136350381572182)) (node (node (lf 131403384938639) (lf 9224110705267177717774) (lf 131403384938639) (lf 131403384938639)) (lf 2056395) (lf 3506491) (lf 9150666020136072118318))) (node (node (node (lf 25840603766799) (lf 1157536166317735978) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949035) (lf 7453286331179692605466) (lf 67623924949035) (lf 67623924949035)) (lf 68727060930637) (lf 1116982327450206224)) (node (node (lf 14966579355) (lf 7453223270889304653832) (lf 14966579355) (lf 14966579355)) (node (lf 2105533) (lf 9224173768856100552742) (lf 2105533) (lf 2105533)) (lf 16644882614) (lf 837765199141748782)) (node (node (lf 129204361732267) (lf 6567788564747913576460) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967755) (lf 9224416980828165046342) (lf 131405666967755) (lf 131405666967755)) (lf 3457297) (lf 9297933718055750565916)) (node (node (lf 7583703057) (lf 7453286324582622838798) (lf 7583703057) (lf 7583703057)) (lf 2089183) (lf 3244363) (lf 9371864833728054919240)))) (node (node (node (node (lf 581641) (lf 141296371138568) (lf 581641) (lf 581641)) (node (lf 1482805) (lf 1125984577425457172) (lf 1482805) (lf 1482805)) (lf 15906709733) (lf 3309935)) (node (node (lf 114910844559503) (lf 1157562556476244038) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548349) (lf 8781397866791225835556) (lf 1548349) (lf 1548349)) (lf 69826438094895) (lf 918823944650850332)) (node (node (lf 160532187676709) (lf 7305712368694143107080) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259987013) (lf 9224434977634488516646) (lf 57729259987013) (lf 57729259987013)) (lf 14020102025499227422780) (lf 1144014371850010678)) (node (node (lf 130304007577765) (lf 8707664920497642422284) (lf 130304007577765) (lf 130304007577765)) (lf 7583965257) (lf 3473695) (lf 7600959370658021179432))) (node (node (node (lf 110511187435657) (lf 1157554856136638478) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388647) (lf 1126008766681628692) (lf 12282388647) (lf 12282388647)) (lf 1908841) (lf 3187075)) (node (node (lf 10330573028833030774792) (lf 8559919828922833928200) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 1044925280483311652) (lf 16980091053) (lf 16980091053)) (lf 111225898279995991998988336) (lf 1080953531370700830)) (node (node (lf 1384489) (lf 8707908112678497615880) (lf 1384489) (lf 1384489)) (node (lf 22146547787) (lf 9224281857446180896810) (lf 22146547787) (lf 22146547787)) (lf 17114718399) (lf 927853684363739212)) (node (node (lf 61026049810447) (lf 6125012664882062114830) (lf 61026049810447) (lf 61026049810447)) (lf 1540282755513507910) (lf 3162411) (lf 9372026947921477763116))) (node (node (node (lf 95117487743109) (lf 765703206922960934) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639129) (lf 8781397861293667696666) (lf 12416639129) (lf 12416639129)) (lf 9150666052579047833768) (lf 734173610343907344)) (node (node (lf 85837127663781805736280076) (lf 747672307484491784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 7305676356389798494246) (lf 12819292319) (lf 12819292319)) (lf 2072825) (lf 783720904101576748)) (node (node (lf 6789194545579406164104) (lf 8707556834106585333772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756332400842) (lf 9224434984231558283314) (lf 129756332400842) (lf 129756332400842)) (lf 3416479) (lf 1135039058432458864)) (node (node (lf 8781505959783715651726) (lf 7453232281387094294542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 137453853294746) (lf 3408193) (lf 9371864822732938641460))) (node (node (node (lf 96217938927759) (lf 1157562554597195818) (lf 96217938927759) (lf 96217938927759)) (node (lf 94905178124558541550600218) (lf 7453376403172240179226) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1639371844329504812) (lf 774708756306296856)) (node (node (lf 270367) (lf 6272640657369000624136) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 1062940778772856870) (lf 2105505) (lf 2105505)) (lf 13872528070709319761976) (lf 95668451065902)) (node (node (lf 1053944578930204834) (lf 8560036924712169029644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 113813078204559) (lf 9224434997425697816650) (lf 113813078204559) (lf 113813078204559)) (lf 3277077) (lf 9372080982320913285148)) (node (node (lf 16174686383) (lf 909805195021025294) (lf 16174686383) (lf 16174686383)) (lf 17114587295) (lf 3359055) (lf 9298239987019668127816)))) (node (node (node (node (lf 1122313) (lf 1157533965012746248) (lf 1122313) (lf 1122313)) (node (lf 12416622771) (lf 765703198936973332) (lf 12416622771) (lf 12416622771)) (lf 15906676901) (lf 3457393)) (node (node (lf 7674638256168252850316) (lf 1157554862176436328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 8560054952304818077732) (lf 8389107765) (lf 8389107765)) (lf 140203907735759) (lf 1116982328255512604)) (node (node (lf 8412526040113757855906) (lf 8781451894593591590920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 7453286339975785627690) (lf 57729259970569) (lf 57729259970569)) (lf 16980598973) (lf 102265520832570)) (node (node (lf 130303739076749) (lf 7453376395475658784780) (lf 130303739076749) (lf 130303739076749)) (lf 14027448521) (lf 3195173) (lf 9371864816135868874792))) (node (node (node (lf 900803498022609028) (lf 141303082745876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1564855) (lf 6272631660065350516762) (lf 1564855) (lf 1564855)) (lf 66527500509225) (lf 3473789)) (node (node (lf 1269787) (lf 6051171642093026263048) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 8560181053094384680996) (lf 4228341807) (lf 4228341807)) (lf 132507192074449) (lf 774711505823563816)) (node (node (lf 57727112224777) (lf 6051171644292049518604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9224443987032766529578) (lf 1679437) (lf 1679437)) (lf 1056895) (lf 1135019267223158860)) (node (node (lf 131403519221931) (lf 6125057700878335901710) (lf 131403519221931) (lf 131403519221931)) (lf 8120901705) (lf 3326251) (lf 7600959373956556062766))) (node (node (node (lf 774704907479523460) (lf 1157536166049300518) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416524441) (lf 7305676349792728727578) (lf 12416524441) (lf 12416524441)) (lf 15906726091) (lf 810737552788455440)) (node (node (lf 846764701413228684) (lf 693629113969360904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325151) (lf 8781415882289246978086) (lf 17114325151) (lf 17114325151)) (lf 2072757) (lf 918828892922937388)) (node (node (lf 8560118009301034123400) (lf 738667309266403340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 1062977062656868420) (lf 1695823) (lf 1695823)) (lf 3547567) (lf 9371864802941729341456)) (node (node (lf 3288719401) (lf 9224119712466432475150) (lf 3288719401) (lf 3288719401)) (lf 1826911) (lf 3547567) (lf 9150485880549023481910))) (node (node (node (lf 113260302041231) (lf 1157554858552557618) (lf 113260302041231) (lf 113260302041231)) (node (lf 105015911276715) (lf 9224263834251578359834) (lf 105015911276715) (lf 105015911276715)) (lf 132507057627309) (lf 918823944382414872)) (node (node (lf 1319071) (lf 7453232278088559411208) (lf 1319071) (lf 1319071)) (node (lf 21743861829) (lf 8560181054193896308774) (lf 21743861829) (lf 21743861829)) (lf 2056315) (lf 837768497676632116)) (node (node (lf 59926403964965) (lf 6567806579146423091212) (lf 59926403964965) (lf 59926403964965)) (lf 122609439662223) (lf 3424537) (lf 7379481348182792060968)) (node (node (lf 11879653521) (lf 7453376396575170412558) (lf 11879653521) (lf 11879653521)) (lf 106390194915959185433296928) (lf 3473751) (lf 9371873843126332932172))))) (node (node (node (node (node (lf 1327236) (lf 1144046255204073558) (lf 1327236) (lf 1327236)) (node (lf 32439284441139) (lf 8707773007988211138574) (lf 32439284441139) (lf 32439284441139)) (lf 1892581) (lf 3473761)) (node (node (lf 82209907429036952849072140) (lf 129749620391969) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260044443) (lf 6272640672762163413028) (lf 138001260044443) (lf 138001260044443)) (lf 9298240007368015970476) (lf 734173611149213724)) (node (node (lf 1368227) (lf 6567806576947399835656) (lf 1368227) (lf 1368227)) (node (lf 5839118407) (lf 8707773021182350671910) (lf 5839118407) (lf 5839118407)) (lf 140204713140411) (lf 1080962877555081268)) (node (node (lf 97318390292621) (lf 8707628891700623392780) (lf 97318390292621) (lf 97318390292621)) (lf 8781650092566125265038) (lf 3326235) (lf 9371729708147047514152))) (node (node (node (lf 84122371432581) (lf 1157554856002420748) (lf 84122371432581) (lf 84122371432581)) (node (lf 846777897163571364) (lf 1071947978161569812) (lf 846777897163571364) (lf 846777897163571364)) (lf 15638257831) (lf 3375481)) (node (node (lf 12282224793) (lf 6051162634893771505672) (lf 12282224793) (lf 12282224793)) (node (lf 12685107373) (lf 7305712384087305895972) (lf 12685107373) (lf 12685107373)) (lf 9372026984762366017710) (lf 783715955963707422)) (node (node (lf 30239724216359) (lf 7453376393276635529224) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557309112518) (lf 1062942977796112426) (lf 127557309112518) (lf 127557309112518)) (lf 14093889002893577273406) (lf 918844286085726280)) (node (node (lf 8707709976289488486540) (lf 8707773006888699510796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027432081) (lf 3162407) (lf 9372026945722454507560))) (node (node (node (lf 42333143965709) (lf 1157562553523453978) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 6272640667264605274138) (lf 3825639465) (lf 3825639465)) (lf 136905372803241) (lf 3408255)) (node (node (lf 102815008792731) (lf 7305550239107557474312) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9224281854147646013476) (lf 8523341871) (lf 8523341871)) (lf 132506789224625) (lf 918826693899681832)) (node (node (lf 101716168335525) (lf 8781289767206029213708) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 7453376416366379712562) (lf 59928551710733) (lf 59928551710733)) (lf 2105597) (lf 1135020366734786638)) (node (node (lf 105015105904783) (lf 8560027918612425900046) (lf 105015105904783) (lf 105015105904783)) (lf 1826971) (lf 3522871) (lf 9150512897748741242926))) (node (node (node (lf 7527046286980976582788) (lf 1157522972178006058) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67624059232307) (lf 9224137733462011756570) (lf 67624059232307) (lf 67624059232307)) (lf 16846250155) (lf 927831143100301328)) (node (node (lf 10551960982613844549646) (lf 6567779555349635563528) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105535) (lf 8560090982201348735014) (lf 2105535) (lf 2105535)) (lf 17047683302) (lf 1144008874291871788)) (node (node (lf 163831125213227) (lf 8781388846397831544844) (lf 163831125213227) (lf 163831125213227)) (node (lf 100949364644900102929465358) (lf 8781560015069509140550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3375377) (lf 9372026936926361485336)) (node (node (lf 7583703085) (lf 8707628892800135020558) (lf 7583703085) (lf 7583703085)) (lf 6375989279) (lf 3539273) (lf 9150666026733141884986)))) (node (node (node (node (lf 90169349832837) (lf 9372081032898448162936) (lf 90169349832837) (lf 90169349832837)) (node (lf 100067639189666) (lf 9224434964440348983310) (lf 100067639189666) (lf 100067639189666)) (lf 1892515) (lf 3244397)) (node (node (lf 97316511015053) (lf 1157552660871446598) (lf 97316511015053) (lf 97316511015053)) (node (lf 9224227824150619963546) (lf 7453232293481722200100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 69826572574799) (lf 810737553593761820)) (node (node (lf 29140078370853) (lf 8560054936911655288840) (lf 29140078370853) (lf 29140078370853)) (node (lf 15436726471) (lf 8781695105466144456742) (lf 15436726471) (lf 15436726471)) (lf 1144052860663447738) (lf 927841589735833654)) (node (node (lf 130304812884139) (lf 7305712370893166362636) (lf 130304812884139) (lf 130304812884139)) (lf 7583965263) (lf 3359007) (lf 7379535391378320605224))) (node (node (node (lf 110511187370117) (lf 1157533965415399438) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416639155) (lf 108856349327380) (lf 12416639155) (lf 12416639155)) (lf 1892551) (lf 3473785)) (node (node (lf 1491102) (lf 630578719186059272) (lf 1491102) (lf 1491102)) (node (lf 12685058205) (lf 8781451909986754379812) (lf 12685058205) (lf 12685058205)) (lf 9372022478413690945710) (lf 918823944785068062)) (node (node (lf 1035923583082487970) (lf 9224263824355973709832) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 127557309112456) (lf 9224263843047671382058) (lf 127557309112456) (lf 127557309112456)) (lf 17114816735) (lf 1117002669690388552)) (node (node (lf 26941189316623) (lf 8781713105571002810380) (lf 26941189316623) (lf 26941189316623)) (lf 8855378520966094717072) (lf 3424553) (lf 9297942734051098345516))) (node (node (node (lf 1207006484530069517) (lf 1157536165915082788) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639513) (lf 7453232287984164061210) (lf 8120639513) (lf 8120639513)) (lf 9150666052579048063144) (lf 3539327)) (node (node (lf 102265185861787) (lf 8781289765007005958152) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325087) (lf 9224443983734231646244) (lf 12819325087) (lf 12819325087)) (lf 9445818464106941382832) (lf 1116985077504344104)) (node (node (lf 101716168319113) (lf 6272586616372495335436) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 9224263847445717893170) (lf 114912724082829) (lf 114912724082829)) (lf 3252619) (lf 138549404860502)) (node (node (lf 7010555477762724118670) (lf 6567788565847425204238) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1663131) (lf 3522875) (lf 9298239972726016966702))) (node (node (node (lf 43432789811215) (lf 1157552658992398378) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 8560090975604278968346) (lf 67623924949019) (lf 67623924949019)) (lf 68727060930605) (lf 1134996725959720976)) (node (node (lf 12819095695) (lf 8560027915313891016712) (lf 12819095695) (lf 12819095695)) (node (lf 1515697) (lf 891803990382641190) (lf 1515697) (lf 1515697)) (lf 17047535798) (lf 900815593925050414)) (node (node (lf 129205167038635) (lf 747674508521160716) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 9224434995226674561094) (lf 114912858300559) (lf 114912858300559)) (lf 3490065) (lf 9297996768450533867548)) (node (node (lf 11879702701) (lf 8781451897892126474254) (lf 11879702701) (lf 11879702701)) (lf 1826975) (lf 3260747) (lf 8855365006862502707272)))) (node (node (node (node (lf 319503) (lf 1157509775756574728) (lf 319503) (lf 319503)) (node (lf 33538661834773) (lf 747687700647411732) (lf 33538661834773) (lf 33538661834773)) (lf 1908965) (lf 3375473)) (node (node (lf 114908697043081) (lf 1157552661139882058) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 9224119724561060380708) (lf 4094124085) (lf 4094124085)) (lf 1648379043718479918) (lf 927831143905607708)) (node (node (lf 99517413531813) (lf 7453286321284087955464) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 9224443984833743274022) (lf 40136939708425) (lf 40136939708425)) (lf 114852675792889672121417788) (lf 900822190994817082)) (node (node (lf 130304007577741) (lf 8781451896792614846476) (lf 130304007577741) (lf 130304007577741)) (lf 5436416017) (lf 3490079) (lf 8855337967672552390696))) (node (node (node (lf 110512261177481) (lf 1157555955648282638) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499315) (lf 1071967769371164692) (lf 1499315) (lf 1499315)) (lf 66528037642313) (lf 3219847)) (node (node (lf 84628054252200188107194376) (lf 8707493781512778776584) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 1062939679261229092) (lf 16980091037) (lf 16980091037)) (lf 111225898279995991730552880) (lf 1116982328389730334)) (node (node (lf 22542605918217) (lf 8781695088973470040072) (lf 22542605918217) (lf 22542605918217)) (node (lf 22146564171) (lf 8781695107665167712298) (lf 22146564171) (lf 22146564171)) (lf 17114587327) (lf 112161125482572)) (node (node (lf 61026049777679) (lf 6272586617472006963214) (lf 61026049777679) (lf 61026049777679)) (lf 5973401673) (lf 3244331) (lf 9372080991117006307372))) (node (node (node (lf 95118293082253) (lf 1157518573862993958) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 9224119719063502241818) (lf 16711622839) (lf 16711622839)) (lf 9150666052578913616040) (lf 756694357259911184)) (node (node (lf 85837127663781805736230924) (lf 891787497707831304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 7453250308979743342630) (lf 17114325175) (lf 17114325175)) (lf 2040037) (lf 810742501865848876)) (node (node (lf 8560118009301034123428) (lf 9224065668171392303116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114362968260748) (lf 1044943972181000260) (lf 114362968260748) (lf 114362968260748)) (lf 3449251) (lf 1144046257687216240)) (node (node (lf 8781505959783715618958) (lf 8560036925811680657422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8389369933) (lf 3440961) (lf 9372026952319524274228))) (node (node (node (lf 113810124972175) (lf 1157533967831318578) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916399648939) (lf 8560181047596826542106) (lf 103916399648939) (lf 103916399648939)) (lf 1639378441399271468) (lf 783715955561054232)) (node (node (lf 270365) (lf 6567788562548890320904) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 1071947978161815590) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13872528070709319761976) (lf 1080959579020197934)) (node (node (lf 1053944579064422562) (lf 8707610877302113878028) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131406606491851) (lf 8781713156148537688168) (lf 131406606491851) (lf 131406606491851)) (lf 3293461) (lf 6420241649148895789096)) (node (node (lf 11879686313) (lf 1062927584633323534) (lf 11879686313) (lf 11879686313)) (lf 778333) (lf 3457359) (lf 9372026963314640552008)))) (node (node (node (node (lf 22541666230281) (lf 1157552656710696968) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058227) (lf 91264028819476) (lf 12685058227) (lf 12685058227)) (lf 1876133) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 1157562558757945448) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 8707628904894762926116) (lf 4094009373) (lf 4094009373)) (lf 140203907735727) (lf 1134996726765027356)) (node (node (lf 8412490009117514285188) (lf 891787497708224520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 8707664936990316838954) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139105067180221) (lf 1080966176089964602)) (node (node (lf 130304812884109) (lf 8560181039900245147660) (lf 130304812884109) (lf 130304812884109)) (lf 16174948559) (lf 3227941) (lf 8855364989270316662824))) (node (node (node (lf 900812294115631236) (lf 141303216979988) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1499303) (lf 6567779565245240213530) (lf 1499303) (lf 1499303)) (lf 1621357445551554600) (lf 3506557)) (node (node (lf 32437673631771) (lf 6124958618387998687240) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 8707755005684329529380) (lf 4228341791) (lf 4228341791)) (lf 132507191877809) (lf 783718705078321192)) (node (node (lf 89464347826477860678582308) (lf 6124958620587021942796) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535388921925) (lf 891810587452407858) (lf 44535388921925) (lf 44535388921925)) (lf 1056893) (lf 1144026466477916236)) (node (node (lf 131403519221927) (lf 6272631653468280750094) (lf 131403519221927) (lf 131403519221927)) (lf 5973286937) (lf 3391789) (lf 8855337970971087274030))) (node (node (node (lf 918820095555379332) (lf 1157552658723962918) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622825) (lf 7453250302382673575962) (lf 16711622825) (lf 16711622825)) (lf 15906726059) (lf 819744752043212816)) (node (node (lf 103364831715468) (lf 7305604282303086018568) (lf 103364831715468) (lf 103364831715468)) (node (lf 96718788214909369626001440) (lf 9224137740059081523238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138555109966004) (lf 927836092177694764)) (node (node (lf 8560118009301034107016) (lf 7305649320498383061004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197556295) (lf 1126029657402867780) (lf 61028197556295) (lf 61028197556295)) (lf 3178765) (lf 9372026932528314974224)) (node (node (lf 3288719377) (lf 6567806580245934718990) (lf 3288719377) (lf 3288719377)) (lf 6376054863) (lf 3178821) (lf 9150666024534118629430))) (node (node (node (lf 113261375783055) (lf 1157555958064201778) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001528610971) (lf 9224281848650087874586) (lf 138001528610971) (lf 138001528610971)) (lf 139104127393965) (lf 927831143637172248)) (node (node (lf 1319069) (lf 8560036922513145774088) (lf 1319069) (lf 1319069)) (node (lf 21743894597) (lf 8707755006783841157158) (lf 21743894597) (lf 21743894597)) (lf 69827377979451) (lf 900818892459933748)) (node (node (lf 59926403964941) (lf 765688907030675468) (lf 59926403964941) (lf 59926403964941)) (lf 131405532684431) (lf 3490073) (lf 7600842277067709333544)) (node (node (lf 16174686377) (lf 8560181040999756775438) (lf 16174686377) (lf 16174686377)) (lf 1827025) (lf 3318163) (lf 9372026965513663807564))))) (node (node (node (node (node (lf 9463472261) (lf 9298276037806919712880) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 8781559984283183562766) (lf 3959857203) (lf 3959857203)) (lf 1925349) (lf 3514795)) (node (node (lf 82209907429036952849072136) (lf 141303082745924) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010609527555859234970) (lf 6567788577942053109796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9298226494919463764140) (lf 756694358065217564)) (node (node (lf 1400995) (lf 765686708007419912) (lf 1400995) (lf 1400995)) (node (lf 13826064583) (lf 8781559997477323096102) (lf 13826064583) (lf 13826064583)) (lf 17114816747) (lf 1135006073083625524)) (node (node (lf 130304007577771) (lf 8781415867995595816972) (lf 130304007577771) (lf 130304007577771)) (lf 8781650092016033906830) (lf 3391773) (lf 7379517376979811090472))) (node (node (node (lf 92918464454789) (lf 1157555955514064908) (lf 92918464454789) (lf 92918464454789)) (node (lf 1499191) (lf 1125991174495322132) (lf 1499191) (lf 1499191)) (lf 1958119) (lf 3408249)) (node (node (lf 12215107736) (lf 6124949611188743929864) (lf 12215107736) (lf 12215107736)) (node (lf 12685107357) (lf 7453286336677250744356) (lf 12685107357) (lf 12685107357)) (lf 8855513644349823500462) (lf 810737553727979550)) (node (node (lf 3691372583) (lf 8560181037701221892104) (lf 3691372583) (lf 3691372583)) (node (lf 114362699792520) (lf 1071950177185071146) (lf 114362699792520) (lf 114362699792520)) (lf 115457138711704186097745982) (lf 927851485340483656)) (node (node (lf 8707709974640019669132) (lf 8781559983183671934988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948553) (lf 3211559) (lf 9372062974519473537064))) (node (node (node (lf 42334217707533) (lf 1157516374705487908) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 6567788572444494970906) (lf 8120639541) (lf 8120639541)) (lf 132506789159081) (lf 3441023)) (node (node (lf 10671595675) (lf 7453124191697502322696) (lf 10671595675) (lf 10671595675)) (node (lf 8523341855) (lf 8781695104366632828964) (lf 8523341855) (lf 8523341855)) (lf 9445818464107210014928) (lf 927833893154439208)) (node (node (lf 92919941079177) (lf 891789696731086860) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 8560181060790966075442) (lf 51132458639373) (lf 51132458639373)) (lf 2105593) (lf 1144027565989544014)) (node (node (lf 131403384971407) (lf 8707601871202370748430) (lf 131403384971407) (lf 131403384971407)) (lf 16846151883) (lf 3359035) (lf 9298086850338686091310))) (node (node (node (lf 1171471) (lf 141298653233194) (lf 1171471) (lf 1171471)) (node (lf 34638576115755) (lf 801725400631099418) (lf 34638576115755) (lf 34638576115755)) (lf 15772246187) (lf 89619862044688)) (node (node (lf 10671579279) (lf 738665110243147784) (lf 10671579279) (lf 10671579279)) (node (lf 1548473) (lf 8707664934791293583398) (lf 1548473) (lf 1548473)) (lf 139654621610166) (lf 810743601377476654)) (node (node (lf 163831125229611) (lf 9224110704167666089996) (lf 163831125229611) (lf 163831125229611)) (node (lf 100949364644900102929432590) (lf 9224281872839343685702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408145) (lf 9372080980121890029592)) (node (node (lf 3288670225) (lf 9224137726864941989902) (lf 3288670225) (lf 3288670225)) (lf 8523603999) (lf 3162443) (lf 8855355999663247949896)))) (node (node (node (node (lf 122889) (lf 141296371245064) (lf 122889) (lf 122889)) (node (lf 102266662445218) (lf 9224443971639603740686) (lf 102266662445218) (lf 102266662445218)) (lf 1925283) (lf 3211631)) (node (node (lf 114908697059469) (lf 1157554859894734918) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224218816401005428890) (lf 8560036937906308562980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69826572574767) (lf 837759151358033948)) (node (node (lf 160531650773029) (lf 8781415865796572561416) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 9224416963235979001894) (lf 1646665) (lf 1646665)) (lf 2072701) (lf 1080963977066709046)) (node (node (lf 130303739125901) (lf 7453286323483111211020) (lf 130303739125901) (lf 130303739125901)) (lf 5436448841) (lf 3408159) (lf 8855274917277769089064))) (node (node (node (lf 110512261111941) (lf 1157536164438687758) (lf 110512261111941) (lf 110512261111941)) (node (lf 1515703) (lf 909835981346619412) (lf 1515703) (lf 1515703)) (lf 1892519) (lf 3506553)) (node (node (lf 1253401) (lf 7305541231908302716936) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 9224173767756588924964) (lf 16980091061) (lf 16980091061)) (lf 1974385) (lf 927831144039825438)) (node (node (lf 1035927981128999074) (lf 8560199052099731406856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663051) (lf 8707773023381373927466) (lf 1663051) (lf 1663051)) (lf 17114816703) (lf 1135017068199903304)) (node (node (lf 25841409253391) (lf 9224434963340837355532) (lf 25841409253391) (lf 25841409253391)) (lf 1540282755513507910) (lf 3457321) (lf 7527172396562072010796))) (node (node (node (lf 1207006484530167821) (lf 1157554857613033508) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639157) (lf 8560036932408750424090) (lf 12416639157) (lf 12416639157)) (lf 8855486620552901755048) (lf 734170311808974864)) (node (node (lf 1286173) (lf 9224011622776840503304) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 6567806593440074252326) (lf 17114325179) (lf 17114325179)) (lf 9445818463007429755056) (lf 1134999476013858856)) (node (node (lf 128105521160357) (lf 6567734521552385032204) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 8560199075189475590194) (lf 130305886871693) (lf 130305886871693)) (lf 3318163) (lf 139648916504662)) (node (node (lf 8781505959783715651750) (lf 747675608032788494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2056347) (lf 3350935) (lf 9372026949020989390894))) (node (node (node (lf 43433863553039) (lf 1157554858015686698) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924883483) (lf 8707664928194223816730) (lf 67623924883483) (lf 67623924883483)) (lf 62129722466349) (lf 1144003925214478352)) (node (node (lf 14966579343) (lf 8781388844198808289288) (lf 14966579343) (lf 14966579343)) (node (lf 2105529) (lf 909818389160558630) (lf 2105529) (lf 2105529)) (lf 2039929) (lf 918829992434565166)) (node (node (lf 837765199746654370) (lf 7305658327697637818380) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912858267791) (lf 9224444002425929318470) (lf 114912858267791) (lf 114912858267791)) (lf 3522833) (lf 9371864809538799108124)) (node (node (lf 11879702697) (lf 9224173755661961019406) (lf 11879702697) (lf 11879702697)) (lf 17114587343) (lf 3293515) (lf 9298086864632337252424)))) (node (node (node (node (lf 581647) (lf 1157516372826439688) (lf 581647) (lf 581647)) (node (lf 29140480991253) (lf 891802890870751252) (lf 29140480991253) (lf 29140480991253)) (lf 15638241445) (lf 3408241)) (node (node (lf 114910844559497) (lf 1157554860163170378) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124077) (lf 6567806592340562624548) (lf 4094124077) (lf 4094124077)) (lf 1648386740299874350) (lf 89620667351068)) (node (node (lf 99517145063557) (lf 8560090965708674318344) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 801734196724121642) (lf 57730333745223) (lf 57730333745223)) (lf 14020102025498287898684) (lf 918836589504331834)) (node (node (lf 103915460010125) (lf 9224173754562449391628) (lf 103915460010125) (lf 103915460010125)) (lf 7583965201) (lf 3522847) (lf 9371846801737359360040))) (node (node (node (lf 110512261243017) (lf 1157562552718147598) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292327) (lf 1126030756914511892) (lf 12819292327) (lf 12819292327)) (lf 66528037642281) (lf 3391869)) (node (node (lf 12416393353) (lf 8781280757807751200776) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 1125990074983940132) (lf 1564735) (lf 1564735)) (lf 111225898279994892218925104) (lf 1134996726899245086)) (node (node (lf 57727112241189) (lf 9224434961141814099976) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 8781713122063677227050) (lf 13893214411) (lf 13893214411)) (lf 9445881521099197104318) (lf 1080976071694614604)) (node (node (lf 61027123585039) (lf 8781343811501069385742) (lf 61027123585039) (lf 61027123585039)) (lf 8120901719) (lf 3260715) (lf 8855274920576303972398))) (node (node (node (lf 112711552868493) (lf 1157522971909570598) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 6567806586843004485658) (lf 12416622761) (lf 12416622761)) (lf 16040960235) (lf 774708755769425936)) (node (node (lf 87971467575436) (lf 1044909887320129544) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819226783) (lf 8560054953404329705510) (lf 12819226783) (lf 12819226783)) (lf 16711983285) (lf 837764099630121004)) (node (node (lf 8560081976655523119240) (lf 6125057699778824273932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129756131049612) (lf 1062958370958917700) (lf 129756131049612) (lf 129756131049612)) (lf 3482023) (lf 1135043456478969976)) (node (node (lf 8781505959233624260750) (lf 8707610878401625505806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6241755165) (lf 3473729) (lf 9372080995515052818484))) (node (node (node (lf 113811198828687) (lf 1157536166854606898) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393259) (lf 8707755000186771390490) (lf 138001394393259) (lf 138001394393259)) (lf 132507057823917) (lf 837759151089598488)) (node (node (lf 270361) (lf 747672309497905160) (lf 270361) (lf 270361)) (node (lf 178125984563269) (lf 1125991174495567910) (lf 178125984563269) (lf 178125984563269)) (lf 2040041) (lf 1135002774548742190)) (node (node (lf 1417261) (lf 8781397853597086302220) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 9224444021117626990696) (lf 122609439694991) (lf 122609439694991)) (lf 3326229) (lf 8855211866882985787432)) (node (node (lf 11879686289) (lf 1071934784022282254) (lf 11879686289) (lf 11879686289)) (lf 778321) (lf 3359063) (lf 9372062992111659581512)))) (node (node (node (node (lf 40133852274697) (lf 1157554855733985288) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170917) (lf 891803990382395412) (lf 12148170917) (lf 12148170917)) (lf 16040927463) (lf 3506545)) (node (node (lf 29139004497941) (lf 1157555961956515948) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 8781415881189735350308) (lf 8389107757) (lf 8389107757)) (lf 140203773485263) (lf 1144003926019784732)) (node (node (lf 8412526037914533249156) (lf 1044909887320522760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 8781451913285289263146) (lf 128107132035271) (lf 128107132035271)) (lf 16980484285) (lf 1116994973108994106)) (node (node (lf 6936768500368374268044) (lf 8707754992490189996044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027448465) (lf 3260709) (lf 9150512894450206359592))) (node (node (node (lf 900812294652502148) (lf 1157516374034399258) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1515577) (lf 7305649328194964455450) (lf 1515577) (lf 1515577)) (lf 136904835915945) (lf 3539325)) (node (node (lf 1270046982769180699) (lf 6272532570977943535624) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228309023) (lf 8781541981979301953572) (lf 4228309023) (lf 4228309023)) (lf 132507057856721) (lf 810740302842593320)) (node (node (lf 89464347826477860678582280) (lf 6272532573176966791180) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132458688581) (lf 909824986230325298) (lf 51132458688581) (lf 51132458688581)) (lf 1056889) (lf 113260637110350)) (node (node (lf 131403519221903) (lf 6567779558648170446862) (lf 131403519221903) (lf 131403519221903)) (lf 8120901657) (lf 3162419) (lf 9150485876150976970798))) (node (node (node (lf 918828891648401540) (lf 1157554857747251238) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622809) (lf 8560054946807259938842) (lf 16711622809) (lf 16711622809)) (lf 16846282987) (lf 837759150552727568)) (node (node (lf 1302559) (lf 8559982879317617229832) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 801731997700866086) (lf 1564861) (lf 1564861)) (lf 17114800359) (lf 94568939438124)) (node (node (lf 1400875) (lf 7453223273088327909388) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1126030756914511940) (lf 43435743043599) (lf 43435743043599)) (lf 3244301) (lf 9372080975723843518480)) (node (node (lf 7583703087) (lf 765690006542303246) (lf 7583703087) (lf 7583703087)) (lf 8523604055) (lf 3227973) (lf 8855337977568157040698))) (node (node (node (lf 113261375897743) (lf 1157562555134066738) (lf 113261375897743) (lf 113261375897743)) (node (lf 102816351084699) (lf 8781695098869074690074) (lf 102816351084699) (lf 102816351084699)) (lf 9298240007368016167116) (lf 89620398915608)) (node (node (lf 1319065) (lf 8707610875103090622472) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 8781541983078813581350) (lf 1630279) (lf 1630279)) (lf 8389615675) (lf 918833290969448500)) (node (node (lf 59926403915789) (lf 7305676342096147333132) (lf 59926403915789) (lf 59926403915789)) (lf 8781650092566125297862) (lf 3162395) (lf 8855220874082240544808)) (node (node (lf 16174686353) (lf 8781541969884674048014) (lf 16174686353) (lf 16174686353)) (lf 2105567) (lf 3375457) (lf 9372062994310682837068))))) (node (node (node (node (node (lf 11074084997) (lf 9372063014101892137072) (lf 11074084997) (lf 11074084997)) (node (lf 1378133375436881971) (lf 8781695092272004923406) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1876131) (lf 3211625)) (node (node (lf 82209907429036952849055752) (lf 141303216980036) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9224227824150620029098) (lf 747687702660694052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9298240007367613317292) (lf 774708756574732316)) (node (node (lf 1466531) (lf 7305676339897124077576) (lf 1466531) (lf 1466531)) (node (lf 126457663258823) (lf 9224281855247157641254) (lf 126457663258823) (lf 126457663258823)) (lf 140204578791611) (lf 1144013272338382900)) (node (node (lf 95119232770189) (lf 9224137725765430362124) (lf 95119232770189) (lf 95119232770189)) (lf 1712209) (lf 3473693) (lf 8855256902879259574312))) (node (node (node (lf 110510650499205) (lf 1157516373229092878) (lf 110510650499205) (lf 110510650499205)) (node (lf 34638307680295) (lf 1125993373518610452) (lf 34638307680295) (lf 34638307680295)) (lf 16040911047) (lf 3424633)) (node (node (lf 1294488) (lf 6272523563778688778248) (lf 1294488) (lf 1294488)) (node (lf 16980091067) (lf 8560090981101837107236) (lf 16980091067) (lf 16980091067)) (lf 9372026984762365821102) (lf 837759151492251678)) (node (node (lf 1324087980348211239) (lf 8707754990291166740488) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127556839325832) (lf 7453376411968333201450) (lf 127556839325832) (lf 127556839325832)) (lf 14093889002892771967038) (lf 109962102227016)) (node (node (lf 8707709976289488437388) (lf 8707908114877520871436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027399313) (lf 3227943) (lf 9372080988917983051816))) (node (node (node (lf 42334217805837) (lf 1157518573728776228) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 747682205102555162) (lf 3825541145) (lf 3825541145)) (lf 136904835670185) (lf 3473791)) (node (node (lf 12550643867) (lf 8559928836122088685576) (lf 12550643867) (lf 12550643867)) (node (lf 12819325111) (lf 8781713118765142343716) (lf 12819325111) (lf 12819325111)) (lf 9445818464107210014896) (lf 92369916182568)) (node (node (lf 128104447402149) (lf 6051225687487578062860) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 8707755013380910923826) (lf 59928551661581) (lf 59928551661581)) (lf 2105585) (lf 131952334995542)) (node (node (lf 131404458746023) (lf 8781388847497343172622) (lf 131404458746023) (lf 131404458746023)) (lf 16846151835) (lf 3391803) (lf 9371873826633658515502))) (node (node (node (lf 3154255887) (lf 1157533967294447658) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 7305712378589747757082) (lf 32439015923739) (lf 32439015923739)) (lf 1941613) (lf 1080953530431176720)) (node (node (lf 12819095707) (lf 7305649318299359805448) (lf 12819095707) (lf 12819095707)) (node (lf 1548465) (lf 8781451911086266007590) (lf 1548465) (lf 1548465)) (lf 17047683254) (lf 819750800632234030)) (node (node (lf 102816082665643) (lf 6272640659568023879692) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300615) (lf 8781695123058330501190) (lf 114912858300615) (lf 114912858300615)) (lf 3440913) (lf 6862963500321660567580)) (node (node (lf 7583703081) (lf 7305712371992677990414) (lf 7583703081) (lf 7583703081)) (lf 1827023) (lf 3195211) (lf 9298077857433082495048)))) (node (node (node (node (lf 319497) (lf 1157502079175065608) (lf 319497) (lf 319497)) (node (lf 102266796662946) (lf 765696601867108372) (lf 102266796662946) (lf 102266796662946)) (lf 128658297356450) (lf 3285391)) (node (node (lf 114908697059465) (lf 1157555959406379078) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227823600260169882) (lf 8707610890496253411364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 62129856700463) (lf 900809546141335580)) (node (node (lf 160532187643941) (lf 801715505026449416) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 8781713119864653971494) (lf 48933166964805) (lf 48933166964805)) (lf 14020102025499227553884) (lf 1135007172595253302)) (node (node (lf 97318390243469) (lf 8560090967907697573900) (lf 97318390243469) (lf 97318390243469)) (lf 5436448785) (lf 3440927) (lf 9150422822457658785832))) (node (node (node (lf 92919001391241) (lf 1157552657113350158) (lf 92919001391241) (lf 92919001391241)) (node (lf 12282388647) (lf 1044943972181000212) (lf 12282388647) (lf 12282388647)) (lf 15503777959) (lf 3539321)) (node (node (lf 10330573028833030774804) (lf 7453115184498247565320) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12684992669) (lf 891802890871013412) (lf 12684992669) (lf 12684992669)) (lf 62129856946281) (lf 89620801568798)) (node (node (lf 1035927981531652258) (lf 8781559980984648679432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 181424653697099) (lf 8781559999676346351658) (lf 181424653697099) (lf 181424653697099)) (lf 17114718431) (lf 1144024267454660680)) (node (node (lf 61026049810471) (lf 891790796242714638) (lf 61026049810471) (lf 61026049810471)) (lf 188022797303895) (lf 3522857) (lf 9371864818334892130348))) (node (node (node (lf 86321394720901) (lf 1157555957124677668) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639145) (lf 8707610884998695272474) (lf 12416639145) (lf 12416639145)) (lf 9150634525732254580904) (lf 734172510832263184)) (node (node (lf 15944730714125) (lf 738665108095533064) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 765703200681836582) (lf 12819292335) (lf 12819292335)) (lf 1007667) (lf 1144006675268616232)) (node (node (lf 128104447385737) (lf 7305604284502109274124) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 8781560004074392862770) (lf 130306155323533) (lf 130306155323533)) (lf 3350935) (lf 1117024659922944112)) (node (node (lf 8781442908838841073806) (lf 7305658328797149446158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16845987995) (lf 3375425) (lf 9372080992216517935150))) (node (node (node (lf 43433863667727) (lf 1157555957527330858) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 891797393312874522) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68726792233005) (lf 756694357796782104)) (node (node (lf 8191210140627843104910) (lf 9224110701968642834440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 1044926379994939430) (lf 2105521) (lf 2105521)) (lf 1693423836756377656) (lf 927837191689322542)) (node (node (lf 1053937981860438178) (lf 7453232280287582666764) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 131405666967695) (lf 8781695125257353756746) (lf 131405666967695) (lf 131405666967695)) (lf 3178773) (lf 9372026939125384740892)) (node (node (lf 11879702673) (lf 891790796243107854) (lf 11879702673) (lf 11879702673)) (lf 14966972575) (lf 3342667) (lf 9371873840927309676616)))) (node (node (node (node (lf 581671) (lf 141296371531784) (lf 581671) (lf 581671)) (node (lf 11363464596172608667668) (lf 1044925280483049492) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1941733) (lf 3441009)) (node (node (lf 6493974569610265067656) (lf 1157555959674814538) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107771) (lf 7305676355290286866468) (lf 8389107771) (lf 8389107771)) (lf 140203907735787) (lf 1080953531236483100)) (node (node (lf 99517413499013) (lf 8707664918298619166728) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 7305712387385840779306) (lf 57729259986953) (lf 57729259986953)) (lf 16980599021) (lf 927843788759089210)) (node (node (lf 130304812884133) (lf 891789696731480076) (lf 130304812884133) (lf 130304812884133)) (lf 14027448525) (lf 3178789) (lf 8855355982071061905448))) (node (node (node (lf 756688309946753156) (lf 141299189956628) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12819292327) (lf 6125057707475405668378) (lf 12819292327) (lf 12819292327)) (lf 62129453998121) (lf 3416479)) (node (node (lf 101165808427144) (lf 639585915219591176) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228341815) (lf 7453376408669798318116) (lf 4228341815) (lf 4228341815)) (lf 132507192107217) (lf 1144003926154002462)) (node (node (lf 57727112241161) (lf 9224443968341068857352) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656686547147) (lf 9224434979833511772202) (lf 128656686547147) (lf 128656686547147)) (lf 2105473) (lf 1117004868713644108)) (node (node (lf 97318524510351) (lf 9224065669270903930894) (lf 97318524510351) (lf 97318524510351)) (lf 5973401625) (lf 3309867) (lf 9150422825756193669166))) (node (node (node (lf 95118293049477) (lf 1157533967026012198) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622745) (lf 765696603612069914) (lf 12416622745) (lf 12416622745)) (lf 16846266603) (lf 783715955024183312)) (node (node (lf 103364831715482) (lf 6125012661583527231496) (lf 103364831715482) (lf 103364831715482)) (node (lf 17114325167) (lf 8707628905994274553894) (lf 17114325167) (lf 17114325167)) (lf 2039989) (lf 900814494413422636)) (node (node (lf 8560118005452542083208) (lf 6567779557548658819084) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129756332400780) (lf 1126008766681628740) (lf 129756332400780) (lf 129756332400780)) (lf 3514795) (lf 1144052854756982908)) (node (node (lf 1450033) (lf 8781397854696597929998) (lf 1450033) (lf 1450033)) (lf 8389369885) (lf 3522881) (lf 8855337975369133785142))) (node (node (node (lf 95668115996815) (lf 1157552659529269298) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001394393243) (lf 8781541976481743814682) (lf 138001394393243) (lf 138001394393243)) (lf 139104396091565) (lf 900809545872900120)) (node (node (lf 270353) (lf 7305658325498614562824) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 7453376409769309945894) (lf 178125984563269) (lf 178125984563269)) (lf 2039993) (lf 1144009973803499566)) (node (node (lf 24741897609229) (lf 9224119711366920847372) (lf 24741897609229) (lf 24741897609229)) (lf 131405532717199) (lf 3408153) (lf 6862972514117985091624)) (node (node (lf 16174686381) (lf 1125977980356034574) (lf 16174686381) (lf 16174686381)) (lf 729169) (lf 3424599) (lf 9372081006510169096264)))) (node (node (node (node (lf 40134926016521) (lf 1157516373094875148) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622757) (lf 909818389160312852) (lf 12416622757) (lf 12416622757)) (lf 1908967) (lf 3539313)) (node (node (lf 151736094490645) (lf 1157562559160598638) (lf 151736094490645) (lf 151736094490645)) (node (lf 8389107741) (lf 9224137738959569895460) (lf 8389107741) (lf 8389107741)) (lf 140203773255855) (lf 756694358199435294)) (node (node (lf 8412526040113556504708) (lf 1062924286098440200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 891806189405896746) (lf 114912455614601) (lf 114912455614601)) (lf 1153060609606910140) (lf 1135009371618508858)) (node (node (lf 8707709976289488486564) (lf 8781541968785162420236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432137) (lf 3309861) (lf 9298086847040151207976))) (node (node (node (lf 1155085) (lf 1157518573057687578) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 8707601877799440515098) (lf 3825655861) (lf 3825655861)) (lf 128108474212521) (lf 3359103)) (node (node (lf 155035032059931) (lf 6567680476157833232392) (lf 155035032059931) (lf 155035032059931)) (node (lf 8523341879) (lf 9224263839749136498724) (lf 8523341879) (lf 8523341879)) (lf 132507057856689) (lf 837761900606865448)) (node (node (lf 89464347826477860678565896) (lf 7305550241306580729868) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710789) (lf 1044932977064706098) (lf 59928551710789) (lf 59928551710789)) (lf 1056881) (lf 1080977171206242382)) (node (node (lf 96218744414351) (lf 7305649321597894688782) (lf 96218744414351) (lf 96218744414351)) (lf 1827019) (lf 3277107) (lf 9371864819434403758126))) (node (node (node (lf 918828892453732493) (lf 1157555957258895398) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1531963) (lf 8707628899397204787226) (lf 1531963) (lf 1531963)) (lf 16040943819) (lf 900809545336029200)) (node (node (lf 10551816850933027127310) (lf 6125057697579801018376) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1564857) (lf 7305712385186817523750) (lf 1564857) (lf 1564857)) (lf 17114800311) (lf 1080958479508570156)) (node (node (lf 32438747504683) (lf 8560027917512914272268) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556239) (lf 8560199086184591867974) (lf 61028197556239) (lf 61028197556239)) (lf 3293453) (lf 6346436649659320827928)) (node (node (lf 3288703017) (lf 7305676343195658960910) (lf 3288703017) (lf 3288703017)) (lf 6376054815) (lf 3293509) (lf 9150485882748046737466))) (node (node (node (lf 1187857) (lf 141300532297796) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 9224434971037418749978) (lf 138001260109995) (lf 138001260109995)) (lf 9298240007368016167084) (lf 1080953530968047640)) (node (node (lf 1319057) (lf 8781397851398063046664) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9224263840848648126502) (lf 47834058006599) (lf 47834058006599)) (lf 8523833403) (lf 927840490224205876)) (node (node (lf 90673421238059478307602444) (lf 7453250294686092181516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8781587041621250719886) (lf 3277083) (lf 9150368779262130241576)) (node (node (lf 8855234388183685070992) (lf 9224263827654508593166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 2105553) (lf 3408225) (lf 9372081008709192351820))))))
set_option maxRecDepth 524288 in
private def p19741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc17882ef022604540a787af0136018c3ac4147882a151c2a28423028e112a1fbc5450a86084408b841509b5045e20d83810a82151c3fd85430ffe226423587af0e76151426d811700050e062a285410ffa151c3fd854305de0ba4171848307020fdc20b847d0ece102422b819d1126112c3ba8799050e10d442687e08aaf0bdc435810c87ef15142a1841709b50e062a185470702105c5c7847c8703150c2a384830332150417782ed0702056c1fb87988703150c2a38483031a00fc23385410ff614dc1ff83fd05de0b8c218841108fa2ea422b84590ed21db4029875901ee07a41ca84b50c3a155c2b5808300ca07441c087bf00da1fe23b4c5410a861ffc29b83fd01e60f5c14f85150c76155c2c480d101720f421fbc5430a8e120c23385450a821ff43ff87fb0a6e09240f384350ed2014c3b683d7053e2eb428a83f70c7212d430cc5550c311da62a285410ffa151c3fd843503ce0924233853705e20bb43ac8395096a185c2a9862709e60ef4243c0b70ec1120e24384050905114e3b4819c819b0bbc1748003022e00140d34063819a05d4235804100c6208a228c4530806114240bc819102e0c4440d4bb98012000a5dbc2ef05da2ed60a98159000e000a2d7c5590b5d2ece00280028bb7176c5d8c41308952ebe0f4839509692eb614f83d709e614543128bab8c6e18d244dc86d05f521de10884da85eb0bd4436c5e10b420442435c59f0bbf17ec2ef484d90ee21ac134889a895321b441181771099129e2548409094d1dd620d87749753151c2a1845508f92e9e21284a0974b0ffc002832a90f70f342a4476b899e21ea3b4c4170ecf151c2a1845b08f90a5e2a083ed08010a563b38297052a1da23b3c767053a1daa5d0c3f91742148a5d1c3f910262e8631f85fc973f03ec15282c705e52dee17582df16f513362a384cc8ba3174416d4b8197020b6a5cec10102060542106c10704192e4e27885530c4d2e361fc85850c6e17fa5c0c5cf0c7f190431f45c18c6e170258ac5510c4a13ba44ec26b1629225e217840e912b115c242489383e60aa4089819c9113118c20748878822103a442c2a903e60bca43cc85110a60bca43ac2c7050921a6197878302c5219e083821d0415213e22e8824906f1184412c425081d149e29c83dd0a4d171632085c49043117420748138a72149a408c53f09660b6c30c861b0ba9185631b86148fb7106c20745f58c8217d22f8c6130c8217c2318c107041d182631886088f9f1e0c19847cd884a13a23c7c1af036620a23c6c5470a8615043e787cd08d21efa3c5c3ff000600141ab45b98a8e15143c7878b08661e322a7c54f0b711eae199878302c915262a484250f9517a62a38545086e10e43ed45b38c4217a22a5c5b3021a152c2cd45a18a9e16823d4c1110b63165c2d845bd8a8e150c2de456f8c6215ba3b9c0cf017d16f60c4847e8a9b06bc0b045498f962e4c2a185410a160f242a6827f0a8e100c2de8549104a21e22a4c8410806119c2a487ab0ee5152643a84030a8a150c4108343066217942a4856f09b6084443288368b7b2e4c1e485430a82142c2a6827f0b79176e20185470a8a0ffc210832508a516f62a685db08ce097c3d487ab080615142a184db0422212c003884f040e16f40078549101e2044409856f10cb033c050484f8a8a150411284e69097041400147ab87fe0d443d545db8806151c2a185db112a209623f81890ee5165e31885968bb7100c2a385430bb60ce423e87a90f56208c1a088848f570bc41748009030e1eaa3d4c4030ee715142a182ed05d21dca2edc4030a8e150c19885e50a92176c3d4847d05f622123d4c40307fe0d442a385450a860bb4174847f03121dce11184da8ab718c42ad45bf8c1e16fa2a6c25f0a8e150c17782e905c60a143e584030ee621bc44b87a908fa22742a68775033d17b6044807a8a9b20940b185b70a9a17b4443482585e20ba40bd8179104a213c00487ab81ae01823d4c8970806151c2a18339066217b42a685b702c605d423f889d0eea2e323b9c7cb08060ba4171828504be151c2a1877308fa11fc0ba833904be1ea419c8b830b6e15342f683310856005c44447a984be1ea42a5859b05d20b8c14287ab108f005c43347ab880610843ba8847170204323d4c5b30bd22e0c19888688ee7100c3b987758a8a150c10e84da8ee71dcc434886510d91dce3d4841f0eea1dca3d4cb830b6e15342f681af05d20bbc0cf812105c60734198833306b61ea44468421109a1dcc09a88988f53151c2a187ab0f511e5e5cb82f68f0716dc3c0c5fb0bd91dd6425813511251dce09082e305de07342a385430a820bb4174819f02a61dd40d78b830efa1e043c187730b6e122c235854d112a17b4199477585da0bbc090815305d2067c2a3854307fe21b443584af0f421dd423783510f2d221e198833f110d21964328b9b867e2e6619882fb172f17945cac6310bb52e4e20487cb8a8a150427147ab8a8e150c236846f0f951ea63d584690f512e46067804c971f00142068002971b2e0c0b18179109d2e2e19f82fa971315142a184da970f082426d4b858c4216ca2d2c6330b4907062a385410382128a5c1c1af02c92e064358135108d2dfe2a285430a82139c27182090806136a5bec42d09c92dee081810503952de61c881e7086e12ca5bbc12902a5) (ReplayFast.packedGroup 6 0xffc1928545006a00b42a3843e806b150c2a0854510161d5c03182f105da0ba401a80db00ae02dc3b280c30fee10cc40d801d0eba013c00140c380ae0ffc195405785d20bc401a80db0a8615043ab8bb2806b15042a183ff006a0cac3fb81a3018500d62a085430a8a202c03183ff06ae150c2a08545101600d41de824b0032085c3b8403587fe045c2a0854300ae1f542a2880b0eae018c29b87f7072210cc1dc82b90f4e079c12484f30c4e18a430b84b508ce033401a878b0ffd0ae62a085430eca1d5c254421781e614dc279862d0c0a15ec0584057805a15142a18876805b15042a1841b082600b402b815b8eae000a016c5430a820bc4174842f042e036c3d987ff005a011c3b840578a8615042a2880b00c60bbc1768ba5057200143fb876502b6015a1abc4330fee045e0d1832281a7104c069402d8a8e150c08b802c842f0ffc1a9835708b2085a28ac63b090f18142c44483895e2172217c2ef05d2106c20b81a687030e04217826b04da218a217c87104ce21f21fbc5590b290e0641f884304d2210214cc26d02c5018e2a0854700c61dbc17483f705e2036a08bc483006a208a089c29f07ae144458a863481a7107c20740638a8615042a38809053e0f5c29b842f0aa218d414c806307ee0ffc1ab406380c60fdc2a3854105de0ba401680d3034e1ec401a80471045034e03183f7022d018e03180070701018e2a38541085e154431a85850a86202414f83d70a6e145423380d3090e15042a382f105da02dc3b1809d0fa60ffc17783f701361d6c3f980630aa6044c02087b081a715042a383ff05de0bc41fb809b0eb6150c40483d701e6034c02183570059154e2a0854707fe0bbc17883f701361d6c176880f003a02dc3b1448787fe0c960d18324885f15042a380f307ee1514403853707fe0bc417785770c4a121c3b183bd049602c400c809b0eb600743f9842f0655121e2a085450a8e201c24382490aa61e8a243c5410a8e200c31285410a8a151c40383b5090d154e17882ed016e15042a38753095300a400144878a6e13ba229c6290af10fde229823b07ed114e1fb85410a8a2df21fbc5470a821d4c001854707ee15141ff82ef05da0024002815100c62e941928421176110fe20f8448885f10c427844238af218a42b343f785720e062a385410ea6000a194c1b110bd0ae617882ed000a02da14cc4670a2905ae5c680d081a70a7c06940c38186205c43f8317110105a62a3854102d210cc0b541698a8e15040b487f2842f151c2a1841708fd078e2aa85688383184c0dac6410b15068e2a285410856138a0a3c44902a5030e40b8319018500d62a385430a8200d40a3880882ff21ac17c416b88721e8a08ac1010229015e3d3843300ad05a621a8794828f11b43d9413f8836136a08bc5470a860bbc1748453090500d62a385410069030e189888a80c7151c2a284510a82201c3b187a30fe610e402bc021103500d6234846f0f6100ce435810e805b150401a802d00660e042a085430ffe151c3fd854505e20bbc174805700c6069c3d7846b1046207406d876d00821d64012802708a1018e02b802d08620e042a285410ffa150c3ff85470ff614dc17882ed007e001440e880d016e11ac3b087af077a092c02884f30eb218bc0f48395010e15642b64057805a10c42a285410ffa150c3ff85470ff614dc17882ed0032030c05b8761077a092c02b875900a2013c3d7876d08d62eb202bc5450a821ff417882ed0032030c05b876104960ef407a802d05de00cc031879902a2108c21885430ffe151c3fd81e9072a00743f4843f022e1ebc02b876d053e0ba41c082ef0066067c01684310a821cec2a287fd0a6e13cc207862702d205ac2a987bf0fc2174c15c82da822f14dc23584b51726185a061c01905da0bbc019854100c61e640a883810e76150c3ff85470ff60ffc17882e9034e026c3d7875908d612a4411804101021db441880d9037e05b4061807680c715140988019005a151c2ed402d80660e042a285410ffa151c3fd82ef05d200b40d381170f3210d40318ba5000a01443f4881b003e1d6208bc033070200b417482ef034e150439d82ed1766056a016c0330702150439d85450ffa150c3ff85470ff60bbc17687af08d6226421984350fd21e640ad802d0005045620d811c8167078c235829d02fe12d430a85ba806700cc00480638a8200d639d8002806704241c085450a821ff42a187ff0a8e1fec1ff82f105de0bb41748063086210cc21a87e90f3200cc3ac80f7022a068c08987d10532036c3b680350652056405b842f0ec2045c04e883b095e20e201ac245003200d43b083bd013a02cc10b85c10aed045e23081c0822b15042a287fd0a8e1fec03184330fd210d43cc80330eb20e042a187ff05e20ba43d7846b1046010406d876c80670ffc17882ef0066026a031c117028e150420a81090a8a1ff42a382f105d2036c3b680630f321144225841d049215042a187ff05d20bc406d876d053e0f5c07982ed022a1d6409f80190036121a09fc5470a821fec1ca81e70a861ffc29b82ef05c604fc2d485ab0aa2154c31a85670ba6185c28a808505b612cc03281b503a61e3208ac5470a821fec0f385450ffa14dc1ff82f105de026c00c8031027e1d842d683bd0aaa18ac27940638a820fdc3e881170702150c3ff85470ff6)) (q (ReplayFast.packedGroup 6 0x14ec08940b38a7602ca057c0f5015d156612a888489e314f427840d181e60342291c5390a45149629c852489df14f4277408781ee021a041c0f7010502c607a80b08a2314ec288450f8a76143a289c53b0a2512c629f84b08aab17642e545498c0a164a2a3c5cd0b0515162e685748a8717342b045418bf6160229bc5fb0ae514d62fd855e8a3f186c2f944cb8c5217da264c6370b8d131e307857e898b183c2b844b58c42182a259c6210ab9124e319860687f3180c1fc44838c020fe2228c5ff07f10ffe2fe83f885b7175416d40e181e2038206fc0f101bd021607b808481c703c407141a38a86068a04cc0ff013100ae07b802a81f714fc5d7409b81fe026a04bc0ff012d035e07d80d681ab03ec06a40d981f603620b6c10502d90ff62a384ca870b151c26443818a8e131a1bfc54709890df629f8b78816f03f405b412b820604aa096c103025904be081812e8237040408d411d8202047208cc1010231047e080811e8417041c10540ef81f203ba0b8c10502e105ce082817282df04140b743578a8214d2194c5430a3d0c962e782da85df0b6c2ec85d685db039403c42e9884e0dec18542e3811201720eac38507f60dfa0e7c1cf05c20752140c10501a5009601287ca818704140614229819201f20b4c10508b606340b840c1820a06fc09740638826103a012c42d0aee10c4114842d0aee10ac17782e300c6009403281cb084a03040b484310965018e216802500ca0b8c1778063084a074a107c5f30c3617e2031c42b004a01941ff83fd00c60ba4212841f0706083c140885a85d3004c0124063804a0ffc1748425083e0c8c03142e985d2109401281b310f60e02174c409081605cc20185450a862e1c2a2854109cd0a062a385450ef61f0c21a87c082d315140b4406380ca0b8c17781d307fa0ffc1c185470a8a217c42d820f064a018c140848d06ad0a062a385450ab108a62058bb6841f215c1b0885e82d30bb42c4877f08661de2060c0c1035a06cc43740c18652214a012c42d0049015e02881a6804b10ac10784090a861504012850b05061524413883d084a107c1e4885b10be215c12f84090806151c2a183ff07fa0df442c835b0666179c2f586330c1e18342bf80c101ba01f40d48167092611fc2414025841e102c2a183ff07fa08a4212841f05d209f45db84b3004a223c448888b00c60a040b484fb0916114402b837c88a31e7c21b87ec85d3083c114841f084a0094447889108a22dfc02bc4b308162edc445806310ae102420185470a860a040b484fb091612bc446847d00ae0cd442481350f3d00961748229083e15ec20f8b7f00490c962a3854106490d5e21c8800845308a42b4889085db151c2a28578804b009414042e9802e2182140c40b0a8a2edc25985b902d210dc21a87de8453005c2c28860841f083c1148829085a10ac17782e305da0ba443c8549079e0ffc1fe8425039a15aa114c20f06ae10b42a084090a86142c1408549107a0804119841f085612cc216885b08162edc03188570a8210242a1850b04be13e429b856d057e08a400185c30bb2192c29183e5018200442bf88150c1e001c00285b5108a207c254c17702c50d5e17782e3085a10940e6842b083e15042048543041e142c12f83ff07fa0ba414283cf06fa15441ff83fd06fa151c413882f106620ac41681af06b612a43e0420f841e0d5a0b4c0630a8e15140b484fb0b721f8c21c87dc82d3151c2a285430969018e2a2854100c605a42aa84370fe9162621a84370f7915ee00b885a8af31f243be84390f75154e07280aa841f154c1e5820e87031dac44f420f885a0e0417482e3051608cc1074381884a15e417782e3039a10c4174828b0816151c2a282ed070215ec3db87b5086a2ed43bb457b884a15ec3b581af0b0b133c42a457b8856218400b8890841f102c1074579885a15de20f842b0aee216a2b6c5470a8a15b42f487d7086a1f622bbc017111515b62a385450f0e1e2421987848aa711442a9856d1051154e2288553105a15b6216842507fe0ff417782e3039a10ac2b5c37d0aa1154e228842507fe0ff417782e3083e10b421581cd06fa15442a94569899e21ca2acc79b0f3a10cc3c845558a8a15040b487a48aa70bbc17181cd0a8e150c2a08835106620bc413882b0f1e0d6c3e387c50f8213ec254c4af095220c22a8c0e500f913ce319860c896b20143d084390fe112ce1ff83228953102420185470a8611f423f833902ea21a2012c4ff09fa0092228c3fd07a110fe1a1817b072110be18882f687231f3c0b1435786ae10b442943578856211a192c7b90fde12343f542f18fce1eb423587e48573124c19782178f0218420d1c2b30a3d056e1cf8400822f14fc2594099874e026206dc0fb01b503362208443007502be1db80ae818706fc0b94057883216f2027c56d0bb2178a01ac61d005b18142b5402b83d20e540414025804a150c2a0815a804b013c00c8035086200b42a185410a8a202c3ab80630a8e14dc17882e9000a2e2406d877101e600ac3fb845107220ee401480250eca1d7412581e909e6189c31485670c2e021c5d7804108ce03343d9402b8a86150417482f1000a036c3b880f3000e006401a84310a8a202c031853705de00ac01387650eba092c1de81e9072a13cc31386290ace185c0438baf0082119c0d387b2809f) (ReplayFast.packedGroup 6 0x7223f3c26702c5030e06180c08fcb0c4447547e3837e17523f0c4cf15691f7600887dc8fbf2a9c09b8a848fbb238c26788ee898b00444714237846e11c204fc4c5013d181630285dc85c7063417147db937e1f6600b89b88faf0f9c1e847d5867e23220fec1f703fa01723e9c2a9033d00ce18c813900651f4615482a10ec508de25a859a838f08dc0e3812e8f9f0b1c14747cb86960bca3e4c31f00711f1e02d82af00b91f162f082fa83370b5c1ab41938336064c147422f845e082a3e1c25f04191f061b4834b066d1ed613e820c8c4f04d41888032837307c40e54183830606e40b7413b848204ea30dc45b0c4d03ee29f80fa8b5303c430d416b87aa05aa07fc4210b51026607f8098822b106c08a423f852608fa2f7c2c90bdd1ea60f487b4822f077408b478582021e12068c29d01a11e8e1ca87a88f3f107c3d14511883e1e7a0abc3d70a2105560ab82eb02a9003600a800c8eef11743bb47bf82f6058231ec2cd0c791ef623281728f77040c44b47b98836088408c427588c609d23dbc2730ef91ed61ca8083006a1ea22eac42d0ba91ece119820a8f630ee421984f08f5f07ac0e54117891e045a3d6c9fb140e0d6c500420985d60b9c104463d8a120fe61f4835681f70e541fc80fa8aab155431e445588b605ca07ec45501f9108e22a84228f5307a425847a788aa20923d2c14f02351e8e20987a189ea11223cfc41309ea112a30bc3e50c2d120e24184cb075d1e760f581a68f3705dc086432b8f1e0caa12bc257016d1e6623084a48f2b119419b409b83ea026a3c8c461038a05ca3c7c30907320c2a3c6c7a902c51e2e15482228f130ac40f5819c8927124c2cc478787360ff23c2c10503421b623bfc00710951df60e181b7051d1d96106824d0c610456163811f0eca04523bdc17710ca0444262c4c50b391de60be810c8eef14a45d340fd882e209207cc0f901fa029a3b5c4f509b5144614f85108b87107c20984f5089d141e283835684130824111458584aa093409641a581ca036c06541a183420b9c0d244238822170a1dec3410b090cf60f48395022d092e12583bd0162108c042433b86760cf4241400d8026003447b41958ed618c416581948ed70b440cac3eb01dd06460cb8191051d063e0c78195051d17fe19f82b8839310a40e445fb875200ea2ebc45f06ee0cda2a2c235025d06ee2a285e0813310a400381450bf6175c0dd811d038e0264012438387ce0e0a04cc0070132095c128876b0239026601b80990bfd0cae19583088edf1dbc3bb835f06c22d0a3bbcb4f06ba2d223bac2d907e203ba305c32f0c1611c23b7c9eb13ce0d6c4f4429b883e0a6a3adc465059e1d6a301c34105ed17be00481870c0617bc08f82a10edd1dc6230816e8edf07b4147414b800e052c08d45ef830e00243018255023d151e2a385ee8edb0e941fe476b880604b2095c3ed06ad030e09580c28ed305cc151816e84eb09d40b8405f831a05a402f8767854a031c06b412b825605bc1638765849e1d723b1c46502e11d8603f807a8ebb07cc151828e8eb70b1c0b940ff81fe03f40038145006d1d6607f80f9037e01da366c42b06151906008801711f118ee2048403090a11fc1d083fc8c6f0e941bf4635884a14a42714089867e0cba02bc1f500ad0016044800505c6016c2e8c2af01ad145622e841d00c504ee2d782ef044e04ea11fc2b7047e1742068c3d7008e11bc06885150a2513be12284ee8c6711940b9816f054607d40d3425d84ba02da316c40b080e112a2e0c457110d009601285c08b5300942d44589804a162213bc02504ed056e012815a8ab300942ac4401804a2e7a179c02508010a3e01282f2851b0a3416e828e8c570ff41bf81f10c5306140b74627804a05bc095812f030a093c179403380660be2312c23b0259188636686c908d61ae230dc3e5058a2e8230bc2c50a49161e068802b03c6161a243c29f07ae0344243863b0a21185612583bd09e2184608b86190c55183e13681648507118c141460d84da1eaa305c6090bc90c6e0bc833f0aad0b8e00282e2809f013c18d460786720182302c4b508e1180e0c380090235180616285228bff001c0a2803c8bf7001c2fd429b820a22220b5c0f30536011c0b545fd82a600ea2fdc145023515ee2bd832e8bf3041422d840e8bef041422d85e88be7116c0c6816e8be31bdc24586f28bd3105c20745d38202174a2f1c54b02c5176e07d803500550a0e14181728bb309f40b945d7828a04aa2eac23b025d0d3622c834d066d174e20c840e8b9f0b5407745cd800e047a2e5c35b065d171e16582848b87107420745c1855207ac17945bd884e0c1a2ddc3650be2045a2dcc00f122113361d084cc8b6b0d0c19f896a870b07dc1c245ad862623722d5cb810a49012e0bd804a8af715ec2f745a986160c241cc85888b27164c02d45958b362e140b14593855e067a2c5c135116116261e084008117022c02c443b895e10ea2c2c2f70096160e2a185e08b031e5c197457f83de07322bdc54f02c109ee18c88da84ef09dc13d4579843e050c08a427b84f60bca2bbc25f02c506ee21481bb028204aa2bac081009515ce0bc81390219157612f855c8ae314d42db41c9839204aa2b6c54b02c115ae2ee84b508e515a60808bb88ac304043ed455f86860cba2aec21104190fe630c83f88227))) (q (q (ReplayFast.packedGroup 6 0xbfc3494b2d842a2b72132c26507ca099c13483f781c20fdc2914b2587be0f943a641b98372128243cc2eb0206040408288790399159620583e70615144e2238154871f0e3c1e980830a262eac2b2417f82fe044212cc10102060554000802f04b2054c17981f3072e0172591c001081a0d2c19b8b15873a016a56cc40708160e7c1d08448959b1b2436584330d812b06000803902021a0433b866f087223ac00f864c954f07cc5ce4a9f8562136a3e6c7cd01dd290639084910dd12806080810514011e9608381010f4a041c0808105155a207c52041f58002040408281a1054607d251dc46702fa0d0c3c241f580b607d40cf4a19808e260a506c5b70a8202fa23bc2b10202041423b8a0183ee067a4c8c001080e1034083848500c226424cac103020a07ac0e6497b929a26541338952929b09b4134894c92b30404082895902f225ec19f897e92b3256419f895c93f7041c082899104ce260a4d6c4cf135927a605184e892a325440be817714bd25464a88179129523be02080430db1238e203840d020204140d0847d03ee06723e9c0010202041402d87d300c12376080810511ba05dc596834116452376559834115810bae083810105ce0bac11147c980021f22278c249086a13c2464c1e90109227e1f382f28ffb029c3fe80aa91330394053489790a2032444544218842225618583e70f1e0bca449c27d0c6121a615980d68f93102c18f88690f9122461cc83a50eed0456391840e81f303e408a460781f2181a430c0f910c11f3e07c87ce823b03e408e436d81f20db23e5c0f90f95064e07c81928f6f03e43db418f81f2063a0c8c0f903211df607c877c8ebb03e43ae45ef81f217ba30dc0f90c35009607c802481ff03e407f458981f2162213bc0f904ed056e07c815a852f03e414b455981f21562179c0f905e50a3e07c828e911f0c4417c8b97066520ae07c840310552236201823b09a613a2445c2330c61015602a809a90b703e4215882b8f1e216c18547fd84a202da2bac7fd0ae9105600384148f37097c415454b882e152a2cac1770b2a1e6a444c1ad0da117e612f878c882310442fc488788c604144244885885617da140c463050117a622b85e8910306bc1ad857a90ff0b34145487d86822e62096c12d03da04ba43dc9d113ae0d6c4e747a584da09a451d4415882a1e9243cc2cf05920b7c16e863104451f3616880a88b5f1f341ab404f8772007c21c804f01090d9617f8364827b04f42d7862e86a70e841a946758cea000a43bc2af033921ce0f9819c90e307d40ce486f8556035a0c0c6a7000505260c081490235045610e811490db001c080800290d70aac06d47cf849a1f3a430c3e905e5216619a83d090af11940b74851846602aa37dc4250f31115622a81a687fb0ea41fe4115822a0832303c2cf03e20a3a1bcc40d0206101c4358acf0df613641bc835907320e5c1cd847d0f3e2b5c56a885701122b4a1bcc379020604045418acf10d60fec4308851081a0cdc3e583490672259c56b82fb02fa21b21bcc103020e2b341bc810702021bec26b840b09d209343c581031432101c26c885d15a62b3c4308001079a290c0dd89670c0e2e6237dc10310c21bec4378ad110b2040c37d886f15a2218437f8acf10d60fec428840d02b60e941d383370dfa1c0c32c8ad3067e0d041ae835b0f5121be435840b0f1d1bee0818acf10d62184205839907361bec3cf8ad506221e3c568486b820621ac0838acd07820de2435c10310a20bca434c39d060d218e39c878508d61cd2198c3410661218608181011506041c56682151431217e2678acc90bb136c27482ab049a088a129c24d04a6136a42dc3e705e5216637d86ff05fe1c0242bc10307360d9c1b48ad115b22b3c25783110e5121560be86d690a72c940d98ace909b06b40d98b1c90931084031411d8012047207dc0f701f516a629c85a89087105c421476b88261daa08bc38b022d1f0622f87c0905706a4415484785460a123acca15000e234a061c42d037e1d64061484586e2102c00144cd880a100c0e2837702de1e643ca81f709990e161d28384906f041441b454b8a2e22520b0c17902c204d42a5484388c6145c0c684849083005c566483f802e2a1241ec1891077145c23f411d823a047c0a1818e9073117c41248358a2e11f231dc40902de06dc31d4833807a00e40fc815290630d044b9482f84d62cda1c8c34102ee0e42416c5f5076118360d7860c824b04940b247d383ea1f4a11bc2370219027e04f810e82c306bc0b0464b9026038c1fbc3f70c9520ae23181729053133c506482789ea138a411c26914a5207e133826b153d15b60d7856c903b0b5c24f812a82c305e40b041bb868206ea044c08909272e5c5c5443b892610ea40dc4cf160d0de62678ada86db0de41b682f290330cfc2c0481785c2067a40ac4171605203e30282fa901b05f4238437186e20c2a405c26b165520262098b5e900f05e43f34805882e2bc2401cb97085d20061ed84828fff0d1c0ddc86503760bea3fec5350b3d1fee0bd804c82c705ec0b145838b060132102c20502c51fe61a3817d00991fde09a879a84531e440e2837704510df61be813d0b5e187a3fac01715211fce10a810e8fe308543f547ef84ce1e323f6ca95099e2a7a3f5c2670fd305e43c641c9802a005c4e64145828a) (ReplayFast.packedGroup 6 0xbfc1c4810a862b14ec5e88745078e031c0ad82f30d3a1cbc1c383d707660bfc085c82d07fd02ce20584eb09c613dc206850b058e041c08284f9032602cc17382850172031c1c6810b062a1b8c34e80d10ead0e36355873b062b2c9416283f6861f11b423787508167102c275840d0a160b1c08280b30912040c0e684e309ee101c0c98485014e0004080858909ea054c1c0825d03ea0e641ce803a83eb2eb42f88491091e1d4a0efc73d0d5a1d141d985a88167101c206840b09c613dc28584eb058e064c2428001020e041427c80b303be0f3414282a500c21034285840b09d60b1c0838105079a0a1417383c109c613dc05385890002040c080882702a609740fa81cd061e00ec03b8bb1071a0c54351865700d61bba18ac31500d201b4356438d9412250c1a389f4862b1944336895317190c3e03f839d074e2e34354872f12a61baa0fac001112217ec18a41df8d562c9430b410b8d421ad40688682816707d44138401080e103420584e309ee142c27582c7032612140008103020e040408284f9079a162414284d70ece0e1c173829100c20e040a981df061e090c1c686a10d6a1a7c34186a50d62011c08584370165100620584e303ea13d42004315820604142058bbf0eee072c184c3e706de0bca0fac40b09c613dc206850b09d60b1c0c988270611064e0838105108e0a8c06388e3032607d2184c40b061a0c24206850b09f2152c2288b250c2e16ac1d9874b0dba11bc5aa831516b1185e08381050e761ce416286170c8619245d5854902ae038434880b90dfb0a9414245ab871a1d9c12144518d421ad435786b70d5611bc1d983dd11061142200c40b09c613ac27b840d0a160b1c18683090002040c080810509f22714147815308021f3c14882a30a9601840ef8243061e0e3435086830d6a2ee4023846f0622269a1c6c38d01e22c942d486e30eae11bc228430f88160c341848101020a0c3c1d98bb90db9090e1e983d50d35077e355873b0d861bf436c80f1164a0b1412181df0b55271620584e309d6103428582c7014e00041868107020a0b9c14283c705e612ec5df81ef03da00ec12e491d8cce10cc33447e58a7e14f43a747bb8202040c18c87bb027204cc57747bb8206040448e83e3970e1f920e0c3e303811d961f582cb019203ba34bc2d900f91a263dd8be3142d143e34b8b370d1e1a24349848f086e2d9a228c53b071a0f4c2288bab0a1d16b607b83b31701139e29582f2857f16b415f427d804208c6467891d026a23d2117c23304f904be1178231085a04ba13ec20b09ae139a137c27d0bb21d940b8421b820e08cc445842b04de103a10cc21904360a3a49cc93902f627122f7c29904da28320b4c41902d217bc2f94bd597aa2e62115c2190456082a1bec43706f901560e2816f00aa01ea094c1ed059e04a40e64be3826604e451046458c8a132c1d84b8187261142558c0a309d52396081810116fe1eea46ac1fb02a50c6646787e506320c4c55c48cf91ca2ac409b8a868f7723545c088ce8b9b228c45888ab026a0c4445287bb115916ae29c85aa84b7096c0ac85cd02a5254e1618952934704cc09a890a92ff149c5d088fe8a4f04cc09a8932857f0afc29345ad8b5a0eba4aec97f134605e44ae4be1866e0f145d84bdf8bba16cc2e54bdd920e23841bc810312160554193813506221b02273c63109d2139c212863c97b70f9c1f5807c8b0b08ec264432b88560caa097c631025a04bc2c28bb497b30d6c4474bd780b6174402e419983320d3c2a5420984121f3a5eac3390a952f4e1cc83a700f1135620184e909aa082a283c36b066d0cae210832a899302a424ec25d09d10d361d1848083d707ac0cf834d03390b361f585ce84df10ac18584eb07da0b3424e8506847f0a4c101823f099209ba314c45b0c511f3e15087ce97a30f9c1cb82f2904f107c4134bcf85ba0b9c0e54bcd884a2efa5e5c34702f611ca5e3c20d178e18c25e4c1ed02a20b7c0e54bc7849a1ef43b1875b004916b626586448b0313dc11684e88a8b0d042c042358a8a08d416a80a484f709ec18885ac84f709ec5394bc5864200e25e1c34702fa0bd244bc08f00f1214644b8195832a21423b2c20d0eca00925e0c1fb049e0a3a5dfc52908ba128a5decbab02ad0d961c48364827b10d409e84f092a70f9403784910c95070608b806f058207022ddc38b0b752536144828d059205ba4a5c94b129a254a3c4c47d0f1212024a8c33d006a232207cc0f910cd251e4a88947147205ec51f4bbb80d2076c0424055874601521b2c3db06c923261ca88c897732eec5dc8b2902fa25f25ddcabb12b605ec54b4bb982f205dc4ce4bb7836606bc4f24bb585420b241474573895e08da21dc139087615ca3d5c35b035e1eaa5d8c39905e52e265bf8b890c992ebe0f381df0dbd2eb6377873f091a1d125d4c1070ede080c5204ba7893607320e0c1c101c500f60008037074e00f25d2c6730036195a5d0cb0b02722a425cfc40d081612e42504b97873a0e643298b93803a1b025c7c6c30d92194c0008407081a017435c8481008a11b44594b8d8e4a0e9c33147df8fbe04cc09c8ae29713007c33b4a17942604dc50b48e9826a23a25c3c13511ea0c4447b4b81826a23423f2c8e70fca23925bfc01b0042197a5bec6bb02161b425bcc6db05fe1b7259bc68f0d2a)) (q (ReplayFast.packedGroup 6 0x6841c0408b88161e3c02782d90a520aa4045807b0eea02e420582a909d213dc0008103020213e4264803b047e13d40a9423f800200ec205878f080e10340eb81f305d611fc02c83fd01ee08fc225853b0a06121c1eb815700822eac36e85138dae0f6c2d64503820204143438b371771022e00084070206103408281cd039e26540f6808b08fe0e02264c40b0991130605b80a888970404082874b0dc2100439642a98a52013c16c840b09ce07dc0fe82a909d202a406680b685530b6429484df01460aa20fec40b0b0107de1d4839b00f600041d08407074a103419b840b0f1e07f40fb84c103f6130c22182bb0702140c36b81150e4a112c3754503880e040c2068101020a007c3dd8319170e17345ee897f124a24c447d892d02fa0d1c44044ef820604040828439063224c40bc890a8703040408286c70d721b1420086c085530ea400083a500720e84203840d051e2e7415683810a36121415484da89cf040c08281f10399120e022846d0f51114601c8154889f1b7c23486e0856f0ea415b444b808a01b44ac89408887040408286650caa198c32f840185fe2ee21ffc715073e1c4a1fec40d080e11fc08386650cb6199c33586630cba197c32a865905fe11ac1018b4686c7193c243866a856f1034205839d06fa01c4252423f8e161cfc38b86ff0a7e0adc11f416b8e4e025439287230d1e1b5c1ed816a824707a4091824106c50df6081840d020a102c1ce81ef09490d8e00f837c8107078c28f861901060d8c1a187a287ef00644a843f586de1034205807b075212921f9c103020204140f68151112e072a1e9c1ed03990f1e1e386a300da19421e3c06f00d6195a1e2c4f7020604041e240cd875213dc000810302020aec06688d4878b110c46a42bb80020ea41d2803a84af01dc1ce807c81c30114059c01f0b9902561da83b30e55013e05985090a0202ac053825109be14a404a804f09f20f341e480e105760f14341869b01e20f7c34c853d07f60e1c000810302020ebc2fa862309de0ffc34583d304ae0bac348815b07462b642fe43c5880e041c080840b10b90aee00083b507661a6439583a7073e2f5c06a40e188161e3c1c383c5078e0f7c05d82bb01c216342c78bab09960ebc1da81570ea90f1e07983870d661ad429e83b507ae120c1ed86ad072e0e6c1cc839d03aa1aac35886a90ca2019423484330086176a1e2c0f30d4e1c7438f83df0a7a0ed41eb848285df101c2068397073611f20f7c1ef039509860818105039a073c0f78078848b00040818101106508260d789a2812b139c059404f816614ac17980b301560b4c053825109be1d242948095009e082412282ad04c22e72122c10506f2040c08081550d8e268c47081371531082635782d30206137c3a4804f0de20b041c3853d01e20404122828f02a20a443638249078a0b6c17781e30c5e0ab41f9874704121ec41e38bd30e4d0fce1fe876d0cca1c9c00f8bba855b101c205844f074a18b2122c6f1048a098436382ad078e130c31643c78206040413881ad03622e82138c103020209c409b813913710ab60488076852706b40d88b0a84e3040c08089c30266274a130c2e70de21abc0008407020610340808bc103f207cc0aa87470cca01dc36e8ad900d21ccc240805d08da01144a042458de2102c3c786af020609140fc866500ee01a445d801711850916378840b0f1e1abc08181010d8e082426184c10c6e0e6c393873d00fa0f8c03788c684131b1c3a484070206102c3a3844b086a24cc0d788fa809f0e1c0818105039e04a40e681ef03e201945e986c703ae19943a387270492013c1dc801f002e04f20d5c1ab0206041c10440958166040c055810705a614a41e386f1012a0fdc06f81ab04130fcc4e541ab8206041c0d681b115cd037e083810507ea0de204ac0b301560b4c08380a704a214a41e386f109be1d2435784070202102c27c809504121c6406f80b901761a54434885c81bf04141bc82c1020e040406f870104460aac14882ad0d2a09c43a5855502ad037e160853d01e2091414982710b9217142a483250356037a104c4070202140c10484da812b02cc05582d3014e094429483c70de2137c04a85090e31025600c83870e9214f435780f1020e040415d826102be1b743c58701048a100414781d7012a0b6c33281e3177510062038a9e878f040c08283c703990fde047807687eb21344ed43f3835e27aa1e3c0950002040c08281cf03da2f4c01d43c5820604140ec81e70de22e9c3a3438d881622521a8c103020a0da41b581ce862b0e7444f428587ce2ec20efc1030202144a059c0b30816134427140b38816138c275840d09f2142c16380b317a20c2c14280c7062a077c1c683510e5a1d2c35a874307660bfc3228600871b1a0c34a81df166e1a3c30083b30c89031e0838105018e1bf20efc3f303bd0d46142840b081a138c275850b058e02cc5e8830b09f20f5c18a835103bf0fd41ee83e103be1c9a1a8c40b09c6103428584eb058e02cc5e8830b062a0f5c07982850a7213e41a88601177a190a1a8c6af0d5a042c3544315820e04141cf815b078e0f144238323073e101c206844108fe0d42142c40b081a13ac28582c701662f441858107020a1d3435b87570e8a0f7c078853b062a0a14152869d07ae042c397839f0713209c191410b8766) (q (ReplayFast.packedGroup 6 0x4040828489094612841b7836905aa0e5c1cc839d03961ebc02e848103da113401d84eb014607945c4813d022a079e47588b1147624c208acb89080e10342408103020204541f1872883cb0e64000839d00760bac337411580020174203840d0202041420584370cbe045436b8bb9002a120a085c021011503ce3978729091a1baa04bc103020a0b542bf40958206041416a83d2811b02343a784370e55023621a84390e51022e20584e28043013c081810505b214a4154808b09be025c0798775014607f404a802106b202340854147820604045c480b1027a0d6c47b8925026a239a09ec103020224b447488f88163040c08088ed0a4e23fa046c407011a036415582b309b502562038103020204142058129012a0e9c0fc8146812b000420381030202102c03d839908921142010c13d00ca102c3c783870c5a00f401080b100f6025436586530d922e5c0f4824a8163040c08280e0812b0194205878f070e040c080807b07322dfc04a86690cce197c48e81e7063202c430a402182020414046809110ee0082058c065070e040c082807b07322dfc04a865f0cae247410488fa812b091c0f280850496159c3a48453012a02c209ec001080e040c0808105081619f4340867f0cf60ed41cc839d00ea112401c864d0ce605540f4866f15822e24124897f041204f2175c39700ff2e5c5c740218c5a101c206807f07460e745c684810e821b1436d802109dd0a7e21a861482d70404082867d0cee100433840f3812e031402740978116137c154852908161e3c2038103081a041404b816b01e62b6415684490642093c0948399154e0cdc03d84810a020e3c14e804704f6004c4b9429596f21b5a089c6c908da1ae2079c097011614a4027840b0f1e04140898399064e028c01e812901e5011e12180470d0d09ee50189f306822502089c16b012e022c26f82a90a52013c000840702061034083810109f20f341e487750146140428481fd00ca00e40aa84db0f1621e423f8355052a1cdc36186910e461ce412483b9022505ae04b8529009e0b64000805900b626541cb80f380f60d8a04bc08b09be0aa402784070a02136c082840d07460e74203847d08161e3c1d384490fca0e1c0818101049a1f4c0af81a10146140c12280f307ae05541c0809702d609ec34480cf03c2173414e80210cf109ee393872b0e4a0ed4400416b88161e3c1c3816b04f61eea04bc0e505d6025a045c5010115090e1218041053d090e32780450d21048e32d82030cb903460ea81070e7e1c3438d870304061dba045c529009e0b6404580c50eea0344091808d01a9048e000812300ba0352091c103020a0e5c085c07b01c3073417380d681a3013c05cc0c50ba1022e20584e909ee0aa4294804f05b21e3c00084070202041427c808b0262112c09180d1132a068401f805b074e0e74226850f01e602e43a587510e721d0c396853f0486042a068c4f9009e14a4154840b09d2022c091844b02620004203806101a20e641ce844d01c202cc477829f808e1982059c131000200ec2058407089a103408081e1053a0bc40598660853b0c3c22741e1820604044b98961026622ca070c131000200ec2038061081a040432786870d22038434740d1800213e402785290552102c274808b02460184225878f081a0404082833708d20e9c1c780d10c9e1a1c349869b1772011414e895d06ba0782068c40d066e0e3c000806102020414023829f081a0cdc1c78047000201840818101020a03445dc846f002e25ca068c40d066e0e3c000806109f2195428480d0808f23bc023865488d313e402785290552102c274808b02460eac264808f06c70f343ba40b9890e02e43ba80a9011e02da091c44b026213dc205878f070e00041cb839f074600ec0918baf00b2110c281815f0a760f5c0ab86391756078c1b18041010e02dc5c443638dba144c36d4123881604c4203844d05b204040828995034201ec287803f0eea02e424383630ea21d0c396870f0dea123c091444b826213dc0008407081a11f41cf83a300761302045c5090115042e1ed810a82bf041408081a108961d0a045c40b055214a402782d90f1e00042038103081a041427c808b074e0e641cf8be108fa016c1c780d10ca60f4c2aa40d1881a101c23e81050202068406886870d262ee4187804502bd0346206840708fa041408081a111de034414fc6e10e862ee4187815e81a31034203847d020a04040d08103053e01940e787750172034436d806d0da10e3e206840708fa0414080800100b6068433087350e621ce4348878508d623bc5dc815f92ba0d6c4d5408b855214a4205878f009e0004080810509f2022c1cb839d05de016c0d0851b00ca01d429c82950cc21cd439c87150d221bb43c2846b11de057c4c14295820a0404000805b034215541c78687052a1a6c02281e0871f041408081a111de0a7c370871f061e27ec4a3429f820a04040d088ef04860a7c0f086df0daa14ac23489fa83c30784187838e8aab041408081a10cce195c335865d0c9e19540af8469143114e6027808b08161e3c29480e50a3514ae36f868711de161a28dc775079e0752045c40b09d213dc154808b074602a41fe86c90d8e1b0c36286c10d0a14fc1ed824301e6042a1fec103020207e40178150847f102c3c78101020a0244047808d173a) (ReplayFast.packedGroup 6 0xa944dd4141859e0b1c17082dd08aa05b208ec1410286106c08e8221051d113e19f847288970bec44d85dd04222e142bb820c887307b45bb41c384f20a3a012c1b7038600945da8170880b05e42f1440184e618a414743f986ee0ee21f2c4171056267420b8017111a25ca1ebcb8b067e15aa1e9c013002e24fa1e7c41f0826034c413834d09ea125c430832108910f1e010884e8773101420181c502de11d4252430186020cba1c7c5e117150e0635d800286fb19bc3af805100050dd631e85090df621fa1b7c34702fa15d43bc43438686033c3fd43638022005c46f435586ea0bca0f3c35503ce27321aac853035a06c4579434d89ea209c27482d307f10c661f787cc83e325ec4a5897904d6261a0eac1d503e101562308054861f04244bf42bf87ba0afa0a2c457107902660a2809884930b14124430987ce21620a4c00702910bc61bd85bc838f10a40e3418388c2060a175c267040d0ace0d081f30b250aae16a82cf01490aa649c817702f22502022c00100ba1aec36886ed008a195a149c23f020606b45878b0515fa05e41ae86da847f02e40818101020a08fa13dc1a9020a064c1498243054a1b6413d8343068e27c2152c17702fa278a149ca09140a28ec0274277800200ec15d808f06f9092e37f84910dc909261f280e28487040c08280b9127606bc49e423f953a06b4548420982fa05dc59a41ff87520d320f3c1e713e9064e0818101020a064c4e341f781720a4c59941f1820e1dbc06f86ee83df101c08181010816055455384f70891079e0d789dc83cb040c08289cf035e277a0f0c729091e1c920efc103020a22f40d788ba8367242c0d688c6811b023456641ab8026231a0c9c9bb035e26e206fc1ab01bd048e0838659171a048c3b7416b861201e20afc103020a274c50381af13c101a61e386ad0cc601a437741378d4e197403486e8812b040c080809482270684089847c822b040c08281ee8227040408282b110e1042e15384da809f041408081a10206250c4c281fd111225d2022c04512b20782010c021009e0bca077c407020604042058b9d02aa07ec22440e18e161b9c2488710819303dc07a864c817304140d981b106f1013e1f5804e81672e243298b930cdd01fe08986c280b3000402c86d30d161af438187050cb2010423581e08043013c000802100fe0e6c1d083a9074a02e406480b305be0b9427b8a0100ba077c02380c7178202a2063c0010072102c3c7810302020ab41c08b89114a162c45140b380fe0ea400083a5019200e407080b9074210341cd83370042102c3c7804f020604040828b9d016611dc28c805d051e02c40ef838105aa2dfc02381e10956229c45788ab115a229445188b502f20cfc44040b380fe03841d48001074a032401c8b9d01720e84206839b0042102c3c7804f020e040408284f90a1602cc16580c703262e7c02d80470a0602c40af838116fe121c0f088e5114e22a4451809d0fd50326064807f07360ea4010804f0206040407780b3173e235415d80b681c312ec0f881f68193008420584f709c502e603f839b0752008402784b70a2e02ce206850b0596032203fc10b09a201fa058c16b0cf501fe010804f0216045403f8097073a07d41d183a709ee101c081840d0202102c285847d0eca08fc0478131089a02564bf80b1152204dc562407f809e0084085811509ee0004081840d0202102c04a843109d60b4405180b901c203bc28580c9018e064c1cc805b008e0914059815500fe19ba077c4d10215038602780210216102c27582d1022a0e5c26880c982061034082850b01921d940f3807b01af0b9c0e640b9880e103406b81e4812b013c0108407081a02e404a80d790761034083810508f6142c16580c9108d025605c839f072e0ce402780210216045427b840b0f1e000420380950696035c02c817501c207fc4ca844d03ea01ec07741ff881a1d740f9850b05620a3a077c103020a281c5b78b3316ce0d74149857a81c3040408282dd102d035e1cb83fb009e0314070807b01de0b7406b40e1809e008406281150206041416a80e0812b02e41cf8397009e008408a840b0f1e00042038101020a068422181ff04120254226803b070213ac0ef8503014601045c486e30dbe1b6c24589328413013c205878f0042045405c8397073e07fc08281010342110c1fd807b0412010428180c501b20b74077420983ea1b8c36e86df0db61b5c36883dd03d22de403685ba83ff041408081a103fe02540fa899f03fa0a520ffc1050202068400084070206102c226803b0702257c458813312e107f6080810503f902e6010840b017213aa0fec963130a05e44d540478486011c36c41e7820e04142e341df881a031406c8519054a142a05cc04f0002040408281df03ca068405c805a83cb101c206883483bf042c02782d100420454081840d020e04140f281df00f603940e682e710ea134428541df881a079419b83ab080e1204000805d009e008408a8103020204140e781f503be0c845b78b73158a28ec4d441df809e0b441fd80ef0042040c082810b022a073c27b840d03be07fc14782770a32142a0f2c04f05a2008408a840b0f1e0fec0f281d5079e03ba0f2c04f014600841b5882700020e6401c8407081a120402e8103020205540f28b8903ce04f208ac40b0f1e00042038103081a))))) (q (q (q (ReplayFast.packedGroup 6 0x41c14684d702be1be41888215135d02ee389871b080e102c38e84490866057a058c08b0086099c0108105020e0a343ba80a3018e1c8202cc3e70081010e020808b00420414083828d02020f9c17983d106a20da41b380b10dd2010c02c823f1375016610a84cf00b1010e020836906a20e5c1ce8021020a041c146865d0e2a1be4374886f0d1a2c8c0218243130902c608283790042041c04ec01708d901660108105144d010604580210202041402c80410162027440f826704d60aac35680bb0d2621bc37f8215144d0276058809d01aa00840828a63020228e40458107051a036437f84d907d213a206cc215141d0356058810500b20084045810304d21e944db8a53035a1bbc5e78b7b0116008408381010446284410a86fe8163041402c8107004202c423680410116035406c8269136e0d7453d40d993660d7452d40d580420414133826b16620d744f240b188160c2a04ec02107a2010602c808b004210340838101020a0cdc020809d05e60d2c1a481a103e2120c36d817d103e251a04ec041081a01640458021020a102c1f483eb0e8a1ab403580d509561bbc04e80b904ca02c44f24041881a01640108107020a102c02082f306160fa4236806b01aa12ac04e81f50982132c24883d880d7102c2754041881a0cdc02c80210206041c080810508160d2c1d083a306920e7c0d081f1060e11b40358bcf01b2110c59b8041052901ae03581050202068402c840d08161294368809d06c2050a035c1050202068402c840d081606a4252809d06c2123c0a186de80b300840828107051a1034080871700b20cdc03586e902b60bcc1a58349022a0a920adc3bf00b104560ba840b0616103419b8101020a0d2c1d18349073e110c036814280d7103402c833700420414083828d0e2e040c0808bcf03d61b540ad8021020a041c1468001059a060408083e905ae045432e87cb055201ac0a1415b8816056a02cc02108160f441f4805902b70354275405980420f441f48105020e0a34000805903021c5c045840d08161ba42558a4100de20a202cc05901bb1dd42058ab080b300840828107051a000402c80dd057e06e40ad8181055700841f583d08373040c20681050816073c15581b882b70afc02c840d0816056c255809c857f1dd4053415b8116008408282bf06f20c0c1358b3113ca2edc0ad4303820a0c0a06ec0dd014d0c0e52d89b30172056a15fc08b0042040c133826914f6294c4db81af02b70d7c377409d8116008404e826704d22a0206ac103081a041420581cf179e2dec30384a0818f0afc38440b184d626ca04ec08b00420414530826b167101662068337077e056c15487cb01aa000417983a30072041408081a108160c1c1d080b10a06031c26884d700b213d41184059800200e406a81050202068408180b300b202744688013116d031e082810103420e8c20583070886000401c83a102062b640aa80c70166023402082951249022e206840b0676022c0d4830301be0c8c19b84a509560e84430432381160c0c06f833b00420c2423d430386760d5404581a917b60cec206833700f60e8c179408b80420414083828d01161ba419d849700420414083828d01161c6438b83030676103419b838d090e04140838a67162e183c2db85df06720bec59d42a583421b52045c40b054a022c25d84e30676103419b833507f6102c185848709920c8c268840b061600840828107051a13bc274432388820c8a277c105020e008423684cb09f613bc3a544cb8e9a0bfc39744c98676103419b833507d6102c2508261059e13aa25dc2a5090e13fc37b408b854a121c25d86f709f61bd426882a5011512ee19d849787ce0d4417942a580420fa419d8487081a041c082840b112a11b419a8337103a2ec43758497054a0c441368a6b05e60e6c3cf4497820e0414010840b112a11b40818840866b041408380210816225423684970676040419a815b05521f2c25d848303e206840be8b78897700840838101020a0aa43e5848303e2068442a43d98dde1bc417f86ea86770cec1d6c0210fad0e2600888f28677121c0108105020e0a341e883e907d60fec2b2833b14d22c645a1826d0e2e1c6417f83890e250cee2438021020a041c146833b0e9a13fc38c433b890e0f641fd84c900420414083828d0002102c271882709a20c8c27484ef0a7612ec0c0871301e20bfc1d983ad09960cec5cc44ef80420414083828d0e3e1cb417f846c89d31c5c3a284fb0e8513262438021020a041c146840d08160a9459e871707a20fa41fd85650e322cec1ad82ff16821c4c25084c18646110427144bb89fa121a24bc021020e040408287a51529121e0818021020e2ba40008013002e27b45a58565108a0f42241c483090e20bc52f448784d2099c53f448396362d441368a6c86d70e6c3ca42a7854e0ca21aac36b06a911f607687fc88f7117c19b847786d211420cfc19f0f8e068223ac8c511f206b4484447380e2173a236c46d162e202c52c446d88e611b41368b4a88e7299c1348a7888df033c2f7446d84d6099c59542318202040c0aa416d8042212209cc231119e05b409c8aee88d70d1c17b44698c620a8410542f78c0a0bda22ac17b0fcd11461df82f285530d2417942a5854a09b41348a64854b227452b4221819e160c17b416d8266233a0a1c2a9127a) (ReplayFast.packedGroup 6 0x103408285af06ae033415b84a5179e072c3d781ed04ee0e7c02e848101b60ca404540af803e0f0c179409d804220a2045c0470115021e0a1827b0da1020e0fa882880eb0084083810500e901f602d8101138e064c4e089bf06b61bba029c101020a0abc029887080d7008408181070202041445e88a1117e22e446688bb118e05dc09a82690bc5016e03584d107ce016c03e82ef05e501f61f38101020a0684179808300020e5c58a405b913e0bbc041828500b6007c000810307360e5c1ce805d008e01044b9807d014d020e142805b003e03140534073881610342518407089a1b040798094806b00d4043405b913e020c03580210002101c0818101020a0e5c1ce803b00b601cc0d182b300ba21ac06d82e70ed6096a02dc00101060e7401d83970736101c2068101020a016c04e82ef09020ac4439409d80020e5c1ce805b073601ac08081050342011c268808b820a04040d08021008226b44c8408384ba01aa03ec0e500262502039c06b09a20bba035c06b003e102c03980e501d20bcc1cd839d13d2101c20584490002040c01c8231016101ce03980a704a202aa039c06b003e0004203840b00e60f9c06582f307360e74224807d007602dc053407d80d6040c08080ef02a60914173825901b501d617082e7050d01ce0108407020e041405582c7050e0194085406b88160e6414b84e280cb0084083810505420a1a02cc33f12610106206840709020a74431401d8dd619cc00e8656806f133c57f402b8042041c08282df05ca0a1a00fc02b003e00840838105071a0272016c24b0e0d00ae00f808b020a0de41338058803f010401b806b0a5e02bc01b806b0a6214bc0108105020e0a34039848900820194206849f093606f438d85af09ee01d403882f30cba020c35f801f086e1c4c1cf83370555007e082808b0042041c14680730e1200dc02081bd00d614c429785af09ee0a3c148807d09361c6c29f8075018e01c432e80f700ca122404186bf04820b6c113837905e6101c2068101067a254430e861f003e00b409d871300560e7c01f81770f120a92041c1030202054c5ce843107ed01f60108105020e0a34020807500e2197401b806b0a5e0bcc063849f0e2e1c641ed849b0e360e2c24480650a3e020c1b283fe80eb00840828107051a00dc035849f0e2e1c641ed852f00e61c24244804100ca00040c082bd01c6164428f836501b21c4a035c06b00e700840828107051a01cc03a871c80e700840828107051a137c039872080eb01d401b8021020a041c146840b09da138c03e881d09321ba40ee871a80fb00840828107051a1c5c01b840b09da138c2978719076a01d4244804100ca08b403e871301aa031c06ccbd305e503560eb8103081a040420586e9094a076435f844502a5031e01b804100420414083828d093601c438d81e90cb901d601b848900420414083828d00020404039872109be1c7403a80a30cea08b4063849f09361c5c38d838b0c2a10c421a84390d7d031e01b852f015e010203ec3db05fe0d9410783b080eb00840828107051a01cc39084df0e3a1c641da8041006e14bc03a80a700fa02be1fa82f280fb00dc244804100420414083828d093e126c38b80790e360ff41c586bf09e210d4308407580420414083828d00020604039872109be1c7429e8719006e12240208065011608f4128824d049e19d437c86bf00ea0b04374849f09361c5c38d838b053d01d61ef80f101c6163c0da8453064a084c0574073806e01040108105020e0a34244806500021c641ee807301da0604162864a80e7148401b80410042103420583d106aa0cdc22883a1094100de0398041081600dc03a84eb07e214cc130807c80eb010407680ba806f00840828107051a01cc38b804100ca00040818101081601d439084eb01760b440518675018e11cc09484e70cba1afc01b871b0036122c47f88ed026a2542063c021020a041c146804100e601d439087190e2e0f6c03286e900f6290416188130c8e147c1b28713074e0bca03ac02106ae066c34b407380820084205807309d620741f6812b05b2095c179407380420414083828d0e32000406380a30cea0edc02080750dd20b44095872107ba01cc32e81db07de01945d887130726007404285630bea0eba063c021020a041c146871900820194045800103020f7c063812b0e420b1412485490c92133c29140c780420414083828d0e3200040c083df0082019415a82e105a60b3c07186e90a921924390871907be204c246871b104e1e1a05dc07d059e0982021c563036a0922020c04300820c6405340b18166023604681ab11f5010e06e80430116008408280bb018e02c205dc0bb0082040c08281cf06a20dcc17940c78176010c02080c701aa004c02c40d580420414083828d062a04da063c0430082022c0108105020e0a3408189b7136209a437481af08ee26d205dc3ad008102c62678a6280b3022c0108103020a208c1bc404380820eb402c808b0086099c0208021020a041c14682f307360e641a8871b0e261ba438c83b301761dd4058848d0e4102ee045804304ce00840828107051a010402c82f307321c4c184871502060da4203800106a21ba40f3871907660e6c38d839d0cba0d9c2058181026e0f7c0c980bb018e10c42268131080a176c1a280fa818f064c0458021020a)) (q (ReplayFast.packedGroup 6 0x1c9432f872300da1f52015c021003a02bc00c83a9005e0e940808103000200e400d84b902aa02cc02d801f05da04140d988fa8043006c02d801f015e00641d482ed005e126c0dc401d815e00641d4802f074a040408180010072006c25c8155016612dc02d840d07420cdc20583070ce61aec37686eb04fa04f41f180588037016c20680af00320e8419b801f07520bb40178001074a00e420583070206040408281cf0036007405980210dde1aec0a384bd0986067c02240218172077a00ec01b00b6007c057801907520bb420683a1066e102c1d28307020a040c0e781d5006200bc000803903f62e74127825500560384016820317521c5a00dc0af00320ea41d2802f000200e4203802100360f140fd8231173a095425e82e50081006e02d801f015e00641d482ed020a040c0e7840d07420cdc0178001074a00e420583070166232c494892f00360d743314019805e02bc1c3805b003e040c2068101007600c400c83a707460cdc01a80470aa207d401e817500a600740498155012a01cc062837d0d0a1b0c36486c50d9e0eec07a83d50a7e0f841618ba2807b016c01d8031008e07d400f8551003200d420680af07460cdc20583a7060e008400084070206040408281ff007a018404981a302aa025431080c514120a4c59a4047803200ec017805b020604140e780970176029201ec407015e006420681ff005e00ec01a805b07460cdc023803d012a1b0c35c807f11ba07f2023c407015e006420681ff006a0084081810103f2054c17284f704aa010619484da806b02bc20583a7080e1e8200ec0af0746101c2068101020a044a00cc03b006200bc057838700b6007c0108103081a041c08280c905da073c0fa801d003210c401a839f063a0c8419b81d50082011c034801b01ce198c32986570cda1934333811703b20f8416182470c26204431f82910a4a0a1c131865c808f041408181cf013a075200dc05b00361bbc35d8ba512520d74497401b80b6040c082806d0cf61b1400d88ff035a2432020c03b00b6007c17680af005e041408181cf006207d400e8019006a0c842058aa7088e093c27240358002101c205803903de113200cc1050206073c02d80010202006401c8155012a02cc32986c5070201b44654019820a040c0e7805b00420004080801902aa025432986c5070201b441480de8033016c20680af073e0cdc18683870002040c0808105003200f43e4806b0ab207cc159815308ce0b94015824f033a0344091803f03d200d4258401d80b600ec0828103003e0bb40e7803103ea00bc05780210002101c2068065003a01d41188039073e0174240804f008e068c0208a0900262c3a03ac1050206073c0108001080e041c080840b00f200e422488cb11fe2464486893709ee06b4134815100ea1ba203cc0af063a0c844948015119501ae05780010206040416f82e1173a2f140a94031815e0fec010835705b200c200ec1030076041402d801f05da073c0fa801d020e02744f5401d80b600ec0828103003e0bb40e781f50202019400c8155026200bc057801d00d613d456c406b847e041408181cf015e016c0008407081a0cdc1d5805d09020c74027829303ce0dbc59a401d820a040c0e780af0002101c206801d0cae0e7c040805d0902013a032c03b020a040c02d801f05da073c01780af07f600840008407081a040403280b300f20e7c02e8481028601a4073835703ea07f41048081047e195a032c02f015e00f401d805b003e0bb403280e7006101960828103039e02bc1fd805b0042041c080835703ea232c47f88ed1232243449b8269035a1ba45be80650dc900ee01780af00b6007c000840702061034082840b0942129416b86cd006200ec07282b703961ebc0f6805d090200f403580a880f319c432a801b0d7101ae0578101020a137c156807900d6050c13886b880f3040c006406f899e2c4201dc05b015e103420584a1094a00bc00f8001080e040c0808105073e0e8c17680391792113405980a909be0232018c0a7005f02bc02d8001081a102c04580b1016a00bc1cf83a1074600ec01884a1094a0b5c1f9403180b6022c057802f074601e4205830b07420e7c1fd8103020204140e7806900621f2c1a481a102861b6c35086d10dae1b7c0e081e70622028a018c0af005e0e8c045805b00f2041408181cf00d2102c18583a1004201f40ea402f811602c405a808700b6103419b80af0042040c082802f17a600c418f806f039e0754034807d8106022c05783fb00420d5c11c80aa80df016c00f80210002040c2068107020a102c25084a5179e0b5c14387af0196017406d402f80b6103419b80af08160eac047802f00de128425282d704ed01be203840b089a016c0818105018a079c037873f0e4a1b1421b81f702bd01be06284070816113402d8307016e01f4360869f062201bc051407d820a040c0e7840b00b60c1c06386a903c201bc4eb813500f9031e1888437014601bc35840c5820a040c0e784070816113402d83070dde1bcc37586bb086e02de3d680b716de0d745b340b786c20d7c5af408780b6103419b80af0002040c080810505760ea446a8079097212f40e782b300d2017404340b181161ff2051c1e513f9022e045840b01461272045c40b003e039c05180e509d6016c20580af07f6008400084070206) (q (ReplayFast.packedGroup 6 0x1892002c1090009014621685848037118400d403f912609bc16785d8804f133c586401d899e2c4a00dc42700060dec17881c50f3201ec0b783a5004e014404d400580c20f2400d8005002e0072002c3cd00c2001400d8017001e0f24027803f042a01c4015885b133606ec5a940718656249201fc85b145d007642d8b5e8037005c00e801b0792216c516401d802e216c007801b003a21f4515401d928a00ac469401b826a00141e482150fe616642cf859d0b4a14dc2df801d002e003c1e6801b009e089401f82070f36049a00dc01b015100fe42d8907005621944be401d800a04d43f9859d0b7e166c5c282150792032c133812505d5001600b80ad003a08bc01f80c9112a109c1e68b4110fa2e644c98339000a036201fc0ad003a08bc5a4803f018e01845a287f70b3e1e041988b3a807f032422e8061168a0f2458b83cd038a013c0b78175018e04d4086859f0a6a28a45c883411675007605680c9003a04d401f8161011605d40bb8087001e017c062891717aa243a02fc98b0056244201fc0ad019208bc01f80c7016a003c05c8b9906720cfc06288a90ffa245c2f9807100bd031e4c5802b0b7100fe056822f007e03240638003018a002a063c87d1675031606e8588810f06bc0638225024e168c2d38597170a043c2ae8b82803b02b4030801d018a033404380d5001e034a06ac0d5167d03365a2800f124a00ac4cd80b116a5007600e800f01a621f459f40c5801e033443e8b20815b03241e480db015a038c00e80e10196003c1e480e901da039c06f80c5125d039e3fb859f0a82039a076c895084e28ca074c00f0792248c01589990fee167c2a08a2d01cf1dcc2ae877a81c72d0c1748b4e81c32c9c59780df884e2252056c0db07920324056801d16860f04007891305e603761b6831f060902b606e800f026a06bc0458177015a031c11281270b46169c2cb8b85021e15740b240dd845e2c6206dc3c900c22d340438b5e81a7263c0158914819b2604015890a816b003c05a8902818b00ac4d240ad815a244a05fc5c3070a1442030c3cd00c102d60158978815b00ac4c64061802e018203ac219051e094c105406181fe00e40308281015a003c483841f0042034a030c06100720f2402780b5110e01d205ac0ff12462c9c0998267080a033203ac15d0862202405a40618792018400780c480c30f240308463003a05b45a140618792036c03a80ff0792013c5a18b63005626640bb8061145a153410880cf0b6e08342a0825f017d036e07f8b2681b3003c48c40d582ee0cc43c1854c81a701ac49340d1802e2cea066c04516c103261e480c901970f3402740c9802e003c00980c90656230a064c013019608bc00980c910b6279c4d78215005606ec49f40cb90b627ba064c0130792216c4fc40c7841618c4108825f021e16c40b240c58842248a060c097078d02ee1a087c4808b107c02240b9921e00ac4c440b782f2011e3d98047111502d614d8b2680ab0ddc02a85d68167003c47340af88560dc2056c00f1235027e09a8069868e01a2049c01313cd01b61ba84a680d305f42b9406182ee01840884065838a1dc2027c065009e10b41178069013e294a034c04f045e01942158092809f00c4032804f00da014c05b8425085a10ac5248a5106220d6c04e854506720cfc4a48843149d014e0188065085601a400b800f00a5006e056801a80db019405780b300ca02bc215806c809f02bc0328031005a013c05a8017016f10b452340b580620194057802d009e10ac53740b3885a2932027c0b3009e0c4405a842d084a29441ad8545129200ac05340b5802e013e0598409080610b4215842514b2292453b804f0116145c0ba8177090a253c1a78588816710ac539842d002e2932058c1770682112a016c065085628f4216802c815f107c03240a7802e004446b40a388b606fc06085f30ed2050430d409d97be10ba032c03d00ca0274529822f013f133c522409d80ca00c452380211736293a04bc4d30c6902560bc85a10a9e0814088406580ca22541178093802e29e42678a66811b298c2678a54811704d42b640878466135410d400180020f3a041c00110710206000882480ff0004410407d80021e9a03cc001084501d6000851480c7000403140738002034a001c001000501ae0bc806a80cb22540348031112a00845cd806480db005c539405b800203f2029c87d00b5013e032833f009e04d402981790aae08dc18884af14ed013e52e8a7d009e29ca035c33f07ae226c28682110ed501a600b8a6e80cb005c53a40618b62153202ec1af06b61eac27f8495042e0cca02dc00111b62ecc4a7405982f20cfc2254053802e2962027c1791101011e10885f8808b00042e040418f6e09e42004031806200f6000842d04762234275840f07d214141e8403b800e03e2018ca4b10b600c201cc001079e034c01ac505104d00c600b8a70805f0fe4266402d802e28da015c0011765008600085e8803f05dc3c6401d84fe222a00dc215013d006647b801511750006057805b003e00040818101081600bc00c83a507520c1c01c82ed003612e40aa80b300420074015802d0d82194c362806d11860c44460402d805602bc00c83a9005e00041d2803900b6007c176840d07420cdc0808103003612e40aa80b3020a008400e8475096e102c183813907c6) (ReplayFast.packedGroup 6 0x28c206dc4cf01a102b64b9805b12e9025642d8019804200ac267801915a22bec57f83c915d6025457b401981d202b426780110212006408388d10fe2036a074c01111e1036e02783c914a502b600888fc810f0e0c19b40218052216c0108adf0712008456e8021015a2b845738adf01b6021c571809d06720d0400a896905c6272a06dc02115ce02b45708adf15ca0cfc04e803915c502b60108adf015a008400a80e7139502b6232807300422b745728ae715c612bc56f8311025225a42328109002a272c064802b06fe23cc19381550fbe1e4a010c85b003b007405680db01d22bdc0438aed16020c4400a89d1143e085428b8021024e18ea06dc0ad003a03a4231807315da2c0c57b810916020c4450f8215178625bc01580da81d30f24056c037003a206c05684cf002a039c4ec40ad806e0074056881b08ca133c58880f70622289410a8bc3014325dc037c02b0022240200ec01d00de2bf45798a23042a03a2037c01d00de0284575801d00de02845cc83390682210c4b640a1865a04241e6804f010e0d6c00883330bca15bc0ac888f11ea00ac4b58a1b019e0854050415995de23ec43e802b12e101be0378aeb02a32e6c57d406f86b6118c19980110bca2e54304807300de223c5c58b0880df2bc447a8aef005612bc2da880d12d50076037801c81ef01cc586406f80de00dc1ad84cf15ea021c4478b0c80df01bc2678aff15ea0cfc04d809d161903a61e68a51002223fc01581bb12e9029e0538a4881a3216c063c0e9045e034400b800516960f2c5338a2901ee031a068c017045e2d0c063887d01a103a600b813701d1053620b813700fa0122075c4690c6202ac2a980eb0515023e07283c305e6023c0b540d1845e034209fc47d0ffa03941e8411f82a2106c0c4811f0ec611642fb83c90796253417382e50fa214743dc813f087a056208cc41b043e053408c415f833216220a2c4cf028904de2b4813682b7003c099414b90fa262a0a4c41b078d022e0c4808b06a6152a09bc151026d047e0a4800710ae1d8c0a58bb5023d054e26789a08237002408d4151843a1eca0a7c21d10ce083427082a7027d051e00b8145802627fa0a1c01313ed050610e87b481a7034c054413d88be106c040413b81ba2d5a09bc86d026d04e60bd83430ae21f9a05fc14f017e105209bc00f026e216c00b891a826f005c09b800f10b622b41e4887d124504de00b800f0266216c4884133899e216c49541318f020cc2061c0c30f7d04b619f834107c9046e0c7811a80a70f2402940e180920382062c029018a216c3ed412b80b60122062c85b00520054062412982fa11aa093c17502fd0496209808282470d741898818822f133c505411584d2007a089c4cf1461043623280728217099c00f4105885a0082081c3c9009d025604a838e81c3038455e40ff885201fa021c043156d03f62678b6481f7153c40340f984d212a207bc17708dd03be2678b5681c70c5c21d40e1891202f611780bc818b004c54440bd817a012442d805d07922adc557885b005621f44ad40c381fa16da05ec04910b6239c028800f15110176024885b00b902a619885470ee5028e2678abe80bb2afc2678aa2809308bc021c04301f6010c3fa800101520174021c001018a028c06183cd065a013c1ad84630022005400b80e106c603fc1a08a130b96033c2f385e50bd613cc2ad84c7172201240ba816f02e206a412f82b9092a02f402188c881c30f3419680a901ed030e0518001079203bc1e480a90205028e06180a301f1030e26780e30147031400080c301c20414051883e820b0d6c55484c50056255c249855e81c304143f180008187042c0618000814710b405140c385fa030c070410b8002030c08240c98696141a061c0c30191041e015810181ca1ff207bc03d01ed039e1df80e681fb177c5c540f5868e0882061c465018502a623180c2814b1e740d387bd05c20a22030c46505ba0b9c0e987688003000401487f480bb2b2c2678aaa8003017400083c9002e041c541405d845e00043f64029800608ec030802900a1000611780a9021a0004085883f065a0f34027835b04ce0ccc3d585eb01fe131c07a400181520d6c1968001009e01740828aad0c1a2a1202ec32d007900060868101015202940008aad00ba2a12000c35b01fa09a444787ab00022a32052c003014a043605487dd06c6042e1968107879a00f2080c22f018b02a419680c5079a005c01e8a86818b1f8455040a9815203141178aa4818b02a40628017007a2a2a062c0a9079a0312054c101045e0f24054883f020b133c07e40a9800608ec0308029805202a2081c01513810406028836281ff00ac4aa40fd802e2a4a052c23b0baa018421680a5025a00a411a80e503a1029611d80610052029207dc015138d03e600a89bc81ef00543ec40f58ee6284a079c4cf159103c6154847a81df005c54540ed8f821142070c0e101d308bc55140e1802e0382073c45906aa0aa419b40e3802a2722070c22f1509019e03385430095037e2da883081b72c0447c8a8b15da036c01940dd84da10fa06dc0cb151503661a087970661035610a87e881a708743e140cd899e2c62065c215143d032655280c5899e2b0a05cc4cf13c902d625785fe815b133c57a409b883e0d32045c4170289021e20f841080e3119c1f24061885a)))) (q (q (ReplayFast.packedGroup 6 0xac00888fa80cb05240124061845e2c5a02fc00b10b6060458b405d899e047202cc0fb071d015e5578017150d0156005885b1652005c56b402184020344058805912e5006e00b80ca8017002c00b802100aa002c00d800510b6044a010c02100aa006c005800502b5008600d805500160014015802110b6133c01c8b688043006c02a821500160014010885b026a043c2d084cf02aa02ec4d040558042216c1178b3b00aa00ac0a54055845e216c005801b000a0084196813f0125011e002809a8037002c00b822f001604dc010815d10b62a8c00d80a2808300ac05940218016005c117885b00422d0c0058137156e001407e402180420104005885b002605b4023404180160f2409b80650f220714114837700aa0a8c03685ed014900be00b815480430084073800b0242008401787630f7a06140e9875b05aa02aa017c02f0eca002c090806107920f2c144875b015500be01780210082002c0908061077e2f1c20b846504560bcc08d834902ce1202020c04106920daa020c46500160484043862b08f212fc42b876304f2074a017c885004100b61e489a1019e1dcc2be855b0ff20552010c02f005a2f1c13c8273077e08ac1798021051d00be428802d805a00bc42d804100160f240a24041805a00bc42d89e70026002a017c02d00160f2409b805d015e002c007810d001600bc5a38b451692017c09a8069167500be005810d079204cc267802b16d22db45b58155013e2682010c091004100b600b800a804306dc1aa807a801700a4005401d961202fc47e400b8042216c00580cb15d60544010885b045e2b7c016805b003900b642d8021045e2b7c005816901160282010c01102e200b4017802d11ea002c065802d00562a1c50d884b004201940ba87910546071441b805b100a015c2da807b06b20cbc2f28597045e2cb4088402d80820084230802c808300540b5802100ca05d400580a706b201bc03888fb0efe0102038c021002a05ac0328175038a002c065831300e225c40c68b09067e0bdc25686fa80df004400580cb002a05ac01081c500ca05d418880710f220a8c037842f0bba12d403e8183030e00ac0c688d111be23f417a844f08e2085428684ad11e61e6413c840300e901f63c880650546071423088a50efe212c03d805707720202038c761077901be032800b01960d04037818d00e201f2053c01502d60084032800b0196004405488fb0622029c2a2806f031a2292054c011002a05ac010806502ea002c065877f00560104053806f025a01f2053c803065d010601580cb12e228841a080bb0a862e44047804e804300841e68025099e0102037c33f01be00ac47e4041845e216c0be886d004205041c44021804201bc020885b0efe029a020c0410192002c0658011002a05ac3bf800d11a20d042e585e50ab62e545c8842f02ea23ec08c80a9004a118c13a877d02dd02a613580a88193002c06580110efe003447980d311a101be010877f0335008642d8173045e0082020c011005f1dfc47a400d802215a4452400b845e00a442d800b02fa0034037802907920094092802f02d6133c42d818a801b002c076804110a1002e3bf800b00521194006816b01921142006c029001901be2328080801700a41e4802510b601bc425800b01e211942b083c9029d03de2678adc81e3133c1c48ade80df216c03780f100b60082078c3cb01ce0652050c4cf004901be0378029018a05cc0328377045201b43c8406f8052047a00ec01d02e5009642d8aff01422bd404180f101ee01bc4bb80f1004a2bd2037c85b00de2bfa07bca93002221b448040f58682177c3c083010c05009617e802481e3216c57f408390fa032a031c3d301e1011e0b08146807f04dc065402d883a018a012caff002a05ac512819f00e603dc188804715b6020c115803f005a0094529817501ea2c42041cae9003a00bc041404782ee011c5748215021606720cfc46508b22b6c58880b715d208543f5819d8796294a0cdc01111fd00260e380088333138426d40c7826e031c54a4193802223d20c7c48506a611fa0c5c01515bd003642d800c8313287410a8ade8303034456f40cb95da0604545822f0195060642d8af710da1902065c85b15ee2b840c0896f143e032c2678b07079a00c43bd87ff15a6205441b8020830300ac320417f82fe2bdc1af8afc82ff0d841ae8b048197032c570417d804205ce0248a8881af0b2406b828682e300540b540b990a2059405c89da82db133c4f3416b82ca276426788511395059642d81610052273c0e4802902c205941e489d082cb00a40b0885b139e0cb45cc833f13aa01140b2888f13a505960b0885b00b621ea0b0c137000a031208ec12715a1046e3de8629038501b60b3818b0f2a11e403640098012106c2bc811d023503c64b68015127501060e28377077e01ec0788632805b215c3db8762804b01040b980250419006e00b8137000a059442d80e109f2006c42d8155026e0014062832d00ca07143c8818d0506097c4ad802d0152285200dc85b0036001409b80e08037118c09b8005018a13e4244801b00ca07140b0817502aa0cfc2128529179a12ac25683590c15059627c885b024d05860628abb00362b1a0acc20101a1055609b8aaf000a2d5a094c137157200145b44127826e2a5c0028b2a8213003c00b8759000a) (ReplayFast.packedGroup 6 0x4019800b10b6133c00d801916d600a400e8aff08da04dc51880d501c10066014885b04020f240138001099e0064000803310b62bec09b80050179009e065803f000a010a00cc85b00322e6c0aa401990b62e6c575400d800200cc42d800d09f205840b28019003606c401483c915f22bec575817f016a032a00dc00b10b600a408e40198002216c0148afc801b0004003c85b099e00a44ff801315fd0006014800b000e000409b8171026e003402081370076064a003c00d003200f400381708033006400680d1000e133c002814280330034014801700e10036005800d003200a400b8ad4803300a401880490072006c0068019002e009a00cc2010066216c0028018807303440068029045e2b8a018c56900350036006801b806208bc014801b007203444b44039802a005c003816a8037002c00b8966801b006c00683c90071006e0068045003600a4005804b01a2011c01588f301c615a4000404b8792005c050404781a22b9a00dc02900b6002c420400d808a003411780290036002c19f80150172002c04e800716390036014801b008a00c4005802b008e000409b800c808f0cfc188831b013a0c3a022c031008a00a409b80330ad225ca022c031006601241178029008a2b9404a8972808b00cc005804500b62c6a022c005006603440038013022d00c6014801700620044019822f15c900c62678029002200dc019801f079a0f2c43e8b70803f00cc527805314fd00461a382fb0bba16cc1988017002200dc005801f025e032c1e58a42803f00dc0058031003e0f2c0664031801600c41e4808c803f002c1e6801e802305ec1a382fb101e17742598b85096a012c0268163179607a41ca84fd02ae18e40f180150022021201bc029002e00dc0228024806f08bc01b40398016214411980ea806f00dc1368039068e058c2db85df05f500e601b8033099e03440148ae4806f133c0058029108100ce117803910b6011c014805f006604dc01b4033808e00a402f800b10b60174023802900be00e442d80ef10b6015c023802900be00e405180470052017c01c800b10b600cc43e8063099e04a45b28135079611b42ca406380be216c57f8189022900ce023802900be00e442d803710b600e4023802900be054c03181290056019449582150065018e0238029099e017a023c02900c6011c01c84cf029a0092031c04710b6002c0638029150a004443688f2808f005c023405b800e002c00a80b8808f011c02bc03900f2026a023c029008e015c56e8ae30622016c4b480630b6e177c17c406382ee00e456e80250532291406c83cb0195016e01480570052004401588f280af00e40504047807200a4012800b10bd00e602384570072174c20c8517043a0664433404788ae00e42e98419079a002c28b83c902be063c0cb80470a1621d442382cb0155011e28b84190a5a13740c8821f09b501060038adc807300e402d80bc807301040028039020a01161e4808280830414002803900162b3c1e68a4714361dec10a803d845e2b7201cc03d000a041401c896b10b6019c575403d8072041442d8056807300e401e885b025601044ad403d8072041442d8955151200ac1b14039879a0414002810308ce216c02283c9019600e44b6897117b202b201cc005020a016c1178589069e152c0ba8023002200540b5802b000e23ca011c00b10b62b4456f81890fdd001e00b8006803b00a4100800b020e000c072855311321ff411c802300ee035c0e682e70349001e01e8039003a00a40058069008e01ac0318a4d00060f2c1e680cb004a09a4003406b8052018c4b88107149901a601c801d0052002c0318ad4808f00e400e8029008e01a4031c4cf17b20142023c00304ce00e400e80290016018c003c35b00220e444478001000e23ea01ec02900162b3c01e8a4700ce011c00140678056064a023c96b0326001c0368048807b00a41e680a0807300e40148af3007200a400884cf11fe01440158066807304dc0248005003a00e410a84cf16ea189c5ae4039826e012400284cf1469007600e8137008d007e1e58b30803b007c014801d007a00e4005802b01d100e6065800b10fa259a00ec029007a00a400580390002007c0658569003a019e43e8974803b00a40658011001600e4000801f08620d6c044809b008a007201cc0110072007c01484cf004a0144035804511f9007e014801f00ce064a038c00b159d019e0338047808e012200fc0670092011c014800b159e00ac0338049005225ac50d8215003e042c1348a4700df0f34012406d8216085450d406790da00a409b819280cb216c5184063899e014201ec4cf00790146065803d87920092004c569007a00fc004813700b6037c5cc403d80a200f2004c051026e002401e80ca8013016c117813700c6002456e84cf01820092031c051083604dc117800b00ca0264031406595ba2b3c50d896b15e204e4523406380a2106c09b885b00c601940088aeb132e2d5453780ff0275019647a88d91156247c07f80dd1241018e005885b163e00444824051883615a4031809900a1018e2b4805b026e216c01f8065011e05ac03680df00c6005457d40638016216c00a8063071e2b4403380c280db216c0e48aea80cb04dc032810102d5019602d8137007e08bc032813701ee216c2678adf11e6048c572406992e2)) (q (ReplayFast.packedGroup 4 0x34442d83470022133c0018b9916c9000e00d800d01a2003c2678011000a056400c800b10b6000c1e5846d14f200b4084401f801a216c06884cf005d006e00680d1099e003409b80190002006c06089648037003400781370002006c00880c11569006e00680d1001e04dc42d8aaf157e0f241e68ab7009e04c42db8454801f00340058033026e003c54d80d110b62aec00c8961156600dc51f83cd01e5003e019800f00520152007c00f001a03440028019006626b2007c00d000a00a4000803310b6003c06d8b5b126a2dac01b808f003d0036014801b004a006400683cd0055006e00d8027006600a40068a8f003225cc42d8afb00162b5c578802115ca03e407a85b6803700a4006801901960f2c015400d80320034117801a801b00640068029004e00c44b58955099e009c014802500a20f241e68059009d00c60188019001a00a4267843f00a100c600c800d0052099c134806f00610036014800b10b6003456840318052216c4a48a4700222922015c0290066216c57d897315e200dc527401b8052006c56e4027800200a4004801d827a032a004c001065a002200dc02912d2004402f4019800203b40008425005604fc04b807e801b00cc0058ad7159e00444b340018002026c01a8072800300a40068001045e017a006c00d0402) (q (ReplayFast.packedGroup 2 0xcc42d802915f600040058ad102f2000c0028adf0046001c1e68a48800b00a442d803315f6000400580b715a100060008003018a04dc014801d000600240624003801a005c42d80030016018442d80030016003426781268007003400c885b01a2006c002800302a6005c0064003803e006c007800d000a) (ReplayFast.packedGroup 1 0x1002e000c00081610016216c00289df01b627fa002c013000300a4001816b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19741 : (runProg 6 (evenMask 217) (s19741,get4 s19741 0) p19741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h75 h105 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u105 (R u75 (R u65 Z447 65) 75) 105)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u107 := (R u123 (R u105 (R u75 Z2231 75) 105) 123)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u106 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u107 107) u121 121)
  have u109 := (R (R (R u105 (R (R Z2135 u73 73) u97 97) 105) u107 107) u121 121)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u122 (R u106 (R u105 Z2165 105) 106) 122)
  have u110 := (R u122 (R u106 (R u105 Z2168 105) 106) 122)
  have u98 := (R u122 (R u106 (R u105 Z2170 105) 106) 122)
  have u74 := (R u122 (R u106 (R u105 Z2172 105) 106) 122)
  have u45 := (R u109 Z2295 109)
  have good : Claims4 f s19741 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z5832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z7146,Z1254,Z1254⟩,(R u112 (R (R Z2487 u108 108) u110 110) 112),Z3760⟩,⟨⟨Z354,(R Z6548 u98 98),Z354,Z354⟩,⟨Z1511,Z7485,Z1511,Z1511⟩,Z2783,Z4110⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6817,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u3 Z1772 3),Z7606,(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R u109 Z3134 109),(R Z4446 u107 107)⟩,⟨⟨Z1122,Z6976,Z1122,Z1122⟩,Z2027,Z3447,Z5338⟩⟩,⟨⟨⟨Z161,Z6060,Z161,Z161⟩,⟨(R u122 Z1351 122),(R Z7221 u74 74),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z6713,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1546 96),(R Z7512 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2834,Z4194⟩,⟨⟨Z936,(R Z6847 u98 98),Z936,Z936⟩,⟨Z1863,(R Z7646 u98 98),Z1863,Z1863⟩,Z3211,Z4550⟩,⟨⟨Z1144,Z7008,Z1144,Z1144⟩,(R u112 Z2070 112),Z3496,Z5413⟩⟩,⟨⟨⟨Z261,Z6308,Z261,Z261⟩,⟨(R u32 Z1418 32),Z7410,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2671,Z3881⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R Z6738 u98 98),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨(R u32 Z1580 32),Z7541,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2882,Z4274⟩,⟨⟨Z1016,Z6896,Z1016,Z1016⟩,⟨Z1931,(R Z7693 u98 98),Z1931,Z1931⟩,(R u112 (R u96 Z3300 96) 112),Z4638⟩,⟨⟨Z1187,Z7087,Z1187,Z1187⟩,(R u109 (R u105 Z2333 105) 109),Z3564,Z5562⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6448,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1471,Z7430,Z1471,Z1471⟩,(R u113 Z2720 113),Z4014⟩,⟨⟨(R Z747 u11 11),Z6794,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1645 96),Z7580,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u123 Z3034 123),Z4362⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6954,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1996,Z7771,Z1996,Z1996⟩,Z3380,Z5028⟩,⟨⟨(R u32 Z1215 32),Z7112,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2409 48),Z3641,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5871,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1281,Z7163,Z1281,Z1281⟩,(R u113 Z2511 113),Z3810⟩,⟨⟨Z380,Z6572,Z380,Z380⟩,⟨Z1515,Z7492,Z1515,Z1515⟩,Z2787,Z4134⟩,⟨⟨Z883,Z6821,Z883,Z883⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),Z7618,(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩,(R u109 Z3147 109),Z4470⟩,⟨⟨Z1128,(R Z6982 u98 98),Z1128,Z1128⟩,(R u48 Z2035 48),Z3456,Z5360⟩⟩,⟨⟨⟨Z181,Z6124,Z181,Z181⟩,⟨(R (R Z1386 u11 11) u59 59),(R Z7239 u74 74),(R (R Z1386 u11 11) u59 59),(R (R Z1386 u11 11) u59 59)⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨(R (R u75 (R (R Z562 u67 67) u73 73) 75) u107 107),Z6720,(R (R u75 (R (R Z562 u67 67) u73 73) 75) u107 107),(R (R u75 (R (R Z562 u67 67) u73 73) 75) u107 107)⟩,⟨(R u96 Z1556 96),Z7517,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2838,Z4214⟩,⟨⟨Z967,Z6852,Z967,Z967⟩,⟨(R Z1869 u108 108),Z7655,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u123 Z3248 123),Z4574⟩,⟨⟨Z1148,Z7023,Z1148,Z1148⟩,(R u112 Z2076 112),Z3509,Z5427⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6368,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z7414,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2675,Z3885⟩,⟨⟨(R u109 Z660 109),Z6743,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 Z1600 96),Z7560,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2890,Z4298⟩,⟨⟨Z1027,Z6933,Z1027,Z1027⟩,⟨Z1953,Z7701,Z1953,Z1953⟩,Z3318,(R Z4682 u107 107)⟩,⟨⟨Z1193,Z7094,Z1193,Z1193⟩,(R u109 (R u105 Z2338 105) 109),Z3595,Z5581⟩⟩,⟨⟨⟨Z308,Z6464,Z308,Z308⟩,⟨Z1484,Z7436,Z1484,Z1484⟩,Z2748,Z4038⟩,⟨⟨(R u75 Z763 75),Z6798,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1651 96),Z7587,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u123 (R (R Z3049 u107 107) u121 121) 123),Z4378⟩,⟨⟨Z1072,Z6960,Z1072,Z1072⟩,⟨Z2006,Z7786,Z2006,Z2006⟩,Z3395,Z5100⟩,⟨⟨(R u32 Z1221 32),Z7120,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u109 Z2430 109) 112),Z3665,Z5760⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z5964 u74 74),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1307,(R Z7201 u74 74),Z1307,Z1307⟩,(R u113 Z2549 113),Z3824⟩,⟨⟨Z389,Z6600,Z389,Z389⟩,⟨Z1519,Z7497,Z1519,Z1519⟩,Z2807,Z4154⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6830,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z7626,Z1821,Z1821⟩,(R Z3181 u58 58),Z4510⟩,⟨⟨Z1134,Z6987,Z1134,Z1134⟩,(R u48 Z2047 48),Z3464,Z5374⟩⟩,⟨⟨⟨Z185,Z6152,Z185,Z185⟩,⟨(R u123 Z1401 123),(R Z7264 u74 74),(R u123 Z1401 123),(R u123 Z1401 123)⟩,Z2628,Z3866⟩,⟨⟨(R Z590 u11 11),Z6725,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1560 96),(R Z7525 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2864,Z4238⟩,⟨⟨Z989,Z6869,Z989,Z989⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53),Z7666,(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53),(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53)⟩,(R u123 Z3255 123),Z4590⟩,⟨⟨Z1164,Z7069,Z1164,Z1164⟩,(R (R Z2214 u11 11) u59 59),Z3517,Z5505⟩⟩,⟨⟨⟨Z285,Z6402,Z285,Z285⟩,⟨(R u96 Z1445 96),Z7419,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2679,Z3982⟩,⟨⟨Z695,(R Z6751 u74 74),Z695,Z695⟩,⟨(R u96 Z1604 96),Z7569,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u122 (R u106 Z2984 106) 122),Z4314⟩,⟨⟨Z1036,Z6941,Z1036,Z1036⟩,⟨(R (R Z1971 u98 98) u110 110),Z7726,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,Z3331,Z4714⟩,⟨⟨Z1198,Z7099,Z1198,Z1198⟩,(R (R u109 Z2345 109) u110 110),Z3615,Z5624⟩⟩,⟨⟨⟨Z334,Z6492,Z334,Z334⟩,⟨Z1490,Z7453,Z1490,Z1490⟩,(R (R Z2757 u50 50) u53 53),Z4062⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6806,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R Z7592 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z3077 u59 59),(R Z4398 u107 107)⟩,⟨⟨(R Z1093 u69 69),Z6965,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2016,Z7811,Z2016,Z2016⟩,Z3417,Z5192⟩,⟨⟨(R u96 Z1236 96),(R Z7129 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2437 112),Z3680,Z5784⟩⟩⟩,⟨⟨⟨⟨Z141,Z5996,Z141,Z141⟩,⟨(R u122 Z1337 122),(R Z7215 u74 74),(R u122 Z1337 122),(R u122 Z1337 122)⟩,(R u113 Z2555 113),Z3829⟩,⟨⟨Z403,Z6656,Z403,Z403⟩,⟨(R u32 Z1532 32),Z7506,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2821,Z4178⟩,⟨⟨Z931,Z6835,Z931,Z931⟩,⟨Z1834,Z7635,Z1834,Z1834⟩,(R u122 Z3191 122),(R Z4530 u107 107)⟩,⟨⟨Z1140,Z7001,Z1140,Z1140⟩,(R u112 Z2061 112),Z3489,Z5389⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6216 u74 74),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u123 (R u75 Z1405 75) 123),Z7399,(R u123 (R u75 Z1405 75) 123),(R u123 (R u75 Z1405 75) 123)⟩,Z2648,Z3877⟩,⟨⟨Z618,Z6734,Z618,Z618⟩,⟨(R u32 Z1574 32),Z7533,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2872,Z4254⟩,⟨⟨Z1005,Z6887,Z1005,Z1005⟩,⟨Z1924,Z7684,Z1924,Z1924⟩,(R u48 (R u32 Z3274 32) 48),Z4614⟩,⟨⟨Z1178,Z7082,Z1178,Z1178⟩,(R u48 Z2259 48),Z3525,Z5543⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6420,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1456 96),Z7425,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2713 113),Z3998⟩,⟨⟨(R Z721 u110 110),(R Z6783 u98 98),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1608 96),Z7574,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u122 (R u106 Z2991 106) 122),Z4334⟩,⟨⟨Z1040,(R Z6949 u98 98),Z1040,Z1040⟩,⟨Z1977,(R Z7754 u98 98),Z1977,Z1977⟩,Z3339,Z4875⟩,⟨⟨(R u32 Z1206 32),Z7106,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2401,Z3620,Z5669⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6516,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1503,Z7460,Z1503,Z1503⟩,Z2776,Z4086⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6810,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),Z7599,(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50)⟩,Z3105,Z4426⟩,⟨⟨Z1102,Z6971,Z1102,Z1102⟩,Z2021,Z3434,Z5330⟩,⟨⟨(R u96 Z1244 96),Z7137,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2471 48),Z3721,Z5795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z5859 u107 107),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z1255,Z7147,Z1255,Z1255⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨Z377,(R Z6549 u98 98),Z377,Z377⟩,⟨Z1512,Z7489,Z1512,Z1512⟩,Z2784,Z4122⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6818,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u3 Z1783 3),Z7607,(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z3135,Z4454⟩,⟨⟨Z1124,Z6977,Z1124,Z1124⟩,Z2028,Z3449,Z5339⟩⟩,⟨⟨⟨Z178,Z6084,Z178,Z178⟩,⟨(R Z1354 u74 74),(R Z7223 u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨(R u75 Z544 75),Z6717,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1547 96),Z7513,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2835,Z4198⟩,⟨⟨Z941,Z6848,Z941,Z941⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z7647 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z3234 u59 59),Z4554⟩,⟨⟨Z1145,Z7011,Z1145,Z1145⟩,(R u112 Z2071 112),Z3498,Z5414⟩⟩,⟨⟨⟨Z262,Z6348,Z262,Z262⟩,⟨(R u32 Z1424 32),Z7411,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2672,Z3882⟩,⟨⟨Z647,Z6739,Z647,Z647⟩,⟨(R u32 Z1581 32),Z7545,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2885,Z4278⟩,⟨⟨Z1017,Z6897,Z1017,Z1017⟩,⟨Z1934,Z7697,Z1934,Z1934⟩,(R u112 (R u96 Z3306 96) 112),Z4642⟩,⟨⟨Z1188,Z7089,Z1188,Z1188⟩,(R u109 (R u105 Z2334 105) 109),Z3579,Z5563⟩⟩,⟨⟨⟨Z299,Z6452,Z299,Z299⟩,⟨Z1473,Z7433,Z1473,Z1473⟩,(R u113 Z2725 113),Z4018⟩,⟨⟨(R Z749 u11 11),Z6795,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1647 96),Z7582,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u123 (R (R Z3046 u107 107) u121 121) 123),Z4366⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6955,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2001,Z7772,Z2001,Z2001⟩,Z3392,Z5053⟩,⟨⟨(R u32 Z1216 32),Z7113,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2410 48),Z3660,Z5747⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5872,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1304 u73 73) u121 121),Z7166,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,(R u113 Z2514 113),Z3813⟩,⟨⟨Z382,Z6580,Z382,Z382⟩,⟨Z1516,Z7493,Z1516,Z1516⟩,Z2795,Z4138⟩,⟨⟨Z894,Z6823,Z894,Z894⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z7619,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩,(R Z3153 u121 121),Z4482⟩,⟨⟨Z1130,Z6983,Z1130,Z1130⟩,(R u48 Z2038 48),Z3460,Z5363⟩⟩,⟨⟨⟨Z182,Z6136,Z182,Z182⟩,⟨(R u123 Z1390 123),(R (R Z7248 u74 74) u98 98),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u123 (R u113 Z2615 113) 123),Z3862⟩,⟨⟨(R (R u75 (R (R Z564 u67 67) u73 73) 75) u107 107),(R Z6721 u98 98),(R (R u75 (R (R Z564 u67 67) u73 73) 75) u107 107),(R (R u75 (R (R Z564 u67 67) u73 73) 75) u107 107)⟩,⟨(R u96 Z1557 96),Z7518,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2839,Z4218⟩,⟨⟨(R Z985 u67 67),Z6855,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1870 u98 98) u108 108),Z7659,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u123 Z3249 123),Z4578⟩,⟨⟨Z1154,Z7027,Z1154,Z1154⟩,Z2079,Z3510,Z5429⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6372,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z7415,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2676,Z3886⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6744,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z7563,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2891,Z4302⟩,⟨⟨Z1029,Z6934,Z1029,Z1029⟩,⟨Z1954,Z7704,Z1954,Z1954⟩,Z3322,(R Z4686 u107 107)⟩,⟨⟨Z1195,Z7096,Z1195,Z1195⟩,(R u109 (R u105 Z2339 105) 109),Z3596,Z5582⟩⟩,⟨⟨⟨Z309,Z6472,Z309,Z309⟩,⟨Z1485,Z7438,Z1485,Z1485⟩,Z2749,Z4042⟩,⟨⟨(R u75 Z767 75),Z6800,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1652 96),(R Z7588 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u123 (R (R Z3051 u107 107) u121 121) 123),Z4382⟩,⟨⟨Z1077,(R Z6961 u98 98),Z1077,Z1077⟩,⟨Z2007,Z7790,Z2007,Z2007⟩,Z3397,Z5146⟩,⟨⟨(R u96 Z1229 96),Z7124,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u109 Z2431 109) 112),Z3666,Z5764⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5972,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1313,(R Z7202 u74 74),Z1313,Z1313⟩,(R u122 (R u113 Z2550 113) 122),Z3826⟩,⟨⟨Z392,Z6608,Z392,Z392⟩,⟨(R u32 Z1520 32),Z7500,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2810 u51 51) u53 53),Z4158⟩,⟨⟨Z920,Z6831,Z920,Z920⟩,⟨Z1822,Z7629,Z1822,Z1822⟩,Z3182,Z4514⟩,⟨⟨Z1137,Z6988,Z1137,Z1137⟩,(R u48 Z2048 48),Z3465,Z5378⟩⟩,⟨⟨⟨Z186,Z6156,Z186,Z186⟩,⟨(R u123 (R u75 Z1402 75) 123),(R Z7268 u74 74),(R u123 (R u75 Z1402 75) 123),(R u123 (R u75 Z1402 75) 123)⟩,Z2645,Z3868⟩,⟨⟨Z591,Z6726,Z591,Z591⟩,⟨(R u96 Z1561 96),(R Z7526 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2865,Z4242⟩,⟨⟨Z992,Z6870,Z992,Z992⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53),Z7674,(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53),(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53)⟩,(R u123 Z3256 123),(R Z4598 u107 107)⟩,⟨⟨Z1167,Z7070,Z1167,Z1167⟩,(R u48 Z2247 48),Z3521,Z5508⟩⟩,⟨⟨⟨Z287,Z6404,Z287,Z287⟩,⟨(R u96 Z1446 96),Z7422,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2680,Z3986⟩,⟨⟨Z697,(R Z6755 u74 74),Z697,Z697⟩,⟨(R u96 Z1605 96),Z7570,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u122 (R u106 Z2986 106) 122),Z4318⟩,⟨⟨Z1037,Z6945,Z1037,Z1037⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7735 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3333,Z4718⟩,⟨⟨Z1199,Z7101,Z1199,Z1199⟩,(R u48 Z2362 48),Z3616,Z5649⟩⟩,⟨⟨⟨Z335,Z6500,Z335,Z335⟩,⟨Z1497,Z7455,Z1497,Z1497⟩,(R (R Z2759 u50 50) u53 53),Z4066⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6807,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),(R Z7593 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z3078 u58 58),Z4406⟩,⟨⟨(R Z1094 u69 69),Z6966,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2017,Z7833,Z2017,Z2017⟩,Z3418,Z5313⟩,⟨⟨(R u96 Z1238 96),(R Z7132 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2456 48),Z3684,Z5785⟩⟩⟩,⟨⟨⟨⟨Z158,Z6008,Z158,Z158⟩,⟨(R u122 Z1340 122),(R (R Z7217 u74 74) u98 98),(R u122 Z1340 122),(R u122 Z1340 122)⟩,(R u122 (R u113 Z2557 113) 122),Z3830⟩,⟨⟨Z405,Z6672,Z405,Z405⟩,⟨(R u32 Z1533 32),Z7507,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2822,Z4182⟩,⟨⟨Z932,(R Z6839 u98 98),Z932,Z932⟩,⟨Z1843,Z7638,Z1843,Z1843⟩,Z3193,Z4538⟩,⟨⟨Z1141,Z7003,Z1141,Z1141⟩,(R u112 Z2064 112),Z3491,Z5393⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6220 u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u123 (R u75 Z1406 75) 123),Z7400,(R u123 (R u75 Z1406 75) 123),(R u123 (R u75 Z1406 75) 123)⟩,(R (R Z2651 u50 50) u51 51),Z3878⟩,⟨⟨Z621,Z6735,Z621,Z621⟩,⟨(R u32 Z1575 32),Z7534,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2876,Z4258⟩,⟨⟨Z1011,Z6888,Z1011,Z1011⟩,⟨Z1925,(R Z7688 u98 98),Z1925,Z1925⟩,(R u48 (R u32 Z3280 32) 48),Z4618⟩,⟨⟨Z1181,Z7083,Z1181,Z1181⟩,(R u48 Z2260 48),Z3528,Z5547⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6428,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1457 96),Z7426,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2714 113),Z4002⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z6784,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),Z7577,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u122 (R Z2994 u121 121) 122),Z4338⟩,⟨⟨Z1041,Z6950,Z1041,Z1041⟩,⟨Z1989,(R Z7762 u98 98),Z1989,Z1989⟩,Z3372,Z4900⟩,⟨⟨(R u32 Z1209 32),Z7107,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2406 48),Z3632,Z5702⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6520,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1508,Z7467,Z1508,Z1508⟩,Z2780,Z4090⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6812,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),Z7600,(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50)⟩,Z3109,Z4430⟩,⟨⟨Z1105,(R Z6972 u98 98),Z1105,Z1105⟩,Z2022,Z3437,Z5332⟩,⟨⟨(R u96 Z1245 96),Z7139,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2474 112),Z3756,Z5813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5869,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1261 57),Z7148,(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨Z378,(R Z6552 u98 98),Z378,Z378⟩,⟨Z1513,Z7490,Z1513,Z1513⟩,Z2785,Z4126⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6819 u98 98),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z7608,(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,(R u109 Z3145 109),Z4462⟩,⟨⟨Z1125,Z6978,Z1125,Z1125⟩,Z2029,Z3452,Z5353⟩⟩,⟨⟨⟨Z179,Z6088,Z179,Z179⟩,⟨Z1360,(R Z7226 u74 74),Z1360,Z1360⟩,(R u123 (R u113 Z2612 113) 123),Z3859⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6718,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z7514,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2836,Z4202⟩,⟨⟨(R u3 Z953 3),Z6850,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7648 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z3235,Z4558⟩,⟨⟨Z1146,Z7012,Z1146,Z1146⟩,(R u112 Z2073 112),Z3500,Z5416⟩⟩,⟨⟨⟨Z263,Z6352,Z263,Z263⟩,⟨(R u32 Z1426 32),Z7412,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2673,Z3883⟩,⟨⟨(R u109 Z648 109),Z6740,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u32 Z1582 32),Z7553,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2887,Z4282⟩,⟨⟨Z1018,(R Z6908 u74 74),Z1018,Z1018⟩,⟨Z1942,Z7699,Z1942,Z1942⟩,(R u112 (R u96 Z3309 96) 112),Z4646⟩,⟨⟨Z1190,Z7090,Z1190,Z1190⟩,(R u109 Z2335 109),Z3589,Z5564⟩⟩,⟨⟨⟨Z300,(R Z6456 u98 98),Z300,Z300⟩,⟨Z1477,(R Z7434 u98 98),Z1477,Z1477⟩,(R u113 Z2726 113),(R Z4026 u107 107)⟩,⟨⟨(R u75 Z761 75),(R Z6796 u98 98),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1648 96),Z7583,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u123 (R Z3047 u121 121) 123),Z4370⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6958,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2002,Z7775,Z2002,Z2002⟩,Z3393,Z5056⟩,⟨⟨(R u32 Z1218 32),Z7117,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2411 48),Z3661,Z5757⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5874,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1305 u73 73) u121 121),Z7169,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,(R u113 Z2517 113),Z3820⟩,⟨⟨Z383,Z6584,Z383,Z383⟩,⟨Z1517,Z7495,Z1517,Z1517⟩,Z2796,Z4146⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6825,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z7622,Z1818,Z1818⟩,Z3158,Z4498⟩,⟨⟨Z1131,Z6984,Z1131,Z1131⟩,(R u48 Z2041 48),Z3462,Z5369⟩⟩,⟨⟨⟨Z183,Z6140,Z183,Z183⟩,⟨(R u123 (R u75 Z1396 75) 123),(R Z7257 u74 74),(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,(R u123 (R u113 Z2616 113) 123),Z3863⟩,⟨⟨Z565,Z6722,Z565,Z565⟩,⟨(R u96 Z1558 96),Z7521,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2840,Z4222⟩,⟨⟨(R Z986 u67 67),Z6857,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1871,Z7662,Z1871,Z1871⟩,(R u123 Z3250 123),Z4582⟩,⟨⟨Z1160,Z7030,Z1160,Z1160⟩,(R (R Z2210 u41 41) u59 59),Z3512,Z5464⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6384,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z7417,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2677,Z3974⟩,⟨⟨Z671,Z6747,Z671,Z671⟩,⟨(R u96 Z1602 96),Z7567,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2892,Z4306⟩,⟨⟨Z1030,Z6935,Z1030,Z1030⟩,⟨Z1960,Z7706,Z1960,Z1960⟩,Z3326,(R Z4690 u107 107)⟩,⟨⟨Z1196,(R Z7097 u98 98),Z1196,Z1196⟩,(R u109 (R u105 Z2340 105) 109),Z3613,Z5583⟩⟩,⟨⟨⟨Z310,Z6476,Z310,Z310⟩,⟨Z1486,Z7439,Z1486,Z1486⟩,Z2750,Z4046⟩,⟨⟨(R u75 Z768 75),Z6802,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1654 96),(R Z7589 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3052,Z4386⟩,⟨⟨(R Z1089 u69 69),Z6962,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2010,Z7793,Z2010,Z2010⟩,Z3399,Z5164⟩,⟨⟨(R u96 Z1232 96),Z7127,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2435 112),Z3668,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5980,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1315,(R Z7206 u74 74),Z1315,Z1315⟩,(R u113 Z2552 113),Z3827⟩,⟨⟨Z398,Z6612,Z398,Z398⟩,⟨(R u32 Z1521 32),Z7501,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2813 u51 51) u53 53),(R Z4166 u107 107)⟩,⟨⟨Z923,Z6833,Z923,Z923⟩,⟨Z1826,(R Z7633 u98 98),Z1826,Z1826⟩,(R Z3184 u58 58),Z4518⟩,⟨⟨Z1138,Z6991,Z1138,Z1138⟩,(R u48 Z2050 48),Z3467,Z5381⟩⟩,⟨⟨⟨Z187,Z6168,Z187,Z187⟩,⟨(R u75 Z1403 75),(R Z7289 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2646,Z3874⟩,⟨⟨(R u75 Z599 75),Z6727,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1572,(R Z7530 u98 98),Z1572,Z1572⟩,Z2866,Z4246⟩,⟨⟨Z993,Z6877,Z993,Z993⟩,⟨(R u109 Z1899 109),Z7678,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3261,Z4606⟩,⟨⟨Z1168,Z7078,Z1168,Z1168⟩,(R u48 Z2248 48),Z3522,Z5538⟩⟩,⟨⟨⟨Z289,Z6408,Z289,Z289⟩,⟨(R u96 Z1450 96),Z7423,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2708 113),Z3990⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6758 u74 74),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1606 96),Z7572,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u122 Z2987 122),Z4326⟩,⟨⟨Z1038,Z6946,Z1038,Z1038⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7736 u98 98),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3335,Z4722⟩,⟨⟨Z1200,Z7102,Z1200,Z1200⟩,(R u48 Z2363 48),Z3617,Z5652⟩⟩,⟨⟨⟨Z346,Z6504,Z346,Z346⟩,⟨Z1501,Z7456,Z1501,Z1501⟩,Z2773,Z4078⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6808 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u42 42) u50 50),(R Z7596 u98 98),(R (R (R Z1733 u33 33) u42 42) u50 50),(R (R (R Z1733 u33 33) u42 42) u50 50)⟩,(R u123 (R u122 Z3080 122) 123),Z4414⟩,⟨⟨Z1095,Z6967,Z1095,Z1095⟩,⟨Z2018,Z7839,Z2018,Z2018⟩,Z3420,Z5323⟩,⟨⟨(R u96 Z1241 96),(R Z7133 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2458 48),Z3716,Z5787⟩⟩⟩,⟨⟨⟨⟨Z159,Z6012,Z159,Z159⟩,⟨(R u122 Z1342 122),(R Z7218 u74 74),(R u122 Z1342 122),(R u122 Z1342 122)⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨Z471,Z6676,Z471,Z471⟩,⟨(R u32 Z1534 32),Z7508,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2827,Z4186⟩,⟨⟨Z933,(R Z6842 u98 98),Z933,Z933⟩,⟨Z1850,Z7639,Z1850,Z1850⟩,(R u122 Z3202 122),Z4542⟩,⟨⟨Z1142,Z7004,Z1142,Z1142⟩,(R u112 Z2065 112),Z3493,Z5394⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6300,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1413,Z7402,Z1413,Z1413⟩,Z2663,Z3879⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6736,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z7535,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2878,Z4262⟩,⟨⟨Z1014,Z6889,Z1014,Z1014⟩,⟨Z1929,(R Z7689 u98 98),Z1929,Z1929⟩,(R u48 (R u32 Z3283 32) 48),(R Z4626 u107 107)⟩,⟨⟨Z1184,Z7084,Z1184,Z1184⟩,(R u48 Z2261 48),Z3553,Z5548⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6432,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1458 96),Z7428,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2718 113),Z4006⟩,⟨⟨Z724,Z6787,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z7578 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u123 Z3030 123),(R Z4346 u107 107)⟩,⟨⟨Z1042,Z6951,Z1042,Z1042⟩,⟨Z1990,(R Z7765 u98 98),Z1990,Z1990⟩,Z3375,Z4903⟩,⟨⟨(R u32 Z1210 32),(R Z7108 u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2407 48),Z3635,Z5713⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6532,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1509,Z7475,Z1509,Z1509⟩,Z2781,(R Z4098 u107 107)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6813,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z7601,Z1765,Z1765⟩,(R u57 Z3112 57),Z4434⟩,⟨⟨Z1114,Z6973,Z1114,Z1114⟩,Z2024,Z3441,Z5336⟩,⟨⟨(R u96 Z1247 96),Z7141,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2475 112),Z3758,Z5815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z5870,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z7159,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u113 Z2510 113),Z3794⟩,⟨⟨Z379,(R Z6556 u98 98),Z379,Z379⟩,⟨Z1514,(R Z7491 u98 98),Z1514,Z1514⟩,Z2786,Z4130⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6820,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1814 u67 67) u97 97),Z7611,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z3146,Z4466⟩,⟨⟨Z1127,Z6981,Z1127,Z1127⟩,Z2030,Z3455,Z5359⟩⟩,⟨⟨⟨Z180,Z6120,Z180,Z180⟩,⟨Z1371,(R Z7237 u74 74),Z1371,Z1371⟩,(R u113 Z2613 113),Z3860⟩,⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u107 107),Z6719,(R (R u75 (R (R Z560 u67 67) u73 73) 75) u107 107),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u107 107)⟩,⟨(R u96 Z1549 96),Z7516,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2837,Z4210⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6851,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7652,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R Z3236 u59 59),(R Z4566 u107 107)⟩,⟨⟨Z1147,Z7022,Z1147,Z1147⟩,(R u112 Z2074 112),Z3501,Z5417⟩⟩,⟨⟨⟨Z267,Z6356,Z267,Z267⟩,⟨(R u32 Z1430 32),(R Z7413 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2674,Z3884⟩,⟨⟨(R u109 Z654 109),Z6742,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u96 Z1599 96),Z7557,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2888,(R Z4290 u107 107)⟩,⟨⟨Z1019,Z6932,Z1019,Z1019⟩,⟨Z1943,Z7700,Z1943,Z1943⟩,(R u112 (R u96 Z3310 96) 112),(R Z4678 u107 107)⟩,⟨⟨Z1192,Z7091,Z1192,Z1192⟩,(R u109 Z2337 109),Z3591,Z5565⟩⟩,⟨⟨⟨(R u3 Z306 3),Z6460,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1483,Z7435,Z1483,Z1483⟩,Z2734,Z4034⟩,⟨⟨(R u75 Z762 75),Z6797,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1649 96),Z7584,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u123 (R (R Z3048 u107 107) u121 121) 123),Z4374⟩,⟨⟨Z1070,Z6959,Z1070,Z1070⟩,⟨Z2004,Z7783,Z2004,Z2004⟩,Z3394,Z5091⟩,⟨⟨(R u32 Z1219 32),Z7119,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 (R u109 Z2429 109) 112),Z3663,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5956,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1306 u73 73) u121 121),(R Z7190 u74 74),(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,(R (R u113 (R Z2521 u97 97) 113) u121 121),Z3823⟩,⟨⟨Z386,Z6588,Z386,Z386⟩,⟨Z1518,Z7496,Z1518,Z1518⟩,Z2797,Z4150⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6829 u98 98),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z7623,Z1820,Z1820⟩,(R Z3179 u58 58),Z4506⟩,⟨⟨Z1133,Z6986,Z1133,Z1133⟩,(R u48 Z2045 48),Z3463,Z5370⟩⟩,⟨⟨⟨Z184,Z6148,Z184,Z184⟩,⟨(R u75 Z1400 75),(R Z7259 u74 74),(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u113 Z2617 113),Z3864⟩,⟨⟨(R Z588 u11 11),Z6723,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1559 96),(R Z7522 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2841,(R Z4230 u107 107)⟩,⟨⟨(R Z988 u67 67),Z6859,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7663,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u123 Z3254 123),Z4586⟩,⟨⟨Z1161,(R Z7044 u74 74),Z1161,Z1161⟩,(R (R (R Z2212 u11 11) u41 41) u59 59),Z3515,Z5480⟩⟩,⟨⟨⟨Z284,Z6388,Z284,Z284⟩,⟨(R u96 Z1444 96),Z7418,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2678,Z3978⟩,⟨⟨Z676,(R Z6750 u74 74),Z676,Z676⟩,⟨(R u96 Z1603 96),(R Z7568 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u57 (R u49 Z2911 49) 57),Z4310⟩,⟨⟨Z1031,Z6937,Z1031,Z1031⟩,⟨Z1966,Z7708,Z1966,Z1966⟩,Z3328,Z4710⟩,⟨⟨Z1197,Z7098,Z1197,Z1197⟩,(R u109 Z2341 109),Z3614,Z5586⟩⟩,⟨⟨⟨Z320,Z6480,Z320,Z320⟩,⟨Z1489,(R Z7444 u98 98),Z1489,Z1489⟩,Z2754,Z4058⟩,⟨⟨Z774,Z6805,Z774,Z774⟩,⟨(R u96 Z1656 96),(R Z7591 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3075 u58 58) u59 59),Z4390⟩,⟨⟨(R Z1091 u69 69),Z6963,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2013,Z7804,Z2013,Z2013⟩,Z3412,Z5189⟩,⟨⟨(R u96 Z1235 96),(R Z7128 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2436 112),Z3670,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z5992 u98 98),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1333 u58 58),(R Z7209 u74 74),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u122 (R u113 Z2553 113) 122),Z3828⟩,⟨⟨Z400,Z6616,Z400,Z400⟩,⟨(R u32 Z1523 32),Z7503,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2815,Z4174⟩,⟨⟨Z926,Z6834,Z926,Z926⟩,⟨Z1828,Z7634,Z1828,Z1828⟩,(R u122 Z3189 122),Z4522⟩,⟨⟨Z1139,(R Z6992 u98 98),Z1139,Z1139⟩,(R u112 Z2058 112),Z3488,Z5386⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6192 u74 74),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u123 Z1404 123),Z7398,(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2647,Z3875⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6731 u74 74),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1573 32),Z7531,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2869,Z4250⟩,⟨⟨Z999,Z6880,Z999,Z999⟩,⟨(R (R Z1920 u69 69) u97 97),Z7681,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3264,Z4610⟩,⟨⟨Z1177,Z7081,Z1177,Z1177⟩,(R u48 Z2249 48),Z3524,Z5539⟩⟩,⟨⟨⟨Z290,Z6416,Z290,Z290⟩,⟨(R u96 Z1451 96),(R Z7424 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2712 113),Z3994⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z6780,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1607 96),Z7573,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u122 (R u106 Z2988 106) 122),Z4330⟩,⟨⟨Z1039,Z6948,Z1039,Z1039⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7740 u98 98),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3337,Z4730⟩,⟨⟨Z1201,Z7103,Z1201,Z1201⟩,(R u48 Z2364 48),Z3619,Z5668⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6512,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1502,Z7457,Z1502,Z1502⟩,Z2775,Z4082⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6809,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7597,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u123 (R u122 Z3082 122) 123),Z4418⟩,⟨⟨Z1101,Z6970,Z1101,Z1101⟩,Z2019,Z3433,Z5329⟩,⟨⟨(R u96 Z1242 96),(R Z7136 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2465 48),Z3719,Z5788⟩⟩⟩,⟨⟨⟨⟨Z160,Z6052,Z160,Z160⟩,⟨(R u122 Z1348 122),(R Z7219 u74 74),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u123 (R u113 Z2603 113) 123),Z3832⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z6700,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u32 Z1535 32),Z7511,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2833,Z4190⟩,⟨⟨Z934,(R Z6843 u98 98),Z934,Z934⟩,⟨Z1851,(R Z7643 u98 98),Z1851,Z1851⟩,(R Z3208 u110 110),Z4546⟩,⟨⟨Z1143,Z7005,Z1143,Z1143⟩,(R u112 Z2067 112),Z3495,Z5395⟩⟩,⟨⟨⟨Z247,Z6304,Z247,Z247⟩,⟨(R u32 Z1414 32),Z7406,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2670,Z3880⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z6737,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,⟨(R u32 Z1579 32),Z7538,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2879,Z4270⟩,⟨⟨Z1015,Z6892,Z1015,Z1015⟩,⟨Z1930,(R Z7691 u98 98),Z1930,Z1930⟩,(R u48 (R u32 Z3284 32) 48),Z4634⟩,⟨⟨Z1186,Z7086,Z1186,Z1186⟩,(R u109 (R u105 Z2332 105) 109),Z3559,Z5558⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6436,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1466,Z7429,Z1466,Z1466⟩,(R u113 Z2719 113),Z4010⟩,⟨⟨(R Z745 u11 11),Z6793,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1644 96),Z7579,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u123 Z3032 123),Z4354⟩,⟨⟨Z1044,Z6953,Z1044,Z1044⟩,⟨Z1993,Z7770,Z1993,Z1993⟩,Z3378,Z4937⟩,⟨⟨(R u32 Z1212 32),Z7109,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2408 48),Z3639,Z5714⟩⟩,⟨⟨⟨Z353,(R Z6536 u98 98),Z353,Z353⟩,⟨Z1510,Z7482,Z1510,Z1510⟩,Z2782,Z4106⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6814,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z7604,Z1770,Z1770⟩,(R u57 Z3118 57),Z4438⟩,⟨⟨Z1121,Z6974,Z1121,Z1121⟩,Z2026,Z3446,Z5337⟩,⟨⟨Z1250,Z7144,Z1250,Z1250⟩,(R u112 Z2484 112),Z3759,Z5816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19741 ok19741)
