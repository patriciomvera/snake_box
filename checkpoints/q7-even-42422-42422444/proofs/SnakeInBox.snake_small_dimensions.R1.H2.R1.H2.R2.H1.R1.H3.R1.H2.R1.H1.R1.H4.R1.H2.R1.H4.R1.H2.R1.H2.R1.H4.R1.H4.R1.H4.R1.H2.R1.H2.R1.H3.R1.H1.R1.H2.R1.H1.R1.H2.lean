import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s16840 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371900847131911159852) (lf 1106053) (lf 1106053)) (lf 16711622825) (lf 14967070927) (lf 3211591)) (node (node (lf 783713206245908614) (lf 129751499767816) (lf 783713206245908614) (lf 783713206245908614)) (lf 1630279) (lf 7449960523) (lf 900827137522073616)) (node (node (lf 1026919682362613892) (lf 107763145932836) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 121509793849485) (lf 69826975031351) (lf 7600959357463881646096)) (node (node (lf 61026049777679) (lf 108864805060676) (lf 61026049777679) (lf 61026049777679)) (lf 134155184308437) (lf 140204310388927) (lf 6641602578033813061672))) (node (node (node (lf 11208351879) (lf 7527109350565335220276) (lf 11208351879) (lf 11208351879)) (lf 12685107381) (lf 942187) (lf 3539279)) (node (node (lf 12282224793) (lf 9224443968341068857352) (lf 12282224793) (lf 12282224793)) (lf 114912455614661) (lf 1135039063399170220) (lf 878301994170105896)) (node (node (lf 57727112241161) (lf 1622086) (lf 57727112241161) (lf 57727112241161)) (lf 100949364644900102929432590) (lf 136905775554745) (lf 6420241640352802766872)) (node (node (lf 3288719401) (lf 134153975529546) (lf 3288719401) (lf 3288719401)) (lf 5973401625) (lf 3162383) (lf 7527082322370501181480))) (node (node (node (lf 6198790635083801870468) (lf 7822338331533634011208) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819325103) (lf 16040927463) (lf 3228003)) (node (node (lf 119309428007049) (lf 108861046964236) (lf 119309428007049) (lf 119309428007049)) (lf 8560262138234951729288) (lf 1080995317645164718) (lf 981891933230809140)) (node (node (lf 128104984289417) (lf 129755928952906) (lf 128104984289417) (lf 128104984289417)) (lf 8781650092016033906830) (lf 114248139087094465260372026) (lf 7379508360984463310872)) (node (node (lf 64325524299813) (lf 137455463252086) (lf 64325524299813) (lf 64325524299813)) (lf 8255135819) (lf 3359007) (lf 8043699242826365239336))) (node (node (node (lf 112710479093893) (lf 137448081276936) (lf 112710479093893) (lf 112710479093893)) (lf 1515697) (lf 136905372803303) (lf 3482023)) (node (node (lf 1288081174635470862) (lf 91268994875406) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 119860593516738) (lf 958579) (lf 7822104113566684741648)) (node (node (lf 11068532865974057410596) (lf 8560172045895129923620) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 16174948497) (lf 139104664527069) (lf 9371909843336049639448)) (node (lf 16577454263) (lf 14832853205) (lf 3522863) (lf 7527082324569524437036)))) (node (node (node (node (lf 9463472261) (lf 7822230230848925761582) (lf 9463472261) (lf 9463472261)) (lf 1548475) (lf 17114587351) (lf 3342663)) (node (node (lf 927837191354310790) (lf 137448081276936) (lf 927837191354310790) (lf 927837191354310790)) (lf 179226167328839) (lf 62129722466349) (lf 900827138058944536)) (node (node (lf 161631296618535) (lf 135250937036836) (lf 161631296618535) (lf 161631296618535)) (lf 8117504253868195217548) (lf 136905775440087) (lf 6420169582758764707864)) (node (node (lf 16040468655) (lf 130855037943876) (lf 16040468655) (lf 16040468655)) (lf 7986667591) (lf 3252619) (lf 7822194198753371848744))) (node (node (node (lf 13356032135) (lf 7822320306140008218676) (lf 13356032135) (lf 13356032135)) (lf 12685058221) (lf 1892547) (lf 3424597)) (node (node (lf 100066162573446) (lf 107761535320076) (lf 100066162573446) (lf 100066162573446)) (lf 128107132035271) (lf 62129856929871) (lf 1144021519011135528)) (node (node (lf 101716168335525) (lf 1949806) (lf 101716168335525) (lf 101716168335525)) (lf 122609439695047) (lf 136905641238745) (lf 7527046284777389129752)) (node (node (lf 11879702701) (lf 130857453863016) (lf 11879702701) (lf 11879702701)) (lf 14564384981) (lf 3440913) (lf 9371756729744811786280))) (node (node (node (lf 7379454317793767399558) (lf 76974940848136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12819292319) (lf 16577847527) (lf 3178857)) (node (node (lf 14698373279) (lf 130851279847436) (lf 14698373279) (lf 14698373279)) (lf 50033081294923) (lf 62129856946281) (lf 963880284506996808)) (node (node (lf 8560118005452542083208) (lf 135256305746036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5436448785) (lf 139654890217690) (lf 9371756720948718764056)) (node (node (lf 1098981675520925860) (lf 8781713139655863271498) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 138003676356811) (lf 3309861) (lf 9371873823335123632168))) (node (node (node (lf 918828891648401540) (lf 8560027915313891016712) (lf 918828891648401540) (lf 918828891648401540)) (lf 1663171) (lf 136905372803241) (lf 3219847)) (node (node (lf 14966841503) (lf 107761669537806) (lf 14966841503) (lf 14966841503)) (lf 42336231399437) (lf 2007157) (lf 6862945479326081286160)) (node (node (lf 11879686285) (lf 111061815083046) (lf 11879686285) (lf 11879686285)) (lf 745559) (lf 1139548160517701820) (lf 7822194192156302082076)) (node (lf 3825655861) (lf 14832804045) (lf 3408193) (lf 7527109346167288709164)))) (node (node (node (node (lf 13221601413) (lf 7600959373956556062766) (lf 13221601413) (lf 13221601413)) (lf 2056379) (lf 1585318752055656528) (lf 3195211)) (node (node (lf 10035389090457605734408) (lf 8707754990291166740488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8486466154191170060422) (lf 139104396091621) (lf 900827138327379996)) (node (node (lf 819750800968704134) (lf 111061815083046) (lf 819750800968704134) (lf 819750800968704134)) (lf 8707854109071898083468) (lf 1144050661371723958) (lf 6420223625954293252120)) (node (node (lf 12819226767) (lf 111063962566726) (lf 12819226767) (lf 12819226767)) (lf 16577667287) (lf 3514795) (lf 6715398561528040243240))) (node (node (node (lf 40134926016521) (lf 7822338320538517733428) (lf 40134926016521) (lf 40134926016521)) (lf 16980091053) (lf 15638241477) (lf 3408225)) (node (node (lf 117659959279750) (lf 135249326424076) (lf 117659959279750) (lf 117659959279750)) (lf 128107132035269) (lf 132507192058063) (lf 954870334929666092)) (node (node (lf 128104984289447) (lf 108864805060676) (lf 128104984289447) (lf 128104984289447)) (lf 122609439694991) (lf 1121531563521933496) (lf 6641611576436974796824)) (node (node (lf 11879686313) (lf 134156257230956) (lf 11879686313) (lf 11879686313)) (lf 14564368585) (lf 3375385) (lf 7527172394363048755240))) (node (node (node (lf 42333143965709) (lf 90169080578056) (lf 42333143965709) (lf 42333143965709)) (lf 17114325151) (lf 16577781927) (lf 3359083)) (node (node (lf 14631256220) (lf 9224254819355742208012) (lf 14631256220) (lf 14631256220)) (lf 1486237360290627659) (lf 132507057856721) (lf 954875284275494988)) (node (node (lf 12483674284) (lf 8560036937906308562980) (lf 12483674284) (lf 12483674284)) (lf 14027448521) (lf 2072701) (lf 7527172385566955733016)) (node (lf 1499191) (lf 1126021967399051466) (lf 3227943) (lf 9371909852132142661672))) (node (node (node (lf 43433863553039) (lf 7305658325498614562824) (lf 43433863553039) (lf 43433863553039)) (lf 178126521434181) (lf 8855486620552901755048) (lf 3506557)) (node (node (lf 1351717) (lf 129751902421006) (lf 1351717) (lf 1351717)) (lf 100344827939109294114947084) (lf 136905641074869) (lf 7895963147455695224848)) (node (node (lf 15906218149) (lf 7305793449980110340134) (lf 15906218149) (lf 15906218149)) (lf 1744981) (lf 14093884496544902529118) (lf 7527082315773431414812)) (node (lf 12416639157) (lf 14832738461) (lf 3522881) (lf 7822320301741961707564)))) (node (node (node (node (lf 1122439) (lf 7822347324439237607470) (lf 1122439) (lf 1122439)) (lf 4094074925) (lf 1810649) (lf 3375437)) (node (node (lf 792713258540826760) (lf 9002920909869565952008) (lf 792713258540826760) (lf 792713258540826760)) (lf 40136939708425) (lf 139104127393965) (lf 1135014318951071772)) (node (node (lf 1035927981531652230) (lf 134151559610406) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 61028197556239) (lf 2039929) (lf 7600815246673852039192)) (node (node (lf 131403384938639) (lf 137452242026566) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568621101254) (lf 3293449) (lf 7822203205952626606120))) (node (node (node (lf 1188989886728962057) (lf 8043735278220454035508) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 8523341879) (lf 15906676901) (lf 3514795)) (node (node (lf 1261056277933662216) (lf 7453232280287582666764) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 128107132035209) (lf 132507191861423) (lf 878301994975412276)) (node (node (lf 97318121808009) (lf 137452107808836) (lf 97318121808009) (lf 97318121808009)) (lf 8191291231262545068174) (lf 2056315) (lf 7527055291976643887128)) (node (node (lf 16174686353) (lf 135255903092846) (lf 16174686353) (lf 16174686353)) (lf 14564270233) (lf 3490073) (lf 9371846801737359360040))) (node (node (node (lf 1207006484530069517) (lf 108860778528776) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1564857) (lf 1621361844068098120) (lf 3244399)) (node (node (lf 14832345229) (lf 108861181181966) (lf 14832345229) (lf 14832345229)) (lf 120410416455883) (lf 1085498367919390896) (lf 1135024766928781398)) (node (node (lf 1523886) (lf 127554355527716) (lf 1523886) (lf 1523886)) (lf 16174948557) (lf 139105067245805) (lf 9371864807339775852568)) (node (lf 135802102669479) (lf 8389369941) (lf 3457321) (lf 7600842279266732589100))) (node (node (node (lf 1216014783430770703) (lf 107761266884616) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 7822338331541218279556) (lf 7449976939) (lf 3506559)) (node (node (lf 160532187676709) (lf 137448483930126) (lf 160532187676709) (lf 160532187676709)) (lf 121509793849541) (lf 1117027413064843444) (lf 7379472327789397770256)) (node (node (lf 130304007577741) (lf 9224263840848648126502) (lf 130304007577741) (lf 130304007577741)) (lf 134704738771141) (lf 140204578889967) (lf 7822320292945868685340)) (node (lf 12416622761) (lf 8523604055) (lf 3227973) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 1597573) (lf 7379508373079091216430) (lf 1597573) (lf 1597573)) (lf 16711622809) (lf 17114587355) (lf 3227975)) (node (node (lf 927828394321764486) (lf 130851011411976) (lf 927828394321764486) (lf 927828394321764486)) (lf 47834058006599) (lf 8255266891) (lf 918841536031588368)) (node (node (lf 1026919682631049348) (lf 108862657576996) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 130305886871693) (lf 140204444672231) (lf 7822320286348798918672)) (node (node (lf 11142328850567662002190) (lf 111063828348996) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 134154915848388) (lf 1148555360443547838) (lf 7379472340983537303592))) (node (node (node (lf 13355835527) (lf 7822257255745224917044) (lf 13355835527) (lf 13355835527)) (lf 12685107373) (lf 23757471850) (lf 3277139)) (node (node (lf 14429708441) (lf 78074720927756) (lf 14429708441) (lf 14429708441)) (lf 119310502125765) (lf 1135037413527748780) (lf 900827139132686376)) (node (node (lf 57727112224777) (lf 1654858) (lf 57727112224777) (lf 57727112224777)) (lf 114912858300615) (lf 136905775456473) (lf 6641602569237720039448)) (node (node (lf 3288703017) (lf 135253487173706) (lf 3288703017) (lf 3288703017)) (lf 5973385289) (lf 3211535) (lf 7600869298665473605672))) (node (node (node (lf 7379382255801213173892) (lf 9371864833728054919240) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819325087) (lf 16577798375) (lf 3260771)) (node (node (lf 118759605084296) (lf 111060070252556) (lf 118759605084296) (lf 118759605084296)) (lf 8560262142083443769480) (lf 1144046262788145326) (lf 1144021519816441908)) (node (node (lf 128105521160329) (lf 134155988795496) (lf 128105521160329) (lf 128105521160329)) (lf 5436465229) (lf 140204713140443) (lf 7527082313574408159256)) (node (node (lf 11363716799950966136868) (lf 8560181070686570725444) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 138003542139083) (lf 3178789) (lf 9371864816135868874792))) (node (node (node (lf 112711552966797) (lf 90169080578056) (lf 112711552966797) (lf 112711552966797)) (lf 104466222612656) (lf 136905372803301) (lf 3252619)) (node (node (lf 1302671) (lf 7231871352502177021966) (lf 1302671) (lf 1302671)) (lf 1679437) (lf 8255365235) (lf 6346436645261274316816)) (node (node (lf 11068532865974057410572) (lf 8560181053094384680996) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 712789) (lf 139104664527037) (lf 7527028272577902870556)) (node (lf 16577388711) (lf 14832853197) (lf 3391797) (lf 7600869300864496861228)))) (node (node (node (node (lf 11074084997) (lf 9371756733043346669614) (lf 11074084997) (lf 11074084997)) (lf 16845873339) (lf 17114587343) (lf 3424585)) (node (node (lf 9346855575561) (lf 7453367386077380771848) (lf 9346855575561) (lf 9346855575561)) (lf 113812943986823) (lf 13429788193594314408012) (lf 954870333587488792)) (node (node (lf 161631833489447) (lf 1359910) (lf 161631833489447) (lf 161631833489447)) (lf 8707800064226900869260) (lf 136905775440055) (lf 6641530511643681980440)) (node (node (lf 12819226791) (lf 134153572876356) (lf 12819226791) (lf 12819226791)) (lf 12618104422856315822150) (lf 3318163) (lf 7895981175048344272936))) (node (node (node (lf 1122313) (lf 8043681235024925491252) (lf 1122313) (lf 1122313)) (lf 12685058205) (lf 15436906690) (lf 3359063)) (node (node (lf 117658348617862) (lf 108861046964236) (lf 117658348617862) (lf 117658348617862)) (lf 128107668906183) (lf 13503521126143666798638) (lf 878300894926897196)) (node (node (lf 92919941079177) (lf 1998964) (lf 92919941079177) (lf 92919941079177)) (lf 131405532717255) (lf 136905641238713) (lf 7600833261072361553944)) (node (node (lf 11879702697) (lf 135255500439656) (lf 11879702697) (lf 11879702697)) (lf 14564384969) (lf 3457297) (lf 7527091329569755938856))) (node (node (node (lf 7379454317793767399556) (lf 76974940848136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 17114325175) (lf 16040911047) (lf 3228009)) (node (node (lf 12483543196) (lf 135249326424076) (lf 12483543196) (lf 12483543196)) (lf 58829174317131) (lf 13577312605488510795824) (lf 1135017070347386952)) (node (node (lf 8560118009301034123400) (lf 91270471270436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436416017) (lf 139654890217658) (lf 7379517368183718068248)) (node (node (lf 134153036562613) (lf 9224434997425697816650) (lf 134153036562613) (lf 134153036562613)) (lf 14967070923) (lf 3326245) (lf 7896161319033439420456))) (node (node (node (lf 918828892453732493) (lf 9076536749378697986056) (lf 918828892453732493) (lf 918828892453732493)) (lf 1613893) (lf 136904835670185) (lf 3244411)) (node (node (lf 12819095695) (lf 108861181181966) (lf 12819095695) (lf 12819095695)) (lf 59928551710733) (lf 139104933028069) (lf 7379454313390888255504)) (node (node (lf 15906250925) (lf 127554489745446) (lf 15906250925) (lf 15906250925)) (lf 942167) (lf 1139544861982818492) (lf 6641611578635998052380)) (node (lf 3825639465) (lf 16980353237) (lf 3440961) (lf 7822257251347178405932)))) (node (node (node (node (lf 13221798021) (lf 7822320302841473335342) (lf 13221798021) (lf 13221798021)) (lf 1548349) (lf 1827037) (lf 3244363)) (node (node (lf 79724190736521) (lf 8560199052099731406856) (lf 79724190736521) (lf 79724190736521)) (lf 8486466157489704943750) (lf 139104396091597) (lf 927848736091652124)) (node (node (lf 1035927981531660455) (lf 127554489745446) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1695823) (lf 1144050661371592886) (lf 6641584554839210524696)) (node (node (lf 16040583343) (lf 127556637229126) (lf 16040583343) (lf 16040583343)) (lf 14967038151) (lf 3547567) (lf 7379481348182792060968))) (node (node (node (lf 40134926082057) (lf 8043699249423435006004) (lf 40134926082057) (lf 40134926082057)) (lf 16980091037) (lf 15638241445) (lf 3440993)) (node (node (lf 1253401) (lf 91268860657676) (lf 1253401) (lf 1253401)) (lf 128107668906181) (lf 132507192058031) (lf 981891932693938220)) (node (node (lf 101716168335497) (lf 111063828348996) (lf 101716168335497) (lf 101716168335497)) (lf 131405532717199) (lf 1121531563521802424) (lf 6715398552731947221016)) (node (node (lf 11879686289) (lf 135255768875116) (lf 11879686289) (lf 11879686289)) (lf 16711885013) (lf 3408153) (lf 7600959370658021179432))) (node (node (node (lf 42334217707533) (lf 91268592222216) (lf 42334217707533) (lf 42334217707533)) (lf 466993) (lf 15503777959) (lf 3178861)) (node (node (lf 14631256222) (lf 9224443970540092112908) (lf 14631256222) (lf 14631256222)) (lf 1486246156383649867) (lf 132507057856689) (lf 981896882039767116)) (node (node (lf 12483674284) (lf 107763145932836) (lf 12483674284) (lf 12483674284)) (lf 16174948559) (lf 68727732084845) (lf 7600959361861928157208)) (node (lf 65424767508519) (lf 6241869909) (lf 3309863) (lf 6641611587432091074604))) (node (node (node (lf 43433863667727) (lf 7453232278088559411208) (lf 43433863667727) (lf 43433863667727)) (lf 178126521466949) (lf 9150634525732254580904) (lf 3359103)) (node (node (lf 29140078370853) (lf 130851414065166) (lf 29140078370853) (lf 29140078370853)) (lf 100344827939109294114897932) (lf 139104664461525) (lf 8855193839290336739344)) (node (node (lf 12684992653) (lf 7453367402570055188518) (lf 12684992653) (lf 12684992653)) (lf 7852433477) (lf 14093884496544902398014) (lf 7600869292068403839004)) (node (lf 12416639145) (lf 16980353181) (lf 3547567) (lf 9371846803936382615596)))) (node (node (node (node (lf 11208302727) (lf 8043735274921919152174) (lf 11208302727) (lf 11208302727)) (lf 4094074909) (lf 1810641) (lf 3391821)) (node (node (lf 936845489248256140) (lf 9076707886164538376200) (lf 936845489248256140) (lf 936845489248256140)) (lf 57729259986953) (lf 1135039063399366860) (lf 878300893987373086)) (node (node (lf 1384489) (lf 135251071254566) (lf 1384489) (lf 1384489)) (lf 61028197523471) (lf 66528440393833) (lf 7822176175558769311768)) (node (node (lf 8781505959783715618958) (lf 127556905664586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1777753) (lf 3326217) (lf 7895990182247599030312))) (node (node (node (lf 110511187370117) (lf 9371900851529957670964) (lf 110511187370117) (lf 110511187370117)) (lf 8523341871) (lf 16443547845) (lf 3539297)) (node (node (lf 12416393353) (lf 8707610877302113878028) (lf 12416393353) (lf 12416393353)) (lf 8560262142083443769540) (lf 140203773255855) (lf 900827139937992756)) (node (node (lf 101716168319113) (lf 127556637229126) (lf 101716168319113) (lf 101716168319113)) (lf 8781587041621250719886) (lf 68727732002875) (lf 7600842268271616311320)) (node (node (lf 8855234388183685070992) (lf 137454926381166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16711884953) (lf 3522841) (lf 7600977385056530694184))) (node (node (node (lf 95118293082253) (lf 127552476479496) (lf 95118293082253) (lf 95118293082253)) (lf 1564849) (lf 1621361844068098088) (lf 3285391)) (node (node (lf 14832607389) (lf 127552879132686) (lf 14832607389) (lf 14832607389)) (lf 981897982156300482) (lf 1085498367650955440) (lf 6198790635077291409424)) (node (node (lf 1417261) (lf 130852890460196) (lf 1417261) (lf 1417261)) (lf 14027432081) (lf 139105067245789) (lf 7896134288639582126104)) (node (lf 16577405111) (lf 6241820701) (lf 3391789) (lf 7822203208151649861676))) (node (node (node (lf 113809185431687) (lf 108860778528776) (lf 113809185431687) (lf 113809185431687)) (lf 8412634141899923931268) (lf 8255283307) (lf 3539327)) (node (node (lf 810742502202318980) (lf 9224254820455253835790) (lf 810742502202318980) (lf 810742502202318980)) (lf 130305886871749) (lf 1135041811574325428) (lf 7379481334988652527632)) (node (node (lf 130304812884109) (lf 8707773021182350671910) (lf 130304812884109) (lf 130304812884109)) (lf 134705007206597) (lf 140204578889951) (lf 7527028273677414498334)) (node (lf 12416622745) (lf 8523604047) (lf 3293509) (lf 9371864818334892130348))))) (node (node (node (node (node (lf 1597575) (lf 7527082325669036064814) (lf 1597575) (lf 1597575)) (lf 9150418326558640242840) (lf 14967070879) (lf 3260743)) (node (node (lf 927837190414786694) (lf 134149546344456) (lf 927837190414786694) (lf 927837190414786694)) (lf 179225630408775) (lf 13355992209000642732106) (lf 954870333050617872)) (node (node (lf 1368103) (lf 127554355527716) (lf 1368103) (lf 1368103)) (lf 130305886822541) (lf 140204444672215) (lf 9371846788543219826704)) (node (node (lf 11879702695) (lf 127556503011396) (lf 11879702695) (lf 11879702695)) (lf 134155184283844) (lf 1148555359906676926) (lf 7527046293573482151976))) (node (node (node (lf 1368199) (lf 7527172400960118521908) (lf 1368199) (lf 1368199)) (lf 12685107357) (lf 1892581) (lf 3293523)) (node (node (lf 14429905049) (lf 90169349013516) (lf 14429905049) (lf 14429905049)) (lf 128106595147973) (lf 1957999) (lf 918841537642201128)) (node (node (lf 89462576903014139050622984) (lf 1900648) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 131405666967755) (lf 136905775456441) (lf 6862963498122637312024)) (node (node (lf 3288702993) (lf 137452510462026) (lf 3288702993) (lf 3288702993)) (lf 5973385241) (lf 3244303) (lf 7822230227550390878248))) (node (node (node (lf 7379454313395251101828) (lf 9371873840927309676616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 17114325179) (lf 15638257863) (lf 3309923)) (node (node (lf 14698143901) (lf 127552744914956) (lf 14698143901) (lf 14698143901)) (lf 8560262142083443753096) (lf 1144045712428351662) (lf 918844288233209928)) (node (node (lf 8560118009301034123428) (lf 135255500439656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436465225) (lf 139105067032763) (lf 7600869289869380583448)) (node (node (lf 134702591025317) (lf 9076689904751377694788) (lf 134702591025317) (lf 134702591025317)) (lf 14832853195) (lf 3195173) (lf 7822347321140702724136))) (node (node (node (lf 774704907479523460) (lf 7231862342004387381256) (lf 774704907479523460) (lf 774704907479523460)) (lf 1614019) (lf 132506789388457) (lf 3449251)) (node (node (lf 1564831) (lf 7305658328797149446158) (lf 1564831) (lf 1564831)) (lf 51132458688581) (lf 974963) (lf 6420223621556246741008)) (node (node (lf 90673421238059478307602444) (lf 107763280150566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 745557) (lf 139104127525053) (lf 7895963154052764991516)) (node (lf 1107989974287311014) (lf 16980353243) (lf 3350935) (lf 7822230229749414133804)))) (node (node (node (node (lf 13221568645) (lf 7822257252446690033710) (lf 13221568645) (lf 13221568645)) (lf 1564859) (lf 14966972575) (lf 3457353)) (node (node (lf 10035389090457605750796) (lf 8560172030501967134728) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8486466157489772093634) (lf 13429734148749316948012) (lf 878294296783290396)) (node (node (lf 161631833538599) (lf 107763280150566) (lf 161631833538599) (lf 161631833538599)) (lf 8707854109071898132620) (lf 136905775308983) (lf 7600770210677578252312)) (node (node (lf 11745419407) (lf 135253084520516) (lf 11745419407) (lf 11745419407)) (lf 135804250415303) (lf 3350935) (lf 9371720700947792756776))) (node (node (node (lf 22541666230281) (lf 9371846808334429126708) (lf 22541666230281) (lf 22541666230281)) (lf 16980091061) (lf 15906709733) (lf 3318163)) (node (node (lf 117659959279768) (lf 111060070252556) (lf 117659959279768) (lf 117659959279768)) (lf 119310502125705) (lf 13503584176538449985582) (lf 900827139401121836)) (node (node (lf 128104447402149) (lf 2015350) (lf 128104447402149) (lf 128104447402149)) (lf 113813078204559) (lf 136905641107641) (lf 7822194189957278826520)) (node (node (lf 11879702673) (lf 137454523727976) (lf 11879702673) (lf 11879702673)) (lf 16711885015) (lf 3490065) (lf 7822239234749645635624))) (node (node (node (lf 1155085) (lf 78074452492296) (lf 1155085) (lf 1155085)) (lf 12819226783) (lf 16040911015) (lf 3309929)) (node (node (lf 14631026844) (lf 137448349712396) (lf 14631026844) (lf 14631026844)) (lf 58829979623499) (lf 132507192107241) (lf 1144024269602144328)) (node (node (lf 8560118009301034107016) (lf 7231871364596804927524) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7583965201) (lf 138555311210682) (lf 7600878297068635340824)) (node (node (lf 134152768102564) (lf 9224444004624952574026) (lf 134152768102564) (lf 134152768102564)) (lf 16846151899) (lf 3162407) (lf 8043735271623384268840))) (node (node (node (lf 918828892453707908) (lf 91268592222216) (lf 918828892453707908) (lf 918828892453707908)) (lf 46734412161093) (lf 9150666052579048063176) (lf 3391869)) (node (node (lf 14966579343) (lf 111060204470286) (lf 14966579343) (lf 14966579343)) (lf 59928551661581) (lf 139104933028053) (lf 7527028265980833103888)) (node (node (lf 12684992677) (lf 130853024677926) (lf 12684992677) (lf 12684992677)) (lf 942171) (lf 2089087) (lf 7822203199355556839452)) (node (lf 3825639449) (lf 14832803997) (lf 3473729) (lf 7527172396562072010796)))) (node (node (node (node (lf 882795696314450053) (lf 9371846805035894243374) (lf 882795696314450053) (lf 882795696314450053)) (lf 4094124085) (lf 1827033) (lf 3293515)) (node (node (lf 97316510998665) (lf 8707773004689676255240) (lf 97316510998665) (lf 97316510998665)) (lf 1646665) (lf 139104396091565) (lf 954870333855924252)) (node (node (lf 1035923583082487942) (lf 129753513033766) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 61028197556295) (lf 1117028512710705334) (lf 7379454317788934766616)) (node (node (lf 16040452239) (lf 130855172161606) (lf 16040452239) (lf 16040452239)) (lf 16577716439) (lf 3178761) (lf 7527055300772736909352))) (node (node (node (lf 1188972293469110281) (lf 9371864822732938641460) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 8523341883) (lf 16443613413) (lf 3473761)) (node (node (lf 153937533927449) (lf 7231871351402665394188) (lf 153937533927449) (lf 153937533927449)) (lf 119310502109321) (lf 140203907735759) (lf 1144021519279570988)) (node (node (lf 128105521160359) (lf 127556503011396) (lf 128105521160359) (lf 128105521160359)) (lf 131406606491847) (lf 1121531562716496056) (lf 6862972505321892069400)) (node (node (lf 16174686381) (lf 137454792163436) (lf 16174686381) (lf 16174686381)) (lf 14564368537) (lf 3424537) (lf 7822320299542938452008))) (node (node (node (lf 42334217805837) (lf 1114120) (lf 42334217805837) (lf 42334217805837)) (lf 1441185969646010416) (lf 9076870068535266164902) (lf 3244397)) (node (node (lf 1279072875734867980) (lf 1163278) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1486246157188956235) (lf 1085498367919587536) (lf 1135020368882270286)) (node (node (lf 1425580) (lf 108862657576996) (lf 1425580) (lf 1425580)) (lf 14027448465) (lf 14020088513050675347548) (lf 7822320290746845429784)) (node (lf 65425170161703) (lf 6241869901) (lf 3326247) (lf 7379481350381815316524))) (node (node (node (lf 1216014782356914191) (lf 8707610875103090622472) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 117111747322053) (lf 9150666052579047833768) (lf 3383707)) (node (node (lf 160531650773029) (lf 134149948997646) (lf 160531650773029) (lf 160531650773029)) (lf 114912724082885) (lf 1135043461982748884) (lf 9297915697060171284496)) (node (node (lf 15906349229) (lf 8560172046994641551398) (lf 15906349229) (lf 15906349229)) (lf 64327672045637) (lf 14093884496544365527102) (lf 7822230220953321111580)) (node (lf 12416639129) (lf 1826911) (lf 3178821) (lf 7600977387255553949740)))) (node (node (node (node (lf 13355786375) (lf 9371900848231422787630) (lf 13355786375) (lf 13355786375)) (lf 4094009373) (lf 1777873) (lf 3457357)) (node (node (lf 936845489248256136) (lf 8781713103371979554824) (lf 936845489248256136) (lf 936845489248256136)) (lf 57729259970569) (lf 1135039063399366828) (lf 878296496611885096)) (node (node (lf 22542605918217) (lf 137450094542886) (lf 22542605918217) (lf 22542605918217)) (lf 100949364644900102929465414) (lf 136905775554793) (lf 7895963151853741735960)) (node (node (lf 1450033) (lf 129755928952906) (lf 1450033) (lf 1450033)) (lf 5973401685) (lf 3293453) (lf 9371729708147047514152))) (node (node (node (lf 110512261111941) (lf 9371846809433940754486) (lf 110512261111941) (lf 110512261111941)) (lf 8523341855) (lf 16443547813) (lf 3162467)) (node (node (lf 14563877001) (lf 9224119711366920847372) (lf 14563877001) (lf 14563877001)) (lf 7969930299079227113608) (lf 1144046262788341966) (lf 918841538447507508)) (node (node (lf 128105521160357) (lf 134153707094086) (lf 128105521160357) (lf 128105521160357)) (lf 8781650092566125297806) (lf 69827243630651) (lf 7822203197156533583896)) (node (node (lf 1482805) (lf 135256305746036) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3391773) (lf 7822338313941447966760))) (node (node (node (lf 112711552868493) (lf 129751499767816) (lf 112711552868493) (lf 112711552868493)) (lf 1548473) (lf 1621357445551554600) (lf 3408241)) (node (node (lf 120958896808076) (lf 135249460641806) (lf 120958896808076) (lf 120958896808076)) (lf 113263389532354) (lf 1085497268139327664) (lf 6641512492847125954576)) (node (node (lf 26941055082509) (lf 137449960325156) (lf 26941055082509) (lf 26941055082509)) (lf 16174948553) (lf 139105067245757) (lf 9371873814539030609944)) (node (lf 12819292327) (lf 6241755165) (lf 3457325) (lf 9371729710346070769708))) (node (node (node (lf 113811198713999) (lf 111059801817096) (lf 113811198713999) (lf 113811198713999)) (lf 8412670170696942895236) (lf 7315742795) (lf 878285499884830736)) (node (node (lf 1026919682631073957) (lf 9224263827654508593166) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 112713566560397) (lf 2023543) (lf 7379508356586416799760)) (node (node (lf 8707709976289488437388) (lf 8781559997477323096102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269854716100) (lf 140204578824415) (lf 7822194193255813709854)) (node (lf 16711622837) (lf 8523603999) (lf 3342661) (lf 7822347323339725979692))))) (node (node (node (node (node (lf 13020217476) (lf 7600869301964008489006) (lf 13020217476) (lf 13020217476)) (lf 1531963) (lf 14967038159) (lf 3293511)) (node (node (lf 927837191354318991) (lf 135249057988616) (lf 927837191354318991) (lf 927837191354318991)) (lf 179226167279687) (lf 1941613) (lf 878294296514854936)) (node (node (lf 30239724216359) (lf 134151425392676) (lf 30239724216359) (lf 30239724216359)) (lf 8707854109071898132676) (lf 140204444672183) (lf 6346382606463792283672)) (node (node (lf 11879702671) (lf 129755526299716) (lf 11879702671) (lf 11879702671)) (lf 1761367) (lf 1148553160883421374) (lf 7600833269868454576168))) (node (node (node (lf 1630343) (lf 7600959377255090946100) (lf 1630343) (lf 1630343)) (lf 16980091067) (lf 1876163) (lf 3391829)) (node (node (lf 14429905055) (lf 1146892) (lf 14429905055) (lf 14429905055)) (lf 110514274869385) (lf 69826572574827) (lf 954870334661230632)) (node (node (lf 97318121824421) (lf 1933420) (lf 97318121824421) (lf 97318121824421)) (lf 114912858300559) (lf 136905775325369) (lf 7379472332187444281368)) (node (node (lf 7583703057) (lf 129757942218856) (lf 7583703057) (lf 7583703057)) (lf 5973286937) (lf 3293455) (lf 7896017203845363302440))) (node (node (node (lf 7379454317793297612932) (lf 9371900862525073948744) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819292335) (lf 15638257831) (lf 3342691)) (node (node (lf 14698373277) (lf 129751768203276) (lf 14698373277) (lf 14698373277)) (lf 1663051) (lf 1974385) (lf 954873085252239432)) (node (node (lf 8560081976655523119240) (lf 137454792163436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448841) (lf 140204578660539) (lf 7822230218754297856024)) (node (node (lf 103366442524836) (lf 9224444001326417690692) (lf 103366442524836) (lf 103366442524836)) (lf 16846135515) (lf 3227941) (lf 7896134297435675148328))) (node (node (node (lf 918820095555379332) (lf 7305649318299359805448) (lf 918820095555379332) (lf 918820095555379332)) (lf 1630403) (lf 136905372803273) (lf 3187075)) (node (node (lf 14966579343) (lf 9224119712466432475150) (lf 14966579343) (lf 14966579343)) (lf 59928551710789) (lf 1007731) (lf 6641584550441164013584)) (node (node (lf 11879686309) (lf 108862791794726) (lf 11879686309) (lf 11879686309)) (lf 942165) (lf 1139548161054572732) (lf 7527046286976412385308)) (node (lf 1515577) (lf 14832853149) (lf 3375425) (lf 9371756731943835041836)))) (node (node (node (node (lf 11074117765) (lf 7527172397661583638574) (lf 11074117765) (lf 11074117765)) (lf 16845889723) (lf 17114587295) (lf 3162443)) (node (node (lf 10035389090457605750792) (lf 7453376393276635529224) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8486430125394151096454) (lf 13429788191944845393964) (lf 878300893853155356)) (node (node (lf 127005338427527) (lf 108862791794726) (lf 127005338427527) (lf 127005338427527)) (lf 8707854107422429315212) (lf 1144050661371723990) (lf 6346436649659320827928)) (node (node (lf 16040452263) (lf 137452107808836) (lf 16040452263) (lf 16040452263)) (lf 14564384967) (lf 3482023) (lf 6641611585233067819048))) (node (node (node (lf 40133852274697) (lf 7600977391653600460852) (lf 40133852274697) (lf 40133852274697)) (lf 12684992669) (lf 16443580645) (lf 3375457)) (node (node (lf 117659959230598) (lf 127552744914956) (lf 117659959230598) (lf 117659959230598)) (lf 128106595147913) (lf 140203907735783) (lf 918841537910636588)) (node (node (lf 97318121824393) (lf 2048122) (lf 97318121824393) (lf 97318121824393)) (lf 131406606491851) (lf 1121531563521933528) (lf 9371720692151699734552)) (node (node (lf 16174686383) (lf 130857722298476) (lf 16174686383) (lf 16174686383)) (lf 14564384921) (lf 3522833) (lf 9371765736944066543656))) (node (node (node (lf 24740957921293) (lf 78074452492296) (lf 24740957921293) (lf 24740957921293)) (lf 17114325167) (lf 16577781959) (lf 3342697)) (node (node (lf 119859250970780) (lf 7453367388276404027404) (lf 119859250970780) (lf 119859250970780)) (lf 12175328519692063703115) (lf 132507192107185) (lf 927853686511222860)) (node (node (lf 12550791341) (lf 7305658340891777351716) (lf 12550791341) (lf 12550791341)) (lf 14027448525) (lf 139654822838458) (lf 9371765728147973521432)) (node (node (lf 134153036538020) (lf 9224444023316650246252) (lf 134153036538020) (lf 134153036538020)) (lf 16846119115) (lf 3211559) (lf 9371900844932887904296))) (node (node (node (lf 1171471) (lf 7231871349203642138632) (lf 1171471) (lf 1171471)) (lf 178125984563269) (lf 9150666052579048063144) (lf 3416479)) (node (node (lf 122608365592719) (lf 127552879132686) (lf 122608365592719) (lf 122608365592719)) (lf 100344827939109294114947140) (lf 139104933028021) (lf 7822176171160722800656)) (node (node (lf 11611185293) (lf 137450094542886) (lf 11611185293) (lf 11611185293)) (lf 1522279352254513236) (lf 69827243729007) (lf 7379508363183486566428)) (node (lf 3825541145) (lf 16980353229) (lf 3506497) (lf 7600959372857044434988)))) (node (node (node (node (lf 9597689991) (lf 7822338317239982850094) (lf 9597689991) (lf 9597689991)) (lf 4094124077) (lf 1827025) (lf 3342667)) (node (node (lf 114908697043081) (lf 8781559980984648679432) (lf 114908697043081) (lf 114908697043081)) (lf 57729259987013) (lf 139104127590573) (lf 963877533110681628)) (node (node (lf 1035927981128999046) (lf 130853024677926) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 43435743043599) (lf 1144050110474928310) (lf 7527028270378879615000)) (node (node (lf 131404458746023) (lf 135253218738246) (lf 131404458746023) (lf 131404458746023)) (lf 16577650887) (lf 3211529) (lf 7600842277067709333544))) (node (node (node (lf 1188989886728896521) (lf 7822347327737772490804) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 4228309039) (lf 15906676933) (lf 3490145)) (node (node (lf 1261056277933662216) (lf 7305658327697637818380) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 128106595131529) (lf 140203907735727) (lf 900827139535339566)) (node (node (lf 128104447402121) (lf 134153572876356) (lf 128104447402121) (lf 128104447402121)) (lf 8781650092566125297862) (lf 1121530463204868280) (lf 7379481339386699038744)) (node (node (lf 16174686377) (lf 134156391448686) (lf 16174686377) (lf 16174686377)) (lf 16711885001) (lf 3473689) (lf 7896107275837910876200))) (node (node (node (lf 1206988891270283277) (lf 107761266884616) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 1564861) (lf 62129453998121) (lf 3211631)) (node (node (lf 1279072875734867980) (lf 107761669537806) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1486246157188972619) (lf 1085498367919587504) (lf 1135023667417153620)) (node (node (lf 1523884) (lf 111061680865316) (lf 1523884) (lf 1523884)) (lf 14027432137) (lf 14020088513050675216444) (lf 9371846792941266337816)) (node (lf 12416639143) (lf 6241820749) (lf 3424553) (lf 7527055302971760164908))) (node (node (node (lf 1216014783430656015) (lf 8781397851398063046664) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 8412670172896167502018) (lf 9150666052578913616040) (lf 3473791)) (node (node (lf 160532187643941) (lf 135249460641806) (lf 160532187643941) (lf 160532187643941)) (lf 130306155323595) (lf 1135043461982748852) (lf 9371702673355143708688)) (node (node (lf 15906218125) (lf 8707745999584586399782) (lf 15906218125) (lf 15906218125)) (lf 12544308438262711230532) (lf 14093884494345342271550) (lf 9371756723147742019612)) (node (lf 16711622839) (lf 6376054863) (lf 3195205) (lf 7822338316140471222316)))) (node (node (node (node (lf 1171591) (lf 7379535397975390371892) (lf 1171591) (lf 1171591)) (lf 8389107741) (lf 122060556402896) (lf 3457359)) (node (node (lf 936845489248239752) (lf 9224434961141814099976) (lf 936845489248239752) (lf 936845489248239752)) (lf 99135164195684672269221896) (lf 1080994217999302828) (lf 878300894658461736)) (node (node (lf 57727112241189) (lf 1605700) (lf 57727112241189) (lf 57727112241189)) (lf 100949364644900102929465358) (lf 136905775554777) (lf 9371702677753190219800)) (node (node (lf 3288719405) (lf 130855440597066) (lf 3288719405) (lf 3288719405)) (lf 5973401673) (lf 3326221) (lf 7379508369780556333096))) (node (node (node (lf 110512261243017) (lf 9371900852629469298742) (lf 110512261243017) (lf 110512261243017)) (lf 12819325111) (lf 15369543845) (lf 3195235)) (node (node (lf 14564139161) (lf 107761535320076) (lf 14564139161) (lf 14564139161)) (lf 8560226109437932765320) (lf 1144046262788341934) (lf 954870335466537012)) (node (node (lf 128104447385737) (lf 135253218738246) (lf 128104447385737) (lf 128104447385737)) (lf 8781650092566125265038) (lf 114248065300118170422165562) (lf 9371729699350954491928)) (node (node (lf 64325255864357) (lf 137455329034356) (lf 64325255864357) (lf 64325255864357)) (lf 6376087627) (lf 3490077) (lf 7896125290236420390952))) (node (node (node (lf 95118293049477) (lf 135249057988616) (lf 95118293049477) (lf 95118293049477)) (lf 1548465) (lf 1621361843598065704) (lf 3457393)) (node (node (lf 1302559) (lf 90169483231246) (lf 1302559) (lf 1302559)) (lf 119860459299010) (lf 8255348851) (lf 7379382255796850196496)) (node (node (lf 59926403915789) (lf 7305793448880598712356) (lf 59926403915789) (lf 59926403915789)) (lf 14027399313) (lf 139105067180253) (lf 9371900836136794882072)) (node (lf 135802505322663) (lf 8389369885) (lf 3506477) (lf 7379508371979579588652))) (node (node (node (lf 113811198828687) (lf 127552476479496) (lf 113811198828687) (lf 113811198828687)) (lf 8412670172895966150788) (lf 8255299691) (lf 878294295977984016)) (node (node (lf 1026915284316102788) (lf 1343524) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130306960629963) (lf 69826975260727) (lf 7527172381168909221904)) (node (node (lf 1433647) (lf 8781713119864653971494) (lf 1433647) (lf 1433647)) (lf 120960776315076) (lf 140204310388959) (lf 6420241649148895789096)) (node (lf 12416524441) (lf 14967070935) (lf 3162439) (lf 8043735273822407524396))))))
set_option maxRecDepth 524288 in
private def p16840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9416a4ac385360a1a4f4c31713d20b4a560c0e314d9192621f8648957f0fcc11980dc957b15f425e4a7585d629ae045805894cb0a6414346518ca20a3a530c12301e927861478675852a09ba337c2310ad519a62ad854c8ccf0b9c4f082d28ccb17e431a848e8cc70994530448b8aa2131c2454661887e09fa32ac02704ce2992328c31305a5192600981028c8b0b4c14a82e304f518ee17582d28c5b0c5c144450184721402027c34b009d17ce1d28a828bcb0d1c53542f387ae0bca2f0c5f30bc1167e2f2859e8b3717942cd459d8c5a16722ccc62d0b31187e330861e8c3b198430e45dd8cc21772314c6650c51182e332860a8c3719bc30d44858cea121231ac6630ca9165e33485968c67199c32444858ca21212211c6450845104631d84108c6318d4208462f8c6610422f7c631082117b6317841084ab17bc12a456f8bda0952256c56f08fe12b24fcc26513f109f6009827c94e7099453a4a3d84ca29ca51dc265147528961ab8a3c8f5f0994512427b84ca09ea16ec26905b909e6132827884ff099413f427784ca09da148c26705210a3e133828e85b709a416d42df84d20b7a2d7c2650b5d175e33285d68be3095420887af0be1179e2f38254957709542f985f093d7038c04149d389ca139c4e0465989060e241e089ea8683108c4e9865886770d0420b833a95730a1430085c48b87170c07a463d8c7a108a170c26905c203240444ab7890227c255ac17702ad279e4f382d6956706345454ab1804a02c2557c18d00420462556c21102b1294e529828495570dcc1384aa984d210aa553c1d1070e2a222d3c62d0b4d282600d8a08954b04840854aa380162a8600e8006953f006c0034a9d819202c24fac2e713e929262e280f88b87108c52485c295370a2425586039532180a548ca910c052a6633186588cd711fc271856f0cd52a5e4e885f68a83138c2b78540952b17d41394a9385c6126a335c5410b13162433549d788fe275a546c01f15192a46331865909592a3e3038288951b038c05846438c86108a32dc00d0cb527fe4ff810a9517007c07180888caf19a432b4a89941a0432323c647084518fe31f8422950f038c0694a858012196a4eac29704dd012e21189d505090126025800100912a0e0f780b8809f00bc0d2804f012113ce279842a950306cc04d4a7f8806161a53ec40907310b061b081b901390afe15f841d058129ee1ab83e3083d29e61af809a94ef0fac2b340ad816202b400c81fb018516be00684310b5d29d621b827a94e710dc13f4a718756101c537c351083d0bce136834705e529b600f808094d70e8c136829e94d30e8405a45ab882216ac05a4a67831a0562518c2a51461299600780068c73110423745ad8c7216b2531c42f0ce3110c21542a784ce0034153827a8b7f19c431c85be94c310ec215427d887e09f22ecc6610bb117ae12a80b70bd616d633285b494bf17ac12a4a31886211b22d4ca3104a9024605c80910b6a19942d445b98c7216e22d5c5b50cca18ca2c7c58f0b55170633a85c094bb10f40804a4b804a001a2d7c2b704f5164e2c985ae8cbb002400345e393aa108a2edc65d0bb5070e0e185e30b6527ce21189f305a5197e1378a4b01e911de2c7865e88eb11dc21284748c1b19843064a5b8016276a52cc13f01fd295e013800694ab0a1c529c27114a3277c2ff466d8cde19b2527c2730bfa172c07c4a4d941e042a525c5c90bf718b42fd45bb8b2616ea2fac4230bea2926333863c948f112c1494a4581c60332521c109006e17342cac6670b2916f6013829288d311a429b429384ce0a4a06bc5bd01ad0af61a880071466099415e4637882218dc1bb45738822290c2b94577882215dc521c6730c5d29061128a3f847e098a51ac26506a2100451d8a35083e0b641d8827e947b09d41f4830894770f841f1827e8bd317a412a4a39899212aa51ac351146a107a51bc26504f928ae5158254946b0a8c19c4a3384ce0a2c00347af8b2618ea2dec4110b7a19bc31847918f5e08ec3c84a318bd228be33785da8c6f18c4313c66f0c4d16462c88637082128b620a83388a0307a428082550aee28ae2f386738cea19ca2f1c66f0bc528a60e182550bc619bc2f44a27876e14d2512c43104f9288e216842a94430fbc2b545cf8846173c0844a1f80f228762d28602919f099413488ce9437112421545a58cc6169250cc26905c1285e2bc84490a2d0a36133828c8cbb19bc32e4a158cc619aa509c43d085518ae33a862a8ca7199c3294a0b94160a12303c62d0c0d284608480f7141f27dc2e645d593ce0a122c6c58d0ba928362ea82890b1a18222d1c6690b45281618b8a049417181c31685d2941300340034a07801a276a502c47d13e327c421146138cc6184a2e5c58d0b95280e134801105fa09fa32dc019000d189631686248c47196c3114a01854a11b24ffc4230b9f173c334863e93fb0bec24d49fb823e03da4fcc011000d27de33385c293eb11f42c5c58b05a927ce4e9861293e3191430a82d693c3278413746158c5a18522c5c6150846162c32249ef8046001a4f6c31513d70b5c4f4c28913cf180430849e585ce278e16a827313c3183c4efc6670be9277600f800693b7005c00349d985ce09ca4ebc4230512275631f86018cd218022c4c5890c83190421149d38cc619024e8c6690b9d) (ReplayFast.packedGroup 6 0x12b261bc44d031e1302507c11d141e2b5a574c51d09ed0ff62a984df15d103861fe823d01c1155e10f8556986b10bc28e8472986707d408b4c0b86aa302a060c13301820122618c1f903e2045a28dc29d0a3609c460f845e985f2a1c1f3c0cb07ce0372616c2af003a0a3a589c42d1625185e2408616896b099c13484b506a60cda615c42709ea13e411681f904c530a613282670832106c15d4c2784ce0eac1cc4c2584ce09a41a88338984700640584c2187620ea41484c1f8bf6193257ecbe315fa136a60ec1af17422f8c5cf4c1b888e11c260cc4510855305e19982dc83bb00940ee8118982b0d7c04e4bd588020cfa5a9c43f020129e600d800b14f207ec0fa8bd5020129e60208a7916a50b16162829095f72bec4c8cc1506320c6c4c84c15933e0c5c4ca4c1386aa027a608c56909f504b60b3812c96fb06140a78b7c9803055c0ac816d02ce2f660c5826295f723cc475831511d904b60b68447025a10cc0a78afb0226000411f810103e2098a5bec12d086605540ab8bd916fa062c0f88c00981b05bc6064c0f86a62e840aa816702e21372606c15502ae2ddc5aa4c0b835a01f404d4c0988260c422a3c4030a8e160a603c24f048a056213ec3b7076609f25d4c2471751163e127858e97f7004c21f8bfa8cc3198416e4c05897a1314601c1af09b92c9e1ff841f07560ea413e4a7194e2101c13e83a9083d1986009843f0cc20b7c59383b108020f845374bf385ba2864147829314f70ffc53d4be782e210e42514b55801e05bc5aa8be717e6040a600c22104c52ffe0bf815497fb00045fdc15702aa03fc5fac10317de08845fa4bf384422fca5fcc21101a12fde0ab815517eb09045f9c1ab04c52fc61f880dc87db0fb406e4bef820607e407f4bed801604ec07f4beb801604ec0804be9853a09ba5f3c16f001e2d540fc8102973f00a45cf4be5811600da5f1c35d09b52f76005812b17b90666010844d033204625f0c993053226125efc3e9083d2f7607f822902012f6e1cb80ae97b304b422380ff0002045a5ebc02905252f562128116861f0d3c19e430b861e106c1854bd3881616122d0c5950b412f4614c826e8b1f102c2c74bcf83fe02a25e6c01b02660442591c45316452ede0c68021089a2edc5334bcb82b2088c0aa4bc9830a2f1e0da8154978b063c0aa4bc3889a131253dc3ab14f50b5e18c82d6978308440694bbf831e2ab25dec1751777082c0ab406b82ee2ad4063806a9773114c0148159176f04545dac155047e07cc5d64bb382b22eb40aa4bb1831e11345cb824302aa009408c811503ae2eb25d7c40d081e13125d6c1b10446098a5d5c111175308fc0ac4ba7804206340404ba5893a127c1168ba387de159a5d0c353097206bc26d4b9f88a60a3a5cec42509462e6e24e8b9986b2136a5cbc18f02b12e56203841e9727027c0d6815497230eb429a4b8f88822b7a5c6c2fb05b92e2e11884990ad12e261dd8b878406030a5c2c1b9013d2e0e1d583b9015d2e0600480dc96ff0eec29b4b7d886603f25bdc429084e11ba5bcc18f16652b9e1828ae696ef0554120815696eb110426684c096e701b403381b30139073e266849e839b073c12e81cc96e3136c26a81af16df05ac0aa458985c60c4c16e453f8b1214fa5b6c32d143115ce1fe823d0ae5192e54c864a96d70ff411e85f096d3024c0214b678422055a5b2c3c10b152d8e090810896c3004c07f4341895a138c1a04b5f8052045a574cae9091d115e22b80f496bb18d42464b5b85fa0b725acc02f01210b4e18b82d296af00a41484b5582de003c07f4b538036002c09580469697002c5a54b51843a015406b4b4f804e0a3a5a6c11f02112d2e09580fe9693004c0034b47886e10aa5a2c11f01ea283e5078108968710d42154b4184222ad259fc29700952cf606e80cc967711fc2114b398c0e0a1259bc15b01e92cd6270837306dd2cce0bb81548cdb19b42f74b318bea09c2253c4a70845293652680f48bab0c5424082d38baa0b4a596c12b16592cbe18182dc965b006c08a46778c3e19da595ca5105092ca621c842a8b1f12ec2c3425383ee14d2047c6310c5e163c2da808f04a602e2593c01304f52c960d784d8964700a408c428d87620ea41464b2189922ba42464b1f852a11c258ec1ad013d2c6e1c4828896330e240ea4b178016040a30bc31505a5167e2cf8616962b01c40474b13888210aa0e5c25f04c2072a588c2290352098a587c44b051d2c3628d845e96170d6426e4b0986e62462583c2eb05ce22d2582c1b509b12c0e001842a8c8b190421186130c0e191257dc44715f50ebe05483af07312c0618b82d295ff0e241434afd86a60a3a57dc12d02292be611d8a2b945615d257bc1f902952bd609e8a5d838a2972579c445051d2b4e15b8ad293c30b9c4f04af18012011a577c22d0ad5191618b864505092bb621882a504f527865678423062617ec4f04651852a1942575c2010a652ba6329863c95cf004413d4ae5887609ea562c6410846184c2fd8ac495c7111c09a81d7022d2b86264845c95bf10bc2154add80522b4256dc2a1051d2b6622282a5051d2b5e08e80f495ab178c0ea4ad3801a1eba568c44515a1075618a828883a707540e985f095a30a941484acf85ce27ca566c3ad0a652b2e132843108552b2609085ce958f04742e74ac584e6)) (q (ReplayFast.packedGroup 6 0x33f62178cfc871b113c1c64cc7888a331a634c42d18d12da600b8b68991f111464742af888a0aba1c2c44f070916b6069824d033502362d6808c9a2709a400349ef84ce27ba688c18f089a0452607cc0f097d343e0c482628a9315642a44d0d853a048c5f24d0b94c2014c01b4d09888e04dc64e4135888e04d2683c13f001604025e9c02317a512ae255814897ff15642514bdd899a11b258fc1710ab212720a4c60113a20a1458f8108826b0634533814902aa083c09a8bac97570a5c5a686070bf62ffa5a5cbdd02562d2c0b38baa9a0b05c45b34d0382860812680c35909b12eae5d5826299ff11cc26cc1b709b133f628e84f496f32de46374b4d8b92174c5a6495d8b1a2d324adc95b08fe25724b7c96f08fe25b22c5c58b1559163e2c7854e99f7120424189ba99f305d467bc20902ad33d62ac8c510a962e7412d8a7e99e713342384c8d8ab2323258fc11b163d33ae1288586991b13ec27b8c8d19d533c60bb8303093d12ae26384aa99b3156466c8c5099df156427d4ced82fe2dd245dc2e91175273e0b88bc493970f9424d49c99392120c24089ce9393272c23f89c88c570c8c194891d083d0e2e315838a923b0bfc1e282de92232474241891099d70ecc1bf4b4582b605fc5a24ce98812161259bcb3702a1273623c89cc99cf147466f84f707d60dfa672c2ab0a5211b253dca7b0a1d171e0de85c699c716ec33d4ce1831e2ee266fc51d09f1337628e850e99b7169403b4c8789f2321c27b4c3184c631241068150965b2f74596812b1696045c08081a9048e30c41314cd98a9209142c34cd7831a2ee24f2c47d13c9335627289a29937075c64d445785da057c22b4a3988f228e2666cccd11e925f623e897c8ca317ec30a865104dd334e1e78c6e99a312042114ccf879e0b7a5a6c11f1699333621a88f08b17163c1e7858a9997139c4cc4cc98462152a1c6c38d055a0a425e9c32d17e50b6650c82d905b929ee28a824b17a50b6616c8b9f14f62f5a663c2ab071a0a424f3c31713ce18b2662c20f02b125f623c897c998706545994cc18af2153a4eac9d50c7932fe1178156891b10f421c83cf16ce084416f816d09190b86587819506660b8265ec1b509b9320e0c78c82943f287c14249d593be275265dc3cf14312cae14c8b2a8b8f15442e34bff850a16244ea49c788f211ec4e34b4d81ea2ffc5a64cb98126019265bc4e112552ed60de80f6955f10940c68aaf02922ed45334b2b96562f4265ac29710d132ce0c68c8292b3045408c81f30299252e4ac8121129532c623c8914995f13944c6465f85320a1231ac29d0246197a22bc4230c8218f42fd863513ee115c1374cad89c223d25aeca61195a09ba510c41308360cda2fccb5d0bf11236510854c88af115c2464cad89121172655c3a906fd32a60b48156994f0b8c54a4ca5852a0c4c5cf4ad589022b525bcc30316f22cba2e3c0f9091f123c31a85c6994715141138566972b28646298b94979f00940eb8bcf022d32861208118993f15e42a44c9d8036045a64dc133022d3266033822f00d1325e23c8422992b078c08b409d835a0272649c24f0b0905e60bd817904c52de62008b7900d60d5419f4a47831e0452195c32b1432291c16e4c91840214da647c02705560e3c14841638b52058a646c3e107d20b7a167c2e7059d02ce1d9852e807302cc01c4c8b852e32261388a5115fd321608e8ad702122ffe0ad8bfe99030c4c6164c6b86560b7450c8027148d0abe00e82af05210e161cb802705210e0e1c284190705162e108854e86cb0b9c63583650b1531d61b1827098d711f41738a94977705cc5dd4c3d88f230f2313c3a50c4d2c8623c8b2096a30f745a84acf88fa2b3a0d2c1a518e929e60958a78964f09945934b5584822d52538c26514e1013e1d3804e98d311046424279869e09e2621c2fb18852eae0c58baa972731645c94bb997722c8a5b4c00916d10d362778c80834f0d340d34c5d888631aa5fec44318d1155e1ef85568293008462e4147829209840a34bb782e22ff20cccbb703312f0e0c78bc288d308042344c83804a320a62dc22f18b52f5e2298bd6896b102c25a4c2d888a30b2625c25118952d5e2298b5696ff080c5bf427d84ca09f25c2c36117092b9e21b8ae68a8f09142a34b8b87de2e2a571c02515c52f6614e8270824f045c08c8129024e2f62643c23107d615a2642c4cd08dd09e620d841d06a209ec13c843b0701320e22881e30231320611681fd0ace106429b4c7f87ca159a63ec1ed0bd131ee21282f504f60d4416e4c798806161263bca230ad531d602981628c4f02e41bb86270b650d0623f834098e7133422084be98e30ccc50c41a7834e132a637c30305bd31b62c28a1b0b0531ae217851d08d931a6217851d08dd0ff623d83fc98cf15ac2a64c65804a045a610cc21083d318e0d4817c8cd30f8c3344c61920e317e1b98900858b0a4c1624c5d831a0452578c09b15e2027262dc06317e131660d9809e98af0de41bd841e98ab0bec16f4b0f832a0562523ca4714f62c3a149c29106a20a4a629c2df069e2862628c5590a99313e2588c4d86a6136a625c40f0b0531260c8818704c5311e27a81fd09f52ff621c8bfc988b00244ed4c43971a100416f4c4188862b2a61fc20f180e153a61ec641153228e261dc445054a10c42384c3982fe) (ReplayFast.packedGroup 6 0x14d258bc20102962c5c0a24d938f061ecc3dc87930f3e1c541fd834304761ede0cf81ed0e051e7612d819d04c206d40d781b9036e2e4429a84670f261e0c3db841507360eec3cf86eb0e2a07b410c83490f221ee425785868f2308ec1fc85f0846f1e4411c82370f3936461a38a2f87ae1eba4a8c3d7074618c430e82f28bd317a40b0ca2f02c1253e4a68951052e253a5e3c05316b118de1d286ed0dd60f5c1a386368e0708642f846e1978e1b843814bc7806200b43aa483f8f9e041c41f476588922dc22abc1af178d13ae0e580fc89231c743db86f1009e1d92231c46304be09842758537083212442b544638aae118c50d84da9b1f24ac64ec373123d1f366308925023e048c5848c9d10a913ae275842a8aaf155c21547c18f820f541eb87cc8f831f041e987bc8aaf13ac23182610a6103562ab80d49a3f184430081d494070bd420f427596b6347c501835104e933be21a8cee97132e240574d8d89ce18f225ec44109792f8e1918be29b17310c62b8327171936261b98a5499d31454288824519d135060098d409b0f109427c4a8f946e31741ac8c56872b147428a8391072a107a158cc9706362a3a157c43105220a3c1588431055d0b3624182cc9b0b120c18b82cc80fb0d5403e4b2988a22ca2089c4510252076408942d388fa0b4a6c1c29715fd36060b78b668c07180c1444a2d883a28b216bc48105ad2cee2718b3a9aff068c10c8254947f088451f4bdf88020d3c20f4bb382ce301c13143a98356098412d8bb2855f101c5ef42a7886200341578ad3054e30b41d483e9080e0ac420f4d2d84ce34b266ec44319b909d662b827507920b7a10fc449043d35f618b82848b1708442c583cf198133c65998cf117422cba04ec0d3019a08945f8407d80fa02725afc45316bd2fd60b88a8102ae2fd40aa4d7b9a1e2ab25f7cbef1a1e055255cc29b157229825a2cb67168a2ab25e8cb83058929465328a5117a135e61768a9486bf011c020835f057535de0ab8155041a08246b84d7584222c3a4eac47d05ce2752169c2e705a535ce1718cce9a17181c2fd82850b1316241374bf9879e2fe22cac1230b2a27dc685447788ee16da6b8c18504c535be0848071006d30560d68c1487bf089c1f98b81000d087e2bc84be81ab0f7c10f80d4959b093c2c14a01886235045008c3b000208045668ad087570eac20f4d6d844e098a6b5c26908060f42028c051109135a6002840d080e02aa6b3c4e111093596213842908e211b40d58d638402098a6b0c223144f083c13147af874618de136863688cf119c51342b385661eba248c4910855118e231849109b929a62da8a689abf0d5c20f4c5986b63162190c3f7064135760f680b8816f16ec05b4b59869607b45ac4d5b844209041314b6589ce2d92166c4e7059912f626684bc946b2e3421b8c55146a29ca07dc16717ee03ea6acc3cf04221532679cabd04c60834600428b85160d4416145eb89ca178c57f43a1888210b4679423d874208f42f54a6f876e29ba4b5c0e30151252e4a5811d024625aa438c879052e21ea437c11f10de0a5c4384853823e214a65ac867196a21926abcbe110f221ec14b887e97c32f846aac29b053a26025d8c7cb07ae1efa2dfc2e709c22a5218fc34305920c7a2abc5bf0aad2eb60c78bb1089a05640aa811503ba2f3c5d64cbf803e038c05541f5803e07d201ec1e3072e00f2302cbdd184a2dd2099c209197d00f6227826716ae00a45af8007007a04cc162846b0a2904ce1db8514825f04bc099826285630d3c158827a859b0f044f8427389c218b42ff86050c02277c311863f04e60b3459a46c58d8a10aa5f1c2f505b928ce17d843700022e34519827a947b0bec21b8a3d04ee000415282a30542310c1958c55083e0f9424d84a3036a2f8a62cc05d18b1354e1c489e883eb038c54680ab03ea030a6a8c265087630626a7c21915752d8621f8b6093b700344ed4a59801629625ffc43517fd353625c849e950305c4540463b88fa18ea6a5c47d139135261b88a529a8f002c6894d45801a344a372c7930dca00bc3884d43886e128a539c2fb14e52b2e2238aca9a830a943d746e180661b824edc26913b52f6e0138bda9a0f10cc6834d3f8362052a69ec3e9070134ee21884729a7309f429a424d9a6a046412682629a6f0a5c52a4d35822e06ac08c4d3385760b0c0068a3c94b310cc52c4d31845a159a572c37f15ca0e02190c28306412a0621c80fe80b7016c54040dd87e6037209cc167027203fa697c3670c7d28fe0f88a3e98cb078c6324d2d888a10aa508c11d1421343e0c98d0e979311345e484be9843308419f4b5380262d4a45cc97b12e60bb445c4cbf997e032a584cb09121934ae26284c3088213725b9c21516e50446010811086c30d8426d4b7383d6179a55ec167030a055219ac247035e098a03dc44b066a2af2033c06706aa01ec5b94bdd885a2f72694c49f093608c453b4d2787c20ea4692c3ff083d348e1d6851f0a590b5617482d48a5b14b41dd80af015609240f24bdf946e09ec1d48bde9a43032c20280d09a3f0bf413d4d1d835216b25dac11d1769346e206833e8b17162c65d4d19889e284a646c4351919345e62983f1062114061fc85009697006c5a54d1587b6189a596c01b165933962228ce494f3098453c4ae9885e2ba264dc0191935))) (q (q (ReplayFast.packedGroup 6 0x3654024873d0e621cfc39c87210e760e8c0f5834707ae0fec3818951047208d402a87330e6a1c240fb8a40809302cc6cb8d950092037404d80f30e520234396409b8e8e026c3a140dd847a32d414e829912c5026e1a3826d047a023407987490e8a0fec4a8804d00a6027c36e408d87ae0d1c1d187230e5e1cac0f5823b07f636440e085f0809302cc6cb8d950092023439187290e5a1cbc39581eb068e0e8c1eb823b07f625442f8804d0436085404d87070e4a005c1ef408d8166365c6ca808d0e8e1d243a18745068e0fec4a88049009a015404d81d30e1502366ca81eb043203cc4a78107024a023406e875e824b03cc10c81eb1b2a1d6406ec23b0bd102361d18d95068e09b41eb895f011a1d3c3ae81f705062e443b0408d84762dac3c885f107f61d6c3a680a70e1901be33984250eca365c2ab84dd092a03f438a80b3092609dc26d844d089612cc25784a5090e313c0278d950aa21464037802b011a07ac0b280dd0e6e1c9c3aa87570ea61d4410c80f307ae0fec1a1823b1b2a03dc2f885d70736049412981070e9505960d181a10fa903766ca8d97016600ac04681eb01ba21043f68843101e023c10c85b501ed03766ca8d97016600ac04681eb02ca023c2da80dd102221143f7821901ed037604785bb07ae0e941a180dd0466205206ec08f0b6e17641d281eb01ba08cc3f980f30122049427481070a6207dc41e423387f610420b2c0490fe20594026805501361de40e9c01704660fcc5c0804681bb16ec04788470fe208ec6a7408f874a3572046c8290e82200c41687df104e20941d281ef034208ec1a183fb07ae17bc2f8861b0426087410b876f103e0374063804d105601c616482f080df121c03888290e82200c41687df104e20941d281ef034208ec1a183fb07ae15dc2f784110be218c42c8861b0b26085c30f86790aea138c04686fd170a0b04026806f05e20c7c165853e811b06840168b1480e3121c263808d046e01c40d181d280e31fc437c87f30faa1fbc3f683a5005a01c41a183fb07ae023a0e9c21901e608f40e9886b10d2219c22c864d0c0e2bfa0e9c1eb0dc200b40e983a50e0a1bec38086ff06ea08ec1a183fb0be108f643289610242253211bc487170a013411b81a302c908de0f587f10fe61fbc3f683a506860fec1eb85aa82cb07ac10c80f302ca177c2ee85b9046e211c1d280b4846f15bc11d8813101e20441d283d706860fec2c8408d83d61cdc39387570ea61d440d0823b043203cc04686df170a01342d48164811b0d0c0d081eb00e2014c0468d7e812307ac10c80f30121074e0f5802d0e0a1bec37c823b043203cc51441c381e621420aec85b10a6214207bc23b14bd02460e18d5c809f1c5433987650166365c6ca85e701ee09845c885350a62106420a84e9037206bc0da825f033a096c3ce8091009e0b8c1a3819f02ba121c2678587046e074c3d4878107f2014c4a841d3837e074a11bc6db0c6e0fe437b41bf80a606fa0e9c3d7068e1e341fc87ae837f0f5c1a38b5905e61c7c30d83f90bdd067e3c5871d0f4e2f1c378404f833a097c0da81b90f3a013c3c5871d0f7e1e9c37881ed16b212440268bf0809f06e40d781b504be067412d879d02ba124c26787a10f2a1c5c3c286ed0b0e07b410c834b005e1f0c0278791047a1d8c3e080c50ef5057621280fd09aa15a425284af0962112c29c815d033e1e3c3d187a9037e1b9a0cfc53903a605743ce819f0f1a1dfc371823b005e15d46718d5c83a7057438c871f0e221b6c0dfc34500e208ec19086770ae9067e10c80490f3a07b40cf87c90dee0a0c0178b591122057c433419f82ba14e40248a2b04761b943cb828310b102463ce871b0f321e943c487cb03da086404887bd092613542b484a5095e12c429c87cf02ba2be2048c6ef005e0d2c3d281ed0f12014c04840f78eca365405986730e2a179c3ce8d97084a131c26e84db189e121c2498495094a12bc259844b089a09dc07e8237083210541d680f70f7a1f3c38d87990f4a1f143c487cb068e08ec1fc819f03da0a0c10c8abb0f2219ec31087c10aea0c7429c82c707a103de6ca80b30f3a365c28c80f70f421e5438b87850f861efc0f6819f043208ec5348a5e81ef0d1c1eb81bf01ee1f443c5879b0f4e1f1c11d83fb0f6d03de1eb834702ba03dc14187870f921e5c3d18219033e07b43c840f784da270c4af89c512e2116c32785cb0b1a03da0aec3f707f21f2207bc3d704da0d1c4a8863101ea183407b821902ba0a7c0e98aa4837f0f5c13683470e261c64387871f0e221c741fd819f043208ec141862f0be2257c31481bf06ed08de6ca80b31b2e14d4297825303ce13a42b0841f0f260d1c1fa879d145e0fd411b87cf0f321e943c48219033e14042f8479d87460e9c38d450187ae1f043d683ff0a022ec23c9c3f5046e1ef43d087950f761e143d587c307460d140cf82190a0217c43df83ff0f811c563b280b3076e119c13084dd09b6124c2258d328ce71d946cb8425036e137426d8495089a2c5a2f3c7651b2e365438a879f03da1e743d884931616300c26a819d04be06d43c984a5095e12c43c187b90f66086411d85e70ce60fbc2b483fb0a7215d23cec7651b2a1c5405987b5074a365c1eb879d09ba136c6278495095e12cc6c940b389da02ca6cbc1fd09de14c26cac3bb0406) (ReplayFast.packedGroup 6 0x92c2bd8a3f04a60794269813108e1037620083c30646107a061c31b13ad02e667e848b18b9015633082f505f22c9c5388a18804f0e14222802703c632542358054816f077c0ec8262813f00244f7409b85f610dc53983b104fd024623c847f128d023e5e98a3317c631546218b8d147a0cac1f08c20811b10e455a8b55166502161d982b280e706540aa8c59010901c60148453022901be0da8bfc80ab0e5c227851480a31114152843108da339429183b31401013e30184ac80930a941574033850a294c3008d2e8063057c53a402f82462492016c0490852109c002807301ee0494113802d040206dc58b8263047e3282016c049005e0edc1dd83ad000a00b40dc8cbf15e100b601783bb076e012403980f7005a00140018047013500be0928227009209a413280710006109c03980f70206001413382bb0122041c02a841300de159c274808d008a01a40478b87157e0144016802f0066094a017c0050852045c018869f0cfe1a84343868d03d200bc68a403380aa104c092822700de159c290804900e60994083808d04ce0aec001800501ee15a40488045170e09a40388069157e014401683a3011e121c21381030852141c2868335047e0454027819d00621a7c352869d0cfe06fc0cf403184ca099c06e803110de2232018c031006619f2047c0050006011420982270ace0994083808f0a42030c0018069000a0114213810304ca099c55f8051005a02dc070826d196a00c4341408f800600140228265020e109c0818267085236541298117005a02dc07080dc805b000c0028045084e040c35d86ad0d461a040e1802d0d11023602a8413024a089c03785690122012413382650576001400181b906c202346ca835f15e2330c04f408d83720d8402a8413024a089c0378567009210a4290857f009e08fc1208517080e1312037c05507ea012413281070122099c15d812504d201c4001842700e603dc0818005085214e40598545011a156460184dd09aa301408a8baf033a09840dc84a5080e14d402284fd017201bc04786c680df0014001804508520454213815300de1ab436286a30d6e1a0436686c9043207ac1a4839d0f2101be1d1806f01e60d1c1a5868282a70f5c1e986d280df099413386a900de1ad2079c5710b2219e205cc6bb0d7e1af4361869b07460d1c1eb8572811b04942a2805501660fd40248265020e024413382bb04d201c4001842700e603dc08180050a5e2dfc29b84fd06be09840fb84db094a023435d86bf0d7a1b0c35c83a3068e0f5c05c408d800a10a408b8265011a023c3e683a30d4a1f0435486a1068e02e611c857680ab107c02a855b0abe14dc13084dc80ab012407b826904ca01c4001841f07e601b4083807307ca024413382bb01e602e435186a50d3a02dc3468055115103ce001806d0d761afc35e86ab0d1e1b041d1834704da015446783bf16a102e60248265020e107c1f28267057609a403880f701e61ab405c86b312660f0449c40f3809203dc134826500e2000c20f83f300da041c0398427020603cc0a986d10d2a01544524153883e0124001842700e603dc08180f304ca31842b08c0302a9049607b8156820f13b41f5837c80e30fbc038409181ee01cc0248005084e10a410081b708d22c5c29a804f09b6065c048811881ef06d424a84dc81c302dc05c80f30d7e09b435e40b98d6209b435740b78d4e09b435240b38af615f429a826109b5026e13282671aad02460fb80730092109c0db84dd009e12540ef8b16811f099413386b100de1a9a046c26508521b1c3e686a280a3001400180470d2a1b1c34586d10d4e1a14019805080e701240018427045a07f41a684ef1b2e14dc20c83ad15de125403980ff039101ce0db84db04c6078450b407189260c1a037c0f301b9013e26e856304c5012623184250eca365c05986730e2a013c2ab84dd09b6313c2438493092a129425784b30896113413b80fd00de01241d38033011a024403887e10fce1f943f1834707ae08cc2dd85f280e3365c059809b00660e9c0f78487016e08ec04787f70ffa0d1c1fd80730be218c410d82150c3a1da43f58abf018e013403887fe80e708ec1ea83dd0ffe1da406387eb018a2dcc3be85c100e60382047c3a7011e16e42dd82550436085405c87f50ece1fa41a28233018e0f4c3fc40b984da0f5c31381c1120102de3fd880104da24d4486811f12010246243808d1b2e02cc04d8033074e02dc079894f012202e4059883f03ee14c42b18263047e054a05cc2190476058463e40b780660e9c0f784870166365c05c8831107620dc1a3823b01ee02dc11940f787aa0f7441c8775018e2afc411804d042e058a05cc033074e07bc2438d97020e16cc2da85bb0c3603dc41a82f300aa02e207bc0f7043a085c05c82f3105e1dc441083450466031c1e98832820f00cc1d38a828173013455f87730eee1dc411d83d704da0d1c1fd82330c5e18c42f0860b0c3a17941778317030502366cb80b30066023405c880b10122014403834707f625440268055157e1daa05cc033074e07bc0598091102e207440c834707f602e42dc85b51afe18bc11a83d507ba203440d80c70ed902460798c5f012102361d3808c813700cc1d381a3034202363ed87d70fb21f4c3ee808f068e0f5c2dd82328093365402481a303421c82024c0b31b2e)) (q (ReplayFast.packedGroup 6 0x2c6226ac18b025d0146014805115ba2b641a9840719c20cf2263c2af097f133424e44b586320b32259c66b0c7a081c4fb8b3688cb00a4133818f148e12fc232842a896311f44f044af862a0b32255c2650876286a251cc5709e90126011804885070f04141449586c60a1a141c4230bf6189455589f105062cd2247c15f091e03d215ec42d1a5909c61b38270842b2ef4002842d1a5a15e426684bd18e606540c98189145a359410a82bc892715b41fb432188fa0dcc2df42cf85ce11f41908371059e293c2a881bd15d1124632b84aa87170e2c2d74051987628c40288aea89170c5432c448984ca2d1a234c3c113e909b624186430c460f041c485eb06de09b40f5428f88d20a3a239c2e90ca111ae616846986260b32230c31308c1119e625808888c700241fc4461804619d457941c1823a27fa098c1c10261116e1b8804c807302bc08d803888b31144632441387122992208c26514c5041e1c48106881f2aac60f8b0c841f331c107430985320c22204cbd9152e2d8a202c43d18190fee2178d2c87f3099c55043f783aa0c5454843f584d2298a08ac115164a2ff21f9c1e31a110b4e14b82d287c7055c0648a1887570ffc1d543df941a042a1edc29b14162d8a1ecc549081633621d3c3a715d90f5e2d0807687a7128c1e984a0847f0c9411f43d586a62e321e9c42d17410efe21b81c918aa0efc24f4327886e34a2125c32704950f0e24f849b077f08c463f43bb989a2e3426b4381882610541c043ad9b0e0eb427a43b5803e27aa1d9cb8b0ad208b432443ad845a15a210bcc07042d02165688227000202121d3c00115a10aee1ab82ba874b004468943a3801e344a150c41b083a0e041508a3704ee00041a78ada844f11141528431044d0e7e5f183ad083e0ffc5ca439d98c6056213ac43b002209d21cdc44515bd0e5617c8a0281bb0b7406e82de872718ac16e438d947a2f8c6938c5487170b8c0f5437d82e219221bbcd1f0c2d0dd664b831b16710d2655681331ae10a46222829306920a421b0c5f904dd0bfe17f82f7083d00be017885486970bfc1a5434d824211721a5cb4f0b7a0e4c6af43498556107a10ac2151a1e0d0e292814318d10856639857f0b02309410a826304020e8219ac2971a150cae17d809b18aa09fc51d8d8b07010c860d185c719f909ee51b8d3d04f50c7e0d88d62863b0e2431641c38386272423d89cc8323061c0c88b111ab6055a184c37319110bce5b7826285e3109c0058a9e859f11f44ec82e70cc90b2e14c8aaa859317242e98c848583002468942af848235b214fc01f011102d61d380b484e705cc0ab425b8462126463141cf885a073a12ac303182d094e14e8be484a3314c16f82ff083d092e198841e847f0cbc20f423d83fe30ca11dc4e109ce26fa11ccc9b04c508de189817f187908d62e5895c846711cc680846c844f33fc23640b985ce27641378371052a02e2110c51d19ba14541258c78834b12240d2421d83c62ac210dc37304e5085e1348c6c842b10a4302421387ca31da107c42f19cd07f6221839483ef12044f64033852e00ca0f7c16d176503ee13080fa83d7120c5b241e99aaa21c20efc47d059d07661348a1a83a710e45fa41c9886e27f20e1c2c71a9507060c28bc8837f11045ee4139801604e20dcc00b1659068e2178cde83430f8c5ef419f87ca328a0cbc40f19d5060e00e838c82cb147421784f5045a337a0b1c515081214420b0c18516dd01c660e807082bb00746a34049888a01220a9c27b08862a3c62e851d082e136469d414b835a2ddc0cd4131829a051c0f98b22824b101c20484c4820f0dcc69b40f7876a02ba079c1f3015d03861fb839f05060d141c585ec81af093c120854a81ab1534201854a818b252c0ae40b18832107418440ad836a136a026c55919de10d427a81fd009a08a40b58263041e152c0ac824f1621013621a855909ea33bc0fe848709d214e45ff849d06b202b4134826704ca03dc05880e1096a103c12880f30a9a19a4184841f009a0e6c1db851f018a29fc26782630426041c06a86cb0dae1b5436c83db07ee0d1406b41078d2a1a6434b86910d260f642aa83f7068a19b2079c0b117fe02b40708251081e10d42ac849d09ea0d6413380f7000a09940018cef03fa088413184d3099e06dc0dc80b319d601142838b8881c315642a580c90a9102c621a855909ea2ffc24e8359015a099c07b8005085233bc1ac8559016202ac1dd80e10a9603cc51f40e183fa092c283846704a60384266858681ef0eb407b85490a0a29f207bc3e31a4902ce1db82ba815b10d42ac849d09ea02b42308a22815b2ffc059854907c633bc2ac8435093a0d6427a81fd01ee041c29a841f0a16142420280ac820f10d42ac84f501ee2ffc0598cef0a96041c000851f075a2ffc21a8559093a0d645b8844d0a59041e1d68221093a07f40e380ff026206dc2268a3f04c6052c1218c2281ef02cc67785590a96088421a84f503fa0492059cbff086a156424e835909ea33bc05983e30806107c294851f01ee10aa059cbff086a156424e835903fa3144110824504c6134c26780b3020e3362059c415016504c61ac8b70824b284c0e341078a0610aa07bc4350ab212742a384af19e9038621a8559082e0384201854b147e05ac24e80f3899e134c5b840e183fa10d420a854918a2) (ReplayFast.packedGroup 6 0x1ce4ed807282430a6c0908d6f0509012e14d804a879b2c741da428b85fe0b7204dc001171a026c1458a72872f0c6c0c083da834f113c1c2839703c62f420d2c123053a29845f4803708ba06942ed81a6826b082459e405188621114133813518320fec02843c7924600761e683c700390cae1b6836713c900fe1748ac4803b00fc00e891f05d207ac11cc1a3125d00fe1e68267154600fa00ec01d04ce1974453403f847200fc4854239847233844854239803a099c32e832b121608e448f432b93a60ecc299423988a60074258832b02c233e45dc818b04710cae1d6832b118d0f3600683f8878f099c55143bf989205621dcc2e903d50ece1088aad16ce035463181330aba01ea01fc38508b2078c01f8bda83bb098c0c581dc875b120423e89ae87572c1c45d412f816e04bc5af439b92f612044bf436996ea2b3425e432788f235e2149c02908a60a4c5eb42a986460aa45cf42c597722fcc0bf831306810a4e149832705890d960808d3f02050cf60b88154867711f424189b486330c64494432b85d218f44ef89f3194a09ba193c41506790c76273846884db1394136422188860882168c26b1b1d0b3e2238464857b10941d642a785f60c9a148c2fb077d09c621b832a844f0fbc1d940fb84be03ea033c00100cd085621a8b1e83ab0bc45a540f185f6350a00ac0f1002900ee13389dd072e0e1465f803b077207d20d1c01511fd065e29084f881cf02f415d40cd8bee09c431f4015968a005204fc4210429005600a892480ff120423e889c80f7065c2a5405f862a093a00ac07b04222c3c03080150426017c491843104ca19c41098aad02fe08445878533125214a442a405f84ca2d9c0ad8aad02fe13a41cd89210a9a283c44184d9044d00565b3815b155a05fc00a8a0f10a9005600a807b04220184491805f161e24a44958481062a1384127405f80c201ec00a892316ce056c556817f04222c3c02f8989013e0c54240842f09ae263422181a3092206f4524405f80c201ec00a892300be01fc04fcaad04222a1c07383c7195501fe1088b0f155a0134494817f09020c54073838703aa0fdc5448a9b0bfe181c2b684a713be151427f89d91365017e5b3815b00f608445878371009a24a4240892709ae0b3c496401596ce056c556817f00f6084404f82a704ce008c003801500be033406880cb078e01fc1488af305520eaa153ca0f10f5027e03d8211155a027c49040e781c632fc09980bb1891027e616809f00fe04cc61740cd879a039c066424f8c7e27c430083690511086e1f4837e842b2b141b3836d13c5084e1328a0682a7225c23c889480df05040374149885e0adc006815281af2364231884c80f701ec5a2892480f7154403d80d704222ab45b3817f042a23540ad83170426249c23e8149141e15544c68557110d084e2bc8545042508565b38aad02fe0844493821502b6310410983fb059e260210ac47d1242099c5c785330b9e085408e82a710a9085648f847d06c9084e2bc8cc90a69052623e831705ce2b3c1b589e881af01ec2a8810501ae086c46a83bd124e11f4502836b13cd035e03d810504222ab45b38503043606a40b9819b049e248413384450736084c2a5407b8aa2018406b807b042a0a04266842d04222ab45b38b4119f205fc0c9815b063e0a5418e82bd097a052447b88f50712362450788e9056e213a0a4c4cd085a0c5c50f814901be184406983bd0a862a4c168407b80c2154406b84cd085a08445568b6719f2064c18f892100f60aa4155841f078e157c0688c5b09350c760268559144a126a15ec35106720f342068bc081af035c15e88eb15f60c744798481085a04142218c4111d22ab45a0821b02fe228c1de84910c220b5218ec8f30902135c47b40d78ab60a0419d80d6843708445568d1d16cd035e18b842d020a086c6208671063a26245568b67168206a4464819b05d2035c24c86ce863b10b4221831709020604248861105ae08441de83690926153a10dc4ed1372035418e8389136e181c10d82c91312220c2abc2650cb513b608280d50902135c4de8211155a2d9c27081a90ac213b206ac55904222ab406a854b0aae161a2b0c3bd0b59156e2168d2d12410f9e1f380d28aaf156406b4555863a13942f1455180c2248a2a2c4430a891536507887c8a9324a450d892c8a8f113c21545458a3a337455385108a7f343c66282628a6b15e4660854b07ca15aa299c4e509c226f210ac443085a2c4c5818214829310b418b860102920a546be414988820a041d081bf099a08042998149145a33b2298c443186914be21b82768a5b0c6c0c084908a531204563450d852a00da18fc3a1063e06fa25dc01700e50d36326834c80c3096c66783cf04d2018408284bb04b501864ee8061148912ee1e78cbb04222ab461f8ca90a9e12ec0cd4063999e2fe40318b668a1704745264073803e01ca042c08501b9096e6678aad16ce096c6ac4073866601cc60b450382b2055c0d4819b04ae0e7206ec50301b9094e09082528a130a64685439f888a2f4a06ec39501b90cd6268833e844f221c5318884811f0cd42e44085888a107420c8c6b011e089c1cf80848a0f11e43234505801a28d222bc47908ad140e19485018792286227ac019058113be0ca815489db0c5455b44d98712139456a44ad830212b226bc4e50bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x1394443402f924609d41e780a7197500460088027005e019c18b823b19f6093a008c265002210dc60c8533004e00bc18b80df16ce2ab45df816119f2056c0c5807504c62ae406140df8902093a061cae3135101d6441848100e900460138011005d00c618b824e80230c5c5b38bbf02b60eb42aa8075157209940088265018610c433889b30062232a061c9a70062231203acd67049d00be0138281005e01d4097892280eb037c491403d85660e52017c067004e21541548281047600bc4ce89b5135e00f4061847f0636231c1c383890c82022c4d985a508ca01d2017c2a90476009c42a812312460a0401e89290476141c2e58acb118a057c017412385020a6c09182c506ea00f44dd89b7119211ec2a9863d0b2a123a154cbbf004e0aa4167829b04ca0a444d0899d133e266c27082b108620e2460c89a2859f0a44162c9a1133a267c270837485530a4443e40c7886a09a41e78cbb018e30641ec42338532108c303859900730a1c1c3803884431474217838f05120a141c38295044229ec11942a38bc601e2148c25b19a6333c18083cf17760844633412f825e117213cc989046e267a126c989082626e211bc3170532199a10fc9a10596260a0d3c42d093e073c19a4125930e0b2c4d8402d831e11342bc821f17860d4c19c8401024a327c66e802d0a1d061643e80791305060e14c86090bfa162432f412f889a28d45c682910002133c26684b912b103764d5824d1359036e2268488818f09a4060c44d085501e618d865e80e3142464b402791fe009c4904067804a2eb2018c63b0b3e00c201ec26905fa2d6c50483a505be019c20080c7172e09e2013c8d5004e00f4168405181ea056c6bb4027804e114c0148bf306522ee40c282a901b5009e02882d1004e00f601e8ce1125100f625a8922804f009c1608029074a139c635845317722fcc149817f0626069c03c803d13520a8c4d7403d805231ac27383a505262ee40bf845317e60c4c03c892501ba249a013c071004e229c635892909ce249422b80c1124d009e01e88a708a600a45f98313177205fc1358c6b059e26a41628027135500f61358c6b0052114c44182c5007a221a038c4e718d601c40148453046e0c644c4898517722fcc162817f0316061418983230652263461e8183025e261c20f817505fe159425043198052351211bc4e718d600a42298237117e21e44c48bb917e6022c23f817f0626336c320423798d601c4229823718d600a42298bb917e605fc1898925124e30f449441a798d600a4229888110fe069c44142d180a224ba167cd0d01160f5a151c47b0545036e64781dd083e036c10483c501a1037614e812301b90a8e091829d0846191c31e85fb0b9618cc5ae429399e210d41e9423784ce10dc17d8a3d039213cc69441a7977208dc5f9414d88f611e445040118022292a098c44d0cc5037e17d8cce814f113c6298d1a80f70f3c6678d1701a101e64c38989187a2612028c92100a2018c03c807b19c223ca03dc8e900f623bc1fd88f5195a23b40148453090223b4211832108e623c45a088a280f70f1c42788ed11be114c133807b09d210ac66682e70c6a056c5b3407b909e0a7446f812311ea32b41b9851b155623dc2fd813119a223ca03ccce100c60f1c014802700f22ab45b382110316061457181dd069208c403d407980c60f1c2298aad16ce33840bf815b0526029c0eb8bcf16be037c08d807901ea23fa03cc5c50b4601e418c8922814f2ab40c2818b069205340538b5e81bb28e43258ae080a323fc67080dd078e0e7406e83c700a2114c331853316ce056c01789f70c7a248c240892881bb0a8c06e410f8cc611346a88aad0766043c4fc4027804e069a098c0290af2063c68882cf026107de5f0828482a717d45f4407f80fe054a0fac05f01e30dac1b681f6805f00bc07a40ad81e202b40e4408f811e29820d9c371009a0b4209accd7036606340cc80211566038c510808106aa0cdc20a8401080e04d404981f48937024c0048040871f09a45a142b989ce26ea09bc43b026d09de58d88870cbe263209bc37904ed045609b85310572045216cc2970532224a160c01b058102161328a0880a3021402840718052114c03881b715f90ab621a8c18818333e45dc82d902c2062c605862b04c60ab40604135826a034a151c2a3071e2d5a13cc01116b609e419f43cd879a2a2a24cc47f0a81124e14c82e90ba909366858b3a847b0d545c9421d88a2009410e80af047a0932248c3731af1052e637817706062ccc0a5806a88d30e2406142db85be28646298c09067d06ce0c68bcb02aa0b6c5d481d704c6038c0d98ba685b732cc16d446581be08720eecae3088e07721cec02508a2078c69a8265183210dc22c8c41029a2d9c10889f904ba0e72182c011060a2b9c0bb8b33182a01a2231c0bd072232fa22ecb8d18860a441ea833e84af095c12f819b17950ebe21d851f0945018e031825a85b72acc19883ae846708cc16d444f999e0f3c04e43b59ae609ba01cc02503c600e422c43af803e038c1d78a8c86b7178c32f41a186b606841da440d943a01da1bdc37906f6315c12585008293110c218800d056e16bc0a482330a4609ea1fcc51d19d1013e18d8181009d0fde18d84ac87a70f4c55a43db99162422179cd0f05e50f4e5978303166631bc0bb819f07a5) (ReplayFast.packedGroup 6 0x229c01f891e8397155c056c1e3087e10e421982bf12420e0c18580ad126622b44a082d906e60bb442040ad815a072a0f1c1e31242072c49184e11252120411941e392420a0c49180ad923e078c0568b0f051b0844497428392461384119801308fa09fe0e989268467004c13286450465078e4538855123e078c46a41cb9246229c49488550926247a07dcbd30336072c07d419f887205c40aa815704fa061c5e98b6d073e067c5ce427d82aa055c120819b035613aa13dc1ff01f909e625d82e084ef11fc56442758016074a139ca571241094600981d2849f13d442a424d95ee09840e58364837f10f4009864916a60d941008c868093111421f82a1002601241528d4115da09ec1c083e904fa0a3418681bf061d08f61f68bf104fd08de13f8a37056a0e52058c0b117fd03361998c1718e203341e6423393ba2352110c2fb0cc1086e27388cc816302c410d421f888a323c1c9862b0695087616e82f7079907de273892e83eb233424188c2829b053444f847f113907a616e8d2b06b2130a0f1c31705d22caa06fcd0f01bd03ae624826301d606120e4c16d19ed070e19d899d08f626920d9cba50343136c5cc841b1a622f9a0c8cc4901bd061614f823d14d9037e0ac80df02a9060e2b3849c82c3099c2a34071863601c203dc21100f5057e6b083be8263038c00f80a8825f02d423b84ca824b35840f783c90a9d048e68784c4823306440aa411796ea102c63940d3841a03940694115865e343c261410f9a1e2fbc0ac80df82ce083413140ad890602b206ec4e10921035613583aa819b10740d040c7882a0eba061c0170935030653c8010817304d400840b788fe12ca056c4e70505029e23d8d78804f31ac51e838d05f60a9c1d383bb004e097c53b4091810a017a047c20904e5006600c8d12810b0cbc266842d18d20e841db8a6f05fe272c12840718cbe022c206405f94320da420184bc805f2dd4639832f180e160a013c1c907aa02b2008c01111fd006e26e8c3680232354008801b175a009a016c5fd0c120a5c63a8286804f00b4008802719f2058401789d301aa14ca013c02700be0a0457d892301be24a202fc02d0022009c02f8cf902c200bc091808508fe24a202fc26900c6274c156823a805f114405b801b022e135408c402d80be00bc008808f004e00b42708421004e006c1b6836b06ce279c52a8bad19aa268414b8451022a266a016c4e10502260c6578071131600b40788988811f139c042c063125d017e01780270022006c1408085175a00e457d808f167e248c02f855513720fcc4d4408f9306037c4c4408580362eb4160891f114e249c49482ed08f20ac41b18a9480f3248c03ac483125d014667d827480730eb4028402f810a004646a8067004e0044017803900ea01e40478cfb05320c5c529836706b5023e18b82990366294a03cc317021e262203ac883009712040fa403980ce00bc0088027009600e403a8299011e029c03c8451071e036c119407993a6108c3038078811f02e411d82330546030203ac039004e260c4c4826900ea10d40638c19131e01c4234898c80eb262418d898b09c2108c303828916360e1c048898c8073009c03a8299007210d4053827504d2142460c85c9011e0b8c13785f70c0201e603c824c811f0a6414082dd05be0f2c19f835106a6127c0ad808f01ea046c60d80dd1351029e140804d014e352201cc299017209d40c1859b018626dc06082cb0bee180401c40c3863611fc5298373137d03064db8309137102e614c8281014e197c2ff89df076a087a03ac0270502260c4c4847f16f2096c4c7404b804e21f4134804b017201d41568d668173220c18d84230c0e2c6c1448887070e02460f18cf90439012e04880c7052100be0088027005e012c05c892708fa08dc2aa8c83131902e643c888105a60b9c23e855510fe2c04443860f13be194c4ec80b906e62212025c3ad062e04bc025810f135d012e18b82c7021e09e2017c067005e004401380c10186012c03880cd06360ae2066c2990cbe180406640db89ce2692066c421019901c6273898e8097030c038804b0636262414c84231662181c24a404b818601c402580db133e26a4223842f1551036e06182810846181c32f828903ee06141c4844704422632061c28110fa220444180c30316325c1ba831b08a2181c0f4822110fd0306031892280a3267423c899e805f0044013802f0476057c42a807101820a0421186470c0e172c0fb845915c6046c0284071838601c423f847b135d01c64c789b500e226ea060c0c10846181c13b40c1849e2c6c2ff89df024a271c23d8309137d00be0178879110a21f4440888306e613846678479194d00be14882cf0532260a008c027002200bc06d843b04ca030413282ad04ca10ec09889d319f6048a098cc1901a9036e0088131004e00bc0088d5101b504be441810f81e2037a06dc3ad021e04ba017c027002200bc06d8855124610ec14082fb18862e34189833f07aa127c0ad8acb1572249213ac99f08fe2692048c88908fe220a017c02f004e00440338090849f270423d89b281233544048418b89ce2222091c4230c0e057c0914091812204be097815f863624a2097c9d30846181c091cb1b1259024604889288187274c444888308d2221a017c011004e0a04098802e814f0c4c65d899080eb)) (q (ReplayFast.packedGroup 6 0x68c0878011026a25a2008c10f002225a2087c481023e004408788fe823f120409a896c8233068c48581178332004208ac873090221da087c01512d9041e4be839a820b25dc23e8972820725a407fc47d122903ee449838905b2041c52a845b113103c600781a2819f12fc5d181ce818f045c2c18c72805b112449680c7005a00f40678441124a0e2411a8609158603a62ab8854819f112c49040a7865e0f2c50c400d801a09c2016c91f014e031c00784491212031c06780a7089211044a282350059033e053844b089224fa053c44b1242031c0538389019e0a5c6c18a550bfe0dc44fb863301d227ec08f81bd08be14646c340e9807a031a067c4411249031e226890a814f112c2248441089a029c0078b09018e243c4898c8b1235031e0078964814f247c053844b089211040638943127a25244838d830c0e2d32063c44b089211041b980c712060f6c48240c788822494224892d023e112c20782971241029e2268965089a1104224844b12ce24644898107123502360aa84c3036a07a2044c2df17aa0b7203ec21d01c60c4c61c818480d72ccc1818c6f165e01ac0a5809300f9021e6588916804f2f8c0138c4318ae28f2039c52516f501c61348b8e809b110c1fc4049844a32e201ec8ff001f003c202800f009a00f4082807302e205540bf843d046609a40248c6b1a32274c0388855125e24a413b892480e331ac0b8815502ae09045db843d088a0e7c0878bf304ae066c5fb862b09a60aac2384049801e00f40b8815502fe10f41198bfb114e248448f8855009224b420986090b1a2d8c4928cf9011a043c68788d500e224a2024c00f009a00f4039843d02e208cc13484fd07ea0124078854880e705c45fd815702aa085464681af038a356a02ac189098d012621e817117f605540c3891d19f230c40e2852109f203f41bf8cab03e6105410b8512807b013401e8c6b04d2003c49388a701f624a448f847905da057442a8d19125a13940a983fb124900f602a8049007a249c453892110aa24b4176838914a1015613f804c8093013413f8048809f249c4538921124a24a41768297099211e41b04049807a0134007843d03b209a4531826b009a249c4908855124a24a45f08509014d00f6024891f124e01340078105007a19845fd808713a60b8c0ad892916420414007804d010e24a44908925125e24b40398389009e2352024c089123e0134007843d046605b400580490272098c5d481ef00aa198411e85130a3e03a41ca4089809a003c21e81d9018e2aa4082891f002602243308bfb18f6316c06740f192422154492839711a9031e0268269001e298c08280f1123d029e264834c811b038c099818507ce06440a7810e807b2fec0b38661002609a421e842b011a115457a8125007902365fd816d02ce198417c82f5002610f429f81c514ba080427c837918ae08fc280408797f605b433082f905ea004c0468af503de021a046cbfb0cc20bd465e808d02da0be4134843d085606fc0e28d3903de045462b82bc81132fec0b681670cc20be417a8c410026029c07882270092031c1318089072903ee0268013050209a4139403d85ea315c01e40878882048c19780fb047d01ce5fd816d02ce004c57a82630cc20be417a8073189203fc0ac8c590486021c198824b01f7315c15940ef887a03ea067c21119760f3c68d80ce814f198417a8013087a0dec05381c5032d03a61e580e9041a033a044c017049603bc624808881e3198417a8227018e2fec0b6816700aa004c21e81030586071451b81ef04c613c45d48512811b2fec0b6866105ea004c21e804903de045462b8236809b248c026808d01e10136078800f04a20134453891f077224ba078c0f112450436011828e81e30464078891f114e249c23e832b007d03c608c801304ca09cc078892d124e229c175801308fa003c21e8389027a354c1bb892511aa0434494413d88fa155c42a829b0bd503c6007843d02c2003c21e8265143624a449388a705d6248430b861501e2325a087c43d038a04f407e4103887a040c087836481ff296409f8d0715a60adc58280fe8233101400740fb801603ea058c48311f101360b880b10099043e2908c86821b2bd4277816d021d03fe2788474814f029c0b383a901fd03ee09c8049014f029c056c16d02bd029e08c8102809304ec52e400f820a029c0248c6b015a003c0b78c0d16ee055421280fa815b04140538049021a249c05680a7009231ac49588a7196e247c64e832712510436635819e815b029c1338281015901260248655014d012605381051246229c086892702e2012448f815705d207ac146404982e210e41e3801300920df41268b60821b029c65b892304ce0a0423e81e3015b004c13940a7814e2484056816f181a10cc0aa817f17f624ac492891f193a102412740ad811a303421f8433124632dc493892513aa247a053c10d087202b4493843f125632dc4538c9d123e029c246892e821b248449580ad04fe072c1418c9d10aa247c493829902e22edc6858d8914a605540ab85d3070e0c4c0bf8a19021a074454e4283839609a427088a7193a215448f83270612152213fc00b003108ce09c800b02aa055c5f68d5b0205072e4958221124e19841718bfb02b60ff411082f90cde356449740ad925602b400581cb124609fc270847d03c7) (ReplayFast.packedGroup 6 0x12142d8803511a6000446840358006022c01a80b5006d00ae028815b000601d403c80f50b9216742e28597001605dc03582c7003602e4243896f094a31ac0158053117a12144bc808b14d6015c30c8509006e0d1c1ee82ee805701ac00d805102b6000c05c8075003e002c0bb807901ea17244b78c6b0b3a259c284802b05c60bec0428059116900ae001805102b601d403c80f50b9201ac015801b0172002c2e2896f18d6259c284891d014e01fc67c808702b2083417980bf0c020b7416f831301922ae41448285070e0a54055831f013625d2043c01b0172007c035805102b601d4005817700f203d42e485c512de31ac48e80a700fe18040438085086e2e3417d8c55062612e41e18137052a0a144b34087832601440a7800b19f201ac053815b000601d403c80f50b8a165c0bb801f005605ac04c801b0172021c0a380898a1a0c7a043c00b0dd214ec29e86f50dee125c10b40858006021428488e5011622da042c8e3011622d203fc2ff018d01f61d8837e80f3000c03a806b003602e408e896f0236000c01580a7018a002c21684cd074218e404283b70515014e028815b000601d407a85c513a217240358c6b003e006c05c800b11fa239c284810b11f60744000cb8d05f6315451a8325078a000411f8b830a5e349c07b401f80d6014c0718003005601440058cf902ee05ac075818502fe007a03bc50b000501ae0358075002a01e203ac01b11fd01ae00d805f8172242a029c00b000600ac12a80cc80a3006c005800319f202e45b3815502ae083403a826100a223fc029842d099a110406784bf039e14ac237846d07de0b8c08d81f3052a0d5c0fe805f12220b242cc85fb006e09bc043405f8016073c171800302aa05fc5b38c6b00be0c4c035807f010e290a035c00304de2cac2fd82c912cd014e0aa819511fe12940bf80b90016000c0158147129601ac135807d00ee02b463582bf17c21e0c02982c911c2022c4594053800617ec284826f00a6230203bc00b090e000c4888a11059204242cc85fb0b9a27dc3198ad70432069403b407d84d6000c03e89110592166401b829d00ed01f60058003005602b46358099057e2f84375406b8006055403f82c90c0e01f403c8c6b00d62602043c155032a002c001802b010e02a40458089060a07d2044c98f0906260a03ec155032a05fc0058003005601f4521808701120c1404880a9816223b2048c003011635f4461408991d235f44c1408782aa06540058003015a01ac474808b117d01fe488806b12c901f6140800317c20a6c0358077935a120c4cd406b801610dc17d8d4d17190146130817f003602e40cd801f81c6007c00d80b90016000c015805112de256c48e806b043a04741258313065a042405f85d1015604c454c8387072207441ef8997133201f44ca407582ae08340aa817f16ce006c05c800b19f2000c6878c4904c623fc0ce81ab035e06b4028806b12de2844164811d0b4e01cc03a847f119a022c03b84a90de501d62d385990006002c24388c9011601dc01a86f3006e0d140f6812e80e723cc23f88f88037002c00d807302e235da039c01b0016003c67c817101be2d9c4b7401b803604a4039800b001e05c45b3891080e7006c09481f303fe01cc635800b0442003c5db81710152055c1f180c906260b7c171896500062cac4b340738016006c0f981ff026204a4130825903360cf202aca8b18262b0200dc25d04c2002c21c8bb702e20cf45b380fd038a07c40fd8ba512d602a400d8055139e07740d04055801e244200dc00b02e210e404683e3097209f2005c00b0036015405c807f02522ab410883cf197611642c740618622022202ac01b0016162c0058061003500e60538086803724bc23d8926801700e4033810301e2070a001c00300ea248c001800b003602e4046816f181a2f1417880728017002c00dc0551215002e00180b9157a02340058073178a063c0438159082e0cbc096801a801704ac17881d50016040406081f1031a0442046cabd139e05c421c815502ae2df404682af025203f40e281b2811b10e40b88b9b17cd021e08b844d178a063c0ac812d011a301c0f781130b0501ce001814c80ab021c23d892710aa003448f800f11fe01545d5800300e62154017892480ab01cc6358920805f00bc1a1805502b22f2c008402f805e01540a1809080ab064c21682f302ea01540ab40c7847e0b72056cc6b05262cbc1818177065e069a043c003125d0046639824500220bca039c929000611fc4974011885a031c266814300e6286a001c011017234146c08011004a000c043807a80ff2af403f408784d22d22008c003002202b4030c061010d02b62c58002811b303c0464061801e0182008c0031a0a334c12d400d801a1412001c0ad0006004400780d5001604ec54080ff001e25a206ac0030022003c43640ad802202b40e48d7a815b0044083800380222af4001807f81de3002001c067002204a405680d5157a01fc0b8843903a60cf40ab80fd16c2000c5be8a3f16522d7c44184811116226c07d888e81df082c51340d585e2075460680c0815b004406a8abd03322abc0c68a6702aa05c4056807f179a28fc5f540d58022003c08384ef02de05c406a887308fa21d206ac0ef001e084c52d830b020a0e0c58486d101aa22e2083c00f020e09d408a40118232))) (q (q (ReplayFast.packedGroup 6 0x277c50a848b0932081c0128029115622bc23588488053035c55a802710b2217442d82e708c2077a012c003023a01440bf8064804724a40258029004a137c0158613000e0f0416b80331242009401183c109be00d431184e909fa363c48f804100920dbc16682e501c1008e001800f11fe009426f846b0886006c4e8803113ee0a941478023190a2132019c4df0056184c1e082d7006500a6012800709ce0f04015861305ae00a4019c93b0076236a014c0250782000c273802b0c260b5c00d89d1008a27dc00788ff002a00a41c58033127a216408e8ad7008e04240ad81d102fe01340a8403388860a94208828f004623d2014c0250782000c273802b0c260b5c02289f7001e23fc014893111ae24dc235802310ae2ed41074029804a0f0400184e70056184c16b801b13a201144fb800f11fe010c01488d91156009c6428858805300941e084e70056184c16b83fb007623d2012c003001e08e2009c015125d002e00d89d1006227dc6428002800f000c00788ff002a07dc001800f00ba23fa001c02900be242c001800b0852114c2238923125224944908025062a001c0098033123d002e02f800b121500a6033890a80430bdc26883c318a5002e00580628007242c0108003123d008602d80b8800702e40318003084a002e12e802500d1000e05c800b04d600a402c808d004200e416d83c500c210741e580630252009422c81d715c60e64057800302b6013a010c0b9157a09a40108a5b031a0e8c02a40298172018c229802904ba01a60eb812680b3016403d406589c602da031ccf30412300202ec235006d016e0098269149500764ab8863003a255202cc0f11216341405c405786e61384020400180020372029c0010a5900fe000803e80930004598404780020702022c0011b1900ce00080328087000416a404180022a5201bc0010c8d00d600086428063000431e402b80021902002c0051509009e6228005884e303400280271215001601881a30056065401a80370176001201bc09308520024015803503b602ec024803719261442015c093158100160498027000a030c5b48037184e02bc020802b03c900de00280ed1ad2020a018c0370086000407889d304ce248401888d4808709a44914041800a02ec0794037808200dc072820d019500de078804101b2078401b80d28083002402980430082011c0228bcb04c5011e020804301e2099421382690012011c1318229045608b40368065039a025c02b8164808f014c002800903b602ec057838702aa00140fc8047052a056c0de80f111fe03e400082670b8a27dc300863d050e332a022c1db0176011202bc3e919560dfc1838cdd082a12fc2c240458092340a020c05302aa01040ad804301e2009c002826504ce09a42148009008a098c0a2822f0446032c69080d107a2106429b835f0142028c28a404584ca03c411d800504ce10a400481db0176012428a839106be046c00085c311fd0106021800504ca099c21480090082098c0ed80bb009214541c8805706bd0106021804100ba025c02d80f1004e00141328267084e0024114823102f6088c64384fb1a4602cc57283e101a10106013800504ca099c004805904c6051464c804101ce011202cc005085200240ed80bb0092145402b8040808703c40028265084e002412f8261012a010c02c817900de06c40228c29038e01f4608405980a60552021c09504be014c078800504ca109c1348429001201640d88141036e01a403283f1174612741838417083a0d3c1ab8c910982010c2c28511014a143a02cc00900a602540028045008202f40b4826504ce09a40dd806900ca0d741f882bb09a60c1a029c0f1000a0994133842704d20024029825f012a06a40d581af008201140348065017a0aec1f8835717fa060c183405380a6023c131405381e2009c002826504ce10a4004826103b602ec024819b0a22145425b839100a608ec02b8b7b06bd015e1308265084e07e461584f707d632aa029c429001201240ed8515072203c405d816302fe109c029803707ca0f8402b4053817605fc002800900b2014c0204059817605fc2138009012e107c06c80d1029e01b41f483ef00af311c0e6820500a7046c028c0010b9d0126002826504ce080410185270a4a0d7a01bc26908520f446b583ff0a2d00d60048c4902e601240ab402b800a091c1248080804f109c21481b90171007e63583c68037000431f400b981a02e2001c1fb04f5000603580010036018a000c05100d601d400f8079005600dc00080270006056c07a85c513a204242cb800b02ee01cc0c088c9132a094c10f89a8804f000c0ad80f50b8a2744084817f02b208342cb800b02ee33e463588eb1182094c04580891325000601b805102b601d4015807703a2002c00f806b004e31ac0008980804f00d423f803700d6002c4ca8027131100de0358079000601440ad807501ea1724284803508fe24a4001805102b601d403c80f50b9201ac2848037005617144e8810902fe0564106807703a2165c300800b02ee33e400f8001117e04840458089130900de01a847f00d600ac028815b00ea01dc0e8801f001623cc00088e8806b01e400f803500a601ca01ac00b00a205ac67c806b00f200ac0ad807501ea17144e8810902fe0564106826303ce01dc0e8859702ee007c16384870302) (ReplayFast.packedGroup 4 0x233418e88c6802f0ba404f803e8027004c00c801710fa084c4c14017803224b4007801b002e00741098953002a263a00ec00f10c6005444440178a7219642458313002e084c42a401790f2262400b802d032a119c262401b803221ec10989808033004c4968019004e21f443d8027001e218c00a826d10c10066009892d09ca248c00c8389003635d4272826d007e233200dcad5007e232200cc019001e005400e401993320ee4460401384f2001a006c8c5000a21fa004c03d0005001e0098923000e000c00788ff002a008c494892f124a139c022801b13ee27446428855001a09a4531892b0886000c00a892f09ce247c6c7805700920b8c00c829505be00241c283cb078a229c4908001124e10b4029802111aa118c20f400d801a0522011c003001e23fc0118929000600544e98031003627dc4e88c8513a600ac54c892d125e2154001802511aa06041fb834119022482012c02701c604cc1f382070cd60ef404e82de8047001c49240138046001c001800f11fe00544e98929004a004c1e0802b0c260b5c014891f124a235422282a5021900a60018929001e23fc00984af1241004e0098002804b000c00a892f000600544e9801b13a200c44fb802b0c260f0416b8043004a23744588027190a217a012c02b0c260f0402182d70062)) (q (ReplayFast.packedGroup 3 0x2407484e5001500360058854800b247c000c01b000e000c00788ff0006005400282790002062c06d8027002e086a000c003000a00dc11a8001002e003442a8003002e13bc5878223032a005401380110031000600284ef161e088c0ca8279003e000c0098015001e21f44cd80270022230c0be899d00de00044d04005803a248c001801f12422eac4928003002a01c400280211096221402b800105c6220416f84cd085a0f0a010c02f114e249c000892a800b001442a401d803e248400180150006005c00e8021000a228a010c0171b0a0014466401d803a3614427401f803e215200dc0090016000c00a81f68033) (ReplayFast.packedGroup 0 0x1123e000c0048015000a155c00384ab04760032002c92d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16840 : (runProg 6 (evenMask 217) (s16840,get4 s16840 0) p16840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h69 h74 h75 h85 h89 h105 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6189 u10 10) u25 25) u74 74) u89 89)
  have u80 := (R (R (R (R Z6190 u10 10) u25 25) u74 74) u89 89)
  have u64 := (R (R (R (R Z6191 u10 10) u25 25) u74 74) u89 89)
  have u128 := (R (R (R (R Z6192 u10 10) u25 25) u74 74) u89 89)
  have u77 := (R (R (R (R (R Z7191 u10 10) u13 13) u25 25) u74 74) u89 89)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16840 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5493,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1457 96),(R u112 Z2429 112),Z3644⟩,⟨⟨(R Z347 u69 69),(R (R Z6834 u25 25) u89 89),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1765,(R u49 Z2693 49),Z4012⟩,⟨⟨(R Z933 u81 81),(R (R Z7205 u10 10) u74 74),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1959,Z3018,Z4860⟩,⟨⟨Z1167,(R (R Z7688 u25 25) u89 89),Z1167,Z1167⟩,(R (R Z2185 u74 74) u105 105),Z3255,Z5314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5599,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1546 96),(R u49 Z2499 49),Z3688⟩,⟨⟨(R u75 Z544 75),Z6880,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1845,(R Z2784 u117 117),Z4268⟩,⟨⟨Z999,(R (R (R (R Z7239 u10 10) u25 25) u74 74) u89 89),Z999,Z999⟩,Z2002,Z3082,Z4952⟩,⟨⟨(R u32 Z1206 32),(R (R Z7709 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2249 48),Z3382,Z5343⟩⟩,⟨⟨⟨Z188,Z5754,Z188,Z188⟩,(R u96 Z1600 96),(R u113 Z2602 113),Z3769⟩,⟨⟨Z611,(R (R Z6983 u25 25) u89 89),Z611,Z611⟩,Z1868,(R Z2836 u117 117),Z4452⟩,⟨⟨Z1034,(R (R Z7267 u10 10) u74 74),Z1034,Z1034⟩,Z2029,Z3131,Z4981⟩,⟨⟨Z1325,(R (R Z7732 u25 25) u89 89),Z1325,Z1325⟩,(R u41 Z2312 41),Z3460,Z5385⟩⟩,⟨⟨⟨Z291,(R (R Z6763 u10 10) u74 74),Z291,Z291⟩,(R u96 Z1652 96),Z2659,Z3830⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7096 u25 25) u89 89),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R (R Z1923 u69 69) u117 117),(R u49 (R u41 Z2901 41) 49),Z4744⟩,⟨⟨(R Z1117 u21 21),Z7525,(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u112 Z2076 112),Z3201,Z5046⟩,⟨(R u75 Z1405 75),(R u112 Z2375 112),Z3543,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5514,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u77 Z1500 77) 85),(R u112 Z2433 112),Z3651⟩,⟨⟨(R Z352 u69 69),(R (R Z6838 u25 25) u89 89),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2750,Z4084⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7213 u10 10) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1972,Z3033,Z4907⟩,⟨⟨(R u85 Z1178 85),(R (R Z7693 u25 25) u89 89),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u41 Z2203 41),Z3322,Z5320⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5610,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1556 96),(R u113 Z2513 113),Z3710⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R (R Z6907 u10 10) u74 74),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,Z1850,Z2790,Z4312⟩,⟨⟨Z1017,(R (R (R (R Z7244 u10 10) u25 25) u74 74) u89 89),Z1017,Z1017⟩,Z2014,Z3092,Z4957⟩,⟨⟨(R u96 Z1229 96),(R (R Z7719 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2269 112),Z3394,Z5351⟩⟩,⟨⟨⟨Z192,(R (R Z6714 u10 10) u74 74),Z192,Z192⟩,(R u96 Z1604 96),(R u113 Z2612 113),Z3793⟩,⟨⟨(R u77 Z660 77),(R (R Z6988 u25 25) u89 89),(R u77 Z660 77),(R u77 Z660 77)⟩,Z1873,Z2841,Z4568⟩,⟨⟨Z1039,(R (R Z7290 u10 10) u74 74),Z1039,Z1039⟩,(R u48 Z2045 48),(R (R Z3152 u117 117) u121 121),Z4990⟩,⟨⟨(R Z1355 u89 89),Z7808,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2335,Z3495,Z5396⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6800,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u113 (R u65 Z1704 65) 113),Z2672,Z3868⟩,⟨⟨(R u77 Z766 77),(R (R Z7118 u25 25) u89 89),(R u77 Z766 77),(R u77 Z766 77)⟩,Z1931,Z2946,Z4788⟩,⟨⟨(R u85 Z1124 85),(R (R Z7580 u25 25) u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u41 (R u9 Z2096 9) 41),(R Z3208 u128 128),Z5095⟩,⟨(R u32 Z1414 32),(R u112 Z2385 112),Z3615,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5543,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u77 Z1512 77) 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3663⟩,⟨⟨(R Z379 u16 16),Z6851,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1815,Z2771,Z4152⟩,⟨⟨(R Z983 u81 81),(R (R Z7219 u10 10) u74 74),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1976,(R Z3047 u121 121),Z4938⟩,⟨⟨(R u85 Z1188 85),(R (R Z7697 u25 25) u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u75 Z2225 75),Z3337,Z5328⟩⟩,⟨⟨⟨Z160,Z5618,Z160,Z160⟩,(R u96 Z1560 96),(R u113 Z2551 113),Z3759⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R (R Z6915 u10 10) u74 74),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,Z1856,Z2819,Z4344⟩,⟨⟨Z1022,(R (R Z7248 u10 10) u74 74),Z1022,Z1022⟩,Z2018,(R Z3100 u128 128),Z4966⟩,⟨⟨(R u96 Z1238 96),(R (R Z7724 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2279 112),Z3432,Z5373⟩⟩,⟨⟨⟨Z262,(R (R Z6750 u10 10) u74 74),Z262,Z262⟩,(R u96 Z1608 96),(R u113 Z2616 113),Z3801⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z7000,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R (R Z1893 u5 5) u33 33),Z2878,Z4596⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7495,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2061 112),Z3158,Z5012⟩,⟨Z1360,(R Z2342 u105 105),Z3501,Z5407⟩⟩,⟨⟨⟨Z310,Z6809,Z310,Z310⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2677,Z3878⟩,⟨⟨Z883,(R (R Z7123 u25 25) u89 89),Z883,Z883⟩,Z1948,Z2988,Z4793⟩,⟨⟨(R u85 Z1128 85),Z7588,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2136,(R Z3232 u64 64),Z5118⟩,⟨(R u96 Z1440 96),(R u112 Z2389 112),Z3619,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5559,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u32 Z1530 32),(R u112 Z2477 112),Z3671⟩,⟨⟨(R Z400 u80 80),Z6860,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1822,Z2780,Z4184⟩,⟨⟨(R Z988 u81 81),(R (R Z7224 u10 10) u74 74),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1993,Z3052,Z4944⟩,⟨⟨Z1193,(R (R Z7704 u25 25) u89 89),Z1193,Z1193⟩,(R Z2236 u105 105),Z3357,Z5333⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5633,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u32 Z1579 32),(R u113 Z2555 113),Z3763⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z6963,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,Z1863,Z2823,Z4424⟩,⟨⟨Z1027,(R (R Z7256 u10 10) u74 74),Z1027,Z1027⟩,Z2025,Z3105,Z4970⟩,⟨⟨(R u96 Z1247 96),(R (R Z7728 u25 25) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2286 112),Z3437,Z5381⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6755 u10 10) u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1644 96),(R (R Z2649 u50 50) u51 51),Z3821⟩,⟨⟨(R u77 Z706 77),(R (R Z7044 u10 10) u74 74),(R u77 Z706 77),(R u77 Z706 77)⟩,Z1899,(R Z2890 u128 128),Z4688⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7516 u25 25) u89 89),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2070 112),Z3189,Z5028⟩,⟨Z1395,(R u48 Z2360 48),Z3512,Z5423⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6829 u25 25) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1760,(R u49 Z2682 49),Z3885⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7127 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1955,(R Z2996 u121 121),Z4803⟩,⟨⟨Z1137,Z7604,Z1137,Z1137⟩,Z2176,Z3248,Z5150⟩,⟨(R u96 Z1450 96),(R u48 Z2407 48),Z3635,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5511,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1458 96),(R u112 Z2430 112),Z3645⟩,⟨⟨(R Z348 u69 69),(R (R Z6835 u25 25) u89 89),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1770,(R u49 Z2698 49),Z4016⟩,⟨⟨(R Z934 u81 81),(R (R Z7206 u10 10) u74 74),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1960,Z3030,Z4861⟩,⟨⟨(R Z1172 u21 21),(R (R Z7689 u25 25) u89 89),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R (R Z2186 u74 74) u105 105),(R Z3260 u128 128),Z5317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5601,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1547 96),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3703⟩,⟨⟨(R u75 Z545 75),(R (R Z6890 u25 25) u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1846,(R Z2785 u117 117),Z4276⟩,⟨⟨Z1005,(R (R (R (R Z7240 u10 10) u25 25) u74 74) u89 89),Z1005,Z1005⟩,Z2004,Z3086,Z4953⟩,⟨⟨(R u32 Z1212 32),(R (R Z7710 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2253 48),Z3384,Z5344⟩⟩,⟨⟨⟨Z189,Z5760,Z189,Z189⟩,(R u96 Z1601 96),(R u113 Z2603 113),Z3771⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z6984 u25 25) u89 89),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1869,(R Z2837 u117 117),Z4468⟩,⟨⟨Z1035,(R (R Z7280 u10 10) u74 74),Z1035,Z1035⟩,(R u48 Z2032 48),Z3134,Z4982⟩,⟨⟨(R Z1333 u10 10),Z7735,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2329,Z3488,Z5389⟩⟩,⟨⟨⟨Z293,(R (R Z6795 u25 25) u89 89),Z293,Z293⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2665,Z3854⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z7097,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,Z1924,(R u49 Z2904 49),Z4784⟩,⟨⟨(R Z1119 u21 21),Z7533,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u41 (R u9 Z2087 9) 41),Z3202,Z5079⟩,⟨(R u75 Z1406 75),(R u112 Z2376 112),Z3564,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5520,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1501 85),(R u112 Z2435 112),Z3654⟩,⟨⟨Z354,Z6840,Z354,Z354⟩,Z1798,(R Z2755 u50 50),Z4096⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z7216 u10 10) u25 25) u74 74) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1973,Z3034,Z4908⟩,⟨⟨(R u85 Z1185 85),(R (R Z7694 u25 25) u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R Z2214 u11 11),Z3326,Z5321⟩⟩,⟨⟨⟨Z141,Z5612,Z141,Z141⟩,(R u96 Z1557 96),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z3716⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R (R Z6908 u10 10) u74 74),(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,Z1852,(R Z2810 u51 51),Z4320⟩,⟨⟨Z1018,(R (R (R (R Z7245 u10 10) u25 25) u74 74) u89 89),Z1018,Z1018⟩,Z2015,Z3093,Z4958⟩,⟨⟨(R u96 Z1232 96),(R (R Z7721 u25 25) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2273 112),Z3395,Z5354⟩⟩,⟨⟨⟨Z193,(R (R Z6720 u25 25) u89 89),Z193,Z193⟩,(R u96 Z1605 96),(R u113 Z2613 113),Z3795⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z6990 u25 25) u89 89),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,Z1874,(R Z2864 u64 64),Z4584⟩,⟨⟨Z1040,(R (R Z7490 u25 25) u89 89),Z1040,Z1040⟩,(R u48 Z2048 48),(R (R Z3153 u117 117) u121 121),Z4992⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7811,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u77 Z2336 77),Z3496,Z5397⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6804,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1712,Z2674,Z3869⟩,⟨⟨(R u75 Z767 75),(R (R Z7119 u25 25) u89 89),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1934,Z2983,Z4789⟩,⟨⟨(R u85 Z1125 85),(R (R Z7582 u25 25) u89 89),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u41 (R u9 Z2099 9) 41),(R Z3210 u128 128),Z5102⟩,⟨(R u32 Z1424 32),(R u112 Z2386 112),Z3616,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5544,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1519,(R u112 Z2472 112),Z3665⟩,⟨⟨Z380,Z6857,Z380,Z380⟩,Z1817,Z2774,Z4160⟩,⟨⟨(R Z984 u81 81),(R (R Z7221 u10 10) u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1977,(R Z3048 u121 121),Z4939⟩,⟨⟨(R u85 Z1189 85),(R (R Z7699 u25 25) u89 89),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u75 Z2233 75),Z3339,Z5330⟩⟩,⟨⟨⟨Z161,Z5620,Z161,Z161⟩,(R u96 Z1561 96),(R u113 Z2552 113),Z3760⟩,⟨⟨Z565,(R (R Z6960 u25 25) u89 89),Z565,Z565⟩,Z1858,Z2820,Z4352⟩,⟨⟨Z1023,(R (R Z7249 u10 10) u74 74),Z1023,Z1023⟩,Z2019,(R Z3101 u128 128),Z4967⟩,⟨⟨(R u96 Z1241 96),(R (R Z7725 u25 25) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2280 112),Z3433,Z5374⟩⟩,⟨⟨⟨Z263,(R (R Z6751 u10 10) u74 74),Z263,Z263⟩,(R u32 Z1636 32),(R u113 Z2617 113),Z3810⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z7033,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R (R Z1894 u5 5) u33 33),Z2879,Z4604⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7512 u25 25) u89 89),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u112 Z2064 112),Z3163,Z5013⟩,⟨Z1369,(R u48 Z2349 48),Z3505,Z5418⟩⟩,⟨⟨⟨Z320,Z6810,Z320,Z320⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2678,Z3880⟩,⟨⟨Z894,(R (R Z7124 u25 25) u89 89),Z894,Z894⟩,Z1950,Z2989,Z4795⟩,⟨⟨(R u85 Z1129 85),Z7589,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u41 Z2144 41),(R Z3234 u64 64),Z5119⟩,⟨(R u96 Z1444 96),(R u112 Z2390 112),Z3620,Z5472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5567,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1531 32),(R u112 Z2478 112),Z3672⟩,⟨⟨(R Z403 u80 80),Z6861,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1828,(R Z2781 u117 117),Z4204⟩,⟨⟨Z989,(R (R Z7225 u10 10) u74 74),Z989,Z989⟩,Z1996,Z3054,Z4945⟩,⟨⟨Z1199,(R (R Z7706 u25 25) u89 89),Z1199,Z1199⟩,Z2242,Z3359,Z5334⟩⟩,⟨⟨⟨Z182,Z5637,Z182,Z182⟩,(R u32 Z1581 32),(R u113 Z2556 113),Z3764⟩,⟨⟨(R u75 Z599 75),Z6966,(R u75 Z599 75),(R u75 Z599 75)⟩,Z1865,Z2833,Z4432⟩,⟨⟨Z1029,(R (R Z7259 u10 10) u74 74),Z1029,Z1029⟩,Z2026,Z3114,Z4971⟩,⟨⟨Z1250,(R (R Z7729 u25 25) u89 89),Z1250,Z1250⟩,(R u112 Z2287 112),Z3439,Z5382⟩⟩,⟨⟨⟨Z287,(R (R Z6758 u10 10) u74 74),Z287,Z287⟩,(R u96 Z1645 96),(R (R Z2650 u50 50) u51 51),Z3823⟩,⟨⟨(R u77 Z707 77),(R (R Z7047 u10 10) u74 74),(R u77 Z707 77),(R u77 Z707 77)⟩,(R Z1919 u69 69),(R Z2891 u128 128),Z4735⟩,⟨⟨Z1095,(R (R Z7518 u25 25) u89 89),Z1095,Z1095⟩,(R u112 Z2071 112),Z3190,Z5030⟩,⟨(R u75 Z1396 75),(R u48 Z2361 48),Z3528,Z5424⟩⟩,⟨⟨⟨Z333,(R (R Z6830 u25 25) u89 89),Z333,Z333⟩,Z1761,(R u49 Z2686 49),Z3886⟩,⟨⟨(R Z930 u81 81),Z7136,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1956,(R Z2997 u121 121),Z4816⟩,⟨⟨Z1141,Z7607,Z1141,Z1141⟩,Z2179,Z3249,Z5199⟩,⟨(R u96 Z1451 96),(R u48 Z2409 48),Z3639,Z5480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5512,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1463,(R u112 Z2431 112),Z3647⟩,⟨⟨(R Z349 u69 69),(R (R Z6836 u25 25) u89 89),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z2705 u21 21),Z4024⟩,⟨⟨Z936,(R (R Z7209 u10 10) u74 74),Z936,Z936⟩,Z1969,Z3031,Z4867⟩,⟨⟨(R u85 Z1175 85),(R (R Z7691 u25 25) u89 89),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z2187 u74 74) u105 105),(R Z3261 u128 128),Z5318⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5608,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u96 Z1548 96),(R u113 Z2506 113),Z3704⟩,⟨⟨(R u75 Z548 75),(R (R Z6903 u10 10) u74 74),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1847,Z2787,Z4280⟩,⟨⟨Z1010,(R (R (R (R Z7242 u10 10) u25 25) u74 74) u89 89),Z1010,Z1010⟩,Z2006,Z3087,Z4955⟩,⟨⟨(R u32 Z1215 32),(R (R Z7711 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2255 48),Z3385,Z5345⟩⟩,⟨⟨⟨Z190,Z5767,Z190,Z190⟩,(R u96 Z1602 96),(R u113 Z2604 113),Z3773⟩,⟨⟨(R u77 Z648 77),(R (R Z6986 u25 25) u89 89),(R u77 Z648 77),(R u77 Z648 77)⟩,Z1870,(R Z2839 u117 117),Z4556⟩,⟨⟨Z1037,(R (R Z7281 u10 10) u74 74),Z1037,Z1037⟩,(R u48 Z2035 48),Z3141,Z4983⟩,⟨⟨Z1348,Z7739,Z1348,Z1348⟩,(R u77 Z2330 77),Z3489,Z5390⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6796,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u113 (R u65 Z1695 65) 113),Z2667,Z3861⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z7098,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,Z1929,(R u49 (R u41 Z2907 41) 49),Z4785⟩,⟨⟨Z1121,(R (R Z7578 u25 25) u89 89),Z1121,Z1121⟩,(R u41 (R u9 Z2090 9) 41),Z3204,Z5082⟩,⟨(R Z1408 u89 89),(R u112 Z2377 112),Z3613,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5535,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u77 Z1506 77) 85),(R u112 Z2436 112),Z3656⟩,⟨⟨(R Z377 u16 16),Z6842,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1812,(R Z2757 u50 50),Z4128⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7217 u10 10) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1974,Z3035,Z4929⟩,⟨⟨(R u85 Z1186 85),(R (R Z7695 u25 25) u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2223,Z3328,Z5326⟩⟩,⟨⟨⟨Z158,Z5616,Z158,Z158⟩,(R u96 Z1558 96),(R u113 Z2549 113),Z3756⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6909 u10 10) u74 74),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1853,(R Z2813 u51 51),Z4332⟩,⟨⟨Z1019,(R (R (R (R Z7246 u10 10) u25 25) u74 74) u89 89),Z1019,Z1019⟩,Z2016,Z3094,Z4959⟩,⟨⟨(R u96 Z1235 96),(R (R Z7722 u25 25) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2274 112),Z3397,Z5356⟩⟩,⟨⟨⟨Z247,(R (R Z6731 u10 10) u74 74),Z247,Z247⟩,(R u96 Z1606 96),(R u113 Z2614 113),Z3799⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z6991 u25 25) u89 89),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,Z1879,Z2867,Z4588⟩,⟨⟨Z1041,Z7491,Z1041,Z1041⟩,(R u48 Z2050 48),(R (R Z3156 u117 117) u121 121),Z4994⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z7814,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u77 Z2337 77),Z3498,Z5398⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6807 u25 25) u89 89),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1723,Z2675,Z3874⟩,⟨⟨(R u75 Z768 75),(R (R Z7120 u25 25) u89 89),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1943,Z2984,Z4790⟩,⟨⟨(R u85 Z1126 85),(R (R Z7584 u25 25) u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u41 (R u9 Z2102 9) 41),Z3211,Z5108⟩,⟨(R u32 Z1425 32),(R u112 Z2387 112),Z3617,Z5464⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5550,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u32 Z1520 32),(R u112 Z2473 112),Z3668⟩,⟨⟨Z391,Z6858,Z391,Z391⟩,Z1818,Z2775,Z4164⟩,⟨⟨(R Z985 u81 81),(R (R Z7222 u10 10) u74 74),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1989,(R Z3049 u121 121),Z4942⟩,⟨⟨(R u85 Z1190 85),(R (R Z7701 u25 25) u89 89),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u75 Z2234 75),Z3351,Z5331⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5624,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u32 Z1576 32),(R u113 Z2553 113),Z3761⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u16 16),Z6961,(R (R (R Z588 u10 10) u11 11) u16 16),(R (R (R Z588 u10 10) u11 11) u16 16)⟩,Z1859,Z2821,Z4368⟩,⟨⟨Z1024,(R (R Z7251 u10 10) u74 74),Z1024,Z1024⟩,Z2020,(R Z3103 u128 128),Z4968⟩,⟨⟨(R u96 Z1242 96),(R (R Z7726 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2281 112),Z3434,Z5375⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z6753 u10 10) u25 25) u74 74) u89 89),Z267,Z267⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2626,Z3813⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R (R Z7042 u10 10) u25 25) u74 74) u89 89),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R (R Z1896 u5 5) u33 33),(R Z2887 u128 128),Z4644⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7513 u25 25) u89 89),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2065 112),(R Z3179 u64 64),Z5014⟩,⟨Z1378,(R u48 Z2350 48),Z3506,Z5421⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6813,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1749,Z2679,Z3881⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7125 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1951,(R Z2993 u121 121),Z4797⟩,⟨⟨(R u85 Z1130 85),Z7591,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2153,(R Z3235 u64 64),Z5120⟩,⟨(R u96 Z1445 96),Z2401,Z3632,Z5473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5571,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1533 32),(R u112 Z2481 112),Z3675⟩,⟨⟨(R Z404 u80 80),Z6874,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1834,(R Z2782 u117 117),Z4256⟩,⟨⟨Z992,(R (R Z7226 u10 10) u74 74),Z992,Z992⟩,Z1998,Z3080,Z4946⟩,⟨⟨Z1201,(R (R Z7707 u25 25) u89 89),Z1201,Z1201⟩,(R u48 Z2243 48),Z3378,Z5339⟩⟩,⟨⟨⟨Z183,Z5671,Z183,Z183⟩,(R u32 Z1582 32),(R u113 Z2557 113),Z3765⟩,⟨⟨(R u75 Z600 75),Z6970,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1866,(R Z2834 u117 117),Z4436⟩,⟨⟨Z1030,(R (R Z7262 u10 10) u74 74),Z1030,Z1030⟩,Z2027,Z3120,Z4972⟩,⟨⟨Z1307,(R (R Z7730 u25 25) u89 89),Z1307,Z1307⟩,Z2295,Z3452,Z5383⟩⟩,⟨⟨⟨Z289,(R (R Z6759 u10 10) u74 74),Z289,Z289⟩,(R u96 Z1648 96),(R (R Z2651 u50 50) u51 51),Z3827⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z7051 u10 10) u74 74),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R (R Z1920 u69 69) u117 117),(R Z2892 u128 128),Z4738⟩,⟨⟨Z1107,(R (R Z7521 u25 25) u89 89),Z1107,Z1107⟩,(R u112 Z2073 112),Z3191,Z5035⟩,⟨(R u75 Z1403 75),(R u48 Z2363 48),Z3531,Z5430⟩⟩,⟨⟨⟨Z336,(R (R Z6831 u25 25) u89 89),Z336,Z336⟩,Z1762,(R u49 Z2687 49),Z3976⟩,⟨⟨(R Z931 u81 81),Z7144,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1957,Z2999,Z4828⟩,⟨⟨Z1147,Z7608,Z1147,Z1147⟩,(R Z2183 u105 105),Z3251,Z5215⟩,⟨(R u96 Z1452 96),(R u48 Z2411 48),Z3641,Z5481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z5513,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1466,(R u112 Z2432 112),Z3649⟩,⟨⟨(R Z350 u69 69),(R (R Z6837 u25 25) u89 89),(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2734,Z4060⟩,⟨⟨Z941,(R (R Z7212 u10 10) u74 74),Z941,Z941⟩,Z1971,Z3032,Z4906⟩,⟨⟨(R u85 Z1177 85),(R (R Z7692 u25 25) u89 89),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2189,(R Z3262 u128 128),Z5319⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5609,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u96 Z1549 96),(R u113 Z2509 113),Z3708⟩,⟨⟨(R u75 Z557 75),(R (R (R (R Z6906 u10 10) u25 25) u74 74) u89 89),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1848,Z2789,Z4288⟩,⟨⟨Z1016,(R (R (R (R Z7243 u10 10) u25 25) u74 74) u89 89),Z1016,Z1016⟩,Z2007,Z3088,Z4956⟩,⟨⟨(R u32 Z1221 32),(R (R Z7718 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2260 48),Z3388,Z5346⟩⟩,⟨⟨⟨Z191,Z5773,Z191,Z191⟩,(R u96 Z1603 96),(R u113 Z2605 113),Z3774⟩,⟨⟨(R u77 Z654 77),(R (R Z6987 u25 25) u89 89),(R u77 Z654 77),(R u77 Z654 77)⟩,Z1871,Z2840,Z4564⟩,⟨⟨Z1038,(R (R Z7286 u10 10) u74 74),Z1038,Z1038⟩,(R u48 Z2041 48),Z3147,Z4984⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7765,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u77 Z2331 77),Z3491,Z5391⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6797,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u113 (R u65 Z1701 65) 113),Z2671,Z3866⟩,⟨⟨(R u77 Z765 77),Z7106,(R u77 Z765 77),(R u77 Z765 77)⟩,Z1930,(R u49 (R u41 Z2910 41) 49),Z4786⟩,⟨⟨(R u85 Z1122 85),(R (R Z7579 u25 25) u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u41 (R u9 Z2093 9) 41),(R Z3207 u128 128),Z5093⟩,⟨Z1413,(R u112 Z2378 112),Z3614,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5542,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1507 85),(R u112 Z2437 112),Z3661⟩,⟨⟨(R Z378 u16 16),Z6848,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1814,(R Z2759 u50 50),Z4140⟩,⟨⟨Z981,(R (R Z7218 u10 10) u74 74),Z981,Z981⟩,Z1975,(R Z3046 u121 121),Z4937⟩,⟨⟨(R u85 Z1187 85),(R (R Z7696 u25 25) u89 89),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u75 Z2224 75),Z3335,Z5327⟩⟩,⟨⟨⟨Z159,Z5617,Z159,Z159⟩,(R u96 Z1559 96),(R u113 Z2550 113),Z3758⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R (R Z6911 u10 10) u74 74),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,Z1854,Z2818,Z4336⟩,⟨⟨Z1021,(R (R (R (R Z7247 u10 10) u25 25) u74 74) u89 89),Z1021,Z1021⟩,Z2017,(R Z3099 u128 128),Z4965⟩,⟨⟨(R u96 Z1236 96),(R (R Z7723 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2275 112),Z3399,Z5362⟩⟩,⟨⟨⟨Z261,(R (R Z6737 u25 25) u89 89),Z261,Z261⟩,(R u96 Z1607 96),(R u113 Z2615 113),Z3800⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6993,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R Z1892 u33 33),Z2870,Z4592⟩,⟨⟨(R u85 Z1070 85),Z7492,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2058 112),(R (R Z3157 u117 117) u121 121),Z5001⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7845,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u77 Z2341 77),Z3500,Z5402⟩⟩,⟨⟨⟨Z300,Z6808,Z300,Z300⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2676,Z3875⟩,⟨⟨Z770,(R (R Z7122 u25 25) u89 89),Z770,Z770⟩,Z1945,Z2985,Z4792⟩,⟨⟨(R u85 Z1127 85),(R (R Z7587 u25 25) u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u41 (R Z2104 u33 33) 41),Z3222,Z5117⟩,⟨(R u32 Z1430 32),(R u112 Z2388 112),Z3618,Z5465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5552,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1521 32),(R u112 Z2474 112),Z3670⟩,⟨⟨Z392,Z6859,Z392,Z392⟩,Z1821,Z2778,Z4168⟩,⟨⟨(R Z986 u81 81),(R (R Z7223 u10 10) u74 74),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1990,(R Z3051 u121 121),Z4943⟩,⟨⟨Z1192,(R (R Z7703 u25 25) u89 89),Z1192,Z1192⟩,(R u75 Z2235 75),Z3352,Z5332⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5625,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u32 Z1577 32),(R u113 Z2554 113),Z3762⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z6962,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,Z1860,Z2822,Z4384⟩,⟨⟨Z1025,(R (R Z7254 u10 10) u74 74),Z1025,Z1025⟩,Z2024,(R Z3104 u128 128),Z4969⟩,⟨⟨(R u96 Z1245 96),(R (R Z7727 u25 25) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2285 112),Z3436,Z5376⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z6754 u10 10) u74 74),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u96 Z1643 96),Z2647,Z3820⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z7043 u10 10) u74 74),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R (R Z1897 u5 5) u33 33),(R Z2888 u128 128),Z4668⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7514 u25 25) u89 89),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2067 112),(R Z3181 u64 64),Z5020⟩,⟨(R u75 Z1394 75),(R u48 Z2359 48),Z3510,Z5422⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6814,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1759,Z2680,Z3884⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7126 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1953,(R Z2994 u121 121),Z4798⟩,⟨⟨(R u85 Z1131 85),Z7592,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2162 u10 10),(R Z3236 u64 64),Z5126⟩,⟨(R u96 Z1446 96),(R u48 Z2406 48),Z3633,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5598,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u32 Z1535 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3684⟩,⟨⟨(R Z405 u80 80),Z6877,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1840,(R Z2783 u117 117),Z4264⟩,⟨⟨Z993,(R (R (R (R Z7238 u10 10) u25 25) u74 74) u89 89),Z993,Z993⟩,Z2001,Z3081,Z4951⟩,⟨⟨(R u32 Z1203 32),(R (R Z7708 u25 25) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2247 48),Z3380,Z5342⟩⟩,⟨⟨⟨Z187,Z5692,Z187,Z187⟩,(R u96 Z1599 96),(R u113 Z2558 113),Z3767⟩,⟨⟨(R u75 Z601 75),(R (R Z6982 u25 25) u89 89),(R u75 Z601 75),(R u75 Z601 75)⟩,Z1867,(R Z2835 u117 117),Z4444⟩,⟨⟨Z1031,(R (R Z7263 u10 10) u74 74),Z1031,Z1031⟩,Z2028,Z3130,Z4978⟩,⟨⟨Z1322,(R (R Z7731 u25 25) u89 89),Z1322,Z1322⟩,(R u41 Z2306 41),Z3456,Z5384⟩⟩,⟨⟨⟨Z290,(R (R Z6762 u10 10) u74 74),Z290,Z290⟩,(R u96 Z1649 96),(R (R Z2652 u50 50) u51 51),Z3829⟩,⟨⟨Z724,(R (R Z7084 u25 25) u89 89),Z724,Z724⟩,(R (R Z1922 u69 69) u117 117),(R u49 Z2898 49),Z4741⟩,⟨⟨Z1114,Z7522,Z1114,Z1114⟩,(R u112 Z2074 112),Z3192,Z5041⟩,⟨Z1404,(R u48 Z2364 48),Z3533,Z5433⟩⟩,⟨⟨⟨Z346,(R (R Z6833 u25 25) u89 89),Z346,Z346⟩,Z1763,(R u49 Z2692 49),Z3988⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z7204 u10 10) u25 25) u74 74) u89 89),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1958,Z3012,Z4859⟩,⟨⟨Z1148,Z7623,Z1148,Z1148⟩,(R (R Z2184 u74 74) u105 105),Z3254,Z5313⟩,⟨(R u96 Z1456 96),(R u112 Z2428 112),Z3642,Z5489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16840 ok16840)
