import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s26662 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 8043618169236979400728) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 111061479882826) (lf 11879686313) (lf 11879686313)) (node (lf 14497259716) (lf 127551134302228) (lf 14497259716) (lf 14497259716)) (node (lf 140204310323383) (lf 1071967769371230282) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 79724190736521) (lf 8043537107742221467678) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 74774575988744) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 882795691481792538) (lf 16980353237) (lf 16980353237)) (lf 140204310388959)) (node (node (lf 1319065) (lf 9150548930943806783542) (lf 1319065) (lf 1319065)) (node (lf 125358554316997) (lf 1062926485658894348) (lf 125358554316997) (lf 125358554316997)) (node (lf 16577781927) (lf 765702104391434276) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 128655344107691) (lf 88520216444942) (lf 128655344107691) (lf 128655344107691)) (node (lf 130305886871693) (lf 1062927585170522126) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 882798993238163498) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 352269) (lf 8043492070646436053020) (lf 352269) (lf 352269)) (node (lf 1499191) (lf 1126029660020228204) (lf 1499191) (lf 1499191)) (node (lf 135254830145734) (lf 765702099425329174) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445854497302006923448) (lf 1126027458379579474) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033116695) (lf 8855256897381701435422) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341791) (lf 76971317051404) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 1071950177184858138) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 161631296618535) (lf 8043735289215570313288) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 78070828711950) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 909817292467552292) (lf 128108474212521) (lf 128108474212521)) (lf 3211591)) (node (node (lf 130303739125901) (lf 91270269943834) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 127550328324116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 1107978974741020714) (lf 140203773485231) (lf 140203773485231)) (lf 3441023))) (node (node (node (lf 42334217707533) (lf 8043564128240474112028) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639529) (lf 882780298318921736) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 909820588183601174) (lf 1794139) (lf 1794139)) (node (lf 1135045110511911098) (lf 9224480052113669275756) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 3959676955) (lf 8043708244528061857822) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 738667310205927436) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 111056177938458) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 57727112224777) (lf 891801246032773128) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 7453250295785603809294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 1125990074984333348) (lf 16040943787) (lf 16040943787)) (lf 3359063)) (node (node (lf 61026049777679) (lf 765702107411333156) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 747687700647411732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 891820486144081988) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371720687753653223440))) (node (node (node (lf 5301854223) (lf 8043681221830785957916) (lf 5301854223) (lf 5301854223)) (node (lf 67623924883483) (lf 9076563770976462258184) (lf 67623924883483) (lf 67623924883483)) (node (lf 137453719216330) (lf 1107996566926999574) (lf 137453719216330) (lf 137453719216330)) (lf 1153060609606910172)) (node (node (lf 17044242358287) (lf 7822230229749414133804) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 9076680866765797359628) (lf 1548449) (lf 1548449)) (node (lf 15705358564) (lf 1126029657402867738) (lf 15705358564) (lf 15705358564)) (lf 3326245)) (node (node (lf 128105521160329) (lf 909815644810723340) (lf 128105521160329) (lf 128105521160329)) (node (lf 128657491853515) (lf 9224263827654508593166) (lf 128657491853515) (lf 128657491853515)) (node (lf 130307900154029) (lf 1062940778772971558) (lf 130307900154029) (lf 130307900154029)) (lf 3178861)) (node (node (lf 7010555477762724118670) (lf 141298653626410) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 909834881834975252) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 9224281872839343685702) (lf 8121131061) (lf 8121131061)) (lf 6420178589958019465240)))) (node (node (node (node (lf 1188972293469110281) (lf 9371909843336049639448) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686377) (lf 127554154201170) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 135247850012692) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050661371592886) (lf 1044946172009840714) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850312) (lf 6862972508620426952734) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 639588114645499916) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 1062939679260966938) (lf 16980353181) (lf 16980353181)) (lf 9445881518900173848766)) (node (node (lf 160532187643941) (lf 8043708259921224646714) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167279687) (lf 9224479999337111142412) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 8707745998485074772004) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 59926403964965) (lf 107762944606228) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 9076870019049658892302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740367253582) (lf 891806192492920874) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3539321))) (node (node (node (lf 614415) (lf 9371657643955939688476) (lf 614415) (lf 614415)) (node (lf 16577405111) (lf 141304022384756) (lf 16577405111) (lf 16577405111)) (node (lf 5973286937) (lf 1044925280483049494) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 130849669234770) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 7527109338470707314718) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 765688905285713932) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 891820483057057818) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 127005338443943) (lf 9372026963314640552008) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 6125057700878335901710) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 1071946878650302500) (lf 136904835670185) (lf 136904835670185)) (lf 3342663)) (node (node (lf 103915460010125) (lf 111061479538714) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 90162369609748) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143362735) (lf 9224416965435002257450) (lf 131407143362735) (lf 131407143362735)) (lf 9297843639466133225488))) (node (node (node (lf 94568470151309) (lf 8043600157037493141532) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639129) (lf 1125974681820807176) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 93466273333270) (lf 67626341195803) (lf 67626341195803)) (lf 68727732084829)) (node (node (lf 1286173) (lf 8855401012569777553438) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 9224110704167666089996) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 1126010965704917018) (lf 1826977) (lf 1826977)) (lf 3473689)) (node (node (lf 101716168335525) (lf 1062938031873163272) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 9076563774274997141518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 9076563787469136674854) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 97318524477583) (lf 1107975679092113444) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1107975676205760532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 1044942872669470788) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 7600959357463881646096))) (node (node (node (lf 113811198713999) (lf 8043735265026314502172) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001394393259) (lf 9076680864566774104072) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369947) (lf 7785299990) (lf 8389369947) (lf 8389369947)) (lf 1153060608667254972)) (node (node (lf 52228882915343) (lf 8043618181331607306286) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 909804096046317580) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15906676933) (lf 135247850012698) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 8560118005452542083208) (lf 88520082227212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 909805197839646734) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 1044926380800540710) (lf 139104396091597) (lf 139104396091597)) (lf 3211631)) (node (node (lf 8781505959783715618958) (lf 107762944720964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 108857154650132) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 108859436449862) (lf 66528305913909) (lf 66528305913909)) (lf 8855148807692109463576)))) (node (node (node (node (lf 110512261177481) (lf 6641539521041959993372) (lf 110512261177481) (lf 110512261177481)) (node (lf 1532085) (lf 137449758998610) (lf 1532085) (lf 1532085)) (node (lf 65426780905495) (lf 93461307146262) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 9224434997425697816650) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801155093) (lf 6715425577628246376478) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 639588120685297676) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 909818389160312858) (lf 8523604059) (lf 8523604059)) (lf 1056881)) (node (node (lf 125906229469349) (lf 9371909862027747311674) (lf 125906229469349) (lf 125906229469349)) (node (lf 117661570236615) (lf 882783596853772302) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361844068098088) (lf 9224254832549881741348) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567)) (node (node (lf 90673421238059478307602444) (lf 10804740118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 9224480000436622770190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 8707773023381373927466) (lf 140203907735787) (lf 140203907735787)) (lf 3391869))) (node (node (node (lf 9814001136677396004876) (lf 6862963500321660567580) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 16577388711) (lf 9076437670186895654920) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 765703198936973334) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 137447141703762) (lf 8255135803) (lf 8255135803))) (node (node (lf 118757994471560) (lf 8043618172535514284062) (lf 118757994471560) (lf 118757994471560)) (node (lf 12819325103) (lf 1044912086343434252) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 1107993268392067098) (lf 17114587295) (lf 17114587295)) (lf 3440913)) (node (node (lf 126455515512999) (lf 88520216551438) (lf 126455515512999) (lf 126455515512999)) (node (lf 119310502125705) (lf 738668411999256590) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579047833768) (lf 1044925281288912932) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391821)) (node (node (lf 6936768500368374268044) (lf 129753177489434) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 111055640674324) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1071950177588068394) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9297861653864642740240))) (node (node (node (lf 918828892453732493) (lf 7822257242551085383708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 738665111182671880) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 107759924707350) (lf 67626072629275) (lf 67626072629275)) (lf 68727329366109)) (node (node (lf 33537051025421) (lf 9298140884738121613342) (lf 33537051025421) (lf 33537051025421)) (node (lf 466993) (lf 765688907970199564) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 7785299994) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 128104984289447) (lf 1125988426656464904) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107537483) (lf 882783597793673230) (lf 6107537483) (lf 6107537483)) (node (lf 68726792233005) (lf 891803991187963942) (lf 68726792233005) (lf 68726792233005)) (lf 3473761)) (node (node (lf 96218744414351) (lf 1071947981584711718) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 91267250044948) (lf 5436448785) (lf 5436448785)) (node (lf 974965) (lf 1044942873474957380) (lf 974965) (lf 974965)) (lf 9298113855443775946768))) (node (node (node (lf 927837191354318991) (lf 9371909845535072895004) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845856939) (lf 9224263824355973709832) (lf 16845856939) (lf 16845856939)) (node (lf 8389369933) (lf 127551134302230) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186634747998)) (node (node (lf 122058542678175) (lf 7896026217641687826484) (lf 122058542678175) (lf 122058542678175)) (node (lf 178126521466949) (lf 1062926485121810444) (lf 178126521466949) (lf 178126521466949)) (node (lf 16040927463) (lf 7453232293481722200100) (lf 16040927463) (lf 16040927463)) (lf 3457321)) (node (node (lf 3154485291) (lf 88520215707662) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1062927584633438222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 9076870032243798425638) (lf 139104127590573) (lf 139104127590573)) (lf 3441009)) (node (node (lf 3288702993) (lf 108862456348742) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369429) (lf 111058459639828) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 9224416980828165046342) (lf 8121147447) (lf 8121147447)) (lf 8855193843688383250456)))) (node (node (node (node (lf 109962438312073) (lf 7526983236581629083676) (lf 109962438312073) (lf 109962438312073)) (node (lf 64324987297813) (lf 1108013062487457896) (lf 64324987297813) (lf 64324987297813)) (node (lf 122060287959238) (lf 127550328356886) (lf 122060287959238) (lf 122060287959238)) (node (lf 113643749955257345633878072) (lf 9224480033421971603530) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47830836387863) (lf 8043591150937750011934) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 76971317035020) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1125991174495322138) (lf 8523604047) (lf 8523604047)) (lf 2105585)) (node (node (lf 125356406571173) (lf 9371927876426256826426) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 765690004797341710) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 891802893958037540) (lf 132506789404841) (lf 132506789404841)) (lf 3260741)) (node (node (lf 103915460059301) (lf 130852689133590) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534031) (lf 93461307113492) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735759) (lf 1044928579018309674) (lf 140203907735759) (lf 140203907735759)) (lf 3506557))) (node (node (node (lf 5167620109) (lf 9297933718055750565916) (lf 5167620109) (lf 5167620109)) (node (lf 8120639543) (lf 74774575480840) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1071947978161569814) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 1126027458379677800) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 1107962482066145292) (lf 12819292319) (lf 12819292319)) (node (lf 761945) (lf 1044943972181000218) (lf 761945) (lf 761945)) (lf 3178773)) (node (node (lf 22542605918217) (lf 88519813021704) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 747675611254013966) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 9224434976534976888868) (lf 15906726091) (lf 15906726091)) (lf 3359055)) (node (node (lf 8707709974640019669132) (lf 135250735710234) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491847) (lf 130849265893396) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 1125993373519216682) (lf 1974385) (lf 1974385)) (lf 7600770206279531741200))) (node (node (node (lf 25840603766799) (lf 9150422815860589019164) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 747672312719130632) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 111056177938454) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 114852675792889672658288700)) (node (node (lf 103364831715468) (lf 8043618178033072422952) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564849) (lf 7305793435686459179020) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 1108013059601661978) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195173)) (node (node (lf 97318121808009) (lf 88520081489932) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314784459) (lf 9224254820455253835790) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057873101) (lf 8560199068592405823526) (lf 132507057873101) (lf 132507057873101)) (lf 3178857)) (node (node (lf 131403384971407) (lf 141298653347882) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 93463991631892) (lf 14027448521) (lf 14027448521)) (node (lf 974931) (lf 9224480030123436720196) (lf 974931) (lf 974931)) (lf 6862891440528599253016))) (node (node (node (lf 82208726765350394861289480) (lf 9371927859933582409756) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 9224281838754483224584) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 135247850012694) (lf 14832853197) (lf 14832853197)) (lf 140204578889967)) (node (node (lf 270361) (lf 8043744285419708792884) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 1125976880844521484) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 7231889378995314442276) (lf 16577847527) (lf 16577847527)) (lf 3457325)) (node (node (lf 129205167038635) (lf 88520216166414) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849541) (lf 1125977980356149262) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855504637150434525356) (lf 7305793452179133595690) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539313)) (node (node (lf 11879702701) (lf 1107994370789785670) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 130849266352148) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 1126008766682005574) (lf 140204444672183) (lf 140204444672183)) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 22541666230281) (lf 7822320290746845429784) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 141300801110090) (lf 11879686289) (lf 11879686289)) (node (lf 14765695172) (lf 129750157590548) (lf 14765695172) (lf 14765695172)) (node (lf 140204310192311) (lf 111058459705418) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 97316511015049) (lf 6862963501421172195358) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094009373) (lf 1107960283043348488) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 909817289648668698) (lf 14832803997) (lf 14832803997)) (lf 9445881521099734106302)) (node (node (lf 1319057) (lf 9371909859828724056118) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1071933684913651724) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9224137738959569895460) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 128655344124075) (lf 1107974028549603342) (lf 128655344124075) (lf 128655344124075)) (node (lf 121509793800333) (lf 9076861011850404134926) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 9076680883258471776298) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 614413) (lf 8855148809891132719132) (lf 614413) (lf 614413)) (node (lf 65424633159703) (lf 1108016361022341230) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 882795691481792534) (lf 5973401625) (lf 5973401625)) (node (lf 1153058409375531192) (lf 129750157590610) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1253401) (lf 9150404802561591132190) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1044912086343401484) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 93466273333274) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 161631833489447) (lf 8855392028460266979400) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 78073110413326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 9076707901557701165092) (lf 136905372803273) (lf 136905372803273)) (lf 3227975)) (node (node (lf 97318390243469) (lf 93469293232154) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 129749620015124) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 1125993373518938154) (lf 131407411798191) (lf 131407411798191)) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 6862999529118679597084) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639513) (lf 74772293828616) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 93463991631894) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052309766652090) (lf 1126030756914561134) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 6107160603) (lf 7896161313535881281566) (lf 6107160603) (lf 6107160603)) (node (lf 9371806279240076607646) (lf 8560027917512914272268) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 1062960569982205978) (lf 1827033) (lf 1827033)) (lf 3293463)) (node (node (lf 89464347826477860678582280) (lf 909815644542287880) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560226109437932765320) (lf 765690007481827342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250187) (lf 9224480012531250675748) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 97318524510375) (lf 909817295487451172) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 882795691481792532) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107241) (lf 9076689904751377694788) (lf 132507192107241) (lf 132507192107241)) (lf 7379481334988652527632))) (node (node (node (lf 5301985295) (lf 8043699236229295472668) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751533025091626) (lf 9224137723566407106568) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 137453853434058) (lf 127550328815638) (lf 137453853434058) (lf 137453853434058)) (lf 1153060609606910140)) (node (node (lf 34636696870935) (lf 8043618180232095678508) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 891789697536802828) (lf 1515697) (lf 1515697)) (node (lf 15906709733) (lf 130849669234714) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 6789194545579406164104) (lf 88520081948684) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491869899) (lf 909805195557945358) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091621) (lf 91267250405414) (lf 139104396091621) (lf 139104396091621)) (lf 3195245)) (node (node (lf 8781505959783715651750) (lf 1107978977626996778) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 107757643005972) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 1044943972181098566) (lf 8389566517) (lf 8389566517)) (lf 6641539518842936737816)))) (node (node (node (node (lf 1188989885655154697) (lf 6198817663272125448220) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686353) (lf 10805477458) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 137447141703700) (lf 52232641470535) (lf 52232641470535)) (node (lf 1117028512710705334) (lf 9076843030437243453514) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7674638256168252833928) (lf 7379481342685233922078) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 6272532573176966791180) (lf 12685107373) (lf 12685107373)) (node (lf 9298154428528259072156) (lf 90167738400794) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1056895)) (node (node (lf 160532187676709) (lf 7896161328929044070458) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167328839) (lf 765690004797292558) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 8781532974780047196196) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 59926403964941) (lf 10805198868) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 9224443971639603740686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740367253550) (lf 9224263843047671382058) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3187075))) (node (node (node (lf 352283) (lf 6862945485923151052828) (lf 352283) (lf 352283)) (node (lf 135802102669479) (lf 1126035157578367094) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 1062939679260966934) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 1108016358136594514) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107194376) (lf 7600896314765679738910) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 882782497342177292) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 107757643005978) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 127005875364007) (lf 8855392030659290234956) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 7305649321597894688782) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 90167738777636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585)) (node (node (lf 130304812884133) (lf 10805198874) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 91262015455252) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 1062942978333311018) (lf 140203773255855) (lf 140203773255855)) (lf 5829873768000938803216))) (node (node (node (lf 112160656195725) (lf 7379535384781250838556) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622839) (lf 7231862342004387381256) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 1107978974740693014) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084797)) (node (node (lf 15944730714125) (lf 9371909846634584522782) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056831) (lf 747674509460684812) (lf 1056831) (lf 1056831)) (node (lf 1810649) (lf 127550328815642) (lf 1810649) (lf 1810649)) (lf 3490073)) (node (node (lf 92919941079177) (lf 1071945231127920648) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9224137726864941989902) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 9224137740059081523238) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 131403519221927) (lf 909818394999078950) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 882796790993436692) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 107759924822084) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7822320286348798918672))) (node (node (node (lf 95668115996815) (lf 8855392004271011168284) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325099) (lf 7453376393276635529224) (lf 12819325099) (lf 12819325099)) (node (lf 6241869853) (lf 135247849734166) (lf 6241869853) (lf 6241869853)) (lf 2089087)) (node (node (lf 52231030431771) (lf 7600959373956556062766) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 909804098328018956) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 137447141703706) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 8560118009301034123400) (lf 1107974028415385612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 9076707889463073259534) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 9076843010646034153510) (lf 139104396091565) (lf 139104396091565)) (lf 3244399)) (node (node (lf 8781505959233624260750) (lf 107762944999492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 108859436351508) (lf 6107603027) (lf 6107603027)) (node (lf 68727329169461) (lf 1107994367903809606) (lf 68727329169461) (lf 68727329169461)) (lf 9371657641756916432920)))) (node (node (node (node (lf 92369178460297) (lf 6715326497336932417564) (lf 92369178460297) (lf 92369178460297)) (node (lf 1532087) (lf 141304022384722) (lf 1532087) (lf 1532087)) (node (lf 103367511432038939215151126) (lf 107756703137814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 1071967769774112842) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039680132481045) (lf 6862999530218191224862) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058205) (lf 9224011624975863758860) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 91264968343578) (lf 6376087583) (lf 6376087583)) (lf 2105599)) (node (node (lf 98967590600869) (lf 8855419042361449857082) (lf 98967590600869) (lf 98967590600869)) (node (lf 126457663258823) (lf 909805195020648462) (lf 126457663258823) (lf 126457663258823)) (node (lf 1621357445551554600) (lf 891802891676336164) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821)) (node (node (lf 97318390292645) (lf 10805198870) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 1745010708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 909820591002435626) (lf 132507192090799) (lf 132507192090799)) (lf 3416479))) (node (node (node (lf 1155085) (lf 7895981168451274506268) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 9224011622776840503304) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 909818389160312854) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 1126035154961088594) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 118759605141657) (lf 8855274911780210950174) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325087) (lf 1062926485121351692) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 1126007667169984538) (lf 778333) (lf 778333)) (lf 3457297)) (node (node (lf 126456052383911) (lf 10805583988) (lf 126456052383911) (lf 126456052383911)) (node (lf 128106595147913) (lf 9076536752677232869390) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 9076843009546522525732) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457357)) (node (node (lf 8707709976289488486564) (lf 130852689133594) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491851) (lf 5503139860) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 9076870034442821681194) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 9371648630159615164432))) (node (node (node (lf 1171471) (lf 7896044218846057807900) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 738665113464373256) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 909835981346619414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366077)) (node (node (lf 51129237069837) (lf 9371927861033094037534) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 765688910251900940) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 135247849734170) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 101716168335497) (lf 725157614727577612) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627659) (lf 8560172033800502018062) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868396) (lf 891803993469665318) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490145)) (node (node (lf 131403384971431) (lf 882798996258062378) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 1107976775717404692) (lf 5436416017) (lf 5436416017)) (node (lf 1007733) (lf 1071964471239229508) (lf 1007733) (lf 1007733)) (lf 8043744265628499492880))) (node (node (node (lf 113261375897743) (lf 8855419025868775440412) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004373065261226) (lf 909801897023062024) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241755165) (lf 1108013059601661974) (lf 6241755165) (lf 6241755165)) (lf 115457138711704186634747966)) (node (node (lf 999903581619609742) (lf 7822257255745224917044) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747322053) (lf 1071933684510769164) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 747687703600218148) (lf 16577798375) (lf 16577798375)) (lf 3506473)) (node (node (lf 1342104577880981547) (lf 765700456868823054) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100344827939109294114897932) (lf 1071934784022396942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 1107976775718043686) (lf 130307497500845) (lf 130307497500845)) (lf 3457393)) (node (node (lf 7583703085) (lf 1044943976006484038) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 1107996566926999572) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 1062958371496099910) (lf 69827109511255) (lf 69827109511255)) (lf 7895990173451506008088)))) (node (node (node (node (lf 900812294652559497) (lf 7600770212876601507868) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622757) (lf 1126027460996972648) (lf 12416622757) (lf 12416622757)) (node (lf 135254830153943) (lf 7784841238) (lf 135254830153943) (lf 135254830153943)) (node (lf 136905775456473) (lf 1062977062656868434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447000599) (lf 8855247890182446678046) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 76973598736396) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 882798990016725018) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 1368103) (lf 8855365006862502707272) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 882783596853805070) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 9224263839749136498724) (lf 128108608430249) (lf 128108608430249)) (lf 3293509)) (node (node (lf 95119232770189) (lf 10805477398) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 108856348950548) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 1062942977796227114) (lf 140203907735727) (lf 140203907735727)) (lf 3539325))) (node (node (node (lf 5167751181) (lf 9371720694350722990108) (lf 5167751181) (lf 5167751181)) (node (lf 3825639449) (lf 74772293795848) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 91267250044950) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663447770) (lf 9224480049914646020200) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 3959660571) (lf 7600959365160463040542) (lf 3959660571) (lf 3959660571)) (node (lf 17114325175) (lf 1125976880844062732) (lf 17114325175) (lf 17114325175)) (node (lf 761937) (lf 1062958370958917658) (lf 761937) (lf 761937)) (lf 3277077)) (node (node (lf 57727112241189) (lf 88519813054472) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 9076545759876487626766) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1071946879053185060) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 8707709976289488437388) (lf 141303753916442) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 7784841236) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 9224480015829785559082) (lf 62129856946281) (lf 62129856946281)) (lf 7895918111459421437968))) (node (node (node (lf 43432789811215) (lf 9297996768450533867548) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232283) (lf 7231889363602151653384) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060556427466) (lf 1044946171204288534) (lf 122060556427466) (lf 122060556427466)) (lf 114852675792889672121417788)) (node (node (lf 120957017759884) (lf 8855401018067335692328) (lf 120957017759884) (lf 120957017759884)) (node (lf 1564833) (lf 882782498282045452) (lf 1564833) (lf 1564833)) (node (lf 1892581) (lf 1126027458379579418) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 101716168319113) (lf 765700456734605324) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314800843) (lf 891790797048430606) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 909818391979180070) (lf 132507057873069) (lf 132507057873069)) (lf 3211625)) (node (node (lf 105015105872015) (lf 1062942981353209898) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 93466273333268) (lf 16174948559) (lf 16174948559)) (node (lf 1007699) (lf 909835981883523142) (lf 1007699) (lf 1007699)) (lf 7895909108658213191704))) (node (node (node (lf 82209907429036952849072140) (lf 6715371534432717832222) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 1044909887320637448) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 137447141703702) (lf 16980353243) (lf 16980353243)) (lf 140204578889951)) (node (node (lf 270353) (lf 8043618185729653817398) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 1044912087149379596) (lf 116561924391109) (lf 116561924391109)) (node (lf 16040911047) (lf 7453250307880231714852) (lf 16040911047) (lf 16040911047)) (lf 3506477)) (node (node (lf 129205167055019) (lf 1044923633766301710) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 1044913186661007374) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 7453367404769078444074) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3252619)) (node (node (lf 11879702697) (lf 1126008769299300422) (lf 11879702697) (lf 11879702697)) (node (lf 120960776315076) (lf 7785299988) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775440055) (lf 9224480031222948347974) (lf 136905775440055) (lf 136905775440055)) (lf 8855256894083166552088))))) (node (node (node (node (node (lf 40133852274697) (lf 8043744270026546003992) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 1107996569813041226) (lf 16174686381) (lf 16174686381)) (node (lf 120960776315076) (lf 1126029657402867732) (lf 120960776315076) (lf 120960776315076)) (node (lf 1144050661371723990) (lf 1107996566927065162) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 114908697059465) (lf 8043555122140730982430) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107757) (lf 1125974681821265928) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 90165456699418) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 8043681238323460374586) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 1107962482066882572) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9076870068535266164902) (lf 882795692421578788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 1417261) (lf 1125988427059118094) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9224434964440348983310) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 9224254835848416624682) (lf 69826572574767) (lf 69826572574767)) (lf 3473785))) (node (node (node (lf 221199) (lf 9150296715071022415900) (lf 221199) (lf 221199)) (node (lf 11437512784544570728470) (lf 1126030759531855982) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901717) (lf 909817289648668694) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 1108015258624950354) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 9371765731446508404766) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 76973598752780) (lf 4228309039) (lf 4228309039)) (node (lf 14967070879) (lf 1107978974740693018) (lf 14967070879) (lf 14967070879)) (lf 3178761)) (node (node (lf 161631833538599) (lf 9150539933640156676168) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485861384) (lf 1107963581577773070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 1044925280483426340) (lf 136905372803241) (lf 136905372803241)) (lf 3260743)) (node (node (lf 130304007577765) (lf 107762944606234) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 7784808468) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 1044928579823796266) (lf 140203773452495) (lf 140203773452495)) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 7822230220953321111580) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 1044909887320178696) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 1044928579017981974) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 1126035154961088628) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 8043735266125826129950) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 738667312487628812) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 111058459639834) (lf 1827025) (lf 1827025)) (lf 3408153)) (node (node (lf 89464347826477860678565896) (lf 88519813513224) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262138234951729288) (lf 8560054940210190172174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 765703201621360678) (lf 16846250155) (lf 16846250155)) (lf 3539287)) (node (node (lf 97318524510351) (lf 90170758676516) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 90165456699412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 909834882371895364) (lf 132507191877809) (lf 132507191877809)) (lf 8043564121643404345360))) (node (node (node (lf 43433863667727) (lf 8043708243428550230044) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107371) (lf 7453367386077380771848) (lf 12685107371) (lf 12685107371)) (node (lf 6241869909) (lf 129749620506646) (lf 6241869909) (lf 6241869909)) (lf 1153060609606779068)) (node (node (lf 52228882915351) (lf 8855401020266358947884) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 891789699818504204) (lf 1515681) (lf 1515681)) (node (lf 15638241477) (lf 1108016358136594458) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 8560118009301034123428) (lf 141296640081932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 8560199055398266290190) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1107976775717765158) (lf 132507057823949) (lf 132507057823949)) (lf 3244397)) (node (node (lf 8781442908838841073806) (lf 891820489163980868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 107759924707348) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 1062958370959016006) (lf 68727597867093) (lf 68727597867093)) (lf 6862900447727854010392)))) (node (node (node (node (lf 1188989886728896521) (lf 6346391615862070296604) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12550856885) (lf 17247928402) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 1126035154961088532) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050110474928310) (lf 9224416983027188301898) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29139004497941) (lf 7895990176750040891422) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 7453124193896525578252) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 1107975676205760538) (lf 6376087639) (lf 6376087639)) (lf 1056893)) (node (node (lf 99517413531813) (lf 8043735281518988918842) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 78070828662798) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 882795694703280164) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 59926403915789) (lf 10805477396) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1107963581578510350) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648379043718479918) (lf 909820588720734250) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3219847))) (node (node (node (lf 614427) (lf 8043537106642709839900) (lf 614427) (lf 614427)) (node (lf 12819292327) (lf 7453124191697502322696) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 1071946878649925654) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 1126030756914511954) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119309428007049) (lf 7822257243650597011486) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341855) (lf 891789696731136012) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 1044942872669356058) (lf 17114587343) (lf 17114587343)) (lf 3358987)) (node (node (lf 100067236446375) (lf 9298239994716249522262) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 7453223274187839537166) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 1107975676206137380) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490121)) (node (node (lf 130303739076749) (lf 17247649818) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 93461307146260) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017742) (lf 9076861027243566923818) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6862891436130552741904))) (node (node (node (lf 112161729937549) (lf 7527109337371195686940) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622761) (lf 7305649318299359805448) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 1125993373518610454) (lf 50033349713947) (lf 50033349713947)) (lf 68727732019293)) (node (node (lf 33537051025429) (lf 8855419026968287068190) (lf 33537051025429) (lf 33537051025429)) (node (lf 499769) (lf 747674511742386188) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 129749620506650) (lf 1810641) (lf 1810641)) (lf 3522841)) (node (node (lf 128104447402149) (lf 88519813791752) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081294923) (lf 7305793436785970806798) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 882796791933206566) (lf 68727060930605) (lf 68727060930605)) (lf 3408225)) (node (node (lf 131403519221903) (lf 91270270304294) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 909818389160312852) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 1107993268392181828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8043681215233716191248))) (node (node (node (lf 113260302041231) (lf 8043744272225569259548) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845889723) (lf 891787498513547272) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 137447141425174) (lf 8389369941) (lf 8389369941)) (lf 69827243729007)) (node (node (lf 104464343359630) (lf 8855337970971087274030) (lf 104464343359630) (lf 104464343359630)) (node (lf 178125984563269) (lf 9224281840953506480140) (lf 178125984563269) (lf 178125984563269)) (node (lf 15369543845) (lf 1126035154961088538) (lf 15369543845) (lf 15369543845)) (lf 3326247)) (node (node (lf 8560118009301034107016) (lf 1125988426924900364) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 9224281842053018107918) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1062940779310055462) (lf 132507057627309) (lf 132507057627309)) (lf 3285391)) (node (node (lf 3288719377) (lf 1126007669787672644) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846528083) (lf 1126008766681628692) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 1126008766681727046) (lf 2023543) (lf 2023543)) (lf 6715371531134182948888)))) (node (node (node (node (lf 109961364504713) (lf 6862900449926877265948) (lf 109961364504713) (lf 109961364504713)) (node (lf 12483739828) (lf 1062977066213671016) (lf 12483739828) (lf 12483739828)) (node (lf 135804250415303) (lf 108856348983318) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 1107996566927343690) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243039680132513813) (lf 7822230222052832739358) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091061) (lf 76967290503180) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 91267250044954) (lf 8523604055) (lf 8523604055)) (lf 2105597)) (node (node (lf 125355869667493) (lf 9150566947541339553850) (lf 125355869667493) (lf 125355869667493)) (node (lf 126458200129735) (lf 78070828679182) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621361843598065704) (lf 8707755005684329529380) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205)) (node (node (lf 97318390292621) (lf 127554154201110) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 90162369576980) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 9076707904856236048426) (lf 140203907735783) (lf 140203907735783)) (lf 3441021))) (node (node (node (lf 1946296333) (lf 8043555121041219354652) (lf 1946296333) (lf 1946296333)) (node (lf 1107989974287311014) (lf 74768535683080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 91264968343574) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 9224435013918372233320) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 2080612379) (lf 9150422816960100646942) (lf 2080612379) (lf 2080612379)) (node (lf 17114325179) (lf 1071933684510310412) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 909835981346619418) (lf 778329) (lf 778329)) (lf 3490065)) (node (node (lf 126456052433063) (lf 725156514947497992) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035269) (lf 9224110705267177717774) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 9224416962136467374116) (lf 16040960235) (lf 16040960235)) (lf 3490125)) (node (node (lf 8707655931444491223180) (lf 10805477402) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 127550328356884) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 9224443987032766529578) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 6862900443329807499280))) (node (node (node (lf 3154255887) (lf 8043618171436002656284) (lf 3154255887) (lf 3154255887)) (node (lf 16711622825) (lf 9076536749378697986056) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 108857154650134) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280076) (lf 9371756729744811786280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9076563773175485513740) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 137447141425178) (lf 1777825) (lf 1777825)) (lf 3490077)) (node (node (lf 128105521160359) (lf 88520081440780) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 882783600075374606) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 9224263840848648126502) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3514795)) (node (node (lf 105015105904783) (lf 909820594022334506) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965201) (lf 882798990016725012) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 1107993268392460356) (lf 958547) (lf 958547)) (lf 5829873772398985314328))) (node (node (node (lf 1187857) (lf 9150566931048665137180) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 8560199052099731406856) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 129750157590550) (lf 8389369885) (lf 8389369885)) (lf 115457138711704186634616894)) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 76973599244300) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 747687705881919524) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 102816082665643) (lf 882794047180668942) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 78073110872078) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1125991174495961126) (lf 139104127393965) (lf 139104127393965)) (lf 3482023)) (node (node (lf 3288670225) (lf 1062958374515998790) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 127550328815636) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672231) (lf 1071965570750857286) (lf 140204444672231) (lf 140204444672231)) (lf 6715425574329711493144)))) (node (node (node (node (lf 122893) (lf 7822131141761518780444) (lf 122893) (lf 122893)) (node (lf 12685058213) (lf 1071986464491683948) (lf 12685058213) (lf 12685058213)) (node (lf 135254427492550) (lf 135247849275414) (lf 135254427492550) (lf 135254427492550)) (node (lf 136905775456441) (lf 127551134302290) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 6863008537417445982238) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 1107962482066096140) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 93463991631898) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9371873840927309676616) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 891790796242763790) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 909817290185850916) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 130303739125925) (lf 137449758998550) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 111055640641556) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 1071950177185185834) (lf 132507191861423) (lf 132507191861423)) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 6715398554930970476572) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639541) (lf 74774575497224) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 1107976775717404694) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663447738) (lf 1108015258625015916) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 6107144219) (lf 8043681222930297585694) (lf 6107144219) (lf 6107144219)) (node (lf 12819226783) (lf 7231862344203410636812) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 108859436351514) (lf 1056857) (lf 1056857)) (lf 3293461)) (node (node (lf 57727112241161) (lf 738678858701897736) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 7231889366900686536718) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 9224443983734231646244) (lf 16846282987) (lf 16846282987)) (lf 3195219)) (node (node (lf 1433647) (lf 137449758998554) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 135247849275412) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 891820483862380612) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 8043492064049366286352))) (node (node (node (lf 43433863553039) (lf 9371783744745506291740) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576050203) (lf 765686708946944008) (lf 34638576050203) (lf 34638576050203)) (node (lf 137453853442267) (lf 1062960569982205974) (lf 137453853442267) (lf 137453853442267)) (lf 114852675792886373586534460)) (node (node (lf 120958896832669) (lf 8855419032465845207080) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548473) (lf 8560172032700990390284) (lf 1548473) (lf 1548473)) (node (lf 1925349) (lf 129750157590554) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 128104447385737) (lf 882794047046451212) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593524939) (lf 891790799330131982) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104127639757) (lf 9076707902657212792870) (lf 139104127639757) (lf 139104127639757)) (lf 3309929)) (node (node (lf 131403384938639) (lf 1071950180607967274) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1107978974740693012) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 8560199086184591867974) (lf 8389599349) (lf 8389599349)) (lf 8043483061248158040088))) (node (node (node (lf 82209907429036952849072136) (lf 6862945487022662680606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 1062924286098554888) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 1126035154961088534) (lf 14832853149) (lf 14832853149)) (lf 140204578889919)) (node (node (lf 1319071) (lf 8043744286519220420662) (lf 1319071) (lf 1319071)) (node (lf 125358017413317) (lf 9076842996352382992396) (lf 125358017413317) (lf 125358017413317)) (node (lf 16040911015) (lf 765702102109732900) (lf 16040911015) (lf 16040911015)) (lf 3522861)) (node (node (lf 102266259734699) (lf 1062938032275816462) (lf 102266259734699) (lf 102266259734699)) (node (lf 112713566560397) (lf 9076842997451894620174) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 882798990956462122) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375481)) (node (node (lf 11879702673) (lf 111061479604298) (lf 11879702673) (lf 11879702673)) (node (lf 120960776315076) (lf 135247849734164) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775308983) (lf 1044946171204354122) (lf 136905775308983) (lf 136905775308983)) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 40134926082057) (lf 8855401009271242670104) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 1157560357721391178) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 130849669234708) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 1126010965704982602) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7674638256168252850316) (lf 6715398556030482104350) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 9224479997138087886856) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1044925280483049498) (lf 14832738461) (lf 14832738461)) (lf 9445881521099197104318)) (node (node (lf 160531650773029) (lf 8043699252721969889338) (lf 160531650773029) (lf 160531650773029)) (node (lf 179225630408775) (lf 1125976880844800012) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 24741897609229) (lf 10804740116) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 1071934784425279502) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 891806190211219498) (lf 69826438094895) (lf 69826438094895)) (lf 3506553))) (node (node (node (lf 352271) (lf 9297870667660967264284) (lf 352271) (lf 352271)) (node (lf 12416639143) (lf 137449758998644) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 90165456699414) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 1126029657402867794) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252200188107210772) (lf 7379535385880762466334) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 738667307118837772) (lf 4228309023) (lf 4228309023)) (node (lf 14967038159) (lf 1125993373518610458) (lf 14967038159) (lf 14967038159)) (lf 3211529)) (node (node (lf 100617059377319) (lf 8043744296414825070664) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 1125977980355690510) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 1062939679261343780) (lf 132506789159081) (lf 132506789159081)) (lf 3293511)) (node (node (lf 130304007577741) (lf 108862456250394) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 135247849242644) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 9076843012845057409066) (lf 140203773452463) (lf 140203773452463)) (lf 7895891089861657165840))) (node (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 74774575529992) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 1071950177184858134) (lf 52232909840411) (lf 52232909840411)) (lf 68727732084845)) (node (node (lf 6107389979) (lf 8043744273325080887326) (lf 6107389979) (lf 6107389979)) (node (lf 516153) (lf 9076536751577721241612) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 1107996566926999578) (lf 2105567) (lf 2105567)) (lf 3424537)) (node (node (lf 97318121824421) (lf 1044923633363648520) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 765690009763528718) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 765703203903062054) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 131403519221931) (lf 1044925284308811812) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125265038) (lf 90167738400788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 909834884653596740) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 8043618164838932889616))) (node (node (node (lf 113810124972175) (lf 7896161312436369653788) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845873339) (lf 882780299258789896) (lf 16845873339) (lf 16845873339)) (node (lf 6241869901) (lf 130849266352150) (lf 6241869901) (lf 6241869901)) (lf 9445872513899808129212)) (node (node (lf 34636696870927) (lf 7896026214343152943150) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 9224263826554996965388) (lf 1450145) (lf 1450145)) (node (lf 15638241445) (lf 1126030756914511898) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 8560081976655523119240) (lf 1044923633632083980) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 8707773007988211138574) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 1125991174495682598) (lf 132507057823917) (lf 132507057823917)) (lf 3162479)) (node (node (lf 8781505959783715651726) (lf 909834887673495620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 909835981346619412) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 1071965570347974726) (lf 68727597867061) (lf 68727597867061)) (lf 8043492068447412797464)))) (node (node (node (node (lf 1188989886728962057) (lf 6420178592157042720796) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1499317) (lf 135250735710290) (lf 1499317) (lf 1499317)) (node (lf 47834326425623) (lf 90162369609750) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1062960570519355466) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 8043564129339985739806) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 639588118403596300) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 765703198936973338) (lf 6376087631) (lf 6376087631)) (lf 1056889)) (node (node (lf 125905692598437) (lf 8043744288718243676218) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 78073110364174) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098120) (lf 9076680879959936892964) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522881)) (node (node (lf 90673421238059478307651596) (lf 135250735710228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1125977980356427790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740299874350) (lf 8560199070791429079082) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375485))) (node (node (node (lf 614443) (lf 8855193845887406506012) (lf 614443) (lf 614443)) (node (lf 16577454263) (lf 639585919380340744) (lf 16577454263) (lf 16577454263)) (node (lf 14564384969) (lf 90167738400790) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 135247850012754) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101165808427144) (lf 7896044219945569435678) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325111) (lf 76971317084172) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 107759924707354) (lf 14966972575) (lf 14966972575)) (lf 3375377)) (node (node (lf 1035927981531660455) (lf 88520082333708) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906183) (lf 738668409717555214) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150634525732254580904) (lf 1125990074984054820) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244363)) (node (node (lf 130304812884109) (lf 127554154201114) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717255) (lf 107756703137812) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017710) (lf 9224434979833511772202) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 8043483056850111528976))) (node (node (node (lf 112161730035853) (lf 7600896313666168111132) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 7453223270889304653832) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 107757643005974) (lf 67626072694811) (lf 67626072694811)) (lf 68727732019261)) (node (node (lf 51129237069845) (lf 9150566932148176764958) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 7453250294686092181516) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 130849266352154) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 97318121824393) (lf 1107974028146950152) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302231115) (lf 7453367389375915655182) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 882796794214907942) (lf 62129722466349) (lf 62129722466349)) (lf 3440993)) (node (node (lf 105015105904807) (lf 1044926383820439590) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 91264968343572) (lf 7583965261) (lf 7583965261)) (node (lf 9445818463007429755056) (lf 1126007667170099268) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8043708236831480463376))) (node (node (node (lf 113261375783055) (lf 8855401011470265925660) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001528610987) (lf 891787500795248648) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 1062977062656868374) (lf 6241820701) (lf 6241820701)) (lf 69827243663423)) (node (node (lf 122056529404046) (lf 8043708253324154880046) (lf 122056529404046) (lf 122056529404046)) (node (lf 178126521434181) (lf 1044912086343893004) (lf 178126521434181) (lf 178126521434181)) (node (lf 1062977070777794724) (lf 7231871364596804927524) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424553)) (node (node (lf 1400875) (lf 88520215658510) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1044913185855520782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 1071947978564812838) (lf 139104127590605) (lf 139104127590605)) (lf 3408241)) (node (node (lf 7583703087) (lf 909835987185123398) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 111056177938452) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 1044943972986585158) (lf 8523817079) (lf 8523817079)) (lf 7895963151853741735960)))) (node (node (node (node (lf 109962438246537) (lf 7379409283991684235292) (lf 109962438246537) (lf 109962438246537)) (node (lf 1482805) (lf 1071984265468428392) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 5503139862) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445145505848) (lf 1126010965705261130) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30238650343447) (lf 7896017198347805163550) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 765688905285664780) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1107976775717404698) (lf 6376054815) (lf 6376054815)) (lf 2105593)) (node (node (lf 125356406538405) (lf 9298140900131284402234) (lf 125356406538405) (lf 125356406538405)) (node (lf 126458200178887) (lf 78073110380558) (lf 126458200178887) (lf 126458200178887)) (node (lf 132506789404873) (lf 8781541981979301953572) (lf 132506789404873) (lf 132506789404873)) (lf 3227973)) (node (node (lf 130304007577771) (lf 129753177489430) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556295) (lf 91262015422484) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058031) (lf 9224281857446180896810) (lf 132507192058031) (lf 132507192058031)) (lf 3473789))) (node (node (node (lf 3020136461) (lf 8855211860285916020764) (lf 3020136461) (lf 3020136461)) (node (lf 3825655833) (lf 909801896485748744) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 1062940778772611094) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 1108013059601760360) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 76973598785548) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 108857154650138) (lf 778321) (lf 778321)) (lf 3522833)) (node (node (lf 1384489) (lf 725157614459142152) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 747675608972312590) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 1062939679798427684) (lf 16846266603) (lf 16846266603)) (lf 3539277)) (node (node (lf 8707709976289488486540) (lf 17247928346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717199) (lf 129749620047892) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 1107978974741299242) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7379409277394614468624))) (node (node (node (lf 5301739535) (lf 8855274910680699322396) (lf 5301739535) (lf 5301739535)) (node (lf 16711622809) (lf 747672310437429256) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 108859436351510) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736230924) (lf 7896026211044618059816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 9224137725765430362124) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 127551134302234) (lf 1712289) (lf 1712289)) (lf 3178789)) (node (node (lf 128104447402121) (lf 88520081457164) (lf 128104447402121) (lf 128104447402121)) (node (lf 129206509478091) (lf 9076680867865308987406) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441399271468) (lf 909818389697478694) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539297)) (node (node (lf 131404458746027) (lf 93469293559850) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448525) (lf 909820588183601172) (lf 14027448525) (lf 14027448525)) (node (lf 1007735) (lf 1126007667170377796) (lf 1007735) (lf 1007735)) (lf 6198808653873847435288))) (node (node (node (lf 44533509398537) (lf 9298140883638609985564) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124077) (lf 909801899304763400) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 130849669234710) (lf 14832853205) (lf 14832853205)) (lf 115457138711704186097745982)) (node (node (lf 270365) (lf 9298113875234985246772) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 1107962482066604044) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 9076545771971115532324) (lf 15638257831) (lf 15638257831)) (lf 3391789)) (node (node (lf 129204361732267) (lf 909815644944941070) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1107963581578231822) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 9224480013630762303526) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506545)) (node (node (lf 7583703057) (lf 1071965573770756166) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 129749620506644) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 1107994367904088134) (lf 140204444672215) (lf 140204444672215)) (lf 7896017195049270280216)))) (node (node (node (node (lf 221197) (lf 7895918118056491204636) (lf 221197) (lf 221197)) (node (lf 103366442524836) (lf 129753177555052) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568621101254) (lf 137447140966422) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153058410315055288) (lf 1108013059601662034) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1252047979033067543) (lf 8043600158137004769310) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341807) (lf 738667307118805004) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 1062942977795899418) (lf 14967070935) (lf 14967070935)) (lf 3482023)) (node (node (lf 1324087980348211239) (lf 7896161336625625464904) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 909805195020681230) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 8781559996377811468324) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 103915460059277) (lf 90170758299674) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271330831) (lf 5503107092) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773485263) (lf 93466273660970) (lf 140203773485263) (lf 140203773485263)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 6862972507520915324956) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541145) (lf 738665108095582216) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 882798990016725014) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 1126029657402933356) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738724379) (lf 8043699237328807100446) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 7305649320498383061004) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 1126008766681628698) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326229)) (node (node (lf 57728185999397) (lf 747686057956655112) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 7305676343195658960910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1107975676206415908) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 61026049810471) (lf 747687708901818404) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 137447140966420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 8560181070686570725444) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8855148803294062952464))) (node (node (node (lf 3154370575) (lf 7822320292945868685340) (lf 3154370575) (lf 3154370575)) (node (lf 67624193450011) (lf 765686711228645384) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967399051466) (lf 111058459639830) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 139105067049149)) (node (node (lf 990895282853224588) (lf 9372080988917983051816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 882782500563746828) (lf 1548465) (lf 1548465)) (node (lf 1925351) (lf 1108015258624950298) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 128104984289417) (lf 891801246301208588) (lf 128104984289417) (lf 128104984289417)) (node (lf 128656686547147) (lf 9076689875064563744782) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104127639725) (lf 1044926379995054118) (lf 139104127639725) (lf 139104127639725)) (lf 3342697)) (node (node (lf 131404458745999) (lf 93469293838378) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 1125993373518610452) (lf 14027432137) (lf 14027432137)) (node (lf 8121131093) (lf 909835984165224518) (lf 8121131093) (lf 8121131093)) (lf 6198817661073102192664))) (node (node (node (lf 82209907429036952849055752) (lf 7895963155152276619294) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 1071931485487513608) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 765702099425329178) (lf 14832804045) (lf 14832804045)) (lf 140204578824415)) (node (node (lf 1319069) (lf 8855401025763917086774) (lf 1319069) (lf 1319069)) (node (lf 125358554284229) (lf 9224416948942327840780) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577781959) (lf 8781415881189735350308) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 128654538801323) (lf 1071945231530573838) (lf 128654538801323) (lf 128654538801323)) (node (lf 121509793849485) (lf 9224416950041839468558) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007367613317292) (lf 8560172049193664806954) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408249)) (node (node (lf 16174686383) (lf 1044946175029739594) (lf 16174686383) (lf 16174686383)) (node (lf 14765719765) (lf 137447141425172) (lf 14765719765) (lf 14765719765)) (node (lf 140204310323415) (lf 1062960569982271562) (lf 140204310323415) (lf 140204310323415)) (lf 9371765728147973521432))))))
set_option maxRecDepth 524288 in
private def p26662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1caa398c7930e6100c63cf80308d771db435d474f8ef61d923a6c78d0eb51a9e3c686a68e971e2c3ac44bf8eae12fa386c751097d1c2e3a784be8d5b1d3425f46958e9612fa169c70d05a51a4e38582d280631ab4018407d81f601f21a2c6930689120634a84809dcf040c7824ec582023bc2752c28b1d491e0607d8ee68d331a44762408b8206022a044c1030111021e081808681b703fc06d40d981fe0362078c0fd01e1173634c85cc8b971a642e545c98d3217222e3c6990b8d02c608080b08167040405946698d2a19a2311c6970c451a2634986888c431a5c310461f8d2e187a079c0fd01e51a1e34986868d0b1a4c34246838d261a0a333c6950ccd199634a86648cc71a5433146618d2a1982377c7830ddd1c3e16984bf0f021c3a382c70505a53c9e16987110e1d3c9627d83bd062d0f26040804c8787020403641eb879213141e141e583ca0b640f548f78c8e0fe410c88f69e4703844604f219c9e1b6278fc1d100e53c7629d81a103013c6e76383089e33074409a4f179d920c1a46ec5bb11b93c56208830a9e2704f40914f1186161634488c76b0e4521c643880b712211dae3bd876a9e1f1b9438a47698f1a1da2786c9d902493c2e26d82fc8c4f189c48b491d86360bb23e2c91b0f7a01943e2491b80b6017444748eb91d624742c2891a8f93222c3e44f0981ee023c11f80aa9e0f00140f8803d1db53c161018086868b128c34443438686134c1a24f0387be11e426c45bf8d2216fa0f7c1ef0b791206240866481bf03fc06f4ea582ea3a92780c2870cb53b3e2728ece9dff13a417e4efd89d20c0277dc4c1098a0e3a77cc42f094e0f6426c4ef785c60b5c28184fb03d13bd607d803f08e6035a779c0f7050600f406b46b3848610ac25f86b3014d3bc621980b29ddf1bb40914eed83a2060a362c6c505dd090612081449dd70df40254ee9811e11bc2bf46b58eaa1ad2773c1f707aa01ea1a6c4670699246619682fc8dab1d5436a487989ea0d2242ec54709c11ece3d9887910ba031441447b38f6622e405c89189cb30bcc1c9483b9cb217023e0c32d002d1ece05f80b711a5010e41d87b300861f0241dc03f008220ea75fc28708ea196475f86149dcb139c771c4f309c13b8627683009dbf13b417f4edd81f211d40468ed68de31dd4378457f81f215fa363c7830d8d1c2638482d29db703e4055807f1db31b1c3c186b08dff1e7c37f46cb8eaa1b2a76bc28701ad3b0e2f38ec29dab12fc359c6c70f061d3a34fc69f0d6515fe055857f01ad3b4e02581ba8dc31b841774ecf86760bf23b9c2f10d6f1b8408446a38d461ada367c2ed0d8b1b84083457f8d9e1e4c362457b8d3e1dca299c57f09ba15ea298c53309b614c2192cecf06493b46082821e9d9f0bac2024ecd82ba0452765c3091d930bbc763c7130e3d3b160fb83d50b813b0e140865c9d830a1c23a86190cba3afe3bf87918f261e4238dce5502451b8636f86cd8e921c6a34dc6e10d360bc22dac6a30d9916ce2da84df0b653af627c85ac9d7713ec18b473d8dc61a963c586a48ddb1bb439e83089d7308640854eb78d2612b426c4eb58a4a188a759ceb304f609dc41c4eb390620a1442d456f8ade1382758c10d043d3ab625f8ead0ce93abe23e8eaa9d5b1e743a54eab85260372749c6971d253aa614680dd81fe0372753c4ed022d3a960fc81b687830f642508e9f078213641aa8ea3886a0c022e7c69907ca173a263c4c709920ba228dc51b0a421382750c6990b9d3a7e23b847906011c1e38382d2917716ec2c643c187b20f0426c488b9176017402d888a917722ec02c88ea9d3b13dc09a4e9b9d360b4a077c0fd01dd0f0619483c08f031a8c3ab469d8d3a1e0237bc7930ded1d4e29f84e08d431a843a984be8aa30a14238855103220dcc37d87358eaa1cd274dc7050f3b1e7c3ce4e9989ca0bfa74bc1cf030509b6136822d04293a5628184e09d2714a43114e918a6e15e2747c54307110fee17983fa9d1b15142704e8b89c61382057c101015d03b607e80ec9d130bcc1a44e878a6e13823efc0fd02021f7a737c53d1cdd3a163208e838d2a12143344e818a0604d273fcbd91cfb17545ed4d239a4617446904e7b85ea138273cc53d1cef13f42704e758a060c5a739c0fd056603b2738c53d1cd539be27d84e09cdb1504735c4f909c139a60de8e5e9ccf13b42704e658a8e0d8a731c67909f2183272fc5451cbd1c063cf87009cc314fc1b14e5f84e2060a1b7c53d09c10d361a6836e9cbb1e4c3674e5b8d2216fc72cc2d30ee61dd43854e57835a04623b0c19b00911d063cf87408e731e7c39c46e98f161d82360c6e90eda1b02393c7490e4d395636b86e28d371a6c38e4e538d361bb24ecc6ed06161cf634d87288e431c843c6873c8e5f1dec39749b78d361b82267c4cf0d2a1a4c31e8271136e26b401589d893c30df418049b7899e1a54349863d04e217544f0802b136d1cee389873a8d731e2c35c473f8eda1cfa728c31b060d281e06580948daf1e2c36b4a03810201ba4ddc6e50241133e34a86930a8626ec267863e8e271e2c38944cf899e131c22d49bb8a86137c34b86930426181c4dd8a070ba2280a4ddc4df0d261a5c1098607005a26ec2e889b69c9f1e3439046f58ef61bd2372c78d0dc939361cb830a9c9714043034e49824e0592723c30d067d) (q (ReplayFast.packedGroup 6 0x120281fc6cd0eb940f61d8835e9e870c5c2d885b30a7a0aea2e7c5cf1e863a8281dc5031f720c5c21783488f0713f43c1503989ee14b281bc50109c140d629f83b706bd40ce1fc82ef2063024c817c6bf0e3940b627b8132a057122406e502987b6171a813c19b030140963318669098211ec344864281e70b0425880f2a047073c174501f8336407a810c3db1f7a05fc0c9819d1d41407e0bf81811f523fe280ec1fd00d2021a80dc255022540660cd819d0725405e25186390d0940562a39013857e0ad40c14ffd887610dc76f4fc78a8e0adc7e34f65857e3d927f9c4ed0a8e3fcc08c811503020a247fe5011851e0602807c547200f401c1af500d8b5a16dc805c1ff1d41402624f84d9085e10b476f4ef99df2129c76f842d09b1401e2768ee106c20bf421a84a108ee0f6426c50058a8e0d7c732900386260c5c781c49f1e053fe60cd8f811fde3fe408c5001837a05fa7fdc18102fe045408c8ff305123fea7fcc2891ff13ffe2a0817e9ffb151c7e6817f1ff70ac47fcc1fb05d13fde24380de9feb120c06f4ff38232093408a4ff182b6045a7f7c19b1f02093408c43e587ca17327f6c4fd03ba04d27f5c47f09b13fa608a8291022d0e460a68114871b0e44266838c9fcf181c30684310c453f9625686869fc70a3402446ab8d561c727f0c31d05d93d962568f649fbf02940074fdd83a2150427e8fd39fa63bb27edc183051605fa7ecc1c3041204c2781c42f1e0515e61c5857884d309a40c04fd786f20ca426c4fd58a06060c7e9c13102fe0abc1238fca9fa3060c7e5817e9f9f12bc25885b69f9b151c0c04fcb84020a2c1744fc9826204b426f8fc7855e060a7e2c147032604c426f817e8297040c080814b00253f0e08180fd1f8307440354fbf86ca0bc22bbc5770af20a5424286649f7b0f6c2ce81ff0b993eee18d8513060e1c9c3ae4fb98a060c4a7dbc3e50b8d181627c86790c093ed615984a501e13ece04083c900963a4e14b80dc8bf7150c1b0424b84963cd431185fb1d15098612a8e9281ab11d43c88e5d0dee196c06a8261031d08f611e85e70c290aee25482bb0c061a127d8c547030605fc14582030375184e1bd8612887f10fc21986089f5f10fc05945938ab6164c2e54fad887e188a7d5c38505f93ea60bf82b103013e9e027804b04060222745c5371d153d3e0aa822b0265133e2678f4e9e07133c7814ef9899e3be21e0c4cf0781136626784d885d3133c1744fa58b9a171c0ff8197832e05fa7d1c441072a0d8a7d0c365072a0d7a7cfcf9311a1216e05c885a8d6f1adc1774ec38a263b0c2aa4f9d87620d8a756c49d055a3ab2442c49d055a1c3a3edc81f012e1f6a431c863117e02dc4834883901a221405f88829f37020400a4f9981aa1e0434f86d29f2f16fc2bd87849ddf10441118eee90f721ec46b80990fd93e5636682ee9f27245c05b88769f230ffc17d4f8f8d3a1c2a7c6c50709dd3e2e18c82ee9f131d3c2aa4f87837e3c427c2c8af113a026c3f248b98c5222e27c1c37d06bd1486009852100293e060cd81149eff17bc33a4f7d827604827bdc21902113de638b86f502e53dde0d0838a9eeb0e547864f739ca61d7a514c53509c1228629d84e0899f22842674a0d87623da2267ca0d099e28a2450c5d3099e22827b8ce5f08b93dbe29d81a102fd284e3c886ac941b176c50648a18baa284a3fdc7fb013222827b6c3071ed71aac3944f698a720e041af4f6786360bb476383068cdf13ac27046138a720d7a07bc1f707aa0a1c23a80f70f321ddc32d865d0b7a1704309866f05a53d962d586889ec70a5c0db4f61844e05540994f5f83ca079c0fd81329ebb01cc0368f5b83fa022a7acc20f02253d5e25683be9eab1e443834f5389e21382761c1851d853d4607880729e9f0a440fc82e89e9b13ec18949658c8618f423d8f3692c725944b182e8935b26b44d582e89e970f847504f4987e62f427a3c4390165081610285ca9e8b16e42894f4387b60c4a74dce9b0ced3d06126816a9e7f0f8c7734f3d86763a621d4c3a91e513cee320863d05760d1279cc6430c760a3c3344f37852a19a279ac24b0c3d3cce02581f9052e06ca798c3db0b953cbe2dd851282a305440984f2d84460492795c32d05fd3ca619383129e1313d419583129e0f04e40834f0589ea0cac18a4f0184aa10c430f4ef189ca1382774c77b0c793b5e18f83089d8704dc08a4ec18c8a155a75fc3e301113ad633f85ac8eff1dfc3c886588f3f06243c6479386ce0fd4178478d8282041a3c5c407072a0c5a3c1c1dd02611dee14c86688eeb1a843d1473b8e760bc23b6c32d00291d962de875b8af61c323acc3d31e0d1ace3468ebe81f303e435947578d1a3b023aac4271dd11d462138f0883df1a440f747498d1a3c02396c68f1d851c4607b8ed68d2f1a5c75a46198d1e186230bc68f0c2d035607b80d481af03dc06b46758d1619d233bc68b0ced19c634586708ce71a2c339407981f601e230ac68f0c29195e346865680ff03ec03f407b81f601ea2e0c6910b8102ae07c80aa814f03e405340a981f202a232cc68d0cb11976346865c8cab1a3432a465b8d1a196a2dec6910b791bf638886fc8e071d5439646bf8e061afa355c7030d551b0e3a486c28d7b1d2435e46a98e921aa2399c7750e651be63ba86f88e871e0c3a1472b8f06) (ReplayFast.packedGroup 6 0x1e1c3bb8ea10c2a191c2de88b30172215a12dc62509920b6c31386870b021a142f684d105c2199c08180fd01ea135c1738101092e3a843ee825b11621f1c48b8801122a244c3468287048610ac0fb83d50c921a8c2da8f2701ce038c41ec7810196029a12dc10301fa03d412d825f212e02dc46788d10f7a20f446647dd820603d407f810110aa21dc43a87af0fba21cc12d825f107b1a34121842b03ee0f5479386498f121de430a86470b79125e31284c905b6189c34285ed0d0e1344170866701fa03fc283909504b6097c32484970c9b21d405b88ce892f425c2f6810301ea03fc34782430856185c3be87850f121bfc2bd8f270c9a3e3c50f80b70936125c07287af10ca21b411281ed0b56180c41e4a1f8b02040c07e87bd1db207b4466859b111d19362c0810301fa193405b87bd1db20f344668599118119362c0810301fe1ebc76c83cd10e61664432464989a20b84312866701fa03fc84c88770c92193450f5099816e11d4468509781fa03fc08087e7016e1f727c7c68f048610ac7c78616a12b160408180fd01ea03fc08088b10f8e245c42a8801122a1a3423a82430856185c3c287870af63b6448985991212126c1e686a0a127135c17385251d41189e07e80ff0c4e1eca848c07d0d3e1a4a313c4d105c21894333908f211a189a847c0fd01fe18bc3158f9ea11b03f407f862910b7216c45b4ed3820603fc17082e71da50dae4d4895906d626c2731c23109fa19e4303813304aa13f411886790c0e398c21886230a7a147c270508b86fa3e0c1b0903d07820bf2844c2bf0b4e07a42808688a10f07e40dd5081a1022f1c1fa8d0c9d2711f47495085895e03c416a82d705720acc841c21f042942061f983f7178541fe5288a538baa294a83ec265030141ee0e88130a0f3059c0b682471e3116c62a085b0a0ef10942f28614a0eb12ac078506f8032022282bc54706bd09461288622a0a30dec1b04f718a8207640c14f399d763c0c7a64ec9862a0f6418b4ebd8a6e190a182cec90609276e1b083d706c527063a686d893430cb418a499f87ea3c5a4c1c1d5038a0ba24b9c37d06b921e626184c5062e21e4188435186a20bc2481c5431e711b762a281830c8607540ec86888d771aec36e48c989be0d7c2d481828c27184c25083608fb713cc778405589a2132402a845a8e4b13d419584e50a59017e26b84d10712414a02ad051020603fc220805506aa1f6c392804b12060074464844120a201541aa87db0e4a03fc081804b00be240a4abc1e300d525562ea899a92070fbc1ca8957081e1c82392d051020603fc3928eeb12e601541aa87251dc2040c07f8eeb0fb60c0c26a84d71dfa0bec180831909ca0d1c3dc8021072a0b9408180fd05ce41bc183813702ca1c7c7e086d71382276c0c681068e4b1f6c02a835520a21104481805f0e49240e02a835512051c961ca810301fe1c94207804b12ad1c86185872107d91c9608180ff0096257418587250e7e0fb41fa895480bf1f6c02a8021003e0c0c1ca905109aa132408180fd0832268c4c88fc1081e017c4d08f0d037a260a3edc7db00aa0d541ad903d1207414c3dc47db80aa0d54829895f003e269a3dcc90311910156838805480c319e475e40558fb61ee402a897b004a26ba02ac10301fe015477580611193254c00f897080c3015408180ff1dd6240a02ac8c920a2018400e905100aa25ce2ea896880ab040c07f8f690ec20152030c5d51301015601289a5004a1f6c1af836500aa0bb418c8321119624ea02ac055004a1f6c3dc84d705ce3a8438a86e50ed2267c4d88f7d00c2268447f89b29207007401289588f7f176c4b64061820603f42dd88bb00c2015c3df48ff89fa074c2d848cb8206040400a48c9a0ae25cc01589708fb7040c07f854706b241c4025806380c6256c01389528f7341443dc85d90fb5201e07e810111fe232404b8806901303f408089031196025c4044983899213447b889a28fb741c44c1802513711ee61af84f320e6416482885d5130200944da41b985c20b9c0d9905a80c7008400e897280bf040c07e80ff020206e202ac10301fa017c03180550f7106e63ed8035037141ce26b84d11de213842718392a0e3040c07e806ca0a3414417282e105ce0b6c4d5801f12c541be0818101002541b608180fd20d70ec40365051a0a241a64bc80251355419e4c285d3130141964de85d31369418e32389b4a0a3416482850619caa041a82fc1390d9d416608180fd01fe4164025505d934e0c7449d505b820603fc024505986aa01b282bc025004e268a4eac9d5005e00a44b949d593aa009c4bb5055805225c2829c10301fe012a828c9fd005a26aa827d04f13aa00ac4d4504f805a413601789a2a097040c07e806aa0931b1c3845047850e1962048c7130dae0bbc0488108926b040c08081370006006c49a5045811e023435b494186420c6c4a0501d84ce18f2773c3dd20390916126824502651eee1fc83210c220bbc81f85148f4f004c00c83e71dcd06e63dd80970f4d06d60da82df03713d4e2718f52a0870064009842f07ce1362728c39d1ca13b660fb83d50b7d1086121842b01523b6403e441d8842130c20e5041848e07ec093816a9e17090c30a448186fa3c2a0d5c435085a0c520d4c60d0c0e105431141a58356069417441a3834606a41744295852a))) (q (q (ReplayFast.packedGroup 6 0xc33486231f26141c29184750e920514489810507aa153403f88e3006606ea339c2250de21b2412086728de303f445880ff055a0a9c3d985f911f51b2607f822510aa03f445882e109a20a1c345c6691f2519ce080880101fe215408187c709aa03d4169865704c2241232bc6cb0d6a10a4238424182061f1c0fa81f711b2424c489422580ee040c07e80f501fe425c11280b704f21ef412084b5097a108c214842b118e22f4467841308861ecc2fb86511e4e07d40fb88810c4e2332328c4d501fa08fc13088808bef135417287a50cea17b430f444389aa0b942fb861e882703f407f829d0546227c131c5f90f65090607e8225016e040c3de8279212e01dc17280f501fe0b841318881000607d411f84130f661944466869107aa0a8414e889f0bf2233c28584431db601fc04686b111321bbc7688240888708fc0fa800301fa03fc17082e7006600f40658883015606ec36481050de20902150c23f03ea000c16982a10d6a110a328c10301fa1ef407a84d705ce172c2cc8499118201c444783cd12360a7c49890908827425c11f810301fa02dc3de81f5000609e407a84d705ce1a2c15182a11e4e0b4c06587a50d6a01fc25b83d50cee23342c085ca84c703f411280b702061ef484b807701ea03fc17084d10826098c16382370486227c4679093119a0f542fc87b30c9617b42fe88c7092a19d43d186a10cd24262325c4d51e6917e626a85f91e69098e11280b701fa01dc07f8263053e0a74151888f113e1ecc093864f11a2192c2d0865109920b6c32086848ca303f42f685f9119e1774359464b89920b9c16d864a8c9f0b8426886688c971a1c0f185938a8a190224cc4d705ce166c2e54263844a02dc209810301fa1ef403b80f501fe0b8426b84d105ce098c0f881ed03ee220c44788cd0b26172c31385810b3a166c45e88c10f66190c1e984990cce19dc84c877484c7089405b8413020603f43de8279212e135407a870905a61b1c35a8471117a098c13088ce84c7089405b80fd212e040c3de80f5082609e438486c705a61ad423888bd0c4e233438287011e4e1e6c17084d10cd2089413c80b700ee03f407f82e105ce426446887490cb2179c2a68899110604340d9816f04c5189e26b82e70a4e3a82238c00507a611b60558443819601fa209c0fd0d221a3c4669093119d0fee2a184e0844b03fc17084d1044a19a443b42a1800607d482480aa84b700041a3422581fa03fc41082a102061ebc84b84d70c8a09ec1128875048610ac12d863f07f6141c20981f103da07dc41a884110e6166c10244138856090c34680f51e4e1e242ee861887f71914121842b04b618fc34680ff02061ebc26480f509ae0b9c16d8ea110e607dc1ea8f270f120fec30b8e5b0bda160434443fb8f3603fc17384d71d4221cc322863f00ee03f4268850910c20fec32b865b0bca11c4434886305e63a3c32043fb81fe0b9c26b8ea110e61424430879b0f1203f403b854b10c60fec2ee865887f710ac26a84c901fe135c26882db0ca211b478588690bda0bcc3448389067e0ebc730425b8d1a03fc08187af01fa208403b84c901ea135c17382db1442096c34287b3093a0fec2838ea110e607dc2dd8e9a87f703f407f8821093a1a3408187af01ea0fec43981f707aa3c9c38787890ca218621fdc0fd01fe208424e868d02061ebc07a84d705ce172c2c086770f421e8c3d2869d1e4e18640f6865110821a842ce83cd10c9096e34680ff02061ebc03b80fd01ea135c2f6825b0a0e185c3be87890f3a3c9c0f881ed03ee20d44208873040a166c2c086730f65096e2f6807714421a3407f81030f5e135407e80f509ae13441738ea1143621cc0fb85090a963c9c43088630f1241dc1fd8868844b191484b84d505ca089431f862300ee03fc08187af04b62544002800310c214a4416425b8206040446585290025089632284c905b6089434486850a7a1902112c27b0d1a03f407f88210542040c3d7909700ee03d426b82e70bda17e44248097046e267433c85cb10e607dc38286ff044901de26480ff05c2134416d86250cce189c342825b0bf217dc03b864b212e104c05b8f9310da110c424441381fa134417086250cce234444f88c70136104a325c0fd09a20b8431286671162245c48788fb08870274209c9970c8e266a03bc62509920b6c34285ed0d0e1344170866701fa03d40808443089e112416584970fba1a3403b80b90c923e1445784230e161d0c20940778d1a03f408180f501fe20543d6884710a6025c11b82a70846104c4cb87450e82193c2da87050d2a01dc05442cb81fa03fc325425b8c4e134417086250cce03f407f825b0596192e06280bf0c5a209a165c62509920b6c34285ed0d0e040c07f88590596192c32480b90f5a0f541e688570b32213a325c4970856090c26882e10c4a199c3ee868d0892110c08180f501fe135c1738f8f0d42141c3c38ea10c2a192c38787d901721eb40fb88568fb3040c07e87b503ee22ca165c4d105c2189433387dd092e132416d86870b021a142f687d90595216607e80ff116a02e442c47dd81fa03fc42d47d9820603fc32480b905521eb441f83d50b36215a324c10301fa1ed41ea83cd11661664455449781fa03fc08087d901721f92165c2c9058e0b2c224844301fa03d407f84d705ce10ac7c786a10a0e) (ReplayFast.packedGroup 6 0x16e44d182e705c217ac0db81b30bba03fc0818eeb09aa135c080906d1f36004c0ae833e8bd701dc2dc89a320b600844ac45dd804e25c2112c10301fa0892229c4690c5a114a2dcc4d100ee0b8433489b50b26174c4de449989aa040c07f84d71dd60d8c1d7833e86d70dac11dc07704761a2a213c4270c5a18ac4694427917222c21b5c077137a26c483180fd00ee26f426882e10cce234431888b68483012c1b5423b8a86151482689a8844b06f40354143903e204c04d8999132e16ec4ca40f981fe03f408087d5084610ac40f8443104901de03b80c701f103de07e80ff09aa13442f28405103901de07c8077020603f407a80ff05c2135c26882e7092e089440a87b50476050c42c824301ee12dc1ea83cd116622ac2e581450b3a19a42c087b311121f7415581ed050e3a6a07bc0f9092e050c42c842b048608ec07e80ff044a205423581030f6a01dc07a84d705ce109c3d984910d4212fc3d186a30b6a03dc2e585810cee0b24238846d114e000c313887c81ef03e424b814310b210ac07a80fd01fe089440a846b0476109c3d984910d421e643c387a3048601dc17084d1093203dc2c082410cee19c433382c50c2219643ee44998bde185a07bc0fd020608943da80f9092e03fc40a814310b210ac11d846b01ea109c3d9849111661a8403b82e109a219a407e80ff0f661f7431f80f70b762892213c0f9092e050c42c842b048608ec07e80ff044a205423584c901ea0b8426882db0b721a843c384270d1217b430a86690bba1f72213c23b01f2125c0a18859085603f407f8225102a11ac07a85b9097e16d435186a10f0e090c08187b509ae0b9c2f588ab084e3a8424c85070c9e222430c87dd03da01742f2847100f622b433988a6884f03f411285eb1156160411d80f9092e050c42c842b01fe205423580f50b7212fc2da86a30d2a1ce435087770486040c3da84d505ca135c17388b30fb2109c2df847108da142c453800110fa05b41a4834709da0c0c27d83a100ba22242d084e08bd7160411d80f9092e050c42c842b01fa03fc112881508d603d42dc84bf0b6a1a8c35087770486040c3da84d505ca135c17381450b3e169445987d9084e16fc238850b114e21f4236800102da399c1a4446d8b6a1a8c23645b981f2050c42c80fd01fe089403b82e109a20b9c2238445091e22ac0a288b30bd616e42cf85ab0b4a1a2c3338a2114361f742a681830a16220c270887d021e06ca364c0fd061a0ebc453850913fd1a2e17084d1093516e626482e109a20b6c34385b913f917ae11280fd01f2123c45581450fb21234457849702862164215824302061ed407f881509920b8426b84d105b6141c21386890d0e17b430b87870cae229c1868f570b73150c24dc6690c81109e28382250fb203f445980f9092e050c42c842b048603fc40a846b02061ed403b858109e2193c76c87dd0eee1dbc14386b50f221a2c3a485e50bce152c2a688ad112622a42f58882828b135c17385990b95050e11d80fd044a03e407f85b9028605142468491115e110c3d9423b81fa089417084d10d1a126a0a1c0fd044a03fc07c849700ee13541728427084610a445688af114e110c3d986730c4608ec3ec80fd1166110c2dc81030f6a132426b82e705b60404283852910fa000c11f807f0d621ad43778777028616fc08d85810b0a160c44488ab03c60c341df85470c86004c4a8467381fa040c3da80ff102a135c2688033007e3964454423b89ae0b9c11d45b981fa040c3da84d705ce0f541e988b3114e08ee2918ea0828b03e407e80ff044a205423581030f6a125c07a84d705ce1a8435684bf0f321bcc72e86a30b6a05144598ea12126148c43e88a703ea08fc238414581f203f407f8225102a11ac08187b5092e01dc26a82e505c2135c26885b903ee19cc33486230c3e1f7428384f30e92152c2a688a91106051445685eb112608ec76e84710066396445345eb81fa040c3da82e505c217ac019807f0006087c086887c8bd70b8426b84d105ce06ec1c984e7021a0bcc296414581fa040c3da80ff102a0b84173808f0bd61c44449803303760414086887d000608fc0a2467381fa03fc40a82e109a2411c24dc669116d090629e8642844b030c07cc0fd01fe089445880f91226090415682a90f661264474424181fe089442a80fd1162135c17380f91226172c3278f93050e11d42c081011002090448a842b048619cc08187c700ee03d424d87b3093a19dc3d187a50d423c9c1e681ed12121674474449b89ae0b9c2e581030f8e03f445880f509321664474890903da126c1e6870e8d171dfc30c40f9820208944008241122a19cc07f885502061f1c07e88b101ea0b8426880eb0d15039607283d503ee1c3c16980cf01a61ad4365878101c2029a072c1f701c903ae0fb842b04860a1c07c80e581d603a407282d30d6a1b2c41e40f9850e11d41ea81f70856090c38784bf01ce038c3518781019603e2120c673044a040440080ff10aa040c3e380fd116201dc26a82e501ea0b842688241047e08dc46c88fb212617e448987b307aa19a430f82611f2617b4482847508523ab2339c22501fa22c407f82e109a21a343454241844a1bc436482410202200407f885502061f1c07e88b100ee135417280f505c2134417382d30e0e1c2435a86570f221bbc482867311b2)) (q (ReplayFast.packedGroup 6 0x35c318865b084e16642cd891b1181035e08180fd0b72029c05b87bd04f2425c021854901fe15ac2b48883117e00f40c88ef3208a0dca06ac4b300a603f42dc80a7016e040c3de80430a92132407f84d705b616041cf88c1078a0f1c1a58539061a0c3c46384950f661a1c320856f117e00fc1b840cd81ea029c13c870701a63c9c3cd86930af61a7c08180fd0b7202dc3de80430a92132407f82db019a01ec259803d007e220c43185750ada18c4292865b044a189421385810d0d034e08180fd0b72029c05b87bd04f2010c2a480ff07a20f5443185250ad215b43188883007a0352066c6930e1e1a7c069807a814f0404400824b0c5a10ac34780d7019a040c3e380fd116216e402180f505c21344053891301d607dc1ea80e5122e039c07182a9054e199421088e90c5614dc0008003000a2364482851b2081029e07e88b10b72010c26480ff09ae0b9c16d80a7055a0aa43d988e90b361734343827f8d1203462798e8a814f0404400824b0c5a10ac34780d7014e033408187c70086152407a80ff09ae0b9c13f85070b9a034479382870f36238c01e896900a215a431884750cb903460808801049618b4215868f014e033408187c701fa22c42dc80430a9203d407f81f103da238c47480d10ada166c31889070f6611d432e83d1093a284a13fc68f0a921d5c30c89170f1215ac79381f111c5092e06b80a7019a040c3e38101100216e4021854909aa0b9407a86f11266188c283867312261a5c29188d90036000c4a640d782022004121862d046e18ac11f88d905a2010c26a82e505c2134434b824b1226199406b8630814f0404400804309aa0b8426882cf122e19940538237048618ac125862c814f1344080880109aa09fc08187c7059a238c0f880cd020220042dc80f5014e12f425c842b1de618b436a86f105a5029e02182e109a20b3c48b86650a6e040c3e382cd11c600f40f88101100216e426a80fd01fe135c3ac8905014e12ec239846f1db6218c486800100060bcc46c851b0691029e08187c70202200416688e30eb2241401e81f1019a03f445885b909aa03d4779857f0da21b5400186c711b2029c13080e30c5a1a3c16942cf8aa218b42f2890d0bce23d4080880104860b3c08187c7059a238c01e81f1019a16e4021854909aa0b9417084d1043e101408282f30322241432b86fa8aa3040c3e382cd11c607c406b89130d1a033408088010b72135417280f50c461bc434b852311b2241411f865705a50b3e08187c7059a238c0f880d7122600f4080880109aa0b9407f890700a20b3c31686230d2e148c49a88d8859f040c3e383d1059a238c01e81f109aa0b9417084d10bce179447a890d043e101408282eb0aa10b3608187c709aa0b9417080d10c620a1c0fa81f711b2244c34b862d0bce3ac447a428781a218c423a81030f8e03f445880430a92132426b80d7122615b448383d1007e0a1c34f873300f60dc4029805900b60d2c47489090b3a0f12143c1030f8e010c068863101ae244c2b68907019a040440084d509a21b4c77a827f811e0ffc48640d788ea1a3406681030f8e040440080fd116216e4021854909aa0b9407a80ff01d60f5431686230de2141c34c87770ef215ec35a8f270ce208dc46c862b04c217e448287b30852127438640d1819a040c3e381011002010c2b585751226241c01f847301a21b4c06b808f121a134426a83fe81a3040c3e383d503ee010c2a484c909ae1a7c399857b0f020dc42de805307360d2c2c083c5121103362dc8043059a0b3c14180d104fe033414388e311ea245c2b589130d16040c3e383d502022004021854909aa01fc76d86b508561ddc31685c10a0e0942345c8e30086157c47a81030f8e040440082e505ce0004001800511b22414086851b02d919ce0fb83d51075195623486548cb30f543ad86988a4b03f407f8873016e2332003c0fd01fe16e426482db0d0a1ecc26a82e50c42425c02181030202170c2928523003619cc32c8003000e1f32339c0fd01fe20b405b88808ce3000c11f807f01a23c9a32cc951129e19b44a5464d8a6a39aa316c5b90c5a2452318c5b901fa03fc7cf462d81fa03fc326462b8b7203f407f88fb113a02e4423462789fa1a222b7c5370add17ae29b8f528bbb13c477845b9936a0b9417082e705b617544d645979372175c4de4557820603f446087cf00b223ba229c3b71cc10dae337821e84830b9c16d81e109fa079a11dc4d705ce0b6c2cb85cd09ee078a112c1f70b7905ce0fb83d50ec901de29c838106c1010e11d8077137a13441708667008601dc07f89b109aa040c2688101136a191c3d887a9130e0ffc04787d0808701dc2dc8173044a26a41b282e109a20b6c1b0835d0a8614fc33389bd1fca414c4d189b1020603fc17082e712b206dc01f818b008620d43148838844b0d9408180ff069609020b9c0ff00ee26c42dc89a3020605cc0c2818b009225620b9c0770b72268c0b9802f135105ce07f8077136216e44d1836b02060b8417385eb036e00cc77589a50c4e24ec31584930bba0d2c029822520da269c7f087170dea1d3c0b985570aaa114c3c086a30e8d18ae03b80ff0c4e24ec4d881030b720b9c17085eb036e3bac4d280331346135426b802712e241b44d3905d06823f8443087170e9e155c2aa84751f3209e4482462780ee) (ReplayFast.packedGroup 6 0x1eb4249803f092e090c215868f099203f407a82db01d20f441e6884d109e15a43ee80e30c4a18a403c40e3817203fc08187ad01ea125c24981ed01d20f4442685690fba15b4759800303ea1524055865b01c61e5436380a883db03fc23484670fba15a442640e9800607d4069c0cd097e1a8c03e40ab820603fc3d6854901ea12ec1e8884d0ada15a475987dd1e4e1e6c32d403d807e16e400384970486010c26a810301fa03fc26887b5102a02ac43e800301d21ecc069824b07a20f5445488b30ada15a4441863f050600f44b68755070a101445640e981fa02ac43e81030f6a00fc00385b90086132416d80e907a20f5432488a911661a1c2ac85690c8103a624b80fd02061ed400181f501fe2054235824308561a3c2a484c901ea0b8426882db08da1e6c3bc84bf0892123c3a488ab0fba199406b88b301d6166413f40d78a161a62055c0fd02061ed42dc804301fe135c17380ab0fb207c40f68883111215b445483d101a603a42cd85cc8157001c07e80ff102a11ac08187b5007e16e424b824308561a3c021854901ea02ac3d9849101ae229c11d824b01a60f441ea83cd115222cc455856d0ad23ef444187dd11120a0c32d82ab1ea9034e2dc800701fa03fc3d9824b09222054235803f092e10ac34780430a9203d417084d10d421e643a480d30fb9092e17084d10c4a1994846423b81fa040c3da80f50a0e149c11d40d7800a0f4c23684be8157001c07e80ff102a11ac08187b5007e16e424b824308561a3c021854901ea02ac06b850701d208ee32c88b281d3132416d80e881af03f407f881502061ed426a80f509ae0b9c06b88b30b9a03ac2c086490b3622ac34a84bf11121ce435185b508da01741d0847100020c0c1a388a681af152426482e501ea0b9c16d83d502e612fc2c0846d0d121a1c000853702d605b4280866e815703f42dc8007092e00fc021854909920b6c25b8447088a123c24688ab115e035c07588b304761a2434389fd0bfe14dc0558640847703f407f881502061ed4121842b09aa135c2c086c9044a1ddc3bc865708da096c45340eb89ae0b9c2cc85cc81af03f425b854909920b6c28380d70b8222cc074c5c30a323a2c34340d78a0e03f422480ff102a11ac24b82430856152426482e109a20b6c3b787710f221a743a486170fba17b433285eb0d1100fe00385b90086152426a82e5020603f407a80ff0202035c05c846b017e1ed43f288b5007e09843118697114e141c07488b30fb210a434886990eee195c35082370922098c315403f800e16e406b80b901fa02fc43e85b9000e035c05f810101fa02e43f281030f6a000c0fa88b50086152426a82e501fe187c31184f301d203ac03f8033007a00fc44188a90ac241ca075c0fd02061ed417284d50c4603a428381010fca000c0fa84d10d621ad4363872b0eee1d442e088ad1166148c4538429064903a61ea83d31166148c45340e581fe040c07e87ab07a604043ea84290992135c35a870300fa0c8c0298303073a0f1c40d40d78b72001c06b80fd01fe030c40a40d7800e031c2dc40cd81c203a476a80a8816f132426b82e705b616ac8448687078a02ae2b7853706c1029e1a3816b02da140c337407b85c21344332400781fe001c42a85b901fa030441040798f66166434340078b72010c2a4810301fa029c84b80b70f7a033406b8007058e097c209862d085601ec31890990e921e543cb86c70d3e039405580cb004a01e2072c5b9014e02dc07e81030f7a425c06680d7000e0b1c021854904be01ec84c86310e921e6432b88bd0f2e15ec14f888f053a227c00080031102410428385270d32149203dc5b9014e425c05b80cd01ae001c209862d085603f407f82a30f660a7c447829d113e097408187bd04f2010c2a484c901ea135c072852507aa03ac44185750ae222fc01f847304761ddc35a87350d4201ec1b8839900a60d2c46085ab078908ee08180fd0f7a0f5426482e705b61704112850b0b0222040c8c6870d12049c3008e8d03c503ae1ea803d031e1bec37b86b50ede01fc2e080010006141c820888081cb03f408187bd099203fc26b82e705b615a42b1859b0ad622fc02885cd0d0e1a2401f84f31d1a256a06bc10301fa16e405380b70f7a010c07f86910d1a149446885690ad622fc028803f125d033608180fd0b72029c05b87bd0086132407f82db03e207b40fb8883111e14942ad856b019a03562cd86410d0d033608180fd0b72029c05b87bd03ee149402180ff03e2220c2b688bf007e15ac31885670ab607b4447863f084e25b478e823b09c1001e07e85b9014e02dc13c909701ea03fc17084d1000e12d4211842b0852231c31688bd088619443d98f270bee1894332908e800f03f42dc80a7016e425c021854901fe033411b8243113e18b42fc87b301aa18c484c863f211e1d243cc878f0f3a001c24a88c70bfa192a003c10301fa16e405380b70f7a03d435083d50cea14942f6800681ab010c17084d101a73af433240cd820603f42dc80a7016e1ef413c90970086152426a80f501fe135c3498f270e0e0b4c37c87330af61e6c72e86cb0cae22f406982a1019a0354387909908e6033c2378863015623142b4800105e614941a485070ce503562dc80a7016e03f444088bd02061ef413c80430a92135c17384b301aa16f429285270b9a)))) (q (q (ReplayFast.packedGroup 6 0x3d401f881f091a1a843cc865b050a0a04406881100b2208c2b38ee301d5016607f810301fa1eac26a82e501ea0b9c32c85070c46209406b880b021a08340b280438a02182a01fc5370a9203f407f81030f56135426b8443015620942708e8b09d203ac41186990a1200f67238816800f132407e80ff05b6010c2a485b9000e00f405f80c500b61ecc03c8059096612dc247881b007e209c13d865b0f2e15ec05386870a6e1902053c0ff020603f43d585810b320894411403f81fa03fc2dc805b0f66001c01e80c5017e010c03c8059091e206c246881f0156111c25b84b3007e04043ea824302061eac347854901ea01ec29b856f09c220642b8888300a201044b083711f9a1cdc4ad825d014d02ae26482db0b4a17fc344407985c2134431286650595016607e80ff0b72016c3d9803f000e00f405f8101018a1f5421581030f561a3c0218549099203d416d8079058a0a7414f8813101e02e402c88270cb61e6435083d107aa2064411855901a90166021803f0d1e16e4003803d017e031407e810101fe1f542158079058a016c3d9829d10260a7c40780b9016e1bf412e82c902061eac2a484c901ea0b9c16d80590e1a15ec0558819019a220c2b58571104605cc06b85810322202a066c041031d02ae02c854901fa03fc2b4855d0aea02ac41140b981fa03fc17084d108d2119c41388190172169c2b786648173132416d86870d1218042b740ab81fe040c07e87ab05ce0b6c06b85bd10161604093818103c501e607e80ff0b72016c3d9803f000e00f405f8101018a1f54121842b02061eac34780430a92135426480f509ae0b6c03c87790156220c13b81f1016e12ec234846708ca209c40c881d0ad2208c33985bd0a0e14242c088170d0e1a24179856f09fe0cfa05bc79b0a9203f407a80ff097e196c02c8826815703fc08180fd0f5603d405584bf07a20f5440c856d104502ae07e80ff015501e601f85b9000e00f405f80fd020203fc06287d50486040c3d5868f008603d4053888300f202ae2348467104e15d440c40798b7203fc07e8007007a031407a803f0d1e02fc08187ab02021f5412180a71106016c3d9842b0086152426482e505ce0b6c03c882700b21c342bd855f0ad615c441181f702e6196406b870f0b02141c40582750d12204408684e10a020592053c27703e23c9a03cc03f0b72001c01e80bf01fa040407f80c50faa090c21581030f561a3c021854901ea09ec32d8f270f3207dc0f886a11046220c1e8856d1031016e01f85b9000e00f405f80fd020203fc06287d5048610ac08187ab0d1e010c2a480f50c5e1244151805b104e11a413d865b0f321e6c3508f2707a20f540f88819104615b4441405b807a0a8c00384910c5e00fc2dc80bf01fa040407f80c50faa090c08187ab0d1e010c2a484d501ea135c02d846708ca206440e85690aea208c44181f704ee19cc79385070a121e9440b86770cea0bcc2c185f3067e206c186881e80b7010c2dc8007007a02fc062805905461244317803f01fa040407f87d508561a3c07a86950f3a3dfa02cc0ff020603f43d583d107aa20642b48822807b00fc2dc8007092e090c215868f0086040c07a80ff007a124c05c87ad00f2215c0fb83d500b220c402d80d308d2119c3ee85751099016e07f80070b7200f405c80591062040c3d6807910ae124c01f849708561a3c021854909aa0b9407a84d705ce000400180051056212c02d87dd0abe15d442684670cb2141c053405b800e16e401e80b901fe125c08187ad000620ac0008059106201e442b83d503ee124c01f824308561a3c021854905ca03d417384690cb212fc07185071e4e05b4140810d1085016608180ff000e16e401e80b90f5a125c02180ab08d2119c23287dd109a21442ae8059000603344154059808616e400380ab08d21f7401e80b901fe119c426855d05c21344332846510a2040c3d6807910ae00fc2a480e700a6016402d883f109e02dc32140cd81fe213408187ad000a033428d884a81cf040c07f87ad07aa07dc26a84d100fa1ad43bb86990a121014179884a819b040c07f87ad09aa135c00080051d12212a055c10301fe001c2dc803d01721eb403c885707aa07dc249803f092e090c215868f0086152426a82e501ea0b8426b84d105ce03a40b98659097e20ac2c085070a121a8c42580ab0fba199429b80cd0002029a066c0cd00f9038e01f85b9000e125c215810301fe00f405c87ad00f2215c1ea868f092603d425f86a30086152432c8507048603a441581f701ce0aa4153807d107e18ac0009040815700fc21580f5000e124c34786a10f32090c2dc80430a92132407e80ff05b60a1432d88850c4a1a1c3d94079820603fc00385b9007a02e43d68493007e125c121842b0d1e010c2a484c901fa03d416d81ed00f220ac05584bf0e1a1a8435187330f3208ec41881f103ea21342b480e30fba3acc31286290e1e1ecc15486870b3620fa11dc1ed01fe152417282e10ad61f743968eb1108507d608180ff0f5a135426b81f1008201fc1b98001000a0bac42585270691038e0f6854901fe15b42b48eb30cb61f72055c0070b7200f405c80ff00f220ac08187ad007e125c121868f008603f41e883cd07a62134427884b0ada149c41880eb03e21ecc156824b015501e602185b9000e02e40f6810301fe) (q (ReplayFast.packedGroup 6 0x136212ecfcd033e0ba426384d108ba001a12dc18916e1095e781836284972c341fc8b7484870dfc481423f9ed213ba11ec4c308b908ee1f983f5161d08de04a8eb901920614027422589ba071c0c18fcd042a075c0cf81f683eb137433c82710c7a3f3478e81f483ef08a417441c7832a071c0bf41f58c8611ec3bd41a989fe06a205fc4eb017d02a623f80a883e313ec7a141ed85623fe20c8c3271fad05ce7ea8e8080fb0f5c03e416986f6184a0b3c1cf1f91051e0e18fc4828b14e4828414382d20b8c0b341118a8223fa030c53d00c103e67ee8fec81ef13cc7a740f589ce0e42075c54706c101462758050807b0ad401e40e9886e0942073c4eb1cad0396281831481c710ec13040d784ae3eb206ac4e91f55034e12b8fae81a30ad480b40cd8a8e060a062c4ed05f902fe0ce811881730c8417740b7826604d40a48147204502ae12980b281530ff4053c4d3072501fe2a2826880fb133426983d91f2101ee1ce81c11e1901e6132898280e3118c260846080bb1044184405b8ed61b9a02cc2dd05be3922028c1ad0229010626f84db06ea0bf41ec835e807b18e42518686800b0b8426886691d161992001c4c905b613cc27886888003001c07e80ff1042014407e810101fe1f5407c803d00ba209c346846902061eac40d83cd01ea123c25f85b500b2209412186a10f0e135c17380010006208c2e58ea10b2216542838ef101ee1862001c0fd01fe03e402e88270d1a040c3d5881b079a03d425f86a303ee01fc00e807c800303f408080ff0faa090c01e805d104e1a3423480f902061eac1e680f5091e1ab439886a10f0e135417284d705ce000400180051016205c02d85ed1f1e41dc11e8507103a20440b6834905e604341758819101a01041a6405b89aa132417284d705ce0b6c34286890c6e146c0b6816b069213b473b405981f203f408080ff0faa040c3d584d505ca135c2fc84431026207c11b809b0152000400180051016205c29483470c4213fc18b405181fa03fc4108007007a0174413846901f204043ea81030f5603d40a288230d2207dc1ea80510b56203c02c88250bf2110c409881f046e026c152848d132e1c3c329899a80b303f407f80510b3e169427081010faa090c2c081030f56001c410803d028a208c1ea81f700ba209c07c80590b7e1dc434e861900b6139407b405b81fa03fc0038821007a0174413805902021f5412180f900a2160408187ab028a208c1ea81f70b7e1dc434e86190bca20742cf85a509c228542a5881905f203da02cc0fd01fe2084003803d00ba209c028859f0b4a138402c85ed0b020514411869101f2040c3d580f505c2135c26882e70a0e142428588171016016c40f848d02e615342a5880d1032043c0dd82f509320e2202dc4d509920c3420f40598b0203fc08180fd0f56051441183d503ee03e408087d500b2016a02ec2e109a218cc333405b9f2e016a02cc0ff020603f43d5814510460f5434880f909aa03d426b85070a12142c40b880b00e21e143c3857b0d42029c246854b103e01ec40c405181fe040c07e87ab000e208401e814510460f5408087d5099203d416d86870d1218dc31985ed104e11a402884e10bea17fc3008825103e204c246809b13323e3c2dd899680a303f407f8821000e132416d86870c66209c23486890bda18dc08187ab007a051441183d501f204043ea84d501ea135c028805d104a01e450a8f8f00b6152c24680591032207c40b807b85ea391a03cc0fd01fe001c410803d028a208c26482db0d0e18dc319882708d2014402e88250d1217b408187ab07aa1a4407c84d501ea135c284850b102e202c03887870d42123440f830d067e3d5c17a836080e303f408080ff0faa090c83b823d103a204417b811109dd017607e810101fe1f542fc84430285014626482db0d1217b407f810301fa1eac1ea81f701f204043ea850700a2205c002805900b620942fc84430a3e204c40f801b013624e202dc2430c2d016607f810301fa1eac08087d5000a0f540fb87850f0e15ec07285be80a3141c07e810101fe1f5408187ab099203d426b851b0a3a202c412823f00063e3c30b848d0f0a207c34f830d00fa00fe02983c6807b03f407f81030f5600f41e883d5079a0f4c40c88231036205c2b2855901d6145c270403d81fa03fc02c882708d21a342a480f902061eac26480f505b600fc2c0853500a2166405388230ede1dc40b987910d3a123440f8443104a00f42d286850c4a016c32a403d81fa040407f87d5088620941218599104614d407c84d509ae17b427c8f5309c2185c28484e90079014601f858101fa03fc02c882708d21a342a480f902061eac07a881b091e01440b9882280b318cc03d405181fe03f440d853502061eac2cd8595101e01c402e84e101fe040c07e87ab0ace15944068051103201044a9403f8a9203e407e80ff099203d416d86870d12189431988270d1a11a401f881b091e1c34350857b0f32196c1428281101a204406880fd01fe132416d86870c66209c34686890a6e152407c82e505c2135c17385cd104601642ff836a807f03f407f84c905b61a1c319882708d21a3429b86250a9203e407a803f0eee1dbc3508791091a195440f84430156209402dc4e109d203da01fc0fd01fe132416d86870c66209c234868d0a6e1894344854901f2) (ReplayFast.packedGroup 6 0xb3422e85bb1e5e10a423e850f027e24b4359886e88e30edc2388e4300fe397c22a848f81ba01a477542a189de32bc6eb802b0542360211fc4dd1f0608fa0afc15705d613bc7b483950bb617540af8c0b177600ac1508bda82bf0fd426e899f04d20c6c2078c7082af1374272815702be0d8c1af85db0baa375c657845708e600ac6c042c788ae11ca0afc4db09ca0e541db85d90bb617546ea8dd713d632bc6288dd3081e0c2c015872302be36020abc4dd02ae0d8c1af85d90bb6175416383f51776302c22b8473091b00ac5ed42c789b60d9482c844105e21c6439f83ed080e103c63d8c1b18f2115c015825f1892186c03f8e5f0c1608a44c1415789b60e541db90850bb2176c2ea815707ea0fa46048c0b180e2eec4c6830b00561c8c5ed815f8ed601fc72f8983037a187411482c70b1d055e2ea85db0bb2137426d8f1706320c741348407081e255463d8c79147a02047cd806b002e034c0b0815702be182c11781e300fe0ba2134c30b0e421c7c220871304d111c6671802b1b610dde7e18376888f111c6898c85178a137469585d31a5e11c4692846f1a0a3e0c274837d072a0edc69383611a5211547d98a51063e0c1c391876b005622ec23ace6919f911be17583f908dd11c62238d2b0ba634bc64284dd08e20d8c1af8457005633f4239c2711cbe07540c080f1008a01b2238c447178a34ac2728d0507f2344c2e88d2d138a0e541db90851e2e0c6418e8a5101023e6c035801701a6094c162815702be08bc174842b03c511be277831b1ed211b61ca8f1688d70d5422a8fb288d308c409a44658102280c03682bd857a03c2223c4dd0bb617546a08d19178e30bc20780c709ca3e0c274837d1a620e541db90851a6e0d841858d3b08aa1c7c2dd8fb30d4a3c4483f81bd063e029403580750015031e617840f09ba420468680c706c60d7c220836508871cec1f640c7a10209dc617840f19160e54842802b0e42340406180c704e222b21bbc1d1059100160028377073f2c840168b6286ef00142ea8b69005a2c8a1b8c3f504eb0c6c136c2ef1d8e089212dc31b0dae1c4c3a58107123a153c2894225881e0c220d7c4db03a60dc40cac2270269001626d8005032a09140d78377043e110c277419589b608945ba85d30ba22de40ca8b76844b136c2ec85db0baa2e345c78195846209b47318215026604d413881fb03cd001622284dd000a08440ca8b750ba617445bc8b7704b608945a8425b961a2c84108823b073211820cac0050422111426e85d90bb617545c68b8f032a2d54112cf8309d201f41cf8965094219e41e34195961e2c8c108823b07320652002c4dd000a3e0c1be807d06c212841e3844716ea2c842e985d116f22ddc0fa8460800b111413b84670476001482d8447166e2dd45ad84650ba6174413a88e116f22ddc5b7822509c6096a233cb550baa2d42002c185088a08ec002836505e21c744db810b08ca111e2ea8447033d11965ba82191619111e2ea8981088d0016002844908c72c84230c02b168511262ea819f964606560158b46800b13741af8361094206840cf819509de011c025810307ba0f1c2238b750ba617445bc800516ed111e2ec85db0baa2e341128b8e888b2cc42ea8b2e88870df41498291009d10f60e9813488772cdc2ea8b38808f0374023847d06c110de05780b3087a005a215c4dd033e41f2112c4dd04e2397c10a822508460adc0f444298982132c20c44278092013424380dc884706540c041af80ee0e040d7442184be13641d1835e88270f5c1c4440584ca0a440c0440386c60d7c24f847908b910061d6825e87b7012475f804e87ab0ccc00c43d3852206ca0aac32102821ada097c4dd09b60b2c0e9821f02aa089c09743b387661a121e8c6a90dbd0f3626e84db042209140c08291043d06be7578245009e06bc10f43a585220a247e64377848a087c10782df05260a44099804f0092055c1bb808887433c84183439f89ba0d84320837f1e6d0e6610b84dd1f9a060c0c28291032a042c10f86df05ae093412786bd0d9a07a404a82f105de0a140648365063241bc02543919d5e013a1b9c18106e63aa41c4804e86e70604754804f07c601221b8c4dd09b60b2c0e981c7026a060c15782e884bf0ddc12f436b863a0c22125c157026508ee11d824a869b18d41a6428f8a66013c147902a869b0a3c3324325856204d20a9c15302650c36478889101321fd2077c4a501dd0b4e1698897012e1fda169c09d01361f8a167c30d059e0b4a191c1fd01110b4e186853107b616742e542d1857e1a1a167c1ff0a610b3623d86608597074c7ed41a7835e069c17442c989ba136c066817f026204d40aa8fc71f950b1e3358606858b136c3058607086612a420c42a389ba0d8c4ed82a304850ab60ab801885570ebc1b18f3906bd0aa612a8622854f07f40f442a58272003a151c4ad078d0a861388f1c853f11dc23f8360853b128c2d6428786360c22142c3a506ee0d7a141c71f06110a060c2900084ff1b347c5427b86660c5213cc4dd038e01fc00242778806132c20041f786363df478782ee800b19e426e84db04e207dc002863c83ef397c13881d703ee085213ac13b06361ada12dc25b1685090e03b824284d33efc1b0424389ba090c1b04263863a04e435b426189ba3f3478e8ee880ff067c03f425f86fe))) (q (q (ReplayFast.packedGroup 6 0xfd417ccbf1005a2eea0efc5d5147904fe09f85d5148d057e0168a36827f00b4006c5d514ed002e0af800b09d20732005c15f210a00240e281cd09ca294c006800b027e31fc0178c82827f00ac03ac5d51a01003603e84e5077e003425384a105f20bd403a8c29184a30bc5ca8c0f063e0fdc226892080eb103c0ef831f123e0fac493400d80fa04fc1df84c307fe0d1a005c39514a6421426e84db03b2071c035907900ea41ec0058c25005a303a005c2cd0e3e1a940ef831f00160034052813d1781077e2ea8d30839b175468641c5810201ac0e2850f07ae073427282f51f36005c12981fb02ca02cc0ee84c3077d07360e684ee838b020403581c503b201f409f83bf1f66130c17a80ab9f3602ac00b415fa10a0e5400482eb2102104c0af81a789c60024040806b034e15cc1c3842700920b741498ea9042a016421b41a781020f247d984cb099a134409f833f03be3e6c00b8253034d104e0049085088e0bac840839509de07340afc15f08250736040806b0a1e0f5c1c484cb027e121c0e6804903660b7405985208a1f020479983c8888f0bac84083950a12057c223450983423c747b7826500d2109a223c1c50827293c0168a3e838b020403581d9027e104c7d9413f898213341df400989ba111c09f800917d231540e28f8306c60d7c6de84ad06ca29b40528de9096f08641fc809308d740bc1784437886e004a0e2c009027e07146c38263805632da11fc5d71bd507161db83a7038a002409f84b5037337b42e98de8801304fc2238009037213741b184ad06be0d9411f84b704c611ac6cf8c4314ba0fe410c80a520623f82235c46b08e300ac668446b87f20864178871d0d7e00ac0498a43014a305a0dcc447027e00240dc846b09d211ba235c13f0012098c223813f0012145c0dc84dd096e11c427783610a1211ac1ca850f0a3214747bd8eb90282062453e451d8db2393c183802b063e290a28cc02b199514261b083b5074e1422287cc431b32143c2358a5d07a3050418583d11ef5143e2e9850e896f1394237ccab07a700ac6be43779f121c5a0dcc3950372138c03b837708d6098c28b83f908de3c5c18e8a7a86ef06e403b83b5072a0ddc0408519096d06e60dc826397b2090e0158bb283730e541db851d0a2e146c84284dd03720d8412183650cd6136c1fc821905e21dcc38a81370ed2163c0de806b026202041318523037e35820dcc3b70a3606e41da83a706aa115423584d907a6174428b43d385d613bc1ca851707f20f4c0af8a7c87a70e541fc852307a6057c54143d389b6186c11881350c0e01a40e4803d009a0f4c10a452384320fe413181891d721b7c36682ef063a147e0158a4284c735141318a5c8a3b333c0158d9c8a37143c28cc5d30a2f33440158d9e8a1f368c0158cd4896f38c45ff8a8507f2057e18e8f16801304fc22384dd02be12dc7c1836306be0b1c5f18c4f06fe11742528f1f00e601b46a681bd00ea02045338139014a048439e800880b7163402d8f7c8a1b02943f844b7874e0edc0e283b509ba12d425b850708e213bc1b0850988ba0ddc265829f01020d1e1a382fa896f0e9c1db81c5096a057c09f85090bae04fc0af83a7076e071425a850909ba143423884b706c1143627285d31b9514266e784e51c41057e09f84dd09b6057c1b1835f058e0dfc201845d094a128c03680450302084c30684c6897712ec71044c7897a12fe2eb85d11c6112f62598e328977175c70f437786aa117412ec47d0095057e1d383b7038a0bac277850702bd071626e84e30702068478e8fa5051d057e0af908505d604fc22384ef0bae07142e98bfa838b0ddc31283b509ba12dc1b083650ba6282c6348d6304be0714540831d027202942498fe0838b020419e806b002e07540e2816100f2097225cc5d31c5112de31283b7076a137426d835508ba10a423e804b00d2060c109803d0c1a12ce2e98e2e82bf04fc25984e3070201dc710845502bd12ce842839505d604fc22384ef06ee12d471885d1096512d626e807f04e2397c0c08069008e012c1aa8e84896738c47198d6714222ffc1fc82191e2e098c18c8a851f36020406982c500d608a42158982895b020423284a500d912762ec8dc2893307f417442c786be0b1c1b1449784623c6224ac3f50282029419080b909271aac00744918aaa143408344738462182a185c31f02823f7a166c40f06150a862078268827f137409f82a1047e11c41b085db0baa37e41668cbc88e30df41c084ee846f086411b42a1827e139415083f18baa3702150c4dd0bb617546fc8cbd07e20d8c1af845708e60a821f8c3b71bea0e5465e815709ba0fc41b0824306ca19ac17887150ed200ac2c78e691b110fc665e8355059b11540af82a1805636220afc07f1cbe0374034804a82af0fcc1fa8bea827f111c26e815702be08fc1ca85db0baa04fc6058be518022e94274837d081e300c1b0830b08aa1c7c7d982cd0dae28e43cf8bda827f111c2ea85db0bb2055c11f815f09ba0a841be8361027e103c60d8c7b08aa0b341f7c02b189104fe1be84dd06c211041d383b709d2171c1da839506161c8438f872307de0fc43a5876b05f60c64238813f08aa3ecc166848f092233740158daa8923136c45d8f2f037a04dc09d814102622962247ccd700563692166c07f091e397a09fce391c7e) (ReplayFast.packedGroup 6 0xd0c2f0880301ae2492162c0c70a3102be25a84e704ee0e6400480c7060613746cc8d9f16862f6418d83f918860bbc38a8f171c9e1a9c1ca805d051e36841a18a5d014a003c401813d015e035c6a28227058912d62478399818e0024097437f804a3272151cb2114860a3e256836284c30c6c26e815b8e4e1b3425a412f804a002e0138c9c8013031c0048dcb001613740cd81df0ba6373a005c009018e04bc65540098606056c00484eb00150026063815b0012139c26e819b06fe09840bf81bd204e3ea482d84db1d521d8405b81df0426084403c855f010201a4201811304aa04dc305828f024212ec25e86e3063618443a58514851f357c5e78a570f763592130ce291c46139c70e831b09ba409c0cd8ea90ec2013c1b282ed0e2a393c3a68e511e5e2dd42af80811ac604f4540415b89ba071c004819b204e416c0bf8fa906fe076413282111d520ba4089815b07b5002600480c7190a04be012848e807f00945ba400b87023da403b81a1000a00fc0264009825e04140638303001609e408283030012002c06380250ba60c0c26e8bb3199e335410c839d1cbe09c40ef82a308aa06f413081850cd6042c2c787690db104be09781d789c60e047b481a11e3a3dbc7de828e825f0414277848f018e09dc0978025199904be082848f00a6031c2b5856907f208642e985d1025e15bc0fa8e5f04e2334c63581d70732038407688948adf009466a412f820a04ba2b4c105091e031c13cc02519a104be0d7812f141e09e42b4456b818e00945d94569941628444c5864f11ed124e0528139092509761b2825c8acf0c6c394871d096b0c1c7d0891c818f0c0c26e85d90bb6175406384ed1f060df41b080050942014c03e83c7096a1566012854b804e328a25ac02519d207d467540c78baa031c25a8d81005632ba25ac5d50bb6031c18184dd1bae09c46579027004a002a1bfc37f06c211f4027448f86060012153c3b71ee207641b186390b6d00fe1ee84a1007d02de0cd905b0426099421380b7054d123609d84dd0dbe1bac236c10705023df21f7c55906c50b1e103852484d331442728c70818f09a41fa85db0baa031c18d82ef0e2a393c11284dd18f6306c0128b1708da0b1c1f7446d863611b2063c5d50bb6031c27384dd1c72123c138902684d3152c26e82690636089438f8713091a0d7c1b282ec891b159c06384eb0bb617546058b0f177612d424645678baa159a134c0c709ce175460040c789ba031c1b0835f09420e54181800500a615a41fa899f008e0c6c08183dd078e15ac1348407081a176c2ea8c7b18f231c422a86050c3613622b5c4dd018e0d7c2b483f5072a0a822b4c54b09ba031c1af8395060600142b482a0818f0c0c00282eb06ca15ac2ed85d5018e35022b5c4dd0ad60fd4178871d004a009c4db84431822306c2e98eb9086e307a221c40f088515ae2b58025172515ae26e840f088615a61f98567804a2eea221c2691f46110a115c22b0269159626e84db2019158e09d8f2e8abf3f0c2aec4dd09b607447e98f18802704dc00945599ee207647da80728aa3175467a4525826204d4123816c868f02941a3433f802a004c18c81370d9d09761ca8f6682bf115426c4047809a012c14b8046827f3b4c82d400d81020d8412e8fb2800b0014005800902be0024006813f09ca0c142a8833f0a620fac052802d197a149465c455197ce29ac6298ddf1bba0294292c21907ee0504049c0930d763dea09fc15f060a04fc19f85250a6317545f54525805a32a465e8c15092a029465c84b709c60d9c65d43eb8baa315a19fc5d514dd0c162ea8d1882bf376c0168cb6827f17546ef400d8012057c19f400b800a0024005833f001a071409f8551038a04fc18283eb09ca15340168cd107a2332a1f5c54d07d6143e0168caa87d70294016853119a104fe7018bef14e6316410c80a5068e371427283d11bf90036002800900160cfc2ac800d027e1494006430b8baa306a09fc521027e17541f584e5005a0c2c66b43eb8ab617541f5400d801a175462f400d8a1e00342ea855b1b8e1394704830b863e0c2c7b582248ab70c74136c3f504d915661d0802d0827175464543a18baa348219fc465098213142618fb301560bd419f84e3071102ae04080aa8017002c1ca800902be07141828413074215460168c1687430e842a6c02d1765145e18e830687430e8428b84e5005a332a28bc3a1014a145c2718e1d1b9214c610c83468a2f02940168ccd19a232ac1b384b6886f06140ef44139c062fbc62c8219014a0d1c6e284e51bfa0e8618f8f6d06150d1e18e9032860b29cc0168a4283bf09c40c041c59a3a069e0168c8482bf421400481c509d2069a005c3950012002c20984e909c642140d3815f03be0c142a5802d1832145c609430587422e720efc437068e2f840168bae82bf077c182815f14690c162078531005a290452283f506360c12298ca7514ca145e18d899e8827002c1ca8009210a071420984e5027e145c298854b8baa2e92298c3a10a4b1754291c02d18350e8662d8c5f02820c7c1d08f7a8a2f10dc28b8521805a14762ea8bba8a2f10dc287c5d517e110de2ea8437090f3824223c02d19ad10de1858f6b0599104e09f8413086e17546284437863a267c5ce802d1725104e1a385d51b8e0fae0168cae868f103c18e830507e6)) (q (ReplayFast.packedGroup 6 0x2f6c0158bba8a6314c42ea84db131a2fc45dd9005076200945874531801214c22b8c1df04e2164c0c28ec0858f0ef40ee87830ae20b1c0374571877a07743c1806f0adf0044189440186c610041b0456b882a0cc418a456987620a3a02ed03d076241b402e454d876241b48024523875e0aac1af84d109ae03fc08187610725111e1b1844706bd11c61de8f711e4a076403982b320e90fbe1db83ee888f0d547dc8f031ce90cbe197840b882a0c5202ed00306c500c626e84db053e06ac1fe400988e20024018840b09da01742878dc485f3132c26983891f65017602e802d05f20174018840b09ce137426d8cd1199611ac1fc831b1e2e00a41ca83971642333c7b881d904d601cc7e780f085f30174018854c80bb00c420584e70012137426d8cc117de27f47018dfd07f20c6c17787151c9e00ac184805d1b1a101c702801f004a2ba45b1819b204e05fc109821100f2406c30540fb827a0482018c5d50062102c2768105001203ec0168dc68063102c273800905f217541b8844700610be62ea82f88073175401c44bd8826321225dc5c91f6e082c1048016896b00b462c440b881600b425a840b00120c0c0128005003e2ba225ac40b005a102c1818025000a175400484af803e2baa247c5d51c11102e0048303091e102c660448f80120c0c20280290baa00140118ab688e311c4247802d0baa305a247c4710012175462c44718a46002462f446b805e3272221cd8d00563302205c02900460014557405b8b76016a204ccc1080b175466240ef81de39cc0798642873334842758e0e868f34842738e0886873f8c213422586360892162c36d054b11ac5034261814a0a9201bc727044900c67018bf118be0dc470440098062002405d8031001200dc121cad10153007c64e4037858a13b401b8031001202a41308242815300c416284ed09ce13ac1a3800909ba0d0c00f8bb307f2332c0d7831b1e2e0e541b1835f08f202a21a1c031058a13b427384eb068e002426e8aaf15de009454c831b151e0fe478b839506c60d7c23c8393098a0f8c037806d03aa03c2162c03700620024560801f1909090e56d84ed158100de01b8031001202ee010802b155d016609b80a300b100de018803701760d0c00482c5073213a400f8105193a090c36c86e5003a2c842af8c931efa06f41e5cfb100d642140374399806200dc13080ba858b00c416280ba86870984272834284c3007c65540bb806e00c400480ba81af12bc07840bb81762abc5688af515320094547855f159604ec7bd86d90dca3df40de8e5f0ba62be205dcaef09ca2b6a02cc319003100de17581050062002426e8059068e174c01b8af9155e2b445778e5f04e2077c54c81af09c6421c13b83f90432101447980bb10890166018826100b2007c00e80d680b300c40048aaf15a2009402c43478062002457a82c5803e334201cccd709c6337201bc03109ba00e436f82c50ace1afc00f8bb307f200da01cc6bd0d9a007c5d9821900710b1616284e30687007c66542c5803e090e6668243176500e61fc809500720bc206bcc9d164212342af8c9280b31234547855f159500c601880d7001217540108aa48063035c01880590baa31442768c2e84d319e4321405981ae00c400484dd020a17642ed85d5154a314427284e918f231ec6248269174a306c63a8e5f04e2077c0d780cb210e07e414c8405203a085433c823100b231dc2e48c3b0b7604ec41740d781ae139401880090baa0d0c56f40d78baa035c00482a3804200ac55b40d7881e00c400485d90bb6175406b82c5054613a41a1c01f195d0b1600f80fa85470024018840f0bb2176c2ea80d70546007c65142a3801200c420785d90bb6175406b801f020a137466e8ce919d6335c72f827103be421c0fc8299080a407410a86790462180c02c8ce30b920a8c64a40d789ba035c5828b0715be2b4c57d81051cbe09c40ef84e9210e07e414c8b01080a407410a86790462180c02c8b030b922b34151c5bb0276236a07dcc8b09da32ba06bcadf09da2b12067c13b00af41847be40318062008406740318062138c06782a3019e137402b83f50baa007c07d8cdc80af033c26e80570baa03ec601405787e6015a067c009019e175455240cf8012035c26e82a0806300c406782a38baa007c60d40a981520e4c1ef83e310be00d43e541f5835e07d2067c0cf04da0c6c2ea801f19ad03ee1b68442819f175402bc01f177500c600484dd05462a541fa8aa306363c5c1ca835f0baa176c018857315a6077c583403187ea0bbc38a8e4f05d600241a584dd1e2e0c241ca840908160d8c1af80a908f20e4c1e583df07c60f843e5892301f6015c34887810d5e1a7c018870d019e036c42f42a380120a8c136831b0baa2bea151c0090baa2a6a150c2a11f42110a01bc2191d7200dc04a4243831a3ae20fac0cb108906be06c828d052e0602057c3f5015d04fe1fa83f31801035e1fa83f31535031e1b6891c815f0fcc5ed4009801213b42478027001213b42478025018e002427284dd1f060df41b084a109da123c029830300fa0f1c1ca84e9027e332c6428c9d035e305c649848d0e4e0c1c78a831919a60bec0fa829f08b900260578009018e11ba057c0c7096a02bc1cc84e7058a0c6c238824307f209dc18184dd00563c5c590839505460a3c60b8347014a) (ReplayFast.packedGroup 6 0xbc0118029155e2c841b98415855616ec64e8541199d0dce18c8321062a10540558a42869333542e98cd0834f069c1a3c34709fe0d221a3c34719810d2670285d11c050d1e00581d783ae0cbe74682c99c0e174c70142ab80160aaa162ce8d1c2d0aae17687150e2e1d343a78ec2806313fc746400b8012002c01883eb18a900c600580310616305a152c2ef051b40fc797409384620aaa018c00b006200b4049420b8baa30ea018c00b0062082a13fc0251629082e00584b48127175462f8531004a2c5a018c0250a622c52005c093041600c40048d870016024c018800909ba32dc6f4801f15c6066c0ef85d31bd9002e0048093001600c468940b7872a1192049c00b006202dc642802d004a024a05bc20b00620bac14680b71982008c0148aaf1642139c275827f193902de018828d041613742988b21003a2abc29180b719390a3601682eb041600c426e8025003e0a345a18b63151e148c05b428d89ce13ac2988d8d15d209fe0cd83488417082c018800904c5082e0188027005600bc15241f5851a03620a7c31501c6182a051c5c91f6e082c0a78016812734742988b2e8073009400e8aae802717446f5400b807200bc13f81f50062002c01c80a3005a008c5d98b21193a2abc10c83f90026024c521427f807200b413f803108d600e213fc031001600e4016827e855709c410a427f93562c842ae8c9283eb00e4016803119a1028e0828009000a32dc5f48ae31bd208641fc80a28073002c01882ab096e00e4230853103af00ac6c640398062002c25b803904fe0fe410c82ab020a07d400f81d716c62ba4009809314e5075e17584dd09b614c44bc8a8f03ae13bc2e885d316ee0cbc5bc41f58b360bac13b8039055613742988b37079a0b141a381d703ea2a3a162c97905d6152416284ef05922a3a1a4c4dd09b606040bf837304ca132c2668427010201a41a4831284ff00c425b800b04fd166e5b189fd0aba355a25bc03100160aac0828009000a007c57142ab801232dc152c59b1641002e01282a5006200a4660800b1356137426d900505560e5466784b71926070400e8aaf03ae333402d8ccb19a2174c2e88cd519a60cbe1978420896f0bac4d58105003a2abc16481d709dd0da610b8214854b00c40048025196d004e08282eb0102004c1b2804d1f66068426584ef066602aa051c3690549004e1fc8219096e1dcc0518012812704e405280928b3714c466040c98192330a2ccc3f917b116564eb8d8d055636722c8c3211fbd112601684488ae300b40158d908a972704797452385560ebc02a83628a430eec1d584d8895f105c1dd831688030504797439b8736379a1f6c43301550d1e6ff853116e109fe701853116e900e65f78531161900c62ea827f006213ac01c802d191509fe2ea83ed068e00c4271803909b600b401780230802335c64a8b231776328c55b83f50a12123413f8312880300b40048cbc87db00a401c439988f6116a1a3c5d5007200b401780291646157c65140c9805a0322018c039005a00c42ea8cdc819300bc64f4095819202520cfc41707720c5a01cc031007204140cf84eb00620d1c29885d51702009466e434789d60fb201cc34700720e6401885db0baa33147078e17080211260158d92880313740ef81a1095d0e6629884490a6200c42ea839903ae2c8c00f8a90873314c45c04039807200942ea854a833f17541cc4039807217540cf4039804a00e40eb85d5080100e601282eb1f1a00c401c43ed801200c42ea8df2868f0d1c00285d500122b9400f8cbc868f002401283528453007c5464031845200c4017834686a7175465e4347805a0b3e2ea8ca2806308a401885d504c3364c0158cc48453148c11483670a421e4c38b872f005a1c6439f874f0baa176c1fa800909b632f4126844119d613742b8424d86a61e2c1f642298baa176c018852107ea152417584dd09b61644114810509ce0d1c13b8b691c2e11c40ef8e130326066c2dd85cf071a2bac1b6892a8453148401885d50b22176c2ec854905d6137426d8b690b2a33142778d211c2e280470a81df04e2397c0c2801f15d601fc4c182290c3a08543058217049e0934167810b07aa0c4c36c8a7706321a9c13045959ab6157c5b445918012377a2bfc0a5096d148e01885d50052067e0128cc48063175429180310afe14c40cf457f806200246c4802b1979148e2ea85228ab314c4591452380621562242c02100562ab20afcb3f00562c72018c5d50afe14841fa815f09ba0bac2a4852309ce14c401884db016e06bc2428b2313022dec5c38a91200a16ec065902110d512160128401803a2ada0afc15f0afe14c42a482eb09ba136c01284ef130240141d183ad0bb2176c5c68b8f065e09c426c845506c212142c9415f8afe14c42a482eb09ba136c4da84ef164640141d183ad003a2adc2ec85db19d233ac197815f08010b2626d82c90856073c0e18f6105d115fe2ea852107ea1524175800909ba15fc2c884e71bde09dc6fa85bb0b2a077c2ed8df88b2b32f40c9819b0b9206bc57280cb10d516460048cbd0b1f0094002801f15c916361bb82f08aff13741f78009197a00945ae453189ba136c02e40b789ba136c0cd902702fe3ea405b44918e260bb437486d709210be617c80aa8843100422b84550841015e09d81bf00ad148629085310baa))))) (q (q (q (ReplayFast.packedGroup 6 0x17642108185031a10dc0ef8da715aa2f7424a8a610ad2167e0128b48886f077c6524421886e176400884f509fe137c12680a70b3e192c6d38a1903be397c00f8afd0842130c32a802516f9195681e81d5008a03c4835464b814e004426f84ff09ea176421b859f049a033c012801f037a397c56a8bdd169212541d8828f14c1167e6528e5f0c96336221bc5d9002213d427f850309f6137c1268c971a922f4c6b58d7107ea077c2dd81850b1a0d9481e80251675047e316801109ea13fc28184fb09be029c2cf865518c6310c63584370276041c36c874d0dca319c72f85bb037a14442f8811e8cab004426f84ff0c5a176432a818503be312a32ac01109fe029c27a862d0a06167c2ec8c4b18e6192c72f462d802213d427f850309f6029c0c4862d0caa00ac66781bf019e332a32ac0a7002213ec28184ff09ea18b4329c02b192518b60c485d90c5a00ac67281bf019e3362316c02b192d167e61e85d918690fb62ec8c1c8023093400584e10a86217400883ed09250cbe19784938b3e176c2ec8dba87db00441f685d70bb612460158cd287db093400584e10a860044197c02b05df33b42ec85b6858b069c2ec8c7c80230934005885d058a00442e985db1b3d0046126800b10ba13842a182c5065e00446d18bdf07ea007c56b8491049a002c42e84e10a8631345ef80a7076212bc18984650632298c24982ee858b00ac16285d30bb63342162c011001609340538189004e13842a1853f177e2c9c6738cd5076206fc1fa8313019e008418c8cdb15761b141f6813914910046126800b09c2150c29f885d05d60b14197862d0bb6351411880110ca300945a1462d849a002c42e84e10a860b14197853f05d6352c1188011092300945a5432f993a176c65342c58056093400584e10a8614fc17582c50bb6324c0138b2104620042162c00b049a13842a1853f05d63264013823100222c9a126c0a7049a0b1419784df0a0613fc27a802d1aae38146fe85d702763164703802b044618b46c6432f858a19440058491065d1946016824c858b093405385db0bb20b1426f850309fe13d40168d5d1c32382c0158d950c9f077c72f81850c9706f406742c58016093401685db0baa0b14126802d092218462ea8d92892300ac126c0a70c2209346608c1706ce192c26f84ff09ea16dc6698ccb044604ec09186e3092200bc0c281df1939192e005802f193a3a341a4424d8c22029c2ec824d09be13fc27a8bbd198e1e4c01787150e3a329437289b708da3362308c00b0c22324464985db0bb2326464b84ff1d1a00bc64746118016140c3088cc1005e00a464e8b211d1a3c6411885b68c231754662800b0baa176c281802f0c2118b60ef8123030a4182236c13b08d90da61b48108880b12a434340a7814e101427f862d0c93176431fc5d51a7d18b6316840509fe137c05382eb0bb2175400f802b160a18fc26884d720a6278c80c905a8c7f002c80f8db68c631ba42a9462f97ba263c80f8a9c8c5b029c20284ff0c5717642ea8ce88c3b17645de40119d0204cc1d884af03b60c4c078868720d6181c00885290c3918962418fa68c3b0c4c81d84cd098a135c1ef844706ba150c22e4619805e2eb230bc1d30a8205ca309c02d074117f62ed8c4c880b10142fe80a684af41b41d88257207917f600585fd0bb61754270854319d517f6005885d0bb617541fd851d805636e2202c0a70bfa093628e84050f261c5c397836707ea1c6439f824d089600bc00585d50c23328c7468cea8c0b0c8409e80b90d563f7a2fec5fd014d180e0168e168bfb00b401585db0baa17f470b45ff833604622fec00b09c217de2a28d9283af15140c140a7814e075c26f84f51a4a332c2fb8a090016407c1eac01f15dd0cce0158bd881a7057419980d307a917e60158c428a4714fc291459d869200b4164459b9c0200b466741d78b3a075c005859b07f60d222cdc59d0b36075a2fbc02b1b31075e0eb800b198200bc0148023155e2c8464e89ab0969075e005802d03ad0cbe1978d8c8b3b167464243ed84f60ccc1f6459d801617d442e859c8beb00b468e40d381a614ba2f5c025165d179e80f819b20b507c61de81dd03e23fb22f2c1d102e50fb61f68f9a8b93150c210459d805633f225ac19b1fde0464108821d130605f2155ce711d1a3282053c59d09f613fc25a859d09fe029c26341a798d6175c63640a78b76167426f81a7014e0dcc013802100562c8455783b1207a0a3c1b28a4306420aaa2e0c5d11ac516f663585d118d1029e2dd859d09fe140c26f81a70b7a029c2aacda10ba2367a053c5bb09fe137c2a482eb04e2397c0ef9027037a06142df836d0556155418c87630ed222ec1ca836320ae0c4422b8455014e106a2dfcaf70ba22bd22decc2719fa34b46798e5f03be088c64281bd030a049437186e9004a15545978365207912e625c8e2c8b73175c71745b799a616d62eb8cd48b5b34b42d2c5d71a5d167e6d085d71b4516760d3800b09c2150c1a4859b8056002c270854310ba15766d185d31b3d12de67e8373805632121a3cbfd0ba22fea0d3c00b068e069c1b984df005a00bc0118aaf1356407c64e441599a21744669437386ce002c2708373005a00bc0118029155e2c8420a831906420c4c18a84a7083610cc7cd8a42896b38ac2e88e2886e7002c2708367005a) (q (ReplayFast.packedGroup 6 0x30e2055c00d0a8600dc00f8a95015600ac5cc423d9176244418340ab849a00dc5cd800b001a17645d38ee317420c6c81b8b9701562e541f7823d07d21c9c18442258a6e40da056c02b006e02b413a8225015a00dc006854503be06740168c5c844b02b401b822504eb00b46204225806e0034005854503ee08941fa85d90baa31e47719037005a3094136cc3307de316a112c037027d07de01b824d005a314a09fc02d173902b601b80ad0baa3122056c00b006e02b408285d50b8102b601b80ad0baa3124005800d0a8617542ec8037027e056e81b8c78827f003401b85d902b60fd42ea85430016397c63c81bd1dc604fc2a1800b092a07dc00f8a9e83ef31c40fb8c3a82b7150c0058ba3092a007c54a413f986e30ac0fb8c6e815b093401b83ea815715142f340478636056c11e4037808e04fc00680370a8a17640558cc7005e3292055c0ab008e04fc207800d006e1514056853709be1754662802f001a002c64f82ab0f263b1c72640ad8c322ec201bc0ab027e011c00580ad06e2089401b8bb10e3e2ea40178713175a24741b3858a815b002c27080ab081e04fc2ec804704ea0fd40568cc704da336213ac61d1dc62ed2136c4f119ca39341cb871f0e421c4c1a8413f8baa011c055813f06e22eea01bc04706e2002c006861d206e2eac7388bb9044a1ca472980371efa06fc5d6413f8baa17640238ce9001a150c056c5d5008e002c7718cd681571754023824d1979011e02385d5005a00ac00685430bed011e02385d901560fcc1fa8c08808f011c05583f307ea002c17590810056007c0564047801640dc77180ab07e60fd4023813f17a200dc01580ae815b263414e8bda815700ac13a8047001617542ec82a1001a007c178855b04da0c646db81df1cbe02ac0cd8b04815727245638a5500fe00945998f9b130602b405542758056002c0068ee3008e09d42ea82a1003e14242b4c5d51b4914260ef8d3103362bea178c62f17910a86023800b005a0bc481b85d90542138427b8e0b06e22fca178c02b008e0a842ea85d9005a385402382a1005a002c771850905e22f341b88d588a132f5c1b88d8e85e3002c77180470542175401680371c11011e126800b0bb2175402390371bed011e2ea8047049a354a0abc5011d19011e1268157001a093401685d90baa377c005802b004a007c2848d890016077c72f8185037a033c02385690e2a170c4dd404780160bc405c8365008e2b922e1c1df030a002c09e8ae5092a011c0cd8d1506ca345c2dd858c808f0d8402a901f008e2cac0408a4c8a1337dc7718dee8467053481641db8466076c09a446d8a5e08242e543ef86363e5411e42f98a8e0fba14ed01f153503061aa829d08b900362ed85d519d600342ea85db0a3900362ea85db19d617542ed8c0b0af20034207846d0a92176c17583f50ab609b4016801f0632009417c80c1072a0b34390871f08821c4c7df80ea85f329e457682f916d900362bc85d90bb609340058bed13f637ec1fa802d1bc2151c2ca885d1be214046aa8605003e29c4573901f1a3608f436682f1004a0d940068b6088db15e423685d90bb6002c2848c051c820dc40168e350b2a3842284c5d50bb614246054037863600dc11e4509801614ec2708579081e17642ed82eb07ea0dc401685c309e63864012801f01822e442848b088b870bac706802516fe007c060850915fd11b62ea85db049a37e211ec6df0dd611b2060c5471cca415c201823d08f2117425288c3018202d44858ea910cd170663a899b014e30ba2cac4f310b915a62a383ef1cda2d7a11ec477047910de729846c8843113c6f0423d847a0ff2126c59509fe17642ea8c090ad2165426f84fb0a0613fc27a85db0bb217541fa8421002210dc0ef8e5f030a06f46b985c1049a38f221bc5690b2a137c27d850309fe13d42ed85d90baa0fd421082ef005a3862210c011001610dc6bb8e3b058a0bbc3028420886f077c72f8185037a10dc6b985c19c6e033c69f4437886e38f22cac5690022002c2ed8e8d10ba138429d8e11005a33822c5cbb7130e029a2b4c5d90baa15a42c584ff1b6d162e2b485db0baa36e400585d500223a1c6d545698ad2176427f80110b1600ac01780270042331c5928a0d1571162e0158cde8ad3176c00584e10ad214dc29c802b005e33222bcc5d50bb631ea2b4c5d5002200ac66e439180ee0e040d6839101cd12560d08f1d00ee0e0431a857c858f0b1c2e181f0886f029c83680a7033a0b6c17381e902fd093600580a7049a135c7d2424d80160bac29d80a7033a0932197c45b000d093626884d720b615e20cfc02d004a2d8a053c53b014d047e27f819e814f06747fd4011802213fc05385d70ba6176c71740a7802213fc08f84f50a0613ec26f80a7058a09347168e211c66359c09d85bb065e088c09181070dc61b9c0c2874b0ed6162c0bf424d823e004427f82ef058a13d426f824d014e176471d8c0d092a108600f8a87161215a40128b90823f004427a84ff0a06137c126834b014e18b408f8421086e17442e082230c96048c08386e3030a06343a581df193a36645688595004a3cbc5a183210ad229722c5c511037a17bc2c5464b82763872083c71b020d1706053801109be140c27f84f50c5a10842e084379aca387c3278da08843047c316801109ea13fc26f824d014e) (ReplayFast.packedGroup 6 0x135c036833f00d5081602a820488d3175c4fd43c78dda049219fc1d9077d0906278836e80cb090403289ce848304e409e89c6829b0dec77f410f89ee3bc205ac32b1d31017e05a805f0482140426e833e816b02d41208e71036502d617382db0992135c05a83bf20e2079c02f82410a0211a205ac05f0482140405a82e5046204cc087810d029a138410a81b30c6e06a2120c3c7005e09022b9c40f0822283a2abc7fd0ff217cc3ff43c7940a1744500432f89921344197405f93aa040c07e806b00be01b42d185a9067d06de04d809d0fc1017e26484d700be0efc83889d480bf040c07e82e705b6017c2b8895680bf02d417082e7078e06dc0d9855700be13b473789dd004e25fa1e3c0b50366155c08180fd05ce0b6c1e384fb03c62774013806b12fd15c608180fd077a01b22b6c45f000d155e17382db0b02078c08180fd00d627521e3c5370cdd0cfe05a82e105ce19bc27081b709da017a120c9df0ba2278a0d8c10301fa1f142ab40b5816a0b9c1709053036106ce26484d108be090205ac00305c20b9c0d981b1070a279c01789d280070d9426b84d105d6000c80c8185067e0f1c17382e502c6003407f8101128a27144c589cd132626ac05281390fbe02d43eb43c7801a040c07e8fc120d10cfe006833f13890e2675c83f90d350d6626b84d11eee0e22102c271000d01960a0813d137d018e4b38f6712bd000e17582e109ae13441738065036e06c41c585610ae615d4031835906aa001c17282e105ce0b6c139821107f618ec08b8003040a05aa1acc2e105ce0194172810301fa0b6c006806d12f200744b142598992134422e420589920b6c81b8626829713fc270406380ca134426b82eb07160b9c17081b10296040c07e82e705b6018c838806b076e078a032c56d00ca06b41024241800e0b8416d8272840b08140068979004e275a102c2eb00be040c07e8205076e01b2102c10301fa0b9c16d895680cb0bac2b681ad00be06141b2810301fa052c032906d00d6416400681bd000e09644f889d7128a3de47f0406580ca15b40d682eb00be0814120800b09c101962b682eb035a017c10280650a0604c40878e9480cb15b417581ad00be08140058064840b0b8416d83590a8609cc003406589ae15b40d680651cee0812032c4d705d613540a5834109920b6c73b83c700ca138427b85010d1215c42c3897b128e27cc1ce831d0b5d161e26b82eb09aa0d044a085bb11d623b42c3892880cb135c26483c705d613541a0810301fa27dc4a5897f063a222c2d787c300ca1eda2d7c10301fa1f222b8c4d709920f1c17584d5068225f44a489f5143a0c741ce88ea8adb16bc1b282e105ce06cc1c085610ae615b42b845af85d6135c268834b07120e2c0d0800d005e275a2b8c185138615c419fc10302020cfa2b8c9c30ae23a544a182eb09aa135c1a089ef063a1b3c09b8141207227fa2b8c94313860b9417381631396417c18c8321063a27fc2b889ee815b139c0564201840205aa2ccc2b504e516461298ec48b1b11fc1ff41498292086c2c5c11709b604ca0c7c4a7083505662768159031e006a2bdc31b1d9515c627a852c8ad71404118854f826607ec09a43f39c960fcc2188250893336742dd8d9a889b139c7664421889a32d42108dda889b11346f68451196d1136226844b197d109615b8498879f13b408a427d833605f211cc19303e7056408a41ef84023d8a0c7c203022900ee09d831b1ece3eec2a783071e2e0f3c38f87290dae1d2c72981090a2a048c090827d047210942f4803b031e1e142f88614831f07cc37c857b031e06fc0f7454f9ece153c7dd4565837e04822adcf13027a1cf42c8430d8baa385a169c2d30619142672a8120892f151432144958a8213f47ec85ae89131404281841c887b151c1358e96885b151c0bf43f589f216c21f4c3e900e108162b6820487e708c4280860c87df0fbc6a68d4f07ee2f2a1f7c3ef1e922f3a1f7c3f907ea358a1f5c41d083610bc18943e988ba11e482b43e1833208740c084dd0231035e03580d700dd037e24480de81231a9409c8091001d0ee627d83b91d690ebe23b842d093e13621ccc2ff05fa10b47f5435186fa0bf2185c3f30b310c262ed8b8e85e3176c583428182723c1c1408120859713d427f8d32858f13ec16342ab8a721252069c4f501a503262b880c883b714040ed42a58a02125a053c4eb014d0a8627f856a853b13f421e42858a820b2a0efc54503bd05a629c816884f714fc142427589ea09ea07ccfc301f109b60408016849b00ac0128b4484970e6431e422b8412173a0fbcfc30bc902ae28081d11f8608ac05540c189ba136c1d78e6520ae11e4060845d07c21a042b2415b875e3aea09fc4f7049502b60ae8116815741ec0e881db1fa100de1d88316801b00dc185802b015600dc00680ad0a8a09d2056c0ab006e02b41fa813e815b056c05585d50bb200dc005802d18c240dc771801f188209b40568c2482b707dc055c02b001a150c2ea8037001602ac00f8c49015b179c55240ab849a003401b80ad0bb2175405583f518ae150c005815b1842312c73890371dc6311c6188c4502760c6c152415b801a00dc2ec85d50016150c0ad824d001a00dc05685d90baa02ac1fa8c5718f2150c0ef8185001639c47718c7106363c5c1ca835f06ca16342dd8c2d07de))) (q (q (ReplayFast.packedGroup 6 0x260a07fc0011f9503f6000900881cb00040f640c380023be2060c0011fe502f6000900e816b00040c8409d800205ca04dc001200d026600084ce812f00041e0408f80023ada046c00109b1019600082e880bf0dd41af405580020c441d78362806b0dec77e4033827e0ab41248f46800f136c18782fc800713a451440018066000c02a800108d227e2000c0550066165c01985b10ae600940038001000601540128627067e06ca003c2db00aa1324268800108be001c0d9803309aa000c20f85b105ca040c07e80ff02022014463886d012e23f411a820d1f8223e4046896e800300cc00080ff02063bac02f896b000627e44dc805514561354264841f09a2117450785e908b23994227803480bf01542eb85d1144d015600080ff0206015477580c10361000e000800300be13b4032808e80bf000c00084ed00ca138402f80bc80cb0194080800102061db401984d509920b9426b82e705b6140c27a84fb046a05ac2e6809b065e41b420d81e90131026e000800309da0b9408081030eda140c17384f502d6084408b40998132056a032c03309aa132420d806480bf137c17082db02f209cc1fd805e80cb0884000800309da0b8416d80650a063a04047809b04e605ec270409b800213b413883fb00be02f2047c4c909a2001c22d83fb0895019604d84fb05ca040400081030eda0b9c032816b011d026e000800309da0b9408081030eda0b9c110806502d6045401984c909ae134416d86890b9a06dc12c815b0b0a030c0f181e9040a05d4836856c811f000400184ed022a135426884e1062e023c1ff8ee0811f040c07f84d709a20d5c2b085cf00bd019600084d509a20ffc05a400382020004081876d0066135426482e505ce106c047816300ca000c04d85b0811f023c26484d50066106c080800102061db407e84d705ce3f0428180e51cea3c1429281d3078a151c1028e7b0bd1019626484d50836040400081030eda0b9417382db046a058c08e800380ca1394195800280cb01944a3893d027624fa047c4c909aa00cc20d81010002040c3b682e505ce0b6c22c808f046a058c13a853d1e4a17740f0809d023a019449d8025126d04762d880fd020221ea04ec2e705ca058c2d880c3023a026e1ac809d01361f7a08ec11d00ca24fa1acc5b101fa04043f7809710fd09d617282db046a000426482e70d12078c13a872502b6026412c81b70b0a030a04cc4d505ca188416d84c90d1216c404c880911ce240446b85850a16285a04cc4d505ca188416d84c90d1203f404c8887114a228c2c285f31445026626a82e50c4216c408080990b5e155c3f6850b1431056e2d880fd0202056c3fd880684eb135c17385cb0b9a13d474540c38b6203f408080c30c3906de2d881b713a109662d880fd0202202404e809b0fd506de1118a2282b716c407e8101100e027404d87e8818716c407e8101036d023e26484d50066106c080800102061db426882e705b6140c7828525011e001c22d906d02b6079a047c0330992135420d81010002040c3b6850305ce3c14172816d042604ca019c0330002040c07f80c3011e3bac0d8c959004208144d140c38066000408180ff011e3bac060c02b003e08144ad408f8066015626484d108b6001c138904e8067132417084d705b6015422582731cda00cc270885d02f6412c1e28615137a26ac4d481b112e100ce22584ff20ca00b400f808f01820b6c1708273067e00ca060c001020603fc77587be811f0004172810301fe0b8417382db13fa3bac4b1406389f21d4a02ac00109ca1354172862309d2136c26482e105b6096400382730426181c3058687083215c40608033806600940168976806741544d4400389ea135426482e505ce187c20d852f04ea03940b14001806600042fb83650b62135426482e5020603f426b84d105b60154001808f072625643dc8539004241b41b189a3134e0e541db82051f8226cc4de86871ece26bc2718595083e26e411a85870cda2022001c5f70002000c82d802b003e015401987b912b641b41028e6512da0e5403140bd84220462031c4d109ae17dc1c9803300020d9403184e30b2a175c4b5403389ae134401985f6811f1704000403386b20e2a000c9a50c5a00cc22085f701fa03fc17084d1003e00ac06180bd12ba274c00088290702081433389ed0c52209a019c9e90bee1354264810301fa135c268808f00660e2c2fd906d13ca106403680358b62103c08180ff06aa21b401a87d2811f17dc4ae808f06b3416c1ac805e811f015431780ff01fa208408087e709aa13444c483fd011e2312317c62f12ea16c407089a48c5f015400385b109aa132407e810120da279420c840f100a231c04b821311f9187644680970fe517ee4ba8025134917de30e85f700aa17ea316c9e7005a269230ed04f040a17da30cc4f71d1517de30c85f70bd2414c30e462792ee11444c2461d805a25822fbc6190bee17044ac46198bd2008c00f89a88c2b009483345e989920b8426882db089611742f445f793da174c4f545f189d6193222cc2e105b609cc225c259000d06c626484d1089611640d845e981d609ca2f2c1d31ffd17062e090528b6316c44cd45cf8ec20e3a2e1c4e311411706001905a8b6317544c945af8ffa026448042d384320b4a2d4c00909c1161e4c8841113710cfe264810301fa) (ReplayFast.packedGroup 6 0x4ec26d83cf011a012c1c1831905ee158c28a848b17ee388c2ef85e1012901a60f6804f822a00b42e98e068097136c189831500161394276803f013a03b40a184e909ba14c42cd864f055e106c3af813b039605cc1c182fb0906012c0278069030a060c0678213042209ac10684050c1e14442c285bb11aa237c2f18e2281db002c1968081002a09b204ec03f013a024c070cb750ba62de204ec09d04f200942e98cd4813b00fc049c00b09da397c0ef827103f207a416a82d7056e420a01fc09309ba02740e781c3001613b41e6855f09b613a4272843701da089c223803f0ba6389c5bc8e211c5a31b45ff85bb01c2086444d44478baa176c0128b8e844f077c1388215044e08c479d80650cbe1dea049c00b09da0f3422385d50bb61764675809319d1111e66885d30ba233540498cd288830b5c0b644379f6e40a418944298012156465e442584aa3f9a1f8c5d91b0507f60128caa8017002c1f88cab03fa009421243fd8562420a1f8c1fd084a00941fe41fd87e207f4005850e87e30fc41fec00b05750fc601681fd87e214c400581fd1b890fc61f883fc884b002c23343f1801600241f8441f87e236f20fec5d51b8d05fe0bf81fd084d106e4db843687fb002c0048dbc878b17541e243f79a1a175468243c58bb2375208fc4dd023d08d604083c5056601aa08fc11f0cf2092c11a43f38baa37421f3c5d51b010f962a38e651e3e3ed4776434188da14aa15cc13906b1049615c80f0813f027c360812485e7075c03f8100853b0a74179834084b311dc0d5825887c3140c191c9a1065a0f3c1918312879f01f4794408f811e18321a0c4c506810e4e27c8392875f06641d74055876201521dec23107e5035627680d48227175408943a989f60ea21dcc53d07710eee0e18494870b09941f040d389ce034a07fc4fd01fd0d361de8f4c865f11e41dd429d886a0cba14ac47b0699082627f84ae838f15040e341db8c1612a430340d581aa0e140d6805101ce082474881da802b136c18a85910029076e1e784ed1dfa031414a85330afa14d4104400f863e04f40078ed6826313d40ed406d80e601b409883e51eb50816306860708520a1c2558431011906562a38f82826308147ae40ff853a074c2f285410262065407f818283fb07940fe8fa903d10f961f182fc87b31d2c2884379857e0ac431e43398c82128c31e40fd88f2127c04640c386723b7c21c8014817b02f41ba837901fa030c732414d86f613a4751814c849f0c8c18a401b8036093c7a340e589d63c740728f6e8417082c61a43c58102035a1d1c31b1e5d01ee208822300f50af605a830083b70cac0ed406f80da0af403743578bb63442156ccf514b205046b440af855a02bc6cf428b82820d5c3cf4287898a134c20c4267923a3b1c143405f8746017a106c60b0c0e0ad4202404d80963a4c026420587b20f9c03641fb8baa297a0f1c3a706bd076e272831506260814272832283970c540c7831280d30f7403441298a02076c2a78064824f0e7411e40438462010a050c2230141045608985b91c61044e2ed85d91c89026604c8127057e05240e5806505160a24133811909da002c07ac0f51bae176c6e540f58ba617546e74099813203d426d8129022903d604c82bf0292044c34384050d06130c23980f50c45044e09382bf03c6026431b863303f615ac099820d02250aee2ea8cae824f0afc0a482bb0132049c10e806503f60f121ebcb5b0bb22d7a1e2c20f022a136c2a74127842a049c7ac42bb857e05240e981cb00ca087415d8215024e3d6409f83d685770afc0a481cb00ca08742d085ab09fa085409382bb1eb239d409f83c487bf17546c443c59d4e06647f485a907890f5e2d085ab09fa19e433f82150b520fac093836f1cea3a9c1e2c00b15b200846bc4099857e05240fc80650532047409f8ea5013208541188127068a1a0c7f484dd0c81078e133827100ca078c0a4c22702910f0610d809886170c5c794830a832f14ec0cb43bb89420f5c04643af8326404c0324323894e06c2134c2691b5500ce19d80331e7901a60348322841b083479d43998a0604ca1c9c6790a7a018480685c51e95003e7b5800e87170dac7638fe086b31c6c084435793821452141c7270d9a0c1c7d082ec818f0c6c78d80c684b70c840a0825b0505023e18b8ec9011d0cd6160833485b7150c16d42df85aa0b7c0f342af8cc60a6480840ff855e03fa104c2090a4e0f921a0c341077621e219fc273154e31fc0c58c88866b12c4078432f88fe0f7c046429787920a5c025428985120ac40324325864a03fa187cf010a590c2e4f081a512e50bbe0a0854b0f3d0ba604b836081370df404d42e78446104404f42e583c601ca170c6e102150b6e22a8360855b0c2c6be83f717a902be0578d8084eb33740c48ca284e709cc0c68187193d09ce5598189155109a62ea8d9a84bf128443c42598a0639d476484a10119028609286c1014109262a285410d0d08d629e8268840b0f5c19a82fc83db0bbc2ed85b683c317645a4410382e6040c2b7806c836f150c02e41b393b20482000c001084906c60008398834b00041d741a38002185a053c001014d064600084b482eb00042234173800214820b5c0010b91058e000825e82b700048454079800201e209fc0010345047600081a48207000482141018002)) (q (ReplayFast.packedGroup 6 0x10240308348872f00147384061800a01821a7c34f0076102418384e51d1a0d9e01782ce869f00ec1a484e508120186746846a8077018401d83078bb610aa030c349007700ec15d800d00770ea420484171956321466583a7196e0c6c01d8c9d0a8a106c394871d060e0d3c48e403b999604ec01d8ccf00c20d9c66685370b51018618d891d1ece1c541ca874d1e8a018201dc1bf072e00ea1d3c3cf074d00ee01d80ce882f10246558417196e00bc64e85450b51105e74583a684eb335c13a8ca300ae338a1ffc4e91d0d0f3e29b81ca875318ac20a43a78022333216ec0051d19065e1188501000a0e642b583e1206e05b416e824504aa065c10a43158a02181c0ed82d10269092627f832d04910ad6207800e84930c541e784170361065e0ed824880f301e41358196801f029400742498c0e0ad431b82490b310706190806c824f070409343278b1217bc288412393b2048a14dc5db1b2d06060ce818081bf0a6c06f4291864e0a4402f42e38afa14cc2718fbc8523137417e421f8522087c17181ba844f0e9c113418b8982130c1ff40fba0ae025c075406d8b7603ea01bc037094a01b201bcf9d09be00da0c3c18b15e2061c693418b8316106456040fb81f63dcc1d442578a86017c7ce83b100ba095c02a849f1f06136c795808a8897389471585bb1c3d0b6627a832b09ca0d020ebc1b5210e075a045c06f01163d6c16c8f50834b14e401a805f034a0512224d03d08f23e72079c0f30409111e2ed8b4a886717542ed8db8858b176c162442f8bb632ca184c5d5061110ae2ea8cea88530dfc5a1422b8a4e08aa1b6c36d06ed10660c6818915a10dde1bb82ec88172a142e98a8087eb088c2ad43eb8baa17646db43d98baa2c8a1e6c02700562c6a1dcc02700562c821d4c13d0a250e2e281855f11410a5e0408296829b0dec0a6814506023a7c1ff438385fe163417e435d917616ec1ec876686b709ac03243298ba217646e543178ba20452189c29f086a0232185c02d00522a2217dc5d315e90bde17b85d916090bde2ea85be84cb3c8476b419784ca065c03242f5800a39b2140c6df0dd60a0207ec43301f90b2e0228f3e83870a642ba908681a300f431c80d107ea16620cac547032a0e9c13c41ab885e1062025c2d9009503fe1c09034800f00141be89e106a203fc1ae8919000e06ac19383b1075a189404640ff800a056c26f835b0615014e07f80530386341c27985d91a1d070e26f80050082070c1a8837d1f0609e417442af8bb22cca156c5d919ed070e02981c3055a007c56142ad89e6176400f8ac680a7309c0e180ff09be014c6898d051a4a010427884f309ee34a46968cf300f62cbc1068279800a27841a88f8304970a7c21a8227876a02320e1cc85190e13cc2ec8c8c81ff0034642800d00a603fc27884f309ee34b40068d131a5233cc00684df0386083600f8ac083870034613807b165e1694006841103860e541b1835f08ae0d94232838b14a1070e11184111e1a00ac23a40ff801a3492029c05301fe070c69241cb800a13820e1c4f5000a34140088d2702ff14e427040ff82623494029c0050bb20b2c005813107f6176c69a400b8baa00346864005800a002c27684bd01fe001400584ed0bea002c276800500a614c42f540ff80a6001400584ed01fe14c42ea8025166105ce2ea8d3a81ff002c00284ed0c25014e00584ed0012001400acd190baa344a002c053004e002400a8053001613b40028484816317646fb4053802a00240298beb0baa2fa2029c0b100a60024005801509da163a029c173002a002402985d51bce361c07f8015001213742e981ca80a7005400584e90012014c2ea8de480a705cc2c08015001613b400484dd0b76070c1258227000a014c2ea8d87041a10ac0c2817e8497007c05842278baa2b8a106ceb90db61d3c2a986470baa072e6a8864f1bd9070e0588015001217546c3855f004a2d6a0b9c009001600542728def0baa378a058c009002a32f42ea8cb6802b00540588173059e00bc05881c3198a009c21441c38baa05ca0d7c5d5192905ce0588015193a05cc0178cc082e714c408fc027164102c600a80b1005600b46c685310ca103b63538fde816300ac00a80690a620054049c5d5012502762ea8db0812b17540168d92812700945a340698baa1122025c20701ad00fe0658836802b0054291800b0752139427484db007e397c138900b023e0ee402583eb062d00fe00a84710a4601a401f85d3033e3352034c5d50bb6180c675404b89ba397c13885ab0496125a01fc19f19a1005600a8069009613742ea85db0c9e33ac012802d171e14c470b401580d2012c01f84db001613a4272843709da17542ed85d91ade35b46ba8d730b76024c72f809518762f4400a8143055a2964058850c802b002c26d832d01da0c4c77380150f8101a6025803f00d214c400584e50baa176c0498e3880d3002c27284870baa012e00584e5013a14c40258ccb00b700b46fe404b813a14c401f804b192600b46ab404b801613a426e809d0a62166c3278071055e106c3af84db079e01a41048095011a012c0d7817306260e5402d8e230ba6389a02dc13b09ba136c2dd805b037a060c10985110c1e08320b9c2f505ee122a04ac3290815012e04e800b0a6213742cd864f083613a4034820900e20abc24686bd0ebe) (ReplayFast.packedGroup 6 0x3b6004800d1a26150c02e84ff01bb34b42e88d2a814b13d402e408b811616a2050c009004a1112048c543001201d6283805380a616a2009c0750013070c07e81b300260024050854303c6089c3278091189e372414080a5049a1b0c17340a18a86011c0ad809183f201fc0b184c30996150c0488a7b04e23ecc2328355093502460b184cb00fe03740fc84c30606150c0ec816114fa29fc1e7827103be397c2798a3b0dba06140de81d5150610741a2822308223cb431e8f0d014221c437186450b0618c2004c1c301fa06cc009854301da00240b184c30996150c11a8139063a024414185f91dde0e54015875d1b423da46cc851301fe126211ac02b14ba36647d9825d08c9089e0f18be2801300242a180ed83c60f4a004c543001204e418e85f901220e541af836505da00ac38a80ed17b102460488332801317e4004802b14b900260b18543051e0cf4004839504da3b8c09b812300563682091c2230822048a0b1c543044e0d7c1b1845702c5089e1da822702c60b6a07ec2d50366070c009854304fe03f43278543046a372207ec543008e03f213fc00505aa06cc0e1811b0a863b8c13f827103be397c1208423030a06f40f48fc7042a085c08586d9004a1b947968b7685ab06cc21742a78e4e0a0213dc395051d088616d8fb28367070c0d98221001a150c0f1827b0a86193c1f9427b801a150c0f185d9049b0f3c0ef8e5f09e606140de816114d204e42848f0682c309c417983cf09e6150c040828f02c20ed413686dd067a0cbc02642218386150c110823581a20f3a110c1b3001a176411085430c9e00945a94221879e13cc0128b568367150c0e181b301a2024c00941b38386004c126827b054e003416a802b081e150c6bf813b001e296c1478395059a048c0d9871f044206f436b823506d10b560158c3e81ff03fc16a42a7801a00ac5ea427b8a8600342ec85d5054e3752126c01305d20e4c13d824d004a00ac59e424d86e209321c9c00d004a2c42174c5430bb20a9c17443318a860a9a174c02b0b3d0a9e0028ee284f700ac0128b0a838f00141fd814d038d070e153801f04f6070c2a1864f15dd070e00f82a7000a150c7718af70a86070c13d801f054e00147718aa105f2004c111841105cb150c72f8265037a3dd482b41d989e20762153c1c304f6007c1538543079e193c26d82f9029a01042ec81c715fa0236132808c854f150c1e7864f09b600342ec8add1dc62b8213dc01f04f60a9a16ad035076e0e4a155c4e902990a9e0158ad084af0c7478382830dbd070e08d824b02cb150c1e7827103be397c0b288c90386169c31e415b863a0a0c14040fd804a2dba049c5430b51004e2a180fd0026106c0ad8093207a0ec4022c1df008a01ba0adc0fd0026046c049854308560172049c0fd0026148c08d8164802700ac00980fd02b606dc049415b854e03f4009854309b613fc0ad800d07e102d62a18f9d08ae0ec481e8257016a0c42153c01304f7007c01585d515a5092e00f802b004a2a2a0f1c37d03c609e20fcc54300ee0e047b48f1d1ede068431a82e281fb150c07e81ca83b3150c15341c78a8609c40ef81d7074a0a6480e80eb8c020852046c0eb05b60bf422b8337011903f607e8013003e1754572416584e2077c72f81f903d20b5416b83f481fb004c07e854302ca020c0e3802b1af1071e00680128163175405841658a86022c0068025169903f62a1800d01a2193c6df84f309390346041808b89b612041be82e91f05020e26d848113c23e0c020824a803309ec0e383b708a63dc40ec8ea101a216ca009c3cf002613d427d811b0a860aac2158019207a115200cc11b0a8611541d884491f3a115c03783e3011602340418331062203f400c816505ae03c41724455804a007c547442b89f613fc2a1827103be397c13281f9207a07a477b82d507eb3f1c84142ab89b613d4155842b0a86056c27f842f1f3a113c0158da117b2310c6be83f514b9113e1d884ac885f0094230442b89ea13fc70f85d11c390aae2a1815b0556193c6e480111c35106e1d684571cc9099613881df1cbe070c1324013879e004c6f185430835004e6f484f30025106e327802b1b0d105e0138d86879f150c0e543a98ba237a21b3c36704560c1a1b3c349045706bc01d8409045617642ea8367192a14046744367881200ec0d7822b0752175426f83670c9e335a1b3c409007606bc1b3822a8753102401d81af082608ae26f8c850456324c28084148457332c017864f193906be01d84f30751024618e851701221c7a03dc07b19a502ae011802f155100ee11583cf05ea00ec11583cf015606bc1544401863e1002154c231000a04d40999037062a073c0bd821505520ef42618686815702ac01d83cf035e08ac17a84e504620e9e18a83798c360d3e118813301c60e0a025d07b0abe0744191804b0a4906be115803b035e0ea2132c3790c7a0ce4344422b88120d9c1a741978262065a0e4c2650f1902ae1d381c9085e08ac0e483cf007610242a280ab00522c6a1a6c54504e908ae20481c9005e326a0e4c00d074d05460e4815083e30d340f8822b0f050f3e31583a7882a0d3c01d8409054a00a4590434f88d6102213ac0051d2906be0028156807700ec0d78c9280c3175455b403b875201841a7803b097a0c1c1ff80051d1a39c42ea827480c3)))) (q (q (q (ReplayFast.packedGroup 6 0xd60d2814501b600d202ac4df00a901de29d807681f703ec0d0800d190a17d4002834b0a8e06540fc9037038d06562a3800d190a09c40048cf31dda17aa07dc3f701f60d9c0ca802d004a2cb20cac0fb06ce17d407d83670342065401681c6832b07441528e5f03e103ee0d080fb190a06542f540fb869607040e38005034203ec1be8547206e099400281a10a8e40dc0f841c183420656155834b032a07040e883ca841b015c67941a183420834111802b1901088e0068372841b33e40068cfc83f300342d641a1834207e467d8201805a0d9a0fcc02f034234740d083a083ef07640e141ef8226002415641a183de07dc2808231034213941fd83a683ef07bc0fb81a109ca13dc1fd837303e3176c0f841f783de33f40d084e509ee0fec0e641a1834207ba0f8c5d91a8507be1a581c6837b192406e41a18342176425b41a1834207bc2808231000a16a42b58133026a0fec18a8539026e06f469e8d351a06183c12a8d3906ba05b41ca839d00422cd456484ad12e507be31f8d2c8343176c25b407780ee3c720b4c37b028a05a422e829f060101de7b483811ede01dc0d0829505c5071e0e383a1038307040e3800903b317542ed8d40839b176c68141c79a3a070400481c39a5e174c69541c18aa233ca0d9c00d19dd069e2ed8db4820f15140fb40c5858e041a042c00507c101be276832309be0cb476f80c508fe029c2f3838f1df60eac042806e809302040d680e7079201241c38eaa832300bc0158408830f00740138aa88303153c1cc84411ebd045e08b8201023105c666c85bb19bd05be08b81ef023105965ac85d316a9055610c8154829f13fc0a7408f89fe023a07dc0fb05f905860b7818682b70014127414d860e0d2209cc4350539048e24f825e82430b140d3411f800a0642083c50303e102ae01680aa81ff14ec0c040fd8bda0c5a011c0230615036e2818258819f00141b740b588fa036a052c37505210116082804481430c6c11e40978b7620da03fc3ab1e5101a62b28f731e5d015e02280570012347400480450741016e0408342808b0024115802b001208ac034804500b601fc045c02d1b1901a602b806880f70014737406980d201fc03d4069801208ac004806880f70114004848e808b011402bc00900ad016600683e680af00b41154045800a025c2a28ee30012015c7028009008a025c02b8c5917de380c10c80050a8a3b8c02c822305720d6409b82410a8a29cc767833b04da099202cc0050a8a3b8c03d80590115015e00285451dc6015a04fcd7b0022364204bc00908860024115802b0c21022e5398dc51c0a3164208808a80b300142a28ee31cbe077c7028c59037a06142088223020e027c02c83c680f701ec6e240918056007c567408d86523732045c2a706d5011600480450455020e1d48dea806300140184045808a0024016802516ca00ac5a0807f8a8a193a022c009005a00945b180050bb22dac2798e8d008901ee0068ddb002213d47458dfe80db36542e88d9280c318f423d866880af17642ea8e14808b00ac5a040178bb23652009c5d90baa2e32007c02d004a08a2004c009008a003c642400980c2002402285430236005c6558013193a00840f18aae802702d40ca8012802f002402280610a8601b464e8021155e058c26584c300f632dc02b8a43002e02047d98ccb04ba01ba02bc54300ad005e2618aaf1486020419e8005182e005c0378ee3026e0e540918cd280f7148c05283b11f3a113c6678ccb1ed2290c0df81c1199901b60308009008a150c72f81df182e001417c81bd030a033c66580a51dc632dc669815b0822088c521816105c901860308009008a2c84013854300da0f3c0688caa80db150c64e81f90c9e333460b8005199600441208595196e01ec66740618012011408f8009008a046c0b28c9c808b01142a1806103c6003c022806100da150c0454075812e0d42036c00706a50186007805d801a0aea02bc31d050604e412b86eb02e20482022c00f008a104a029c40f039101160298045016a003c2a1811b00260174002814d067e00842ec8ab90fb639c455880571569017608d8053008a02d4009800f059d0116007806100420114007854300ba003464d864f195901761988053001e003464d8cb105f2304c206822305c901160108053001e150c08d8075008a0174215806c80eb0034654405380a6003c030406d8bb23292029c00f023601b40b2805280db009c1ec4053801e007458c404589fe017200cc4ff07f5003e05080090a8600640078d05008a020c1e740458012003c10640138a860f3c17c81c7000a01040468504801f006402280a10012150c00981630996134c036805304f22f0c611840f001e292c7d9828f07020e541db8d091a1616ec7c3406d82c6134c2a1805304f233e45e18c2303f2397c17c840f1a1206f4685800f0b76292c13d8f10802700ac05080450032024418180090236150c2d4801305f214140e3801f1579006602280a10012003407e80750056349418d8163098633f403f81f91cbe006469381bd03aa34a4036823d01e229441ca83c281fb0034004820c80eb0024022854300e903b618e8282808b028400480ed008a344c05a8d04808b028407680090a8603f40b184c3060a40f41d880b5008a00ac67c40fd81da002407e80b5039903f6004801f157d) (ReplayFast.packedGroup 6 0x20c064841700ea02c40418035018e032600285948163020c03a80350162105c063c5db004e362a058c5010551020e03a8035032901d60418075004a06ba03ac503006a02c41188e81018e01d47af8153057e06a2063c23107323a0413a8503039e05ec10a8245035210140a740b1806a131c04180350bb2176c0148e18813f009c2494083806a020c13a8547013d020e013819701b6124a01ac035004a08aa01ac03509ee0f3a01ac0c7006a04e420f403587fe00d4280808307fe140401a80b0818f150c063804b079e14040588082818f13bc74a9037016236f2062c543079e09c40688e5f03be087c0958214816b0c6c170409f813e04ba051c0270052363204fc027004a003464d40978496061a04ac12316dd02366ec8085161101fe6d2807f1b71022e521831d195500fe01f8de8810b151c02f407f89ee0fea03ac50303023a0202fc0051f060df403a83608097140c002854300be05d41d6815b06260af201fc00d1b8100ee1cd8b5a802f012c00b853704ea00fa00bc04b007e041c28181b7002e00ec06480111afa00bc6e2403b807e012c00b8107001a0f9c025803f0a0606dc0838017005e064404f4017807e065c00b803f0096041c2aa802f0076005c025803f018a065c28181b71bfe38040838d8d010a3814539807f1bfa16ec17781410f3e0c6436c8fb90e9a1da41ca83268077005c01f819701b9005e01f8197007e012c0838503036e00ec0168191002d01fe281807f028a0cac7828f0905b21394798830e8083002c68f403f807e074472f804a807f010401f8095009602346c38005193a310c30c82251b32368420880970556022a04bcd7d015e15ea046c191012a00fc025808d000a0894041408d812a012c01f8619038a0aac00282250b7a025c0468491082203e405183d51995025e00282250c32025c24884110a32028e18d802b1d9633441fc8bb2812f2f8c6e48dcb07a2299a01fc03f0083019c025403f812a071401f8c9d1b0e022c6218d9b000a012c2a183fb206e13dc2448da11b3210440208d7d04b6099c0638a5d06ca088456840418a86078c02084190b8e037a01fc09504c602540e28191000a012c2a183fb206e13dc244803f0922012c04b85430822033c05180f902c206d405a80df01ae20ca07cc54302c60a3c26583951f663c541b2871f00561c4c655891d1995037e0da80b511ca20cc06f85bb199e2fe40658af281bf2fd466580cb15dd033e0f781890a32072428f409798ca319c6318151189e06242dd831b06da0ddc5508365044100fe2a181e3008205840da85c7016a025c5fe8cd3089600fc57b40978a86078c2e380970822239441980cf01af2fdc66680cb15e1033e2e88e290b76387204bcb9f182e31946338c631542032c04b40b581be07d405a8640812b02541ef80050096033c28080f8819f02c404ac04b000a39e40068005009603f404a82250bb232946c182ab0229025607e80cf0096035c09080950455048600680050096150c1fd9037091217646d38d831b66312c6d685bb03c6010420781b515aa171c0c688e481af03f40068005009613dc1fd803b0baa045406b8d80822b17640168d9481fb001402580fd044a17642ea8115045600b470a4115801a0aac6ea40fd819e03f40c885d9001a0014025854307f640dc2448115005632c208ac54303c601040da85c70056176467283ed02e209cc20788e481fb001402584f701f30fec0c840d7846213dc0028031069e0e0c02181db0355033e02580cf000a002c73c8d16819f012c07d8e630c91019e27e80ce809704a40ee80f900ce0e2c02580fd1b9e0044713406782520774152841d00ce0d9c06b80fd854a03f425940d7805a381a033c12903ba03e40e082a503a2151c21e80cd085a0f947ed80d7042608440338203025a01941298121022a0b4c1a341ef805633320f6c02d19390776094851a838f00ac0a641c1801634a2001c4fd000505b60058d0a8253176c094816d038e0a9401681c0839717546fc416d8bb605b20e3c1ed0a0200ea0b6c129040206446cb412982520a9408941298252176c0068d85005632ca094c5db038e072c1be800506a2078c26f81290baa33ac0158492825315ac1188315026609542948129052e05b20e5c5d50a3a2aec0108ca6838f077427e8fed076e14fc0398fcf024902460168090838b03ec68941c18bb238620d9c113098d06962e9811482d313a40b44195832a068611f8dec832b17642ed8dfa82a331946318c43024628ea0a2c4f702a1048e18f82ee8063134c30d83370681002e018800b19e6015c01881c2801700c40e28581002a002c06dc54704e900c60ec80570b0200540ec800b00620d340d940318b02005406d81450062160400a80290245051667881971a45048e5948197055d00c62c0800b03b2151413880151dda00c415640db8b02076400a83cf0a0613fc0f7400b8016048c106800b028a34142c08123002a140c0e5853701b5002e0a2800a831f00941b341458246051410681450246015c2a841458b0200540cb80dd0b0200540cb86488273150c13a404b8a06065c1c5804b00fe3c1416c8f090862063a091c1d9096d036e0088d26802b03ec00a4055800a015201bc547076215347ce903d0806136c1f483110272048c4f080368097140c0254055865a0c8c79580a500a9)) (q (ReplayFast.packedGroup 6 0x82404780b30582040a039c22f1fcd01ae160807300d60f747ab40398072006c03e80ad0072025408d8239036639b412481e905a202c413582b7014b1824052821480fb02b404a809f047206cc12480b1070a0194135822f0306085426f80a50c1500e604f80ad070a04040568039012a06cc0588e6d00fa01cc09280f105660cd40c184df0c19031627680f481830e1421680cd03260d6a044c005070a066c2ff8fef1f02109c103806504d609f40ea83db01121334755407d80fa0efa01ec09b01ea02b4276803d0b2a06ca01ec0ad017a13b408d80c11d4e045c16b8255048e06cc10a8e6d0c123f9401e8e64818302b40608193017a0e142a3821b014a01941d78fc70c1206ca061c14b036502d60bc82148137026c03340b1850e06ac0d840ad838e012a055c211041e0b0a052cffd04a1021e27680a5065a01547958383018610e40ac808681470204213409f84363fc204dc02d0299025e2ea82f0812713b40b78293012502560c58efb0601024e7fa8ff706010236275808c812307fc144408d80ca04740f94069827a01a2042c065027e07ca00dc15d089a02b419d8ecf1e7a0b2c00d402380422aaa007c00f00461022041c4df02ee11347f3407f9baa39c46e9407b8a8a09bc33e806180c2190a03ac543013501be26084570cf6240a033c2c900bf176c18640338bb600ca029ce6d0365013e2ed81ca809710cc2ae40439c3a174c710403b812202ac204403980aa01ba01ac1e300bd005e6798003802e000a019c5d51c7100562228033002a344c0e0852300523472019c015060a0764005807b02e5005600181f7041a19240fb839701f5000e01a80030066065c00a80330006398c0ec8038806b00cc01a8003038200d400182f519fa00d40018372806b000c01a803b001a05b201dce63001a0d5a01cc003038500d60018648806706f4001c0350066000c1cf40358006063a013c00500c5000e0198003004e118c06d8b5b006a00ec058403585ba077c58684f716ea061411d8b6f043202d2013c033000600d40138039008600ec1bf4043804a334a01cc027007200942da40398a8610a41e7827103be397c27b81850256085410b810b004a26dc2b38cca806b00cc0018035097e009c01c8005008637ac6c38547206d010e002801104ea217429c8d9a806b00cc01a83cf0073140c2808dea806b000c17585d1079e140c01f4033801a000e0198003006a2d3c0168b1a806b063c019c003006607f45a84033806a000c019803901e900ee28085470b5100e628080928067000c1e2403185f62be2001c031000600cc231812f006700e4019803b098d00e6041804a800700c401a8039009e014c067800300ce28bc5a18b7116de0c7c0c4828b0392183c203804280cf01fc0514053806200e403380b1006200e40278067013d013e17a8067018e0d9c03382f5009d00e6018803900a6028c5b1802f1685014e01c8031006a014c0708031007204ba029c2ab0a86043c0978b7316e228bc04a8b42807300c401c804b833e0d9a01cc0310a8e020c02580390161012e3ed803a8073021401c4031806a00c402584fd006601d41188153026a16a42d08fe6809700c4019804b00a61404118856b02a604d40f382bf1fcd014e02985d50bb2080470a40538066014c0468501046215ac06b8135000a04cc0f38315026e0ac43078215042e03a408482ff0db20c643a685db0a2a2dfa046c01300a700cc0298501046215ac06b8135000a079c18a82b1042a03a44f0809680a7027c2a1805f012d012e018803300760314018803300760232018c0350062012c03f80c91cc6000c06780d1088e00bc5b38a2d16ca2c4c0c4805281a3009c73180290535032601a8031009601fc06481e10bb20372064c0310bb2034203fc4fd0a7e16a203ac0670225012e0188035009601d403f819104022d0203fc18f00eb01fc06f80750a02035c06480e30bb62e2a071c5db16fe28cc0918b8481bf035c223407f804e037c28384e50bb6175403f40df8a02035c06485fd034e0e7416685db0e3e36bc6d48a630e96100206bc501079d012e018804b0bb2035c5a480dd805e2daa06bc02700523652025c031006a17640688a3117120aac5a48b8302462df427b84e507f6012a068c5d5004e36da064c4e902fd00c60648501046200ec17a85c305ba1394018834f0629032604680c586ce1764012802d16d5023604185d90bb6023400e8b908077140417a82dd055100d601a803b07ae2d6c06285db16c1031628082dd02bd020e15580c4807700d401d8165006a00ec0cb808301632ddc2eb8b788107065c2ec804b8bb62e4201dc03b0a060b741e68b3c80770d342318197007600bc015804b163d00ee1a681e0806b00d401d80830162068417a84168163020c01d80b10192009465440c98192033e3ed84e5046213f409a85a106f2392a064c23109fa001409a8133206e16842128e4a818f074c2a0818304d6179414284fd010a05a40dd8fd907760ecc08840838076020c13a82311d020e642d085a31c96038c7a640838076020c0588035034a368c291802f1c0d02c601a81128107068c01d4075846215ac07b8e9d05be0ff40f3403b80ea020c0f580b109ee00d40638ded1bb600ec2eb8deb0462315407981af00e2108479140c7810601d401a85db00523782041c0b100ea) (ReplayFast.packedGroup 6 0x340018061000e00840e080450b39003600380031926000464280450299001e003800d003600042ea80191a19006e0018062800f000c00780070baa0142003c01b005a00840038001004e0102010c00f003b001400e8052800f0004004800f0a8e001c0d987db0065001e2ea801b000600ac000802100ae176c01d80070c0500860018507001e0014181802100963a340d94003801e000c0a38149070a0194135822d039e059c10a810d02f9008600780051cda008402880370005008600d800f0002012402b802d00be151c01a804e8037003c00285d50c5605340ab80230055003e010800f000600dc315801a8043016401e800f000600dc00d803903661754010802d05ee01d470a4059801e000c01b805d003500f60078003006e00f2025c0590a09003e0078063003500e62ec801a805f1ae436b87131f7e08da00dc00f005e194c0178003003600de01c8231006d00be0078d4503da36340028d9f009617442a190371b41003e034800f000200140058cfd19fe00bc0e64069801e011402540679a9a2f3c52b801702aa357a031c5d500573254028802b1a8d014664a805100c300b402a4029805210ea028cd6300c6358c0338cf500c2152403e805080cf358c03180671ac601842a481050a8e0b7413881df03ae087c14c901d042a180402840679ac6151c00680351a9d01860308d6c80c7176c6ba40619ac600341558d4e80ab01846ab403982921404118858b042a00141928118806f08cc28083bd013204d2017c05906dd007602c82dc800f001c007804a800f001c00e8055006d007600e80391525007600e802e80c317546ad40518baa014202cc4fd09f20184000805880c3018427c81bd09f2004a030c4fd09f2016602c84f909fa17542e88d6480b335cc2ec8d6280a317646b9404f808a025c00f814c809300040058d3a8077013c0dc402f86120382007c02f001d00e6012814c805f000400481c6801f00bc007804500cd009e022805e801f003c011c00100ad006602280f4802701140d9400f83ee000600c80a7003200041c8800f001a02ec121400f8072003c1f380390056008a007c03908dd000600080190236003c0c8803b0026009c01e40138032003c01d80e7043a06440d685f1014601b40098554804f13ac04f80e7043a023429b867d0092079407780aa801f000400c8537001e009c0288ee507d5009e0078019000214dc0288ee5004d014600c803b035a014408d80e71e82081c10e842680730064155819100720fac0c8855500730064275864d01aa00ea00cc0010072150c00c8271079e01cc066806100d601647b2905680b3150c03983cf04e201e4030806b1d0640541a2859280330164031801907d5018e00c80590aa9017600683c480b3016400c802680b3006400d4027805618aa00cc0010072017400c8027054205ac0348242804f01740318059004d01a62ea8ca3003e2b4a013c05d00c602bc00c80390002150c772806f004e36646cd8d7d1b3a361c18d80a9024e3c5c56880b71685018e02e8e7f000200e42a18ee500ba01d400c8087004e13b40378063013a0f7c04980b10ad201d413484bb0b7617546518ad31892032c207886e80c700e4000807500ba090a00cc0390002150c772802700ba006405780631cfa00e40008543004e3b9402e8019015e018c0fd85d51b4a36043028c4880c736646cd8a5d1afa367409e8321051a02e200cc0390002150c772805d09da01d400c8063175a007c54b406384860f7c0fd85d51b4a0ad4624405d80d2018c02e4069807200040348005003101a60008039004e150c772806900c601ec13181bf000200e42a180bb077200ac1478ccd19560e540508cca80d3009c031806900bb00ac02e4069800a00e400085431dca0064034807b8056333a034c02b199633345218cb7011601a2031c0630072000403a85d50545018e01c800100ea02ea013c00500c6009c01e406380f6000403185810bb21754006807e80f7006c013c0270071018e03d8039000213b4031807505ee17642ea801f19d101ee01c800109da018c03a80bb0aa900e600080390a8a01cc138806100f601e40418689204a0ce2041c001007201f603582dc80f301e416e407b857e397a03cc54504e201cc03085a71cbd01ce0cc907c80d709c42a2838503be397c030807b078203aa01ec3eb0aa9004e01480128073003c2ea8261001e17540c8802d1945003e0078442803700ac20a400f832207b2000c0ad0002067429d800f085a3f3405f84eb043602442bb400f815a0004072800f015a000407f8079043602fa000c005015a00e411c809f0002006c1c2806504d63f1c80a807d036500060568039013e000200dc01b007a0534006802501c100f600d82eb071a02b401c8071013e08e413b83850cc6019406c848b03660e14080826b0306137c01e80d300e500f6135818302fa08bc05a84df1ee201ac10280aa807302b404d85470112006c0d980c31dca018c0a68039003e025a01cc40b097206e402180ed027a007c3ae83a315e1006e062803d0072006c07a407d9f9a03041c28101042a04343d3843f0165006e0568239013e0e14032826b018240547e38101017a006c05281b2807300f404f80ad007200060cd85e7070a0214135842704fa000415f8083036500e601e803901e901ce150822f00e6))) (q (q (ReplayFast.packedGroup 3 0x5c00080190012003c2a3800501860bac00b8001003200240038ded0ba600fa00dc0170002006400481b3001e00642a38017008e00040048007000a16540214017800e000c6b1802706ca000c0038019001e151c01180351a9a006c00b8bcf001a0e242bf8025030a295c21d805b1f99009e00180070032003c2a38023006a353403b8d61002235445e7801b002e0034002835f06c20e540268d6307de00bc38f8f15004a359421d85950102019a011c00700062b2c00f800c8037003c00c8547001a001c00180050bce008a00cc00d000e000c00780190002006c08f8023803e2b2a00dc0030032000401480548033) (ReplayFast.packedGroup 2 0x31642a3859518c6011c00f8c4f006a2a82005c0010026002600380030415000600580010006018c004400b800e003c005801d185900260038003186a00046134007801e001c00c8017000200240e082f90029002600d80170002006400480f5001e00642a380170002001c01a8009001a007c018401b8036)) (q (ReplayFast.packedGroup 1 0x305c6368c670016003462a814b09fe151c29d8c5900e231942288011189e04c41248c63086e050c09d88dc801b002c00080070012305c0078005005a) (ReplayFast.packedGroup 0 0x7000200240228579004200040048045020a001c001800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26662 : (runProg 6 (evenMask 217) (s26662,get4 s26662 0) p26662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s26662 := ⟨⟨⟨⟨⟨⟨Z141,Z5007,Z141,Z141⟩,⟨(R u96 Z1238 96),(R Z6618 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R Z7280 u74 74) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3043,(R Z7799 u105 105),Z3043,Z3043⟩⟩,⟨⟨Z380,Z5203,Z380,Z380⟩,⟨(R u32 Z1532 32),(R (R Z6866 u105 105) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R Z7401 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3254⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5695,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7028 u122 122),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2616 113),(R Z7509 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6158 u122 122),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1960,(R Z7164 u122 122),Z1960,Z1960⟩,⟨Z2787,(R Z7649 u122 122),Z2787,Z2787⟩,Z3860⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5068,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1360,Z6686,Z1360,Z1360⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7308 u75 75),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3103,(R Z7822 u105 105),Z3103,Z3103⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5254,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z6925 u75 75) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),(R Z7430 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3337⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5769,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R (R Z7075 u77 77) u105 105),Z1834,Z1834⟩,⟨Z2670,(R Z7543 u122 122),Z2670,Z2670⟩,Z3644⟩,⟨⟨Z1131,(R Z6298 u77 77),Z1131,Z1131⟩,⟨Z2002,(R (R Z7182 u74 74) u75 75),Z2002,Z2002⟩,⟨Z2828,(R Z7671 u105 105),Z2828,Z2828⟩,Z3883⟩⟩,⟨⟨⟨Z263,Z5110,Z263,Z263⟩,⟨(R u32 Z1431 32),(R Z6783 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R Z7335 u75 75),Z2295,Z2295⟩,⟨(R Z3156 u121 121),Z7848,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u5 Z632 5),Z5287,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1608 96),(R Z6952 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),(R (R Z7461 u77 77) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3427⟩,⟨⟨Z1005,Z5994,Z1005,Z1005⟩,⟨Z1866,Z7110,Z1866,Z1866⟩,⟨(R u113 Z2720 113),(R Z7565 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩,⟨⟨Z1167,Z6354,Z1167,Z1167⟩,⟨Z2025,(R Z7202 u74 74),Z2025,Z2025⟩,⟨Z2866,(R Z7738 u122 122),Z2866,Z2866⟩,Z4812⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5152,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1486,Z6827,Z1486,Z1486⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7375 u75 75),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,(R Z3205 u122 122)⟩,⟨⟨Z735,Z5436,Z735,Z735⟩,⟨(R u96 Z1650 96),Z6999,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7482 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3496⟩,⟨⟨Z1035,Z6070,Z1035,Z1035⟩,⟨(R (R Z1922 u69 69) u97 97),Z7144,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2770,(R Z7613 u105 105),Z2770,Z2770⟩,Z3810⟩,⟨⟨Z1195,(R Z6484 u122 122),Z1195,Z1195⟩,⟨(R u112 Z2070 112),(R Z7249 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2950 57),Z7775,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5046,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R Z6630 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R (R Z7290 u74 74) u122 122),Z2191,Z2191⟩,⟨(R Z3048 u121 121),(R Z7805 u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z404,Z5224,Z404,Z404⟩,⟨(R u96 Z1546 96),(R Z6886 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7406 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3262⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5727,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7036,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z7526,Z2645,Z2645⟩,Z3616⟩,⟨⟨Z1102,(R Z6194 u74 74),Z1102,Z1102⟩,⟨Z1971,Z7168,Z1971,Z1971⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7657 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5072,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u89 Z1390 89),(R Z6708 u122 122),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2260 48),(R Z7314 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,(R (R Z7827 u105 105) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z590,Z5259,Z590,Z590⟩,⟨(R u32 Z1580 32),(R Z6934 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),(R Z7444 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3357⟩,⟨⟨Z969,Z5785,Z969,Z969⟩,⟨Z1846,Z7082,Z1846,Z1846⟩,⟨Z2674,(R Z7548 u105 105),Z2674,Z2674⟩,Z3651⟩,⟨⟨Z1138,(R Z6318 u77 77),Z1138,Z1138⟩,⟨Z2009,(R (R Z7188 u74 74) u77 77),Z2009,Z2009⟩,⟨Z2832,Z7677,Z2832,Z2832⟩,Z4749⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5133,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),(R Z6792 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,(R (R Z7340 u75 75) u122 122),Z2311,Z2311⟩,Z3164⟩,⟨⟨Z671,Z5299,Z671,Z671⟩,⟨(R u32 Z1629 32),Z6958,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),(R Z7467 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3436⟩,⟨⟨Z1017,Z6010,Z1017,Z1017⟩,⟨Z1870,Z7116,Z1870,Z1870⟩,⟨Z2734,Z7576,Z2734,Z2734⟩,Z3756⟩,⟨⟨Z1180,Z6394,Z1180,Z1180⟩,⟨Z2029,(R Z7213 u74 74),Z2029,Z2029⟩,⟨Z2888,(R Z7748 u105 105),Z2888,Z2888⟩,Z4860⟩⟩,⟨⟨⟨Z336,Z5173,Z336,Z336⟩,⟨Z1501,Z6846,Z1501,Z1501⟩,⟨(R u48 Z2351 48),(R (R (R Z7380 u75 75) u105 105) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3210 u122 122)⟩,⟨⟨Z739,Z5537,Z739,Z739⟩,⟨(R u96 Z1658 96),(R Z7009 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2554 113),(R (R Z7486 u77 77) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z1039,(R Z6090 u122 122),Z1039,Z1039⟩,⟨Z1931,(R Z7149 u122 122),Z1931,Z1931⟩,⟨Z2774,(R Z7620 u122 122),Z2774,Z2774⟩,Z3820⟩,⟨⟨Z1199,(R Z6542 u105 105),Z1199,Z1199⟩,⟨(R u57 Z2086 57),(R (R Z7258 u74 74) u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2962,(R (R Z7779 u105 105) u122 122),Z2962,Z2962⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨Z186,Z5060,Z186,Z186⟩,⟨(R u89 (R u73 Z1286 73) 89),(R Z6650 u105 105),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨Z2209,(R (R Z7295 u75 75) u77 77),Z2209,Z2209⟩,⟨Z3054,Z7811,Z3054,Z3054⟩⟩,⟨⟨Z475,Z5235,Z475,Z475⟩,⟨(R u96 Z1556 96),(R Z6898 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),(R Z7415 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z924,Z5742,Z924,Z924⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7058 u75 75),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7530,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩,⟨⟨Z1121,(R (R Z6234 u75 75) u77 77),Z1121,Z1121⟩,⟨Z1975,Z7172,Z1975,Z1975⟩,⟨Z2815,Z7662,Z2815,Z2815⟩,Z3874⟩⟩,⟨⟨⟨(R u5 Z218 5),Z5091,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨(R u89 Z1401 89),Z6746,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2274 112),(R Z7320 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3124 57),(R (R Z7831 u105 105) u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5263,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1600 96),(R Z6940 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),(R Z7451 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3394⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5883,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1853,(R Z7092 u122 122),Z1853,Z1853⟩,⟨Z2679,(R Z7554 u122 122),Z2679,Z2679⟩,Z3672⟩,⟨⟨Z1142,(R Z6330 u77 77),Z1142,Z1142⟩,⟨Z2016,(R (R Z7194 u74 74) u77 77),Z2016,Z2016⟩,⟨Z2836,(R Z7682 u122 122),Z2836,Z2836⟩,Z4766⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5141,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6799 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R (R Z7359 u75 75) u122 122),Z2315,Z2315⟩,Z3175⟩,⟨⟨Z679,Z5305,Z679,Z679⟩,⟨(R u32 Z1636 32),(R Z6975 u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z7471 u77 77) u105 105) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨Z1022,Z6026,Z1022,Z1022⟩,⟨(R u5 Z1880 5),(R Z7130 u105 105),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2754,(R Z7598 u105 105),Z2754,Z2754⟩,Z3761⟩,⟨⟨Z1186,Z6434,Z1186,Z1186⟩,⟨(R u48 Z2045 48),(R (R Z7224 u74 74) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7756 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z4887⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5182,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1510 89),Z6855,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2362 48),(R (R Z7385 u75 75) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3232⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5592,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7017 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2602 113),Z7493,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3512⟩,⟨⟨(R u5 Z1045 5),(R Z6110 u77 77),(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1948,(R Z7153 u105 105),Z1948,Z1948⟩,⟨Z2778,Z7628,Z2778,Z2778⟩,Z3828⟩,⟨⟨(R u32 Z1215 32),(R Z6574 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2140,(R (R Z7269 u74 74) u122 122),Z2140,Z2140⟩,⟨(R u57 Z3003 57),Z7786,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4948⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5064,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1327,Z6666,Z1327,Z1327⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7301 u75 75) u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3078,Z7817,Z3078,Z3078⟩⟩,⟨⟨Z519,Z5242,Z519,Z519⟩,⟨(R u96 Z1560 96),(R (R Z6910 u74 74) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R Z7422 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5746,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1818,(R Z7070 u77 77),Z1818,Z1818⟩,⟨Z2661,(R Z7536 u122 122),Z2661,Z2661⟩,Z3637⟩,⟨⟨Z1126,(R Z6278 u75 75),Z1126,Z1126⟩,⟨Z1992,(R (R Z7176 u74 74) u75 75),Z1992,Z1992⟩,⟨Z2821,(R Z7667 u105 105),Z2821,Z2821⟩,Z3878⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5100,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1420 32),(R (R Z6761 u74 74) u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z7328 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,(R Z7841 u122 122),Z3147,Z3147⟩⟩,⟨⟨Z622,Z5267,Z622,Z622⟩,⟨(R u96 Z1604 96),(R Z6944 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2461 48),(R Z7455 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3412⟩,⟨⟨Z992,(R Z5966 u75 75),Z992,Z992⟩,⟨Z1859,(R Z7104 u122 122),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7560,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3680⟩,⟨⟨Z1146,(R Z6342 u77 77),Z1146,Z1146⟩,⟨Z2020,(R (R Z7198 u74 74) u77 77),Z2020,Z2020⟩,⟨Z2840,(R Z7686 u122 122),Z2840,Z2840⟩,Z4776⟩⟩,⟨⟨⟨Z308,Z5145,Z308,Z308⟩,⟨Z1466,(R Z6815 u122 122),Z1466,Z1466⟩,⟨(R Z2342 u105 105),(R (R Z7370 u75 75) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3181⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5368,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1645 96),Z6992,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R Z7477 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3489⟩,⟨⟨Z1027,(R Z6042 u77 77),Z1027,Z1027⟩,⟨Z1905,Z7136,Z1905,Z1905⟩,⟨Z2763,Z7606,Z2763,Z2763⟩,Z3793⟩,⟨⟨Z1190,(R Z6468 u105 105),Z1190,Z1190⟩,⟨(R u112 Z2061 112),(R (R Z7231 u74 74) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7768,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4910⟩⟩,⟨⟨⟨Z374,Z5186,Z374,Z374⟩,⟨(R u32 Z1522 32),Z6862,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R (R Z7395 u75 75) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3248⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5638,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,(R Z7021 u105 105),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z7502,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3531⟩,⟨⟨Z1077,(R Z6142 u105 105),Z1077,Z1077⟩,⟨Z1955,(R Z7157 u105 105),Z1955,Z1955⟩,⟨Z2783,Z7643,Z2783,Z2783⟩,Z3832⟩,⟨⟨(R u96 Z1229 96),Z6594,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,(R (R Z7274 u74 74) u105 105),Z2156,Z2156⟩,⟨Z3032,(R Z7795 u122 122),Z3032,Z3032⟩,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5014,Z158,Z158⟩,⟨(R u96 Z1241 96),(R Z6620 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R Z7284 u74 74) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3044,(R (R Z7800 u105 105) u122 122),Z3044,Z3044⟩⟩,⟨⟨Z385,Z5211,Z385,Z385⟩,⟨(R u32 Z1533 32),(R Z6867 u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R Z7403 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3259⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5697,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R Z7031 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z7511,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6162,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1968,Z7165,Z1968,Z1968⟩,⟨Z2795,Z7650,Z2795,Z2795⟩,Z3861⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5069,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1380,Z6694,Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z7310 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3104 u122 122),(R (R Z7824 u105 105) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z565,Z5255,Z565,Z565⟩,⟨(R u32 Z1576 32),(R Z6926 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),(R (R Z7431 u77 77) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3339⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5770,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R (R Z7079 u77 77) u122 122),Z1843,Z1843⟩,⟨Z2671,Z7544,Z2671,Z2671⟩,Z3645⟩,⟨⟨Z1133,(R Z6302 u77 77),Z1133,Z1133⟩,⟨Z2004,(R (R Z7183 u74 74) u75 75),Z2004,Z2004⟩,⟨Z2829,(R Z7672 u105 105),Z2829,Z2829⟩,Z3885⟩⟩,⟨⟨⟨Z267,Z5116,Z267,Z267⟩,⟨(R u32 Z1432 32),(R (R Z6786 u77 77) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,(R (R Z7336 u75 75) u105 105),Z2305,Z2305⟩,⟨(R Z3157 u121 121),(R Z7850 u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u5 Z633 5),Z5292,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨Z1624,Z6953,Z1624,Z1624⟩,⟨(R u112 Z2473 112),(R Z7463 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3428⟩,⟨⟨Z1014,Z5998,Z1014,Z1014⟩,⟨Z1867,(R Z7111 u105 105),Z1867,Z1867⟩,⟨(R u113 Z2724 113),Z7566,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3719⟩,⟨⟨Z1175,Z6370,Z1175,Z1175⟩,⟨Z2026,(R Z7205 u74 74),Z2026,Z2026⟩,⟨Z2867,Z7739,Z2867,Z2867⟩,Z4816⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5160,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R Z1488 u25 25),Z6828,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7377 u75 75) u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,(R Z3206 u122 122)⟩,⟨⟨Z736,Z5459,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z7002 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2549 113),(R (R Z7483 u77 77) u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨Z1036,(R Z6074 u105 105),Z1036,Z1036⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7145 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2771,(R (R Z7615 u105 105) u122 122),Z2771,Z2771⟩,Z3811⟩,⟨⟨Z1196,Z6486,Z1196,Z1196⟩,⟨(R u112 Z2071 112),(R (R Z7250 u74 74) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2953 57),(R Z7776 u105 105),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5057,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),(R (R Z6642 u105 105) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2200,(R (R Z7291 u74 74) u122 122),Z2200,Z2200⟩,⟨(R Z3049 u121 121),Z7806,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z405,Z5225,Z405,Z405⟩,⟨(R u96 Z1547 96),Z6889,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2399,(R (R Z7408 u77 77) u122 122),Z2399,Z2399⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5732,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7041 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,Z7527,Z2646,Z2646⟩,Z3617⟩,⟨⟨Z1105,(R (R Z6206 u74 74) u105 105),Z1105,Z1105⟩,⟨Z1972,Z7169,Z1972,Z1972⟩,⟨(R (R Z2809 u51 51) u53 53),Z7659,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5077,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1395,Z6710,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z7315 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,(R Z7828 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z591,Z5260,Z591,Z591⟩,⟨(R u32 Z1581 32),(R Z6936 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R (R Z7446 u77 77) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3359⟩,⟨⟨Z980,Z5798,Z980,Z980⟩,⟨Z1847,Z7086,Z1847,Z1847⟩,⟨Z2675,(R (R Z7549 u105 105) u122 122),Z2675,Z2675⟩,Z3654⟩,⟨⟨Z1139,(R (R Z6322 u77 77) u105 105),Z1139,Z1139⟩,⟨Z2010,(R (R Z7189 u74 74) u77 77),Z2010,Z2010⟩,⟨Z2833,(R Z7679 u122 122),Z2833,Z2833⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5138,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z6796,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R Z7341 u75 75),Z2312,Z2312⟩,Z3165⟩,⟨⟨Z676,Z5302,Z676,Z676⟩,⟨(R u32 Z1631 32),(R Z6964 u105 105),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2477 112),(R (R Z7468 u77 77) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3437⟩,⟨⟨Z1018,Z6014,Z1018,Z1018⟩,⟨Z1871,Z7117,Z1871,Z1871⟩,⟨Z2748,Z7577,Z2748,Z2748⟩,Z3758⟩,⟨⟨Z1181,Z6418,Z1181,Z1181⟩,⟨Z2030,(R Z7217 u74 74),Z2030,Z2030⟩,⟨Z2890,(R (R Z7751 u105 105) u122 122),Z2890,Z2890⟩,Z4861⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5174,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1503 89),Z6848,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2352 48),(R (R Z7381 u75 75) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3211⟩,⟨⟨Z740,Z5543,Z740,Z740⟩,⟨Z1712,(R Z7013 u122 122),Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7487 u77 77) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z1040,Z6094,Z1040,Z1040⟩,⟨Z1934,Z7150,Z1934,Z1934⟩,⟨Z2775,Z7621,Z2775,Z2775⟩,Z3821⟩,⟨⟨Z1200,(R Z6558 u122 122),Z1200,Z1200⟩,⟨(R u57 Z2089 57),(R (R Z7262 u74 74) u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2965,(R Z7780 u105 105),Z2965,Z2965⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5061,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1292 73) 89),(R Z6652 u105 105),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨Z2212,(R (R Z7297 u75 75) u77 77),Z2212,Z2212⟩,⟨Z3067,(R Z7812 u122 122),Z3067,Z3067⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5236,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),Z6900,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),(R (R Z7416 u77 77) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5743,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7060 u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7532 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩,⟨⟨Z1122,(R (R Z6266 u75 75) u105 105),Z1122,Z1122⟩,⟨Z1976,(R (R (R Z7173 u74 74) u75 75) u77 77),Z1976,Z1976⟩,⟨Z2817,(R Z7664 u122 122),Z2817,Z2817⟩,Z3875⟩⟩,⟨⟨⟨Z247,Z5096,Z247,Z247⟩,⟨Z1404,Z6747,Z1404,Z1404⟩,⟨(R u112 Z2275 112),(R Z7324 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,(R Z7832 u105 105),Z3135,Z3135⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5264,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1601 96),(R Z6941 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),(R Z7452 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3395⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5943 u122 122),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1854,Z7093,Z1854,Z1854⟩,⟨Z2680,Z7555,Z2680,Z2680⟩,Z3675⟩,⟨⟨Z1143,(R Z6334 u77 77),Z1143,Z1143⟩,⟨Z2017,(R (R (R Z7195 u74 74) u77 77) u105 105),Z2017,Z2017⟩,⟨Z2837,Z7683,Z2837,Z2837⟩,Z4767⟩⟩,⟨⟨⟨Z300,Z5142,Z300,Z300⟩,⟨(R u96 Z1456 96),(R Z6803 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R Z7362 u75 75),Z2319,Z2319⟩,Z3176⟩,⟨⟨Z680,Z5306,Z680,Z680⟩,⟨(R u32 Z1642 32),(R Z6979 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R (R Z7472 u77 77) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨Z1023,Z6030,Z1023,Z1023⟩,⟨(R (R Z1892 u33 33) u53 53),Z7131,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7602 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3762⟩,⟨⟨Z1187,Z6454,Z1187,Z1187⟩,⟨(R u48 Z2048 48),(R Z7225 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7763 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z4889⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5183,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1516 u77 77),(R Z6856 u105 105),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2363 48),(R Z7386 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3233⟩,⟨⟨(R Z774 u77 77),Z5601,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1749,(R Z7018 u105 105),Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z7494 u105 105),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3514⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6122,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1950,(R Z7154 u105 105),Z1950,Z1950⟩,⟨Z2779,(R Z7630 u122 122),Z2779,Z2779⟩,Z3829⟩,⟨⟨(R u32 Z1216 32),Z6578,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,(R Z7270 u74 74),Z2144,Z2144⟩,⟨Z3005,(R Z7788 u122 122),Z3005,Z3005⟩,Z4973⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5065,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1335 89),Z6670,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R (R Z7304 u75 75) u77 77) u122 122),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3086,(R Z7818 u105 105),Z3086,Z3086⟩⟩,⟨⟨Z522,Z5243,Z522,Z522⟩,⟨(R u96 Z1561 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R Z7424 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3328⟩,⟨⟨Z936,Z5764,Z936,Z936⟩,⟨Z1821,(R Z7072 u77 77),Z1821,Z1821⟩,⟨Z2664,Z7538,Z2664,Z2664⟩,Z3639⟩,⟨⟨Z1127,(R (R Z6282 u75 75) u122 122),Z1127,Z1127⟩,⟨Z1993,(R (R Z7179 u74 74) u75 75),Z1993,Z1993⟩,⟨Z2822,(R Z7668 u105 105),Z2822,Z2822⟩,Z3879⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5101,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u32 Z1425 32),(R (R Z6772 u75 75) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R (R Z7329 u75 75) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u121 121),Z7842,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u5 Z626 5),Z5269,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1605 96),(R Z6945 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2462 48),(R Z7456 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3417⟩,⟨⟨Z993,(R Z5970 u77 77),Z993,Z993⟩,⟨Z1860,Z7105,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z7561 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3697⟩,⟨⟨Z1147,(R Z6344 u77 77),Z1147,Z1147⟩,⟨Z2021,(R (R (R Z7199 u74 74) u77 77) u122 122),Z2021,Z2021⟩,⟨Z2841,Z7687,Z2841,Z2841⟩,Z4778⟩⟩,⟨⟨⟨Z309,Z5146,Z309,Z309⟩,⟨Z1476,Z6819,Z1476,Z1476⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7371 u75 75),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3182⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5404,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1646 96),(R Z6994 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2506 113),(R Z7478 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨Z1029,Z6054,Z1029,Z1029⟩,⟨Z1911,(R Z7138 u105 105),Z1911,Z1911⟩,⟨Z2764,(R Z7609 u122 122),Z2764,Z2764⟩,Z3794⟩,⟨⟨Z1191,Z6474,Z1191,Z1191⟩,⟨(R u112 Z2064 112),(R (R Z7235 u74 74) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7769 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4915⟩⟩,⟨⟨⟨Z377,Z5196,Z377,Z377⟩,⟨(R u32 Z1523 32),(R Z6863 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R (R Z7396 u75 75) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3249⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7024 u122 122),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2613 113),Z7504,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3533⟩,⟨⟨Z1083,Z6146,Z1083,Z1083⟩,⟨Z1956,(R Z7160 u122 122),Z1956,Z1956⟩,⟨Z2784,Z7644,Z2784,Z2784⟩,Z3854⟩,⟨⟨(R u96 Z1232 96),Z6598,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R (R Z7275 u74 74) u105 105) u122 122),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3034,Z7796,Z3034,Z3034⟩,Z4998⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5042,Z159,Z159⟩,⟨(R u96 Z1242 96),Z6622,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7286 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3046 u121 121),(R Z7801 u105 105),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z386,Z5217,Z386,Z386⟩,⟨(R u32 Z1534 32),(R Z6868 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R (R Z7404 u77 77) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3260⟩,⟨⟨Z883,Z5712,Z883,Z883⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7034 u122 122),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2626,(R Z7524 u105 105),Z2626,Z2626⟩,Z3614⟩,⟨⟨Z1095,Z6166,Z1095,Z1095⟩,⟨Z1969,Z7166,Z1969,Z1969⟩,⟨Z2796,Z7651,Z2796,Z2796⟩,Z3862⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5070,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z1383 u25 25),Z6698,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2254 48),(R Z7312 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,(R Z7825 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z567,Z5257,Z567,Z567⟩,⟨(R u32 Z1577 32),(R (R Z6929 u75 75) u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2431 112),(R Z7432 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3351⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5771,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1844,(R Z7080 u77 77),Z1844,Z1844⟩,⟨Z2672,(R Z7546 u105 105),Z2672,Z2672⟩,Z3647⟩,⟨⟨Z1134,(R Z6310 u77 77),Z1134,Z1134⟩,⟨Z2006,(R (R (R Z7185 u74 74) u75 75) u122 122),Z2006,Z2006⟩,⟨Z2830,(R Z7675 u122 122),Z2830,Z2830⟩,Z3886⟩⟩,⟨⟨⟨Z289,Z5120,Z289,Z289⟩,⟨(R u96 Z1440 96),(R Z6787 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,(R Z7337 u75 75),Z2308,Z2308⟩,⟨Z3158,(R Z7852 u122 122),Z3158,Z3158⟩⟩,⟨⟨Z634,Z5293,Z634,Z634⟩,⟨(R u32 Z1627 32),(R Z6956 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R (R Z7465 u77 77) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3433⟩,⟨⟨Z1015,(R Z6002 u105 105),Z1015,Z1015⟩,⟨Z1868,Z7112,Z1868,Z1868⟩,⟨(R u113 Z2725 113),(R Z7571 u105 105),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3724⟩,⟨⟨Z1177,(R Z6374 u105 105),Z1177,Z1177⟩,⟨Z2027,(R (R Z7208 u74 74) u105 105),Z2027,Z2027⟩,⟨Z2876,(R Z7741 u105 105),Z2876,Z2876⟩,Z4821⟩⟩,⟨⟨⟨Z320,Z5167,Z320,Z320⟩,⟨(R u89 Z1497 89),Z6840,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2349 48),(R (R Z7378 u75 75) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3207 u122 122)⟩,⟨⟨Z737,Z5495,Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z7006 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2551 113),(R Z7484 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨Z1037,(R Z6076 u105 105),Z1037,Z1037⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,⟨Z2772,(R Z7616 u105 105),Z2772,Z2772⟩,Z3813⟩,⟨⟨Z1197,Z6534,Z1197,Z1197⟩,⟨(R u112 Z2073 112),(R (R Z7254 u74 74) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R Z7777 u105 105),Z2958,Z2958⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5058,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1281 89),(R (R Z6644 u105 105) u122 122),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,(R Z7292 u74 74),Z2203,Z2203⟩,⟨(R Z3051 u121 121),Z7807,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z471,Z5229,Z471,Z471⟩,⟨(R u96 Z1548 96),Z6893,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),(R Z7409 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z920,Z5733,Z920,Z920⟩,⟨Z1796,(R (R Z7046 u74 74) u105 105),Z1796,Z1796⟩,⟨Z2647,(R Z7528 u122 122),Z2647,Z2647⟩,Z3618⟩,⟨⟨Z1114,(R (R Z6222 u74 74) u122 122),Z1114,Z1114⟩,⟨Z1973,(R Z7170 u122 122),Z1973,Z1973⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7660 u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5083,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u89 Z1397 89),Z6740,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),(R Z7316 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R Z7829 u105 105),Z3115,Z3115⟩⟩,⟨⟨Z611,Z5261,Z611,Z611⟩,⟨(R u32 Z1582 32),(R Z6937 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),(R Z7447 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3361⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5858,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1848,Z7087,Z1848,Z1848⟩,⟨Z2677,(R Z7550 u105 105),Z2677,Z2677⟩,Z3658⟩,⟨⟨Z1140,(R (R Z6324 u77 77) u105 105),Z1140,Z1140⟩,⟨Z2014,(R (R Z7190 u74 74) u77 77),Z2014,Z2014⟩,⟨Z2834,Z7680,Z2834,Z2834⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5139,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z6797,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R Z7342 u75 75),Z2313,Z2313⟩,Z3166⟩,⟨⟨Z677,Z5303,Z677,Z677⟩,⟨(R u32 Z1632 32),(R Z6968 u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),(R (R Z7469 u77 77) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3439⟩,⟨⟨Z1019,(R Z6018 u122 122),Z1019,Z1019⟩,⟨Z1873,Z7128,Z1873,Z1873⟩,⟨Z2749,(R Z7590 u105 105),Z2749,Z2749⟩,Z3759⟩,⟨⟨Z1184,(R Z6422 u105 105),Z1184,Z1184⟩,⟨(R u48 Z2039 48),(R Z7219 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,(R Z7752 u105 105),Z2891,Z2891⟩,Z4863⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5178,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1505 89),(R Z6849 u105 105),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2360 48),(R (R Z7382 u75 75) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3222⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5547,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7015,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R Z7488 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩,⟨⟨Z1041,Z6098,Z1041,Z1041⟩,⟨Z1943,Z7151,Z1943,Z1943⟩,⟨Z2776,(R Z7624 u122 122),Z2776,Z2776⟩,Z3823⟩,⟨⟨(R u32 Z1209 32),Z6566,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7264 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,(R Z7781 u105 105),Z2999,Z2999⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5062,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6654,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2223,(R (R Z7298 u75 75) u77 77),Z2223,Z2223⟩,⟨Z3075,(R Z7815 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5240,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z6901 u74 74) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),(R (R Z7420 u77 77) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5744,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7061 u75 75) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7534,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩,⟨⟨Z1124,(R Z6270 u75 75),Z1124,Z1124⟩,⟨Z1977,(R (R Z7174 u74 74) u75 75),Z1977,Z1977⟩,⟨Z2818,Z7665,Z2818,Z2818⟩,Z3876⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5097,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R Z1411 u75 75),(R (R Z6749 u74 74) u77 77),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2279 112),(R (R Z7325 u75 75) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z7836,Z3141,Z3141⟩⟩,⟨⟨(R u5 Z620 5),Z5265,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1602 96),(R Z6942 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),(R Z7453 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3397⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5954,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1856,Z7094,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7556,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩,⟨⟨Z1144,(R (R Z6338 u77 77) u122 122),Z1144,Z1144⟩,⟨Z2018,(R (R Z7196 u74 74) u77 77),Z2018,Z2018⟩,⟨Z2838,Z7684,Z2838,Z2838⟩,Z4773⟩⟩,⟨⟨⟨(R u5 Z303 5),Z5143,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1457 96),Z6804,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,(R (R Z7363 u75 75) u105 105),Z2329,Z2329⟩,Z3179⟩,⟨⟨Z695,Z5351,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6980,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R (R Z7473 u77 77) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3456⟩,⟨⟨Z1024,(R Z6034 u74 74),Z1024,Z1024⟩,⟨Z1899,(R Z7134 u122 122),Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),Z7604,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3763⟩,⟨⟨Z1188,Z6462,Z1188,Z1188⟩,⟨(R u48 Z2050 48),(R Z7228 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7766 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4904⟩⟩,⟨⟨⟨Z353,Z5184,Z353,Z353⟩,⟨(R u32 Z1520 32),Z6857,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R (R Z7389 u75 75) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3234⟩,⟨⟨Z777,Z5603,Z777,Z777⟩,⟨Z1750,(R (R Z7019 u105 105) u122 122),Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R Z7498 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3521⟩,⟨⟨Z1070,Z6130,Z1070,Z1070⟩,⟨Z1951,(R (R Z7155 u105 105) u122 122),Z1951,Z1951⟩,⟨Z2780,(R Z7631 u122 122),Z2780,Z2780⟩,Z3830⟩,⟨⟨(R u32 Z1218 32),Z6582,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,(R (R Z7272 u74 74) u105 105),Z2145,Z2145⟩,⟨Z3030,(R Z7791 u122 122),Z3030,Z3030⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5066,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u89 Z1338 89),Z6674,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7305 u75 75) u77 77),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3087,(R (R Z7820 u105 105) u122 122),Z3087,Z3087⟩⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨(R u32 Z1573 32),(R Z6915 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),(R (R Z7427 u77 77) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3333⟩,⟨⟨Z941,Z5767,Z941,Z941⟩,⟨Z1822,(R Z7073 u77 77),Z1822,Z1822⟩,⟨Z2668,(R Z7539 u105 105),Z2668,Z2668⟩,Z3641⟩,⟨⟨Z1128,(R Z6290 u75 75),Z1128,Z1128⟩,⟨Z1996,(R (R Z7180 u74 74) u75 75),Z1996,Z1996⟩,⟨Z2823,(R Z7669 u105 105),Z2823,Z2823⟩,Z3880⟩⟩,⟨⟨⟨Z261,Z5103,Z261,Z261⟩,⟨(R u32 Z1426 32),(R (R Z6776 u75 75) u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z7330 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u121 121),(R Z7846 u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u5 Z627 5),Z5272,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1606 96),Z6949,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),(R (R Z7458 u77 77) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3418⟩,⟨⟨Z999,Z5974,Z999,Z999⟩,⟨Z1864,Z7108,Z1864,Z1864⟩,⟨(R u113 Z2718 113),Z7563,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3699⟩,⟨⟨Z1148,(R Z6346 u77 77),Z1148,Z1148⟩,⟨Z2022,(R (R Z7200 u74 74) u77 77),Z2022,Z2022⟩,⟨Z2864,(R Z7734 u105 105),Z2864,Z2864⟩,Z4779⟩⟩,⟨⟨⟨Z310,Z5147,Z310,Z310⟩,⟨Z1480,(R Z6822 u105 105),Z1480,Z1480⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7372 u75 75),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3184⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5408,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1648 96),Z6995,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2507 113),(R (R Z7480 u77 77) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨Z1031,Z6062,Z1031,Z1031⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7142 u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2768,Z7610,Z2768,Z2768⟩,Z3799⟩,⟨⟨Z1193,Z6478,Z1193,Z1193⟩,⟨(R u112 Z2065 112),(R Z7236 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2947 57),Z7770,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4916⟩⟩,⟨⟨⟨Z378,Z5197,Z378,Z378⟩,⟨(R u32 Z1530 32),(R Z6864 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2378 112),(R Z7397 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3250⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5693,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7025,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2614 113),(R Z7505 u105 105),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3534⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6150,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1957,Z7161,Z1957,Z1957⟩,⟨Z2785,(R Z7645 u105 105),Z2785,Z2785⟩,Z3858⟩,⟨⟨(R u96 Z1235 96),(R Z6602 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7276 u74 74) u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3035,(R Z7797 u105 105),Z3035,Z3035⟩,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5043,Z161,Z161⟩,⟨(R u96 Z1244 96),Z6624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R (R Z7287 u74 74) u122 122),Z2189,Z2189⟩,⟨(R Z3047 u121 121),(R Z7802 u105 105),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z403,Z5223,Z403,Z403⟩,⟨(R u32 Z1535 32),Z6883,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R Z7405 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3261⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5720,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7035 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z7525,Z2628,Z2628⟩,Z3615⟩,⟨⟨Z1101,(R (R Z6174 u74 74) u77 77),Z1101,Z1101⟩,⟨Z1970,(R Z7167 u122 122),Z1970,Z1970⟩,⟨Z2807,(R Z7653 u105 105),Z2807,Z2807⟩,Z3863⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5071,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u89 Z1388 89),(R Z6706 u122 122),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2255 48),(R (R Z7313 u75 75) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 Z3106 57),(R Z7826 u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z588,Z5258,Z588,Z588⟩,⟨(R u32 Z1578 32),(R Z6932 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2432 112),(R Z7433 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3352⟩,⟨⟨Z967,Z5774,Z967,Z967⟩,⟨Z1845,(R Z7081 u77 77),Z1845,Z1845⟩,⟨Z2673,(R Z7547 u105 105),Z2673,Z2673⟩,Z3649⟩,⟨⟨Z1137,(R Z6314 u77 77),Z1137,Z1137⟩,⟨Z2007,(R (R Z7186 u74 74) u75 75),Z2007,Z2007⟩,⟨Z2831,Z7676,Z2831,Z2831⟩,Z4745⟩⟩,⟨⟨⟨Z293,Z5127,Z293,Z293⟩,⟨(R u96 Z1444 96),(R (R Z6790 u77 77) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,(R Z7339 u75 75),Z2310,Z2310⟩,Z3163⟩,⟨⟨(R u5 Z638 5),Z5298,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1628 32),Z6957,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),(R Z7466 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3434⟩,⟨⟨Z1016,Z6006,Z1016,Z1016⟩,⟨Z1869,(R Z7115 u122 122),Z1869,Z1869⟩,⟨(R u113 Z2726 113),(R Z7575 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3741⟩,⟨⟨Z1178,Z6378,Z1178,Z1178⟩,⟨Z2028,(R (R Z7212 u74 74) u122 122),Z2028,Z2028⟩,⟨Z2887,(R Z7745 u122 122),Z2887,Z2887⟩,Z4854⟩⟩,⟨⟨⟨Z335,Z5172,Z335,Z335⟩,⟨(R u89 Z1499 89),(R Z6841 u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2350 48),(R (R Z7379 u75 75) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3208⟩,⟨⟨Z738,Z5526,Z738,Z738⟩,⟨(R u96 Z1655 96),Z7008,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2552 113),(R Z7485 u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨Z1038,Z6078,Z1038,Z1038⟩,⟨Z1930,Z7147,Z1930,Z1930⟩,⟨Z2773,(R Z7617 u105 105),Z2773,Z2773⟩,Z3818⟩,⟨⟨Z1198,Z6538,Z1198,Z1198⟩,⟨(R u112 Z2074 112),(R Z7257 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z7778 u105 105),Z2959,Z2959⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5059,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R u73 Z1283 73) 89),(R Z6646 u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2204,(R (R Z7293 u75 75) u77 77),Z2204,Z2204⟩,⟨Z3052,(R Z7809 u122 122),Z3052,Z3052⟩⟩,⟨⟨Z472,Z5230,Z472,Z472⟩,⟨(R u96 Z1549 96),(R Z6894 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),(R Z7411 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z922,Z5738,Z922,Z922⟩,⟨Z1797,(R (R Z7050 u74 74) u122 122),Z1797,Z1797⟩,⟨(R (R Z2649 u50 50) u51 51),Z7529,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z1119,(R Z6226 u74 74),Z1119,Z1119⟩,⟨Z1974,(R Z7171 u122 122),Z1974,Z1974⟩,⟨(R (R Z2813 u51 51) u53 53),Z7661,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5084,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u89 Z1399 89),(R Z6741 u105 105),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2273 112),(R (R Z7317 u75 75) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,(R (R Z7830 u105 105) u122 122),Z3121,Z3121⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5262,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z6939 u77 77) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R (R Z7450 u77 77) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3392⟩,⟨⟨(R Z984 u81 81),Z5879,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1852,(R Z7088 u105 105),Z1852,Z1852⟩,⟨Z2678,(R Z7551 u105 105),Z2678,Z2678⟩,Z3665⟩,⟨⟨Z1141,(R Z6326 u77 77),Z1141,Z1141⟩,⟨Z2015,(R (R Z7192 u74 74) u77 77),Z2015,Z2015⟩,⟨Z2835,Z7681,Z2835,Z2835⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5140,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z6798,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R (R Z7355 u75 75) u105 105),Z2314,Z2314⟩,Z3167⟩,⟨⟨Z678,Z5304,Z678,Z678⟩,⟨(R u32 Z1633 32),Z6974,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),(R (R Z7470 u77 77) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨Z1021,Z6022,Z1021,Z1021⟩,⟨(R u5 Z1875 5),Z7129,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2750,(R Z7594 u122 122),Z2750,Z2750⟩,Z3760⟩,⟨⟨Z1185,Z6426,Z1185,Z1185⟩,⟨(R u48 Z2044 48),(R (R Z7220 u74 74) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2892,(R Z7753 u105 105),Z2892,Z2892⟩,Z4878⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5179,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1507,(R Z6853 u122 122),Z1507,Z1507⟩,⟨(R u48 Z2361 48),(R Z7383 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3226⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5561,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7016 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2574 u122 122),Z7491,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3510⟩,⟨⟨Z1042,(R Z6102 u74 74),Z1042,Z1042⟩,⟨Z1946,(R Z7152 u105 105),Z1946,Z1946⟩,⟨Z2777,(R Z7627 u122 122),Z2777,Z2777⟩,Z3827⟩,⟨⟨(R u32 Z1210 32),Z6570,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,(R (R Z7265 u74 74) u105 105),Z2136,Z2136⟩,⟨(R u57 Z3000 57),(R Z7784 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5063,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1307,Z6658,Z1307,Z1307⟩,⟨Z2232,(R (R (R Z7300 u75 75) u77 77) u105 105),Z2232,Z2232⟩,⟨Z3077,(R Z7816 u122 122),Z3077,Z3077⟩⟩,⟨⟨Z518,Z5241,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z6905 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),(R Z7421 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5745,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7065 u75 75) u122 122),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2660,Z7535,Z2660,Z2660⟩,Z3635⟩,⟨⟨Z1125,(R Z6274 u75 75),Z1125,Z1125⟩,⟨Z1989,(R (R Z7175 u74 74) u75 75),Z1989,Z1989⟩,⟨Z2820,Z7666,Z2820,Z2820⟩,Z3877⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5098,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1419 32),(R Z6756 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R Z7327 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,(R Z7840 u122 122),Z3146,Z3146⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u96 Z1603 96),(R (R Z6943 u77 77) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),(R (R Z7454 u77 77) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3399⟩,⟨⟨Z989,Z5958,Z989,Z989⟩,⟨Z1858,(R Z7100 u105 105),Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R Z7558 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3679⟩,⟨⟨Z1145,(R (R Z6340 u77 77) u122 122),Z1145,Z1145⟩,⟨Z2019,(R (R Z7197 u74 74) u77 77),Z2019,Z2019⟩,⟨Z2839,(R Z7685 u122 122),Z2839,Z2839⟩,Z4774⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5144,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1458 96),(R Z6811 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,(R (R Z7367 u75 75) u122 122),Z2335,Z2335⟩,Z3180⟩,⟨⟨Z697,Z5357,Z697,Z697⟩,⟨(R u96 Z1644 96),Z6981,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z7476 u77 77) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488⟩,⟨⟨Z1025,(R Z6038 u75 75),Z1025,Z1025⟩,⟨Z1900,Z7135,Z1900,Z1900⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7605 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3764⟩,⟨⟨Z1189,(R Z6466 u105 105),Z1189,Z1189⟩,⟨(R u112 Z2058 112),(R Z7230 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7767 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4905⟩⟩,⟨⟨⟨Z372,Z5185,Z372,Z372⟩,⟨(R u32 Z1521 32),(R Z6860 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R (R Z7392 u75 75) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3235⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5636,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,(R Z7020 u105 105),Z1752,Z1752⟩,⟨(R u113 Z2605 113),Z7499,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩,⟨⟨Z1072,Z6138,Z1072,Z1072⟩,⟨Z1954,(R Z7156 u105 105),Z1954,Z1954⟩,⟨Z2782,Z7632,Z2782,Z2782⟩,Z3831⟩,⟨⟨(R u32 Z1221 32),Z6586,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R (R Z7273 u74 74) u105 105),Z2146,Z2146⟩,⟨Z3031,(R Z7794 u122 122),Z3031,Z3031⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5067,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6678 u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R Z2240 u75 75),(R (R Z7306 u75 75) u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3101 u122 122),(R Z7821 u105 105),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5253,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6918 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R Z7429 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3335⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5768,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1828,(R Z7074 u77 77),Z1828,Z1828⟩,⟨Z2669,Z7542,Z2669,Z2669⟩,Z3642⟩,⟨⟨Z1129,(R Z6294 u77 77),Z1129,Z1129⟩,⟨Z1997,(R (R (R Z7181 u74 74) u75 75) u105 105),Z1997,Z1997⟩,⟨Z2827,(R (R Z7670 u105 105) u122 122),Z2827,Z2827⟩,Z3881⟩⟩,⟨⟨⟨Z262,Z5104,Z262,Z262⟩,⟨(R u32 Z1430 32),(R Z6779 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z7333 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3154 u121 121),(R Z7847 u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z628,Z5280,Z628,Z628⟩,⟨(R u96 Z1607 96),Z6950,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R Z7460 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3420⟩,⟨⟨Z1004,Z5978,Z1004,Z1004⟩,⟨Z1865,Z7109,Z1865,Z1865⟩,⟨(R u113 Z2719 113),(R Z7564 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3703⟩,⟨⟨Z1161,Z6350,Z1161,Z1161⟩,⟨Z2024,(R (R Z7201 u74 74) u77 77),Z2024,Z2024⟩,⟨Z2865,Z7735,Z2865,Z2865⟩,Z4780⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5150,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1482,(R Z6826 u122 122),Z1482,Z1482⟩,⟨(R Z2345 u77 77),(R (R Z7374 u75 75) u122 122),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3194⟩,⟨⟨(R Z723 u74 74),Z5417,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6998 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2511 113),(R Z7481 u77 77),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z1034,Z6066,Z1034,Z1034⟩,⟨(R (R Z1920 u69 69) u97 97),Z7143,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2769,(R Z7612 u105 105),Z2769,Z2769⟩,Z3800⟩,⟨⟨Z1194,(R Z6482 u122 122),Z1194,Z1194⟩,⟨(R u112 Z2067 112),(R Z7237 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2949 57),(R Z7773 u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4921⟩⟩,⟨⟨⟨Z379,Z5202,Z379,Z379⟩,⟨(R u32 Z1531 32),(R Z6865 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),(R Z7399 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3251⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5694,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7026,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2615 113),Z7508,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6154,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1959,Z7162,Z1959,Z1959⟩,⟨Z2786,Z7646,Z2786,Z2786⟩,Z3859⟩,⟨⟨(R u96 Z1236 96),Z6606,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R Z7277 u74 74) u105 105),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3042,(R Z7798 u105 105),Z3042,Z3042⟩,Z5001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26662 ok26662)
