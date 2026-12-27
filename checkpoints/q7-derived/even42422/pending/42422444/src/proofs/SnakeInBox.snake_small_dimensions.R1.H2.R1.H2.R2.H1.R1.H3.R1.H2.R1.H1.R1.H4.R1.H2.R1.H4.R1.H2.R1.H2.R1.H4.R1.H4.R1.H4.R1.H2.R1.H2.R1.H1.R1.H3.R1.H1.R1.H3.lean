import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25706 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9150395803058917769260) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1044916484390141972) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198023) (lf 9002920943954426413126) (lf 13893198023) (lf 13893198023)) (lf 1135043461982617780)) (node (node (lf 1187857) (lf 630578720125583368) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 1126008766681628694) (lf 65424633258023) (lf 65424633258023)) (lf 65426780905495) (lf 2105593)) (node (node (lf 981886983818403978) (lf 9002650696090946486284) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 1107975676205875236) (lf 12685107357) (lf 12685107357)) (lf 16980353229) (lf 3359035)) (node (node (lf 57727112224777) (lf 78068681195534) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 1098971775352061994) (lf 119310502125765) (lf 119310502125765)) (lf 7315742795) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 93467145748502) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452175) (lf 84667898478614) (lf 11745452175) (lf 11745452175)) (node (lf 7583965257) (lf 9224416983027188301898) (lf 7583965257) (lf 7583965257)) (lf 1144050661371592886)) (node (node (lf 417813) (lf 1044909887320145928) (lf 417813) (lf 417813)) (node (lf 3825655833) (lf 6272631660065350516762) (lf 3825655833) (lf 3825655833)) (lf 5973286937) (lf 3293453)) (node (node (lf 86441664369572614550798358) (lf 8559982881516640485388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 9224434976534976888868) (lf 12819325087) (lf 12819325087)) (lf 17114587295) (lf 3293509)) (node (node (lf 8560118005452542083208) (lf 747675608972312590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486246157188956235) (lf 909835981346619442) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16175177933) (lf 3211639))) (node (node (node (lf 13624369291) (lf 91264968343585) (lf 13624369291) (lf 13624369291)) (node (lf 16174686383) (lf 1062940778772611094) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 9224471044914414518380) (lf 6107603027) (lf 6107603027)) (lf 114248139087094465260372026)) (node (node (lf 98966516727957) (lf 765686708946944008) (lf 98966516727957) (lf 98966516727957)) (node (lf 1531963) (lf 84667898675226) (lf 1531963) (lf 1531963)) (lf 67626072694859) (lf 3490079)) (node (node (lf 29140078370853) (lf 891789696731332620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 909818389697478694) (lf 1613893) (lf 1613893)) (lf 1908933) (lf 3342667)) (node (node (lf 1417261) (lf 8560172033800502018062) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 135247849734194) (lf 59929625469003) (lf 59929625469003)) (lf 16175177961) (lf 3408255))) (node (node (node (lf 1216014783430770703) (lf 107762944720964) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11289920815357227335731) (lf 5503336470) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 119311307415701) (lf 9445872513900345000124)) (node (node (lf 972878685320454292) (lf 909801897023062024) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 138001260044443) (lf 1098962979259039770) (lf 138001260044443) (lf 138001260044443)) (lf 1126021967331803290) (lf 3506473)) (node (node (lf 1324114368627277863) (lf 909804096046317580) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 118211393151111) (lf 7453367404769078444074) (lf 118211393151111) (lf 118211393151111)) (lf 62129454243913) (lf 3539291)) (node (node (lf 95119232770189) (lf 81367216078868) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 909834882371895364) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 9150548914451132366872)))) (node (node (node (node (lf 13355786375) (lf 9150566945342316298294) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 7305793440084505690132) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 1098987168514850886) (lf 122609439662223) (lf 122609439662223)) (lf 66528440148023)) (node (node (lf 79724190736521) (lf 8559928836122088685576) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 1126010965704917014) (lf 65424633159703) (lf 65424633159703)) (lf 122060287959238) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 882782497342144524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 8707745998485074772004) (lf 12684992669) (lf 12684992669)) (lf 6376087631) (lf 3277119)) (node (node (lf 101716168335525) (lf 1098956382188781582) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 9224416965435002257450) (lf 114912455614601) (lf 114912455614601)) (lf 7181262891) (lf 3309933))) (node (node (node (lf 900803498022609030) (lf 5503197206) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7010555477762724118670) (lf 882795691481792534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 1062977062656868434) (lf 16174948559) (lf 16174948559)) (lf 66528440393833)) (node (node (lf 679959) (lf 693629112761401352) (lf 679959) (lf 679959)) (node (lf 8120639529) (lf 747682203894595610) (lf 8120639529) (lf 8120639529)) (lf 16711885015) (lf 3293455)) (node (node (lf 999903581619609754) (lf 738667310205927436) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325175) (lf 909818389160411174) (lf 17114325175) (lf 17114325175)) (lf 1827025) (lf 3227975)) (node (node (lf 32438747504683) (lf 9224137726864941989902) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 1098987168514752562) (lf 120410282221707) (lf 120410282221707)) (lf 139104127393965) (lf 3408249))) (node (node (node (lf 1207006483456327693) (lf 111059332055090) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879653521) (lf 93461844148246) (lf 11879653521) (lf 11879653521)) (lf 7718232147) (lf 139654890217690)) (node (node (lf 3691192343) (lf 882780298319118344) (lf 3691192343) (lf 3691192343)) (node (lf 67624193450027) (lf 1107970178647736346) (lf 67624193450027) (lf 67624193450027)) (lf 104576584825608357357961242) (lf 3227941)) (node (node (lf 160532187676709) (lf 1062926485121548300) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521466949) (lf 1107976775717765158) (lf 178126521466949) (lf 178126521466949)) (lf 1941669) (lf 3162451)) (node (node (lf 24741897609229) (lf 9224263827654508593166) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 1108013059601662002) (lf 59928551661581) (lf 59928551661581)) (lf 16174948529) (lf 9297870661063897497616))) (node (node (node (lf 113809185431687) (lf 108860308865094) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864357) (lf 135247849472022) (lf 64325255864357) (lf 64325255864357)) (lf 134704470204565) (lf 14093889002893577273406)) (node (node (lf 50031738724379) (lf 1062924286098554888) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 747687701452734500) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 6241869853) (lf 3260715)) (node (node (lf 100067236446375) (lf 1044912086343893004) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570228358) (lf 9224254835848416624682) (lf 117661570228358) (lf 117661570228358)) (lf 62129453998121) (lf 3473761)) (node (node (lf 130303739125901) (lf 1062930883167830036) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1044942872669470788) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 7822194192156302082076)))) (node (node (node (node (lf 891803995215036551) (lf 1044909887320236040) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879702699) (lf 1044916484390404116) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9224416980828165046342) (lf 1712209) (lf 1712209)) (lf 113039213253971786519593014)) (node (node (lf 114908697043081) (lf 666607514997129224) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465954168998) (lf 135247849734166) (lf 104465954168998) (lf 104465954168998)) (lf 1777753) (lf 3514795)) (node (node (lf 121506572230797) (lf 1062926485121318924) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 8707773020082839044132) (lf 4228341807) (lf 4228341807)) (lf 14967070927) (lf 3440961)) (node (node (lf 101716168335497) (lf 693632413443768334) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 891820483057057842) (lf 114912455598217) (lf 114912455598217)) (lf 59930564993069) (lf 3408241))) (node (node (node (lf 9597722763) (lf 90163309215777) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 1107975676205760534) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 1108015258624950354) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445145505848)) (node (node (lf 1220629) (lf 8559982879317617229832) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 765696602404110362) (lf 12416639129) (lf 12416639129)) (lf 14564368537) (lf 3408153)) (node (node (lf 270365) (lf 7231889365801174908940) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 1098969576328544294) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777873) (lf 3424585)) (node (node (lf 1342130966965370923) (lf 78070828908558) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119860459298954) (lf 1044946171204288562) (lf 119860459298954) (lf 119860459298954)) (lf 17047617742) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 17247649842) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1044928579017981974) (lf 3691421747) (lf 3691421747)) (lf 51132995625029) (lf 2072701)) (node (node (lf 1253401) (lf 1044909887320375304) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 882790194863439898) (lf 67623924883483) (lf 67623924883483)) (lf 138003676356811) (lf 3162407)) (node (node (lf 12148088997) (lf 7305793435686459179020) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 891806189405749290) (lf 1630279) (lf 1630279)) (lf 1099008067021340836) (lf 3424597)) (node (node (lf 59926672416805) (lf 1125977980356149262) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 1126029657402867762) (lf 114912724082829) (lf 114912724082829)) (lf 7852679251) (lf 9150359758868735950864))) (node (node (node (lf 96217938911367) (lf 127554154201170) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 107757643005974) (lf 101716973625493) (lf 101716973625493)) (lf 1761367) (lf 17114783935)) (node (node (lf 6107389979) (lf 9224434961141814099976) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 765702102109732900) (lf 8389107771) (lf 8389107771)) (lf 8389369885) (lf 3277107)) (node (node (lf 1384489) (lf 8707908114877520871436) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 9224263843047671382058) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960348811304) (lf 3162467)) (node (node (lf 130303739076749) (lf 747678907507195924) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 1126007667170099268) (lf 43435743043599) (lf 43435743043599)) (lf 13724936103172250681428) (lf 9297942726354516951070)))) (node (node (node (node (lf 1188989886728896521) (lf 78073983025166) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 96218744414351) (lf 9224434967738883866644) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 1098989367538106442) (lf 5436465169) (lf 5436465169)) (lf 140204444672215)) (node (node (lf 7674638256168252850312) (lf 765686706262425608) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135252682399910) (lf 1108015258624950294) (lf 135252682399910) (lf 135252682399910)) (lf 5973385289) (lf 3293449)) (node (node (lf 8117414157133615939724) (lf 693631311784656908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 1098968476817178660) (lf 8523341871) (lf 8523341871)) (lf 17114587351) (lf 3178821)) (node (node (lf 101716168319113) (lf 738668409717555214) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 1062957271447273522) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429788193594314408012) (lf 3178869))) (node (node (node (lf 10403045515) (lf 882796790993436705) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 891803990382395414) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1126035154961088594) (lf 50033618231379) (lf 50033618231379)) (lf 2056315)) (node (node (lf 46731190542357) (lf 747672310437429256) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 9224137733462011756570) (lf 16711622837) (lf 16711622837)) (lf 9150562459341049888920) (lf 3473693)) (node (node (lf 1319069) (lf 8707628891700623392780) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 8707745999584586399782) (lf 1548473) (lf 1548473)) (lf 942187) (lf 3195211)) (node (node (lf 102266259734699) (lf 1107963581577969678) (lf 102266259734699) (lf 102266259734699)) (node (lf 59928820162635) (lf 1126010965704917042) (lf 59928820162635) (lf 59928820162635)) (lf 17047339182) (lf 3391869))) (node (node (node (lf 918828892453707914) (lf 129751030005810) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3959873587) (lf 1125993373518610454) (lf 3959873587) (lf 3959873587)) (lf 64327403610181) (lf 139105067245757)) (node (node (lf 101715094446217) (lf 1125974681821003784) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 9002902905366661087258) (lf 138001394393243) (lf 138001394393243)) (lf 1126021967399051466) (lf 3309863)) (node (node (lf 30239724216359) (lf 891789697536802828) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468229558850879559) (lf 1062942977795964970) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7986798663) (lf 3490135)) (node (node (lf 97318390292645) (lf 9224434964440348983310) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629963) (lf 891820483862380612) (lf 130306960629963) (lf 130306960629963)) (lf 7986896947) (lf 6715317487938654404632))) (node (node (node (lf 7600842263877932630150) (lf 6272523563778688778248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925860) (lf 108857154650134) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 52232641470487) (lf 1056889)) (node (node (lf 120409073901723) (lf 639588116256112652) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 90165456814116) (lf 8389107757) (lf 8389107757)) (lf 14832853149) (lf 3424565)) (node (node (lf 57727112241189) (lf 666610813532012558) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9002920928561263624234) (lf 57729259970569) (lf 57729259970569)) (lf 16712016073) (lf 3309923)) (node (node (lf 8707709976289488486540) (lf 765693306016710676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 9224416979728653418564) (lf 114912858300615) (lf 114912858300615)) (lf 16712114389) (lf 9298086841542593069086))))) (node (node (node (node (node (lf 1130630) (lf 9150666019036560490540) (lf 1130630) (lf 1130630)) (node (lf 26941189349391) (lf 1062930883168059412) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966972619) (lf 9224281872839343685702) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 9346855575561) (lf 639585917232857096) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 111056177938454) (lf 65424633258007) (lf 65424633258007)) (lf 103367511432038939215151126) (lf 2105585)) (node (node (lf 981886983952621706) (lf 666609714020384780) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 7453367401470543560740) (lf 16980091067) (lf 16980091067)) (lf 14832738461) (lf 3391803)) (node (node (lf 89464347826477860678582280) (lf 882783596853772302) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 1125993373518938154) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 3355713558) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105872015) (lf 1044919782924828694) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 9003074068540780544074) (lf 7583965201) (lf 7583965201)) (lf 136356019486902)) (node (node (lf 679957) (lf 1062924286098063368) (lf 679957) (lf 679957)) (node (lf 8120639543) (lf 738675004639838234) (lf 8120639543) (lf 8120639543)) (lf 8120901657) (lf 3326221)) (node (node (lf 105014032031887) (lf 8707556834106585333772) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 765703199473877030) (lf 17114325179) (lf 17114325179)) (lf 106390194915959185433296928) (lf 3342661)) (node (node (lf 8560118009301034123400) (lf 765690005334343694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486246157188972619) (lf 108857154650162) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175177901) (lf 3228023))) (node (node (node (lf 13624500363) (lf 1044926379994693665) (lf 13624500363) (lf 13624500363)) (node (lf 11879686313) (lf 1098969576328445974) (lf 11879686313) (lf 11879686313)) (lf 7718215763) (lf 140204713140443)) (node (node (lf 116558702772373) (lf 8560054936911655288840) (lf 116558702772373) (lf 116558702772373)) (node (lf 67624059232299) (lf 1044919782925025306) (lf 67624059232299) (lf 67624059232299)) (lf 50033349713947) (lf 3522847)) (node (node (lf 1315079681447624741) (lf 909804095509250060) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 1044926379995054118) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1908901) (lf 3490125)) (node (node (lf 26941055131685) (lf 9002893891570336563214) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 137447141425202) (lf 59928551710733) (lf 59928551710733)) (lf 16175177905) (lf 6346391609265000529936))) (node (node (node (lf 96216999387275) (lf 141300398178372) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 127550328553494) (lf 1482805) (lf 1482805)) (lf 134704738771093) (lf 9445872513899808129212)) (node (node (lf 972878685320454280) (lf 8560199052099731406856) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1126004373065261226) (lf 1125984577425915930) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1810525) (lf 3162411)) (node (node (lf 1324114369164148775) (lf 8560199054298754662412) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 117661570236615) (lf 882798990956462122) (lf 117661570236615) (lf 117661570236615)) (lf 62129454243881) (lf 3318163)) (node (node (lf 130303739125925) (lf 909808493555531796) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 8560199085085080240196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528306159669) (lf 9298275989428408090648)))) (node (node (node (node (lf 11208351879) (lf 9150666024534118629430) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743823) (lf 882786896328556564) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893165199) (lf 1126008766681727046) (lf 13893165199) (lf 13893165199)) (lf 65428660084791)) (node (node (lf 97316511015053) (lf 9002650693891923230728) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 127550328815638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135254830153943) (lf 3318163)) (node (node (lf 86322065875085) (lf 891789696731103244) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091053) (lf 891802891676336164) (lf 16980091053) (lf 16980091053)) (lf 6376087583) (lf 3350935)) (node (node (lf 92919941079177) (lf 1125977980355657742) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 9003074050948594499626) (lf 128107668906183) (lf 128107668906183)) (lf 1941613) (lf 3342701))) (node (node (node (lf 900812294115631238) (lf 10805198870) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1450033) (lf 891802890870751254) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1099005860212703314) (lf 14027448465) (lf 14027448465)) (lf 66528440393785)) (node (node (lf 417819) (lf 7231817306008113594376) (lf 417819) (lf 417819)) (node (lf 8120639513) (lf 747682206042079258) (lf 8120639513) (lf 8120639513)) (lf 14564384921) (lf 3440913)) (node (node (lf 8191210140627843104910) (lf 747674507313201164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 91264968441894) (lf 12819226783) (lf 12819226783)) (lf 1810649) (lf 3260743)) (node (node (lf 58827026571307) (lf 882783596854001678) (lf 58827026571307) (lf 58827026571307)) (node (lf 119860593524939) (lf 1107994367903711282) (lf 119860593524939) (lf 119860593524939)) (lf 1135039063399170220) (lf 3449251))) (node (node (node (lf 1207006484530069517) (lf 5503336481) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 882798990016725014) (lf 16174686377) (lf 16174686377)) (lf 7718264915) (lf 139654890217658)) (node (node (lf 5838675991) (lf 891787497708077064) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 1125984577425653786) (lf 32439015923739) (lf 32439015923739)) (lf 138003542139083) (lf 3260709)) (node (node (lf 1315079681447624741) (lf 1098955282677383180) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 1125991174495682598) (lf 117111747322053) (lf 117111747322053)) (lf 2007237) (lf 3277139)) (node (node (lf 59926403964965) (lf 1044913185855520782) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 1126027458379579442) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818463007429755056) (lf 8043537100045640073232))) (node (node (node (lf 96217938927759) (lf 1098987168514752545) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325524299813) (lf 137447141163030) (lf 64325524299813) (lf 64325524299813)) (lf 1098999269854716100) (lf 17114816759)) (node (node (lf 3959676955) (lf 1098953083654389768) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 7231871364596804927524) (lf 1548349) (lf 1548349)) (lf 6241820749) (lf 3309867)) (node (node (lf 95668787273862) (lf 1062926485121810444) (lf 95668787273862) (lf 95668787273862)) (node (lf 1646665) (lf 891806190211219498) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3490145)) (node (node (lf 97318390243469) (lf 1107966880112623636) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 1062957271447388228) (lf 44535523139655) (lf 44535523139655)) (lf 68727597867061) (lf 7822194193255813709854)))) (node (node (node (node (lf 1122313) (lf 76969169657868) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1062930883168321556) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 9224434995226674561094) (lf 5436465229) (lf 5436465229)) (lf 113039213253971786519461942)) (node (node (lf 6493974569610265067656) (lf 666607517144612872) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 137447141425174) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 5973401685) (lf 3547567)) (node (node (lf 103914386137229) (lf 1125976880844029964) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 9002920925262728740900) (lf 4228341791) (lf 4228341791)) (lf 17114587355) (lf 3473729)) (node (node (lf 128105521160359) (lf 9002704740385986658318) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 909834881834975282) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 10403029131) (lf 90168610930724) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 1125990074983677974) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 1126029657402867794) (lf 16174948553) (lf 16174948553)) (lf 113643749955257345633878072)) (node (node (lf 3557007381) (lf 8707556831907562078216) (lf 3557007381) (lf 3557007381)) (node (lf 16711622839) (lf 7231889373497756303386) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3424537)) (node (node (lf 270361) (lf 7453250294686092181516) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 1125991174495420454) (lf 1564861) (lf 1564861)) (lf 9445732885817342951584) (lf 3457353)) (node (node (lf 102816082665643) (lf 1044913185855258638) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593516682) (lf 1062960569982206002) (lf 119860593516682) (lf 119860593516682)) (lf 17047617710) (lf 3244411))) (node (node (node (lf 774704907479523466) (lf 127550328553505) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225610018867) (lf 1062942977795899414) (lf 63225610018867) (lf 63225610018867)) (lf 64327135158341) (lf 68727732084845)) (node (node (lf 13745439023113) (lf 1062924286098292744) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 8560172040397571784730) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122610245001371) (lf 3211559)) (node (node (lf 12148121765) (lf 7453367388276404027404) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 909820588183666730) (lf 47834058006599) (lf 47834058006599)) (lf 7986815079) (lf 3490133)) (node (node (lf 33538124849165) (lf 8707908115977032499214) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 1108019656671526962) (lf 121509793849541) (lf 121509793849541)) (lf 7852679219) (lf 9297933711458680799248))) (node (node (node (lf 113810124955783) (lf 141302814277714) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025301) (lf 1044942872669356054) (lf 134702591025301) (lf 134702591025301)) (lf 65426915254355) (lf 9445881521099733975230)) (node (node (lf 102815008792731) (lf 9224470989938833129480) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 8707628904894762926116) (lf 4094074925) (lf 4094074925)) (lf 14832853205) (lf 3326259)) (node (node (lf 26940786663461) (lf 9224434963340837355532) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 909820588720734250) (lf 40136939708425) (lf 40136939708425)) (lf 13282196222757367775272) (lf 3195235)) (node (node (lf 130304812884109) (lf 765693303869227028) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104534031) (lf 8707908145663846449220) (lf 52232104534031) (lf 52232104534031)) (lf 13724936103172250681396) (lf 7822338308443889827870)))) (node (node (node (node (lf 1188989886728962057) (lf 81367216168980) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745452199) (lf 747682203089190934) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 1126010965704982602) (lf 5436448841) (lf 5436448841)) (lf 140204310192311)) (node (node (lf 7674638256168252833928) (lf 74770146312200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 1126029657402867734) (lf 1515577) (lf 1515577)) (lf 8120901717) (lf 3326217)) (node (node (lf 1302559) (lf 7231817308207136849932) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 1125990074984054820) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14967038111) (lf 3195205)) (node (node (lf 6789194545579406164104) (lf 8560027918612425900046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 1098986069003108402) (lf 1663051) (lf 1663051)) (lf 13429788193594314407980) (lf 3277173))) (node (node (node (lf 11476787339) (lf 882796797234806822) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 909818389160312854) (lf 7583703057) (lf 7583703057)) (node (lf 63227757764691) (lf 9003074085033454960744) (lf 63227757764691) (lf 63227757764691)) (lf 68727731871803)) (node (node (lf 46732801155093) (lf 9224119709167897591816) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 882790193923768346) (lf 12416524441) (lf 12416524441)) (lf 1794139) (lf 3490077)) (node (node (lf 1319065) (lf 9002776796880513089548) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9002893904764476096550) (lf 1548465) (lf 1548465)) (lf 194621209395302) (lf 3244363)) (node (node (lf 95669055742090) (lf 1125977980355887118) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132458688581) (lf 127550328815666) (lf 51132458688581) (lf 51132458688581)) (lf 1974385) (lf 3416479))) (node (node (node (lf 1171471) (lf 891820483057057825) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 107756703334422) (lf 63225878470707) (lf 63225878470707)) (lf 64327672045637) (lf 139105067180221)) (node (node (lf 119307280490633) (lf 882780299258789896) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 909811792627712026) (lf 105015911211163) (lf 105015911211163)) (lf 999920078253801626) (lf 3326247)) (node (node (lf 56628003282983) (lf 8560181039900245147660) (lf 56628003282983) (lf 56628003282983)) (node (lf 1468229559387750471) (lf 1098971775351799850) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7986798631) (lf 3539287)) (node (node (lf 97318390292621) (lf 693635708220522516) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 8560181070686570725444) (lf 121509793849485) (lf 121509793849485)) (lf 8255332435) (lf 6641602569237720039448))) (node (node (node (lf 7600842271574581174410) (lf 630578717978099720) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 1044943972181000214) (lf 1499191) (lf 1499191)) (lf 65426781003847) (lf 1056881)) (node (node (lf 837756402579759242) (lf 7231763265011608305676) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 1044925280483164196) (lf 8389107741) (lf 8389107741)) (lf 14832804045) (lf 3473717)) (node (node (lf 31338833174537) (lf 738668406630432782) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 9224281857446180896810) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789159081) (lf 3342691)) (node (node (lf 8707709974640019669132) (lf 882786895388885012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 9224434994127162933316) (lf 14027448523) (lf 14027448523)) (lf 16712114357) (lf 9298239963929923944478))))) (node (node (node (node (node (lf 9597689991) (lf 9150503894947532996662) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 1098959680723894292) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 1044943972181098566) (lf 13893197967) (lf 13893197967)) (lf 66528440279127)) (node (node (lf 82209907429036952849072140) (lf 7231763262812585050120) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638307581975) (lf 1044946171204288534) (lf 34638307581975) (lf 34638307581975)) (lf 135804250415303) (lf 3187075)) (node (node (lf 1286173) (lf 765688905285681164) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 882795692421578788) (lf 12685058221) (lf 12685058221)) (lf 16980353181) (lf 3506491)) (node (node (lf 89464347826477860678565896) (lf 78070828679182) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 8707908131370195288106) (lf 110514274869385) (lf 110514274869385)) (lf 8255266891) (lf 3178861))) (node (node (node (lf 110512261177481) (lf 10804936726) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226791) (lf 1125984577425457174) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 9224434997425697816650) (lf 14027448525) (lf 14027448525)) (lf 139654554370230)) (node (node (lf 221207) (lf 1098953083653898248) (lf 221207) (lf 221207)) (node (lf 3825639465) (lf 738675006787321882) (lf 3825639465) (lf 3825639465)) (lf 14564384981) (lf 3211535)) (node (node (lf 122606218076303) (lf 9224065668171392303116) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 882796790993535014) (lf 12819292335) (lf 12819292335)) (lf 1827037) (lf 3162439)) (node (node (lf 8560118009301034107016) (lf 765690007481827342) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 1044943972181000242) (lf 120410416455883) (lf 120410416455883)) (lf 132507057627309) (lf 3252619))) (node (node (node (lf 1155085) (lf 93461844148257) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1107976775717404694) (lf 11879686289) (lf 11879686289)) (lf 63228026216531) (lf 139105067032763)) (node (node (lf 116560313385109) (lf 8707628889501600137224) (lf 116560313385109) (lf 116560313385109)) (node (lf 34638576115755) (lf 1062934181702942746) (lf 34638576115755) (lf 34638576115755)) (lf 67626072694811) (lf 3178789)) (node (node (lf 160531650773029) (lf 76971317280780) (lf 160531650773029) (lf 160531650773029)) (node (lf 178125984563269) (lf 1062940778772971558) (lf 178125984563269) (lf 178125984563269)) (lf 2007277) (lf 3457359)) (node (node (lf 59926672416811) (lf 891790797048430606) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 1062977062656868402) (lf 44535388872717) (lf 44535388872717)) (lf 16175145169) (lf 7526983229984559317008))) (node (node (node (lf 87420906365063) (lf 1098986069003108385) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538661834789) (lf 129749620244502) (lf 33538661834789) (lf 33538661834789)) (lf 121510330671253) (lf 9445872510601273245884)) (node (node (lf 1269787) (lf 8707773004689676255240) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 9224416956638909235226) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241869909) (lf 3195179)) (node (node (lf 1324114369164197927) (lf 9002920912068589207564) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 113263121064070) (lf 8560172049193664806954) (lf 113263121064070) (lf 113263121064070)) (lf 66527500754985) (lf 3408225)) (node (node (lf 103915460059277) (lf 81369363562516) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 8707773037675025088580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329415253) (lf 7526983236581629083676)))) (node (node (node (node (lf 13355835527) (lf 9298276005921082507318) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 9224263830953043476500) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966972559) (lf 8707908146763358076998) (lf 14966972559) (lf 14966972559)) (lf 65427854778423)) (node (node (lf 114908697059469) (lf 9224011622776840503304) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 129749620506646) (lf 135802102669479) (lf 135802102669479)) (lf 135254427492550) (lf 3350935)) (node (node (lf 103914386186389) (lf 76971317051404) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 909817290185850916) (lf 16980091037) (lf 16980091037)) (lf 6376054863) (lf 3375425)) (node (node (lf 128104447402149) (lf 693632411296284686) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 9224434979833511772202) (lf 119310502125705) (lf 119310502125705)) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 900812294652502150) (lf 8657715222) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719405) (lf 90165456699414) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 1126027458379579474) (lf 14027432137) (lf 14027432137)) (lf 66528440295513)) (node (node (lf 679963) (lf 7305604282303086018568) (lf 679963) (lf 679963)) (node (lf 12416639157) (lf 8707610884998695272474) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3457297)) (node (node (lf 999903581619609742) (lf 747674509460684812) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325167) (lf 1044926379994791974) (lf 17114325167) (lf 17114325167)) (lf 1810641) (lf 3293511)) (node (node (lf 1342130966160048171) (lf 891790796242960398) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 981897982156300426) (lf 1126008766681628722) (lf 981897982156300426) (lf 981897982156300426)) (lf 16174932143) (lf 3473785))) (node (node (node (lf 1207006484530167821) (lf 10805198898) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 891806189405683734) (lf 16174686353) (lf 16174686353)) (lf 12470512453668972429395) (lf 138555311210682)) (node (node (lf 47832447000599) (lf 909801896485994504) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924949035) (lf 7305793443383040573466) (lf 67623924949035) (lf 67623924949035)) (lf 121510733373595) (lf 3309861)) (node (node (lf 99517413531813) (lf 1107962482066341900) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867589) (lf 9224434977634488516646) (lf 14295867589) (lf 14295867589)) (lf 2007205) (lf 3293523)) (node (node (lf 59927477723179) (lf 1062927584633438222) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082885) (lf 1099008059235991602) (lf 114912724082885) (lf 114912724082885)) (lf 7986913395) (lf 9297915697060171284496))) (node (node (node (lf 113810124972175) (lf 1098987169387544646) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 891820483057057814) (lf 64324987297813) (lf 64324987297813)) (lf 990910679573102740) (lf 17114816735)) (node (node (lf 6107160603) (lf 1125974681821265928) (lf 6107160603) (lf 6107160603)) (node (lf 4094124085) (lf 747687703600218148) (lf 4094124085) (lf 4094124085)) (lf 8389369941) (lf 3326251)) (node (node (lf 100066833784966) (lf 1098955282677645324) (lf 100066833784966) (lf 100066833784966)) (node (lf 44535120453701) (lf 8560181056392919564330) (lf 44535120453701) (lf 44535120453701)) (lf 13282196226605860044872) (lf 3514795)) (node (node (lf 130304007577741) (lf 1125981278890541076) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1098986069003223108) (lf 44535523106831) (lf 44535523106831)) (lf 66528305913909) (lf 9150359766565317345310)))) (node (node (node (node (lf 1188972293469110281) (lf 76974471397388) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702671) (lf 1107966880113115156) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 1044946171204354122) (lf 5436465225) (lf 5436465225)) (lf 113038991888536552793096246)) (node (node (lf 7674566190327676371080) (lf 738665108095549448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135252682408119) (lf 1062977062656868374) (lf 135252682408119) (lf 135252682408119)) (lf 5973401673) (lf 3178761)) (node (node (lf 121508719730837) (lf 6051225687487578062860) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309039) (lf 1044925280483426340) (lf 4228309039) (lf 4228309039)) (lf 14967070879) (lf 3522881)) (node (node (lf 128104447402121) (lf 9224065669270903930894) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 107757643006002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 11476770955) (lf 91262820859937) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 765703198936973334) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 1108019656671526994) (lf 14027399313) (lf 14027399313)) (lf 136905775554793)) (node (node (lf 5704687637) (lf 738665111182671880) (lf 5704687637) (lf 5704687637)) (node (lf 12416622761) (lf 765696604551594010) (lf 12416622761) (lf 12416622761)) (lf 14564270233) (lf 3490073)) (node (node (lf 270353) (lf 765688907970199564) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 7305793449980110340134) (lf 1564857) (lf 1564857)) (lf 876647) (lf 3539273)) (node (node (lf 96218878664843) (lf 1062927584633176078) (lf 96218878664843) (lf 96218878664843)) (node (lf 1679437) (lf 1098989367538040882) (lf 1679437) (lf 1679437)) (lf 16107815086) (lf 3277179))) (node (node (node (lf 918820095555379338) (lf 127552006717490) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3959857203) (lf 1098971775351734294) (lf 3959857203) (lf 3959857203)) (lf 46734814781461) (lf 114852675792889672658288700)) (node (node (lf 84628054252200188107210772) (lf 1098953083654127624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399583387) (lf 9224254827052323602458) (lf 103916399583387) (lf 103916399583387)) (lf 138003676356763) (lf 3227943)) (node (node (lf 98967590600869) (lf 882782498282045452) (lf 98967590600869) (lf 98967590600869)) (node (lf 56630687899719) (lf 93463991697450) (lf 56630687899719) (lf 56630687899719)) (lf 7047274567) (lf 3539285)) (node (node (lf 59926403915789) (lf 9003056021156922195982) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1126034055449444402) (lf 130305886871749) (lf 130305886871749)) (lf 8255365235) (lf 9298122862643030704144))) (node (node (node (lf 6420178585566483398790) (lf 134148203888673) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 1098986069003108374) (lf 103915996881045) (lf 103915996881045)) (lf 65426915254343) (lf 1056895)) (node (node (lf 120409073885339) (lf 6051171644292049518604) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 9224137738959569895460) (lf 4094074909) (lf 4094074909)) (lf 14832853197) (lf 3375413)) (node (node (lf 31338833174565) (lf 666610811652964366) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 8560199070791429079082) (lf 57729259986953) (lf 57729259986953)) (lf 16175145161) (lf 3228003)) (node (node (lf 8707709976289488486564) (lf 7231889370199221420052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 9003056050843736145988) (lf 52232104501263) (lf 52232104501263)) (lf 13724918087124272185396) (lf 9150503881753393463326)))) (node (node (node (node (lf 84122371432583) (lf 81372517908500) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904783) (lf 84665750994966) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965261) (lf 8707908148962381332554) (lf 7583965261) (lf 7583965261)) (lf 139654621749462)) (node (node (lf 188437) (lf 891787497707847688) (lf 188437) (lf 188437)) (node (lf 3825655861) (lf 1108019656671526934) (lf 3825655861) (lf 3825655861)) (lf 5973385241) (lf 3178765)) (node (node (lf 17044242358287) (lf 7305604284502109274124) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 8707908128071660404772) (lf 12819325111) (lf 12819325111)) (lf 17114587343) (lf 3227973)) (node (node (lf 8560118009301034123428) (lf 8707601871202370748430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829979623499) (lf 1107993268392067122) (lf 58829979623499) (lf 58829979623499)) (lf 13429734148749316948012) (lf 3309941))) (node (node (node (lf 13624270987) (lf 891803990382395425) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 91264968343574) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 9224435013918372233320) (lf 5839167571) (lf 5839167571)) (lf 114248139091603013227069530)) (node (node (lf 46732801187861) (lf 765686706799460360) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 891797393312727066) (lf 16711622809) (lf 16711622809)) (lf 51133398278219) (lf 3522845)) (node (node (lf 1319057) (lf 9224137725765430362124) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 891803991187963942) (lf 1515697) (lf 1515697)) (lf 1941737) (lf 3260747)) (node (node (lf 102266125508746) (lf 7305793436785970806798) (lf 102266125508746) (lf 102266125508746)) (node (lf 59928551710789) (lf 129749620506674) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132188794928) (lf 3441021))) (node (node (node (lf 43433863553039) (lf 891820487016497220) (lf 43433863553039) (lf 43433863553039)) (node (lf 7717969971) (lf 108856349179926) (lf 7717969971) (lf 7717969971)) (lf 64327135043605) (lf 9445872513900345131228)) (node (node (lf 119309428007061) (lf 891787498513547272) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001528610987) (lf 1044919782925287450) (lf 138001528610987) (lf 138001528610987)) (lf 1126021967399051418) (lf 3424553)) (node (node (lf 56628540153895) (lf 9002902897670079692812) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468229559387799623) (lf 1107978974740758570) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 6912794663) (lf 3359067)) (node (node (lf 130304007577771) (lf 747678904554274836) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 9002902928456405270596) (lf 130305886871693) (lf 130305886871693)) (lf 8255332403) (lf 7822194189957278826520))) (node (node (node (lf 7600842271574581174406) (lf 7305541231908302716936) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 1062958370958917654) (lf 65424767508519) (lf 65424767508519)) (lf 47834326425623) (lf 2105599)) (node (node (lf 981871590655615114) (lf 7453124193896525578252) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 1062939679261081636) (lf 12685107381) (lf 12685107381)) (lf 16980353237) (lf 3506485)) (node (node (lf 57727112241161) (lf 747675606019391502) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1044928579018309674) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117024664621220008) (lf 3178857)) (node (node (lf 8707709976289488437388) (lf 909808493555761172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 909835981883523142) (lf 14027448519) (lf 14027448519)) (lf 136905641074869) (lf 7822194198753371848744))))) (node (node (node (node (node (lf 11208302727) (lf 9150539923744552026166) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743847) (lf 1125981278890770452) (lf 34637770743847) (lf 34637770743847)) (node (lf 14966972615) (lf 1062958370959016006) (lf 14966972615) (lf 14966972615)) (lf 66528440279095)) (node (node (lf 82209907429036952849072136) (lf 639585919380340744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65425170161703) (lf 1062960569982205974) (lf 65425170161703) (lf 65425170161703)) (lf 135804653068487) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 76969169567756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 8560172045895129923620) (lf 16980091061) (lf 16980091061)) (lf 6376087639) (lf 3522875)) (node (node (lf 97318121824421) (lf 1062927584632946702) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 9003056036550084984874) (lf 128107132035271) (lf 128107132035271)) (lf 8255266859) (lf 3244397))) (node (node (node (lf 756688309946753158) (lf 17247387670) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745419407) (lf 90163309215766) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 9224471026222716846154) (lf 14027448521) (lf 14027448521)) (lf 2039929)) (node (node (lf 417815) (lf 1125974681820774408) (lf 417815) (lf 417815)) (node (lf 3825639449) (lf 8707601877799440515098) (lf 3825639449) (lf 3825639449)) (lf 14564384969) (lf 3244303)) (node (node (lf 999887088878043278) (lf 738667308058443788) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819292319) (lf 891803990382493734) (lf 12819292319) (lf 12819292319)) (lf 1827033) (lf 3211591)) (node (node (lf 1400875) (lf 8707628892800135020558) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 1062958370958917682) (lf 113813212455051) (lf 113813212455051)) (lf 16980484301) (lf 3277175))) (node (node (node (lf 24740957921293) (lf 111055640870945) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 1125991174495322134) (lf 16174686381) (lf 16174686381)) (lf 6107619411) (lf 140204578660539)) (node (node (lf 116560313417877) (lf 9224137723566407106568) (lf 116560313417877) (lf 116560313417877)) (node (lf 67624193450035) (lf 1098962979258777626) (lf 67624193450035) (lf 67624193450035)) (lf 67626072629275) (lf 3195173)) (node (node (lf 160532187643941) (lf 1044912086343630860) (lf 160532187643941) (lf 160532187643941)) (node (lf 178126521434181) (lf 1098969576328806438) (lf 178126521434181) (lf 178126521434181)) (lf 1941701) (lf 3490127)) (node (node (lf 33538124898341) (lf 8707754993589701623822) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625468997) (lf 1099005860212703282) (lf 59929625468997) (lf 59929625468997)) (lf 16175145137) (lf 8043492064049366286352))) (node (node (node (lf 96216999387271) (lf 108857154650145) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 134148203626518) (lf 64324987412517) (lf 64324987412517)) (lf 134705007206549) (lf 2089087)) (node (node (lf 3959660571) (lf 1044909887320637448) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486385306) (lf 9224434971037418749978) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 6241869901) (lf 3244331)) (node (node (lf 100617059377319) (lf 9224281840953506480140) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575174) (lf 8707746001783609655338) (lf 117661167575174) (lf 117661167575174)) (lf 57731273269289) (lf 3440993)) (node (node (lf 130304812884139) (lf 1044916484389912596) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898083468) (lf 9224281871739832057924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 64329148440629) (lf 6641602571436743295004)))) (node (node (node (node (lf 13356032135) (lf 747672307484598280) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510351) (lf 909808494092828692) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191291231262545068174) (lf 9003056051943247773766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113039213253971786519593046)) (node (node (lf 97316510998665) (lf 666607513118081032) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 134148203888662) (lf 135802505322663) (lf 135802505322663)) (lf 135254830145734) (lf 3482023)) (node (node (lf 121506572230805) (lf 1044912086343401484) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341815) (lf 8560199067492894195748) (lf 4228341815) (lf 4228341815)) (lf 14967070935) (lf 3408193)) (node (node (lf 97318121824393) (lf 7231817309306648477710) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 9224471008630530801706) (lf 128106595147913) (lf 128106595147913)) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 900812294652559497) (lf 17247649814) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719401) (lf 1044925280483049494) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 1099008059235991634) (lf 16174948557) (lf 16174948557)) (lf 66528440295481)) (node (node (lf 679987) (lf 693629114908885000) (lf 679987) (lf 679987)) (node (lf 12416639145) (lf 9224119719063502241818) (lf 12416639145) (lf 12416639145)) (lf 16711885013) (lf 3490065)) (node (node (lf 270367) (lf 765688905822715916) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 1062940778772709414) (lf 17114325151) (lf 17114325151)) (lf 1810593) (lf 3342663)) (node (node (lf 1342130966965354539) (lf 909805195020877838) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 113263389532298) (lf 111056177938482) (lf 113263389532298) (lf 113263389532298)) (lf 17114456239) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 8657715250) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 93463991631894) (lf 32439284441139) (lf 32439284441139)) (lf 1744981) (lf 139654822838458)) (node (node (lf 5838921751) (lf 74772294025224) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 7453367395972985421850) (lf 67623924949019) (lf 67623924949019)) (lf 138003542139035) (lf 3326245)) (node (node (lf 11611218085) (lf 1125976880844259340) (lf 11611218085) (lf 11611218085)) (node (lf 116561924391109) (lf 882798990016790570) (lf 116561924391109) (lf 116561924391109)) (lf 1613989) (lf 3391829)) (node (node (lf 59926403964941) (lf 1098956382189273102) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 1108015258624950322) (lf 130306155323595) (lf 130306155323595)) (lf 8255348851) (lf 8855211853688846254096))) (node (node (node (lf 113811198713999) (lf 127550328815649) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 909834881834975254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098999269854716052) (lf 17114816703)) (node (node (lf 50031738740763) (lf 9224416946743304585224) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 765702099962249252) (lf 4094124077) (lf 4094124077)) (lf 8389369933) (lf 3506477)) (node (node (lf 100067236438150) (lf 1125976880844521484) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964805) (lf 9076689890457726533674) (lf 48933166964805) (lf 48933166964805)) (lf 13282196226605860044840) (lf 3539297)) (node (node (lf 103915460010125) (lf 693635711978651668) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534087) (lf 1107993268392181828) (lf 52232104534087) (lf 52232104534087)) (lf 68727329169461) (lf 9297933719155262193694)))) (node (node (node (node (lf 1188989885655154697) (lf 78068681285646) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 105015105904807) (lf 1125981278891032596) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 1062960569982271562) (lf 7583965263) (lf 7583965263)) (lf 113039213249465437307715638)) (node (node (lf 7674638256168252850316) (lf 747672307484508168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252279746726) (lf 1126027458379579414) (lf 135252279746726) (lf 135252279746726)) (lf 5973401625) (lf 3211529)) (node (node (lf 8117414157133615939732) (lf 6272586616372495335436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228309023) (lf 1062939679261343780) (lf 4228309023) (lf 4228309023)) (lf 14967038159) (lf 3547567)) (node (node (lf 97318121808009) (lf 6272631653468280750094) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 1044942872669356082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792233005) (lf 3506545))) (node (node (node (lf 13624254603) (lf 91268122558502) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 91262820859926) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1126034055449444434) (lf 16174948497) (lf 16174948497)) (lf 9445854496202495295672)) (node (node (lf 29139004497941) (lf 7453232278088559411208) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 8707628899397204787226) (lf 12416622745) (lf 12416622745)) (lf 16711884953) (lf 3522841)) (node (node (lf 1319071) (lf 8560054939110678544396) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 882796791933206566) (lf 1564849) (lf 1564849)) (lf 942183) (lf 3162443)) (node (node (lf 837765199746654346) (lf 1098956382189010958) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 1107996566926999602) (lf 44535388921925) (lf 44535388921925)) (lf 139654084542638) (lf 3309947))) (node (node (node (lf 918828891648401546) (lf 129749620244513) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7717953587) (lf 1107978974740693014) (lf 7717953587) (lf 7717953587)) (lf 64327135158293) (lf 139105067245805)) (node (node (lf 84628054252200188107194376) (lf 1107960283043086344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393259) (lf 8560181047596826542106) (lf 138001394393259) (lf 138001394393259)) (lf 138003407790235) (lf 3260711)) (node (node (lf 1368103) (lf 7453376395475658784780) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 1044928579018047530) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7047274535) (lf 3424599)) (node (node (lf 90673421238059478307602444) (lf 9224416950041839468558) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 1126035154961088562) (lf 112713566560397) (lf 112713566560397)) (lf 7986896979) (lf 6346382606463792283672))) (node (node (node (lf 7600770206283894702214) (lf 5239505895649074839560) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 1126007667169984534) (lf 134702322458773) (lf 134702322458773)) (lf 65427317907539) (lf 1056893)) (node (node (lf 102815008776331) (lf 6272532573176966791180) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 882795691481907236) (lf 8389107765) (lf 8389107765)) (lf 16980353243) (lf 3391797)) (node (node (lf 22542605918217) (lf 6272559595874242691086) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8707773023381373927466) (lf 44535120437257) (lf 44535120437257)) (lf 16175145129) (lf 3260771)) (node (node (lf 8707655931444491223180) (lf 7305676346494193844244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423588720590862) (lf 9076843027138708570180) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 13724936101522781667380) (lf 9298077834343338311710)))) (node (node (node (node (lf 92918464454791) (lf 93461307203606) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819226795) (lf 909811792090447894) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 9003056054142271029322) (lf 5436448785) (lf 5436448785)) (lf 139654621749430)) (node (node (lf 221205) (lf 74772293795848) (lf 221205) (lf 221205)) (node (lf 3825655849) (lf 1126035154961088534) (lf 3825655849) (lf 3825655849)) (lf 8120901705) (lf 3244301)) (node (node (lf 34636696838159) (lf 693631313932140556) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 9003056033251550101540) (lf 12819325103) (lf 12819325103)) (lf 14966972575) (lf 3260741)) (node (node (lf 8560081976655523119240) (lf 747675606824828942) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246156383649867) (lf 1126007667169984562) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13429788191944845393964) (lf 3342709))) (node (node (node (lf 11476885643) (lf 891803994342080550) (lf 11476885643) (lf 11476885643)) (node (lf 11879702673) (lf 1044926379994693654) (lf 11879702673) (lf 11879702673)) (node (lf 63228026200147) (lf 9224471042715391262824) (lf 63228026200147) (lf 63228026200147)) (lf 114248065300118170422165562)) (node (node (lf 117108525703317) (lf 7305676339897124077576) (lf 117108525703317) (lf 117108525703317)) (node (lf 9150418326558640242840) (lf 909811792090644506) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 52232909905995) (lf 3408159)) (node (node (lf 1351717) (lf 882782497342373900) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9076689888258703278118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2007273) (lf 3293515)) (node (node (lf 102266259726474) (lf 882783597793673230) (lf 102266259726474) (lf 102266259726474)) (node (lf 42336231399437) (lf 134148203888690) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161131920359472) (lf 3383707))) (node (node (node (lf 1215997190170869775) (lf 107757643005985) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7718002739) (lf 111055640870934) (lf 7718002739) (lf 7718002739)) (lf 102762974726248130400632852) (lf 9445872513900345131196)) (node (node (lf 972865490711117960) (lf 9224263824355973709832) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138001528610971) (lf 1062934181703204890) (lf 138001528610971) (lf 138001528610971)) (lf 1126020867820175514) (lf 3457321)) (node (node (lf 1324087980348211239) (lf 9224263826554996965388) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 1125993373518676010) (lf 118211393167559) (lf 118211393167559)) (lf 1908841) (lf 3391835)) (node (node (lf 103915460059301) (lf 765693303332192276) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 9224263857341322543172) (lf 114912724033677) (lf 114912724033677)) (lf 7718199347) (lf 9150359763266782461976))) (node (node (node (lf 7600842271574514024582) (lf 7453115184498247565320) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 30239992635415) (lf 1098987168514752534) (lf 30239992635415) (lf 30239992635415)) (lf 65426781003799) (lf 2105597)) (node (node (lf 981886983952629915) (lf 8707502790911056789516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 1098968476816916516) (lf 12685107373) (lf 12685107373)) (lf 14832803997) (lf 3522871)) (node (node (lf 31338833158153) (lf 765690004797308942) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 1062942977796227114) (lf 114912455614661) (lf 114912455614661)) (lf 8255283307) (lf 3211625)) (node (node (lf 1433647) (lf 81369363791892) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 8707773038774536716358) (lf 122609439695047) (lf 122609439695047)) (lf 16443416757) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p25706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc429187430e291dae57686d3815e2ba2362cd5b0d8a2f1457e81790ab614ec3b987b10da6058c1448a648d8b156c3628bbb15f205e4373c1cb1a311b162ad86c50dce072c3b546e78ab620c4419853b0eea1e9437381ad036207140e68771050e09f46b647718ab6349a362c55b1aca072c29d87730eea1dc43d887a50f5e1b4c37386c5035e35bc6b8c159028935be0e58207040235840b1885310aa05d40a482ed1adb02b4386c33105a61c043864d658152289a6aec70d0661356e2ad82811aba02bc6ad8c289abb35940578d5c9ad7102c00683689ad300c404480569acf16ec2d94d658ab635940578b149acb072c29d87750ee21e943d786e70d8a06bc6b1c255029135860bc81629abf16142c3857f16ed3576140855b1ab714ec3b980a70f621b4c0b18179145930e66ad8d5d17ae177c61c4d5d8bb617745e04d5b8bae17642ea8bc29ab30ef41a24d5786b2355639386c69a33337c0a24cbd8ee214ea428c03b1a3120be1d980f900fd209e41788510152209a39fccbd0e7d354e0f481bc9aa331c41d147198e4a1ebc38c4cf199e20d626a7ccef0689050e0bc81429a9b0dc46a5c453068d35261b883428287099c0a14d4784f611c464e4cbb99760592354c7630d5132762ae8c9c8e431d8c39083489a8b12041ae48058b2620126a1c6290c2935060be81628f4f1e343d347b58f1a1ed269fc009000534f60b88c8c9a7731346544d3986ba34de39386e49a6b072c0d74d33877a3212698c14919bf14ec66f86c498b331640b24d2f988a1c6a629cce106911ece62987b2829705e40a54d2d8ec60dc439083448eef1ddc29d4d2b991e058a694c3e90745327664e81649a4f323c0b2477b8ef614ea692c7730a75348e238835c9a430ed43454cc38b12330a62dc37106891cd629d8c5b06b11ade06b837b0e6a1ada68fc245012d038e06c80c4804300840714d1d886e093404c476f884a1dba3dec42d09ea14ca2dfc67b0b7d1b0e21a80968a5f08cc2de40f78a5e14941908129025a03dc63046ad824213243de86c285570aac25185230d5a035268dc4ab01c11b6e2ae86db02c5346610c81be99fb33f41a342a9806a000a0c2c2a903091cd638b87348d5f1e5c3b686ae87530ea400146bb8eda1aea68bc2d1035d1c6638c83488ea700f400146df8f2a1b7a359c7ab0d651bfe38883308d571acc3d586aa8d231a443a946938d261bfa35ac76d0d6933e601e8cf89a2b148c042868f0ed11ab635987ab0ecd1a3e34786ac8f7b1a4c3b047518f7a1d42689c04300051e863d887a09a2309ec30b4d0f81020062686c0370005339667283469a17341c1a24d098692341e67281469a0b00ec6304d03800e000a680cc5b0a75312629d8c49073d33fe1a28cfd99ca05123c9c68f0f2533ee3d687338f2a1cca00fc01f000533e6005800299ef01040014cf58aba33ce1ad8cf1868e33be63487248f731eec3dc47a9989a06ba319c5e9093613b4319845f0dde1ea2676cceb06911a1634286c5029133ae3918ce98d9e0522673c6ed02c533963668ce38ec61c823dec7ab0f79338629d871919bf1ebc3b84cdd8076000a66dc033000531ee1df8c7a9937006436886958f5e1a5236dc6db19360d6a66cc03900051a0e13681488337090c0a6819a869710b41a54397827213e43414167864a059a1a5c34b072d1a0e28885328b971a0c21985ca98971a0c2e5476f874a103a387c70f06611dae29d8c4b03590f961d283e48e9f00cc02947438d261dba0b3c16705211bbe3dd874e85f31a443b5852283af0be40eb43cb8a4e103a0ebc4ef0b2e075c1e586ef0eda1d0a37bc7bb0ded335e19886f70f761c3a167c2cf169d33561f081f48df31eac37c4cd3829a33461828278999f0c14121833e999b1524665c54f07c53326256842d06960e62663c5010cc9331606080c7096232fa661c39f18f331e40d74cc1827612d40714cbf8276038a65ec7630f6d323629d8c8d02c132ee03086d50d4f1e943534cb98cd61892380c7bf0e0132de33d85bf196b0cc43c987950e2532ce33b867b0b3532c63d287b2995f00d40f08052995b1b8c3c2c7af0f0932ae37186850f0a167a62ccc9906b11cb63b1872c8d131a2462c4ca9841206c2653c161028e1bb664386d08d1b1a343764ca58dda0d143468722994716241d18c79036132866388358993f1a3436d4c9d8db60d7464dc68d0e5d1a963d886a4992f0fc464b4c998e5a1d8c36c4c978b0231fe63f853a8e771e9439d46cf8d1a1b3a64ac1491927321c371474998d21d22648c1710add1d363b1874c8e971e343a54c8f8a76323636987b10ee5322e0bc814699130dc41ac4c878f5e1b1234ec7af0d3932162c0868b8d160e82624cc490e751bc63c686f0990702240028c81806201e263fc77918fb31dc1d14c7b874231ae635834498f31bac63bc7630e7d1a2e39f853b0d161de263ac031001a000a639c35d18e31c9c39c4c6f877a31b61d0834918d71cdc634c7af0e31319e018808900f11a1e37286870da60582632c28902c5318e0188c61800a000a62fc031000531761de834898b71dcc393c7b10e4d316637381ae98af14ec62581b098ab1e943734c538d1231463ba853a989f1a1c3698164989b14ec625c6e718931e943ba4c478dca31163d886d2905f02bc053882e9887108411c85690b7d) (q (ReplayFast.packedGroup 6 0x14ca149c31105260cf419c829b055a0ac404c81f510021f7c3e8880305da04cc1188dcc8b27162c1cd880b0b26133c32183e3100a20322c9c79d0f121dc440483bd0b2610e42f88b3a9bb7162c31c86c518b1372e628820918aa06b26e4c1771919371e1de8dc1869211041d04d79839e0f0c3b889c389760e824aec209035924061ba835a8ee306bc2cf82c10ee121f61cf886587d21eae1b2836b1ab10b166d0855318a2315429d8c771a4a1e843b48727111621f40568dad03fe089c0d681cf058a18bc31488650a9e153456c862d13260dc41de87aa90cb18bc31485531b5a089c2a7854d0c5a0ef46d18c7319b62402317c5530c2a1ebc13d817102d918b65ee878713850b162a98c5118aa34943d08dad03fe06c40d6853b18ee1da43018da90cf218a4316862f039a07146e1854f058a0ef44ae42c58a9a370c4328b9b1b8e0b141f48dca92bb37241cf487d8aa614ec63b8ce308f6376c43e854f12ba0e84261843906922b324aec3bd015a2b3243ecddb08f6154c65e876718a21de462a853b18ee338c2a6854f1bc20e841cf843907d235e40e081cf19b625444ae83430c520de42fa8dc110f9378e0c581549bc30f0c1de8cdb12a1377e31485f49bbb02bc5c84ddb88e2154c29d8c771b730da41f48db898e70fc4639839e9bb305bc0b581231baf0abc14a4dd597b62b5c6e8c3bd09861a2a6cdc2d91ba11966327864d0cde196419f495b88f62f6c4ad853b19c631dc6cd4dd3886202626e8c2df067d256e1e18cdb12b5373e25b80c49b9b108c65b4dcb873e0e8c1e083b9097e1c526e4c3e91b8f0da41b284a70b96122c33685b09b8b02b45614dc38426061c0b54dc1831636fe13181549b7b02bc4a34dbb8dd631dc6dcc447074536de1e18db58106012a6d9c1cb1b49243e1f88d449117243c6d0888b1b6302bc6b24daf877a02bc57b47af8c1e15bc33385bb0b2a1ebc2d84dad82de05ac13d86170cce16e42d98da78852369a6d5c3e90c2e199c2dc4da98c2a09ec0b681710ae615bc1b585950f5e0d926d3c24b189534460d781ad058207fc688488b997a321c6288c550a7631dc69287a10e4e072c0d781ad058207fc6d28da71a2236a400580071b5622161ad835d06e20fa41f885b9110a199c2a5860f0c52222a6d5c0a9113936a66288c55039606b40ff8cbd190e365a688c00f0f2a05bc3338d109b4f32f464381cb18a231540d681ff1b4d359e308856f0cce359a6d3c47f08f636946cc8d97000e22726d2c1810289368e66d895c9b4302bc6cfc0a914c536761de8d9b869210e41d04d99801e365e0b58d9382e20512487c90f0aa6156453dc0a914f534760e583c31b121b240a4490f8aa602bc4878553144702a40568a22945f31546438d1c921f243c6c98a2e9b2b12ec3264d938152072c0078d8d14e5243e4878a2f815228ba487c0a90396003c693890f078636241cf86c907d205141b28171070a05ac46881ff044e26cc04181ad0096364635086ea921f003c66d890e9b1f089c0b54d8d877a356c6c483e90e3a362e1b2836b0689362662a873b0ef2361e0d6839f0b3a07fc3a14d85894a122a6bfc16f02da07fc0b88d7e9b070dac6c0c3e906c935fe0d68d7d992605126bdc7791af306b42ce8d7783fe16ec2da4d758b6a16c40ff8667035a184c3d386e89ae71b343758d1c9adf0adc19f4d6d88e2003c1b483e9088e349c1d14c6b877a31ac1cf4d5b83960ef46a9cd27073d34a638e87790b3d349e39b8741190e347e3468d1d828a346e0d68ccf82e207fc0b54aad815a2ab2638c6291a4a1e8430a4c59815e290e0548a36905f02a452147bf887220ca3ddc4570be91ec60e783c30b3d1ebe1f4839e8f570fc41ad8c71073d1d263a483488f4b00cc08581008f370f0c1cf47998cce183a3cac64f0f1b16e425d8d288f0f0fc41ae477f8216031a3b6c5bd0d6f1e4c29146ad89761dc2250c4a10d6d04be09786ac8ec7010441742ab82660aaa0b3c2af02cd18ce33b86328eb3157462c452f8cf614ba010c2bb00411c5e15a8cce8c6319e4318410982620422083c131020d19a633a8668810b04d404240d78266035a06ac13301a9195633b86548b7b19ec2de47078e2e1c1a35ec7170d791d1e3b687588e171db43a346c18eda1b02379c70b0de51a8e38586a28d371c2c34d46a18ec61a8234cc7630d311d163ca87448eaf1eac3ab47318f561cc23afc7bb0ebd1c0e3dd87028ebb1efc3ae431b8f1a0c6a3bec78d0f351de63d287868d3f1e9434f47698f621dfa34bc7b10d2d1d9e3d787988ecb1ebc3be453b8ef214ea291c7690a451c4e3b385228e131d9429143318e260cc218dc709063504860978120810f04d4043476f8a221dba669c55d02c9331e09e8d1e8d8704f43614c438276346a1a5c4ad0695066e15a819a8cff19fc6634aed856a334a04dc13d0135025609e8094812704f40494099827a026208bc139022d025e09e8096823304e408c412d826e04b2094c137025120ce2c483a08d0319ec62140df8276037a070c13b01c1199633f86648c6f1a0431b4127826e049a095c137025519ce33e86728cc719fc33146618cfe198232fc67f0cbd197633f865c906300d46a94775827a34723b9c04307651c462da83630b760dac2b646dd83060cc438887ab0db91dc6328864c8e8716ec1f485b48e2b) (ReplayFast.packedGroup 6 0x190a20cc131077a072c24a84190be11c1e375868399c631dc1a2866d9b060e7a2f8c77118a2141e1f48d7a892b315462884198aa60df651f80a7165904c609881cb02720df420c8c51197a315464381ad092a2c9c40485410ec2001446d44958272106465e8c870a761cb42c586390d8a106459e8b31000a26844878a3c86fb072c006800908a2156c6288cbd18aa321c1be81ac88a328f40538b2a86fb08244048886826304e422885f10abe072c20c8c510a7632f434f8c550e761de43968c87035e06b465981ff062215043b08b3710be2f6440482011b0e236c09883c10772255463383e907460d741ac84950a0e0df43998522883315642ad8b3c8263072c1e1804d00961ec40a2839f0b3a04c417d841902f205d465b45ff8bfe15422f8c4510272162c31c85f10d8a2cda2f8c1390b1618e43628b3d130632f464381cb18a231540d781ad05821de43b3853b0e5a1cec2c5839b1b0e0ed41e1892d16761c1c1a7854b089e2d1c2f886830ca227c4326864b19b6119433684da967707fc4c1836b06b20fa41f885b51342172c0458c8088a304e42288cc318aa2cec6284cc3839606b459d8cbd190e2c9c4048cc306ca102c2a0876099870e0c1c788da9677156c593c541166d11462288b2706ca04e42c58639130632f464386c5166e0e14598cb431b6622e2593c139164e31544c18c50964f102c0e581ad03fe06bc16081390b1618e43b0898318a2349439d87a10f2a199c30786c50e0f2d0c314854b168d11460e5813908e21c1c2288369164e3154628855b166d2c9e0d6840b0ec12bae64388088ec32cdc10489be8e0f11c409c898318a21cec383839f07d20da2383c3c1039604e4238898318a231540d781ad062232f4643873b0c720da41f483a30a0e03c40a484c905da09543b0870705a5260e2ad85531685222e628853b0e76338c6e0480b88820d22316c08b00a51836019810b0f4a03f406180c705b20b7c09b8d6e827304e46d845eb86d60d92149c00f0c5236a209cc2931116260c09c880b197a321c0e58c5118aa06b40ff860d001617ac3bc853b18ee3494393853f1b0e0ef4316814904ce28be0548a5a8c1b072c6cb45eb8396314462a81ad03fe32f46438d9882730a4c44589830ab204e40e5853f1bba0ef46c4871d069202a42298a7e84730b043d241398526222c4c1880b0abe072c00781391a4e0e8425e81cb1a4e0e7c1f48d7f04f618e46c486c9028a05240b8816b03fe06b437187850b3a167c2dd8239082e0bdc6ba85bf0bd6183209cc3bd07860a4c4c180ad001e28aa088c0fd027204442994a2b815e24fc66d8aba901711fc23d81cb145e28ac5368d89101528ae51784710396003c5158368945f0ef423f847b039635b45364a2b87d2354a514cc51145e32f24c1c2930a82222a4bdc0a914b922560548894920702b40578abc912b02bc52e483b8d461c8a210c311190e31a43c28149028a0d142ce82ed054a08bc2108cb690731a340d6480d86fe0d92404c17702890a4e31c8293101231642ad880d0a7620e40e281cd107602a42ad8d250e4e0fcc4818a2b12f628a41ad800506e62252481c00d12f50fce2ad8c5118aa08241f98ca8907711fc63b8a29077a111c1d04839901a156c29d8c5118ee31543bc8daf1b0d20362ad81cb1a4a14ec6288cbd18ee31543bc8c87035a361c0ff8209077a20e4054880d14da35c4401483988f611fc536880d801a260a405c71d087a0d22404c5411bb52006104828902c91b062ad816487e7156c0568d250f423114352880102ca0fcc140828704fa0b4c38287030d821f04090866900be183c09a86790e1d201e2ad853b18ee0e8c2618800900b16e4253866d09151b4e25d83a28527376c14986d31b61200e39387a11b560d72400c55b1a4a14ec3528c4518ee01840b283a3062e0a0414484bf05a6048436087048fbf08240b24745850e09f438a46d38ab6072c692853b18a232f43d08ce318ee315464381af035a0b0436981ff0ab61d143ca47d18146240a3a2c6671ae2185a369c47b08fe36742a08a6d08e236e2302c3f70e8a148a228c38306cd0a4e2288ddb0526181436947919a020d6a302c1cb0a8215e46928c51197a1c9c3d08c550ef2321c05681af035a32cc0ff879107d218142dc47918ee20d7459a45798ab215e23b8c3bd189119f66708d588c0b199c30b860f05460c4431c8149028a0bb4127822f05a620d430244519bb61144369426985da0c4441b8835133e2cc4169820304d21816381870e88a318141b283e9039615042288cc3077a10e2228c5410c7210e40e583bd1b120e7c27e86c90e3a1cdc0a4814506921e14176845308a216742cf86438d02183632a87b90f2118160e5854106d613f421cc0af16490a4e6ed847b08e611dc14984390af1164e1338148887311c41b3836906d60e0c1f4853b18a232f421c8ce318ee31543bc8c8703960e8c1cf8d9d035e06b46598149028a12f41dc883905da0c4411782a50e290a4e23f847b1bb6180c3068605052615e60578b2689fb0ef41a28d890e3910e66358aea85271b4c238836907d236ec0e5847106d20d9c0d78293146e0b2c50d42938816101c1f48383071e0e2c1c381cb035a07fc0d782c10abe162c0d385790a7e15d42d9867d0cde0a4c2c98ce318ee0e8c6ce84bb087220ec326880709fa))) (q (ReplayFast.packedGroup 6 0x150c0774579877a202c419418d831a05aa24ac2eb0af207fc07786030a9a34943b487a1092a055c104854f0cde1d844e589cf0ee218a41f487110b7211c43cc449581de153469287a10ed214ec6718c510ef2162c3628495077a1dc41f4836506d216d42dc836b08e216ec33383430c1e36b42cc85e9168d125659b8be9092a2fb23b5c3791ab11cce39d83a08af3162c1628c5904120bac0ff857901de180c2a686c50cde1ccc1de877118a214ec1f4873b19c60d94419836b09860d0c22989928e6702b44c7457984120bac362823305d607fc301866f0a76314463b8c550ef235e42bc466f88160d9440283688af3336c47d42eb83fe03bc2ac855305d615e40b5818d0c573684602457985d6156c2ac8b3d0ab615e2309c73718d231721bbc431198d0bae2a981ff01de162c175873302d6061c0c68da11396102c1bb42eb8aa607fc077858b0406082c362873302d605bc0c381890316063413d8da117d221c4439886f11ce15341de8c2b05d60e7c1f4837786ca172c2da42eb877a154c2c587390e6e1e8463487851ab231741b5837706ca0d9c1fe8471189616cc333866f0c260cfc2f4862b05d632dc2cc473381de150c1be46d3839e012a362c54f01dd1b060e78db486fb154c2ad837c8d6f20e43a046a785121b02344c8650ee119b6007800d134119666a28a70892b18a4362429987fa2032134c64f0c920c0c3324139860e1992098c3fd070e0d92077c131027209a40778b050532314429d877118aa1cec3bc872d19c60fa46bc849512521eac58583f11332089c63388b50c5f0dcc6ac456d86e2356214cc13901de2c142ac855316162c5429f8b190532073c494800f19b613f655280a514590a662ac8b0b001e0ef46c4871d0f4621f400783bd0e6e1d043c2868d0b3e16740d685bb03fe16cc0b7866704f635641a4836b0bd20d9c238861281df04e42a58b190532314462a873b0ef235e4494866d0a761cb424a862901dd1256005800f13322c2c4878a2c81df34943d0876918a21cec62a86a70d8a07fc11381b1035a2664317847108322c2c1f88c9700c2336c0778aa488330da41b383e906d60e7c2ca856c8533154c3364269839618e414c8659083209a42ac84950d6e32f2134c55f02ae09a4007868884d3072c434886717b20ef427e8d890d921c740a48145069209a42f78caa8d13072c6938d8d03961a2437186b7990e05241338b948d13072c0d681ff02d605c40a286c90ef235e44aa8a71014a336c56844198cb20a640e586390832156424a8c510a76349465e8be918aa1cb43b487a1190e06b40ff87328833196414c81cb0c721adc2a98419092a2f6232cc299039618e432c86890ab21daa344c6d30d111dae24a853f17d91b4e00786d28d131a24369c53f18111a260e5853f1b1a2fb232cc299039618e432c8559092a32f45f48c871b661a2446d46598532072c31c86b70aa612546288d25197a2f64430886317da315439d87a1190e003c0d781ad1a2236cc16081ff08e2236c0b583690322063c1f486d30cb11ade0e58c0517d2003c6c6429983960a642ac8c510a76349465e8c550e5a1da43d08c87035a07fc35b85930e661d762a08bba8e6715643148db30d8a002c003889f09022212362c16b02de05c413d8d668d6f15646288c55039606bc65e8c870a96358c5df4689800e28a2321cba30be3029c53c4419801e072c2a9862918a2349462a873b0f4206bc0d682c103fe17c43ca42998396150414c86430976106460285530c5231446928cbd18aa1cec3b48c87035a0e8c6d981ff07d223742da80070b7632440b544198976072c20c85530c5231446928c550e761da43d081ad074634440ff83e908e21c4220cc00f0831190e2a0829903961a2460285530c8632f40038c871b662372344c1cb001e190c20c46818d121b22321c5530c5231446928c550f4206bc0d682c103fe193c2f8c16f0cce09ec30844198a8210645dd442195ba0294545441984ce34744b48cdb01562b7214cc54b03963024615800f0aa631446928cbd18aa1cec3d08c871a2236cc23888eb070a0d9a14bc299066a0a5a098c421083217c409881391616156c29d877119c634943218289145911d62ad836f08ea0d6a321c64306a63562321cc450ab6190c669466d8a822c52321c1ff100517c609881390832156c2108d25188a17c4006855b1332200451645f18ab608ce1de8232884304c42108418825f142c097442182722c142a0858b0c721b1220cc1310ed508ce3b8853b07d2338c6c54131827218e40e58131077a12542ac855b0aa61064119883f107a362427e86c90e3a05240a28349093209a437586e318ee1e141cf83a10b3a105428484e50d6e1a02134c499054a0ef40e581af035a0bb41888421045e1cdc36e839f07420ddc28484e50e2908ce31c81cb077a09a436686c919c631dc62a8779068a0d241cf83a1035e06b42ce84150a12139411985bf0f1e1d7407884c884d3072c1de8149028a09a437586e319c631dc3c2834506920e842cf859d093202d427285ef0d02117c348879684d3072c0a481af035a17c400686390a7e095451b80a504d117c60e581ad035e0ef4420842109fa1cdc33644198c72072c09884950ab6106224ac3bd18a214ec65e873b0ef2338c64383a10b3e16741a283490292051427282f70bde) (q (ReplayFast.packedGroup 6 0x21c60e786b690df072c1de8cfe90d30efc6244867807606ea432c00f02d9218e671834690c300cc085805890bf15541ac449b86e2126a42ec7790b391c6638c835c90b705dc36d4841808606f241fc043037d20f601b83d7075d19a61f886689073003c1b34807800e062c01648058ece32f2401c17902c1200613681468d6f162435b47c18dda05823dfc2e110611ade35b839e8f77154c62847b999d60d123d7c7b50dd11eae2e68d428f4f1744229844c8f4700241b3479983d200d40dd478f9afa06ba3b0cce1068d1d1663e86ea8e6b00fc17081be8e170e9426c42c58aa60b1236bc58918911b1667381448d5b34943b485728d1300e4094466999420e7a317c00b18bd185e0c586028c230dc467f460f806e0f741d74603800e05aa2f9c1c91a3115b61b884be89c733bc1ac44bf9a9e0d6224dc5550e6911d60008097012a09240164419801e05ba1fbc4ad094a0d8a1bec77918a10c1e23d835c85d7146424542938246088c03f42878d461d0213ec7b90e1d03a61d080e9009907362148c4a838b0c1411e833e8273180c149855b05d634f4077827d0d8a0a4c2ad853b18a2315439d877905d606c416081ad039a07140e08cbd0ece3494622872d0b16055409c854d04c60a1c1de8771106612ec284864d0ca20c1c332859909c619ec20b837d0f1e21d460484750e8a334a1bec67b10de16fc602879708ea0be2143cbd919a60a045ca413981de15340e681c50382156c69287a10ed214ec6718c510ef21cec2c581550272199c1be83bd0ee220cc1f484bb0a120da41b2864d08e20dac32883070cca183c30b83430b32138c33c82a3050e0a0424d841710961c521becbe917da18a420c84710c1d0a4e07785430d8a09f417580ef06fa05c41fb8c510a76315467181ad097e062c14985f30c221dc43b588dd0f320fc4113856c8c2314ec67185f30e5a2f643cc87bf07e2089c4df45f38c5e3012149cd250f421da429d8ce318a21cec2a685f305262fb43b588ea8be714ec671868917d112fe69287a10ed214ec6718c510e762d0c59b83bd0ee20fa425f8c5b167912fe2a68369168e11c436b43f784fa0bac2ac8553180a2fa41de8707035a073c4b48003006610821bec6c504fa0bac077837d18a231540d681b103820b0465e87671a4a1e842c581550a9a098c1fb8dc302d605b4113822504f60ab425f81390cce17cc308862917da273c60483f10ee104e6327864b09ee04e22f9c6670b5e185c2388368897f2fa44388873077a0cfc64283071b290fde5a18b47166e18a41de85f30d5a32121bec27d05d603bc2ac855306fa30140b6816b044a370c439887117d20fdc0e08155055a0cfc13a83f387e62eea1fbc3bd0e0e06b2149c2930c5211c420c43f381422842162c6290ae509f6077854307e60b14175847b0ab218e4628853b1a4a323462a872d188a1e840d681b10e220d740568cd3038a073405783ef050e09f416987010e061f04334860f0cf215ac4298d5c87e7180c36282c50ab60bac077876118a2349465e83f318aa1cec3bc87690ece06b40d88d7903820b041fb88330976130c69e84bf02aa098c32686510e0a368c56c470588a617da25fcbdb12a22f7456686290f4a055450482630f750fde0e083bd0b2e16545ed8bdd0c5215bc2f981711b7d0fce17582c50d8a156c31c8c5118aa06b40d881c5039a0fcc0e6855b18a21cec3bc8d250f421e8c1cf883307d212ec25f84c306d211c4160855b0c72193c32686670ca2185c2cc82870502105c16983f70e161c123d1c55b18a2315439d87791af20ef40568a2a87e7156c6288c5503623494622880702ca0fa4144836908e20fca3c7c6290be51d862a680ee8daf18a43d74659885e312a162c0ef0a860b1224ac3c3077a24fa162c58b058a3162239c7a70dad0bae0778543092a0bac0ff80ef08e61b14628853b18aa1cec3bc872d19c635e43b087a30f1e082432c83e90ada1eac1f4858b1ab22554640808d0116312c2da46598ee219623c7c7a30f1e1e6669287a10ed214ec396858b1b5a05ac0b8818b0f321efe3b888db06ea0d623d1cbe90f461dc41f889ca8ec334943b4853b19c607fc602895917b21dc41f4876102d616d40b8818b0b7623741bc85708f570dc41ba895518ce236a3d1c53b19c62fa44b4862f0ee20fa4633479987d20d4c2da87958b7615c2317cbe90c5e239a2b6c9cb0ada26fa3c7c53b19c62cdc2b68b428ec32cf410489c518ce1dac46e4605923e15e6055894488ef0fc41cf44738d8a162c1628c59041207fc628853b18aa1cec3bc872d1af21d842bc8473015a11dc1ad835d07d218141b883751236319c455460592422b4c6338373116111de29d8ce31baa2474566877107d2319c3b588ac88e7314439d847b08e611dc6ea878f09860e841d183c1077a0ee442d885d0c091e3e29d8ce318a21cec48e8acd0ee21e3c1bc83e918ce22b22bccc5118aa1cec3bc8d790a761cb43ca857906b602bc0548a6306e2296a2bccc510e7614ec67185791bb908e625d82388f2b11ec23f895b14da14ec6718c510e761dc43c783e906f22274633890a8f1f0ef43df83428ec3314439d853b19c61cb4362858b058a3164104878f0ec20d6c3ca8371015e26aa3cac0af13651e3e104847b0ec315e44de471188f60d6a24ac603092919be21483648c07) (ReplayFast.packedGroup 6 0x38be11f8098990b00d4642465d89ee1972716c21b19d516b60f981ed05d116ae2d685aa9c5726bc2c489a292f3028c4bc4e29814e2612713c66b0c3d3896311861f095614642444ddf843605aa2e2c4010766377c1d7413186e60d1a010c3fd02620e1c2e281fb004232fc15e857c92fb25f4053899e8e2316241d144738ab60a240b184730e21388e1c58575067e144c2d84e2186e204ea1fdc03707f60f441d74cf586e633d26b7c1c11add387e05389b09c3b1dec13d8c9f02c5386e3138acc930f02a44c3479f85c2193a2c8cd2f068d163670c858d0b1f0d24391871f0d9e1df42c781488b1b16442c6879e9c331ddc3bd8c530efa1b3c2fb85970291385e6718c5c9c1f0ef4707844188821a2a70ac43d068d384e23e87709c2316442c681490e0a1df43654e0f8b0238361de8c529c1713042c28c6e8e671ccc38e4e09859a325269ac2cd035d32560e58c951a6927364e8857f1399381e0548980921f0dcc0bb890e990b07946424e0587b60cfa4d4c9a90b0e160c4ec49a9935215fc4d34e0387ee11aa700ccbf1982349e255836299031de438e4c6783b608440dd48b18b0622c23c8c5351a4d1db609a876c8ee315543c841398b0204e2250c5810ee104460198110826704cc25048078316201a1ddc135077528ae1bf8c8090cf010c51547b198ce1062382c5d10e0903be2c080ee88df16043d842ab8cf20aaa211c42508dd08ee11d84228edf15643b746899bce1a22401c58110cd1eae2ab88028e23154c3d541a18ab21c420cfc1a1067a067a10cc2191a9d36162878d84826f00ec09b4dff839e28a26fac21b0b71369e2c4839e827715741ad4021827600824dec32f1b4d12de15e84b6886f10dc4de46b9807e1ae2357c379068d138615d80e088df14b42988427069e152c2374423884602143578df489bf138429284de8edf12041ad423d847a08a2377c0090edd1ac637786b09bfb078c0dc4dfb806e0ec26fcc66b0c9d378601d8de09bef10141d94df5847616f23b6c23b08461db26f9c03707ba0ec26f8c4c10d1518460bc86109b3315fc6cc41858dbe06123abc7130eae120a6f7c55d02c537b611e81fc9bd707240a24de99bd202bc05488229bd320a4053884a9087001466c48118a1e12223c8c3710f21203e421881102f2203a421c1770302210a6f3c24501353796258846a9a6b160c69a4de1844206fa6efc369192e0d9248dc5391235163e2c785f69ab714d46ad4ddb876210941d94dd5839e0f0c63c4dcd870a1e8a6dfc4531bbd36ee10e820f05d136e60ea81449b5f19ac2d84dad843616d2136c6530b9e117413685f68f8305dc3e088089b571bb40a24da986e605dc67f4d998ca6173c1bec37d0b3d31e6419858918f1123e6348c87068e02ec0a3406f885601ba15ac2b5055a05b203ec3790c520d1c6cc857280f701ec000807c83f70e3c004836483ef07dc19d81fa891b00b401384a7086a0cfa20fc48f0a4e12321ddc41f09d61c4a1dbc3b707761c4a6d3c5210259368e25684a506cd367627c84dc9b3707ac0f782e89b33338c3c0466f8b9619bc6254d8f8016363a6cbc6570c95365620283ae9b2310d404c4807800e201c6c6c2b102d9362e01a81e10379201e01386c3100d198e27b86629b1306f40df81df03b2085c1744d87885216b40dd81d903c6312a037c23f00de025a6c1c32d064620fa6bec303037935ee2d88d798b7235d61208c4a992f143c64b4d71877e0d126b7c1ff037535b617081009acf0b843264d6386f20d126acc00f06c9354e04180189a9f002c113816e9a8b341c00c4d43974a0dcc5cb49a184ea268269ec00f06d1347602183ae9a3300046754d118c3e189425486369a0f1a6c3914c7d86e60d12428cb150ae5086601d8219001631f44284ceb837e0bfc0dd4cc3841a092c1238cb382d600040dd4cab843606ea650c1950c05325e25387169923086c39a4c67801e319a642c2d70379319e0b58c67037d32061e98381067d31f60b58c6783760c74157840e97bb147c096412b84362f740958ad9864204b2095c21b17ba2b640df832702552f7628f85210b7104ae01f812a881f090c17f82e886bf11741a3413d86be103a09bc13d026e086403a4b3b8a9a11aa575caeb0da12cc62ac835a964f15541b8857106b22c56396878095b3086c0df800102dd2b4e28b833e959b19ac30e4a3f8b6616e46d3816a90cf0ef41cf41298642145407c81288d13026c04a823f10cd08de11b85bc8a37146451f407980fa01e428d83270d1128fe194861b0ce528ae0df81bb05fe09140fe4a298b0606b2504c3d5075d26f6126809a9343044c06046d3839e1b4c6c881ac896f12dc31b4993806a06ec18f81bc931f17042da498380b20154122809892b7031c06182b7197d256601b83db075d209e530845314b5071641381c48c1b209c3064111904e04423dec8271b351c5e41387bc872f209c1cb4533904e1c5a19fc8270a650ba6413833e85cf0b9c19982e883bb07740dd4951904e06ec0b5816f03ba0abc19f4921876a24761f483ae92371a040a4479d99c61e723cfc5f719d21e7a487cd07068d242e1f483588d730b840de468f8d1e1ae247dc17d02c122c66588c55035e165c31f48ad85a206c2455c48105121b6a44ec55d02c122162ea853a90fb155c62848758aae3232439c7850e6d)))) (q (q (ReplayFast.packedGroup 6 0x10ac034898285672b3465c82b30a8218da780c4f3094a143c19f4eff877e0e82750c4c10b0a18f274dc2e3064203f21adc55506b52c8e19282908e431c843c44a359646029c51a4d6f82ee20246b781608b5f16bc69346c58aae1b125c3c54d0a862e1a745c10b1ba5216e1b9885a80fb154c03e43ff80660ffa1d6c42707591db672f8e9a8adb15542b6467b8cf61db26dfc5cd1b7d1b4e2c186d29cfb177c7504e5f8086397a010c5310041201e19e88069a83155c6a04d178b0e345a54fc583153d10260068408986f177c61b48ad8b0e22b2633c03518cd392e0208e7c9a4f010474541e7807e079a38bc089000a00aa1ffce4b09a60ffa25ac4b51a4d0e2e1c587169dfb042c07d4efb856e09e2725c3ff099a392a77cc4d70f493bde01b85c49deb361c2d9466f849619ba32bc6570c913bce20083649de30de40c08d528d8b05e43624eef8086088420281bb0b6a347412386589ddb10041b442198b0623c209bc00b026e0862775ccbf0a560462741c3711cfe1cb46718e829dd3098c7374ee7894a188a111c28f044605ba772c405131d218e1b888631cfd38ee2bf8e3a950329342c38a809dc7327c73c45af8b5e1cd2770c47f08e5079e0f38edf85aa06f2037c06f0055009601285c11d99078e0f18caa9dbb3b745b9858517053b762c3858918353b6e54f8d5f17192a7e2c38589184917562ea85d7153d384670881449db307040ff8daa850709fc1418b489ba316046e84ed784ce38221d6c52d0a5210b426e83ac8f63086c3d847478e8e1bf276ac6350c393b4e5c185dd16a93b4620581fa9d9f14041f34ecd8816089c2da45d5952217545494ecb978217345df4b0b9616150c6024c6f8b0231ba764c1c10d7133ee3188cfb06f50bae6bd8d7905d53b1e656859c9d8b089414784188d7b162435e8d729d87072c0d646138c26200a3aac3bd0b021a0a35ec3bd0d05121e35e87548813121c20483689d831a0c3664ebf89ae37ca6b0c5571ac13af60ff85b49d7708243d54eb9890e101c1b44e7d89ae0ec273cc1791cf916be2d784d70f3d35ae185864a9aa3160c5a941398bae04e264bc08900a901e61ff84d10996392a012cd6b0816089c6a78d8f004a39e403c40259ad6102c1138d4f1b1e01e4012836487ff0ecc1ff83b0874b0ecc1d783a51ab2325c69e4367890a0d9a5f2c2b30c6d2c461f88d510f0d2c1e29f8bbe839b091c0e64b0385ba06fa52bca570a9e151c58845cb9b5e35e42e485ca93832c1c2a189c094af2f942a48b028cf3296465c8a568adf19ec33c856e9d6f149c0964b13962615242a68c2296272c442a28b129d633ac42a1854d183d3ad62aa83711cb12c3e75a8549161d3ad660e854316212c3e29e8b0e9d1b15547464c838d421b32485c90b19053ace33582210b713ac6589853f161d2a8e551854915893abe0e78e8e960b2c1458c854f17d92c162a6854b160920ee41d804c9d5b3ab42a2853d178d3ab65e2853f17993aae75585450a8e2fb2755cbeb0a9630ba754ca8f0a7e2a2a691c3e91a453a9e4b4854112a93a86750854d0a962bda752c3d304d13a8e0bc8dea9d431744733854f17353a7e57e854f17313a765cb854f15f536ae0bc8dab0f553a6e35c82e10e6a135c6f6830b0c993a367468cbc86130c240de4e5f8a9a152426b86b905c20ec40ef8e5e9d33089c51f47b38f6638ea73bc0270d8600b23b1cde1044210143b14bf3848e312a4e0cb070a92153c5f9499b9336153c4e04b1f9cee2c7a74bc1c91a3637aa74ac3c918b53a4e13f8a709d230fa46bc4e8f8b0606ba742c5551d09068e0d181549d1b31a462d4c378ba6177461b4e8b89ae0eca271c37309c52c862c1858716412ae655c857f156d3a26040802a9d0f2eec2ee8c2c9ae7072c6b9491d876a24741ac4e8586e21cbc3918e8386b2248462d4e8196d22b541658b9e9cff05e436686d91cfb05146b787aa93d327a42c189de9ac309fc6b04e7b82de0abc0b54e7984922c7273bc54f17e939d604480529ce7066413881549ce3177c2e88bc69cdf194c382458f8bbe114c133858e89c7138c63e4b1d82d605bc15781a496132bec0be8ae8960f2c1c2a0854716392c1e583853d161139b61b9835899ff0de40c08cfe9c2338442ce4e6b936217744e84e698bb6177c4dd4cfd88a633f2732c4611cc9399e2e885df15fd39961c9834e9cc717442ef89b686bf0dcc1af49018aaa240206fc4ab01bd1386270802a90bb217438e4e6182f2060445c4e5f8cfe19326bcc66b1af236ba72ec47d06b9396e1b88c8718d21d940a28c5b0b2a15c272cc47d06b5395e10d816e9cab1494295848880af014c02b8503022d394e1b584711071394611d85709c9f05e40bb88889c9b042c0614e4b806e375c19f83f9075d392629684fb1305391e1d983af0a1e13d426e43ff87fe375a6e9c0531ba60162722c30503e9390e15c86368f3b3384357426d8f3a09b2720c57f19c138fe34c86cc8327064c0b44e3d85fa09e271dc6530c7d38e60a48e198b3e38463bc86c8932b2654052898a84230844174458f9c3238442c74e0587c6260a6ebc3d11c092cc61b98b308cc305bc6eb816a8c8b0c0408b43038c8a0c0c330467d8b020dcc33e4ad38766376c5694e378cd6192271ac12d137a0cac2dc41278a2a049a719c0550612015a718c32b0259) (q (ReplayFast.packedGroup 6 0xda4238854d015e02ac0538cff1d522884516890d19b61e8c44f8007001228f453c855702f20dc472d47a3814e02ac0578a2119fe24340858cdb0a9a28b41b48ea9168211c47648a7906c21e8c1ff83f715b712ac06147a3815e029c0558a2119fe243466d836908e22d04754854d145a3b2453c800f147a00cc29f8adb15061e8c3b581cb19c639fc5274ec986f206042aa8e5b9cb61c941ad4ea98a9629c267fcb410a9a152c05780a71d5229c41e48a2d03aa33fc44f8007001228f43088a789d5302bc05580a714422d0429f854d0a9602bc05580a7145a29c40ea83c9000633dc01f8adb1506293c3d18a3d1ae6357c3418c5b14f12d062f080af014e3aa21b4c5e1015e029c75480a7015e15341b48a2c8cf3017400c4369814e02bc2a58a711e820da405380af16823b247a286790082227c67f83b507920ebc4868cdb1e8f042c0344679808202bc0538d030ea628f44c286c51b561e8c13d828103fe08242bf86790e6a2a4a7a2c0a701563d0e0578a209d93029c05580af1442029c05785e11d52029c057854d145a070405380af1682152c0ea81cb14e20da402080a7015e3d045a0890d149e336c085886103761ae43a783b51526019c11f85dd0afe374c746800914f12d062a28a8c86d3151405380af06d22a32586c5dd18650da629f854d0a9602bc05580a715b60da453847a38aae05e436287a302892b6e2c085830afe2b6c60a8b0d16e6306c39a86b903fe086c0e08dab16810da605780a706d20ef454147a3990e097465e4369815e029c764854d0bc229e47548a2d15060da41a2876b06d61e8c44f43698e361c746718c450e760e7c1f48d3d06d228f4000800d1cfe1eac4c28209149d3b262a685e1015e02ac0538ea9144228b41b88e8d0bba097c12b8a93192a1ee47648a4e9e8302846c8c0af1afb029c4f24acb847e3642553c24b055e0ba2278c2fd063a0b9217dc66b0b65042627882fb02112a86004838506c9245e17282e7063e06ea32fc65f061635f23ffc32d0ce51f760e7858102921b343648c7718aa1de479783a0881f0c7420747db8bb6177c56547198e9a31dc2268539074102f629b8718817317442ef88d4816f02dc3ed80b90ffd02de05e80b70fb9245648b89151542073c5534f3f81f603fc02084d89e7b13ec216833e998f10c466343e5884a0f9279dc2fd063e0ba26f8c5db1be13ce62ed84c118fd3cde05780ad157d254610d81bf1cae0c744a84f35807e1ec2799c0af015a2b1a798c5471af51bb613186ec9acf135c6b34f2f839e11bc31d81ae9e5b15642eb8d010341311e0b28c471e19026e215809a965b19040d8866703fe16e254ec5190b6128c65348a3104ce2a72584cb0902ee06045964d439a860dd41bc8b909e5709fc14089ea948b145c28c85b8947328e4522847b147910e621c8b369e53072c35b4f03828e095c69243fd87fa0cfa11dc20904753396672814897172d641338b8a88ab11545df4edb965e36f60578b4495e3290c595482f905e2d1a55bcdbd12d124960578af09247248c4a782cb1249248e16882cd1231245e48b81d503922ada48bc9230396245a74bc0af16b136d605789489abf1c8c367871d18aa000474b4b7b83920522184c2d50611063e0c7819105d12a7e0e48db48e972a7c6af8edb0b022dea395c0af16a50e762e887870e4a1cac3938c690e9634941a4839d0f4d10ce21384331b5d20961fd84cb067d084641282109b9f20946e74ad3904a2b4a780c8251e053bde4128f00871720941c543ff904a0ffa3d8c8250f610e9641283a480f3209403c4dd7904a375a711c8251c4537de4128ef68b8b20942e245ad904a16b26cdc8251b3536264128d88891b20942464dbb904a36ea207c825081d28ae4128a2a92a320944a841c5904a07123dec8250f7914ce4128532867f209419f42e9904a0ba21e6c45318d90dfe1bf83cd075e00041b24de7807a37da663c04f1bcd14be04b8cc70a5d3c9e2c08c489907320c6da4f259a023972791c4c107413c862e78e3a9b2b00f46ca468183921a046f54f1f86e2217a78ec3bf10653c6e10d883e9e3308840dd4f178e82369a3cdc5810f353c560bb882b9936058a3f4c177028d1f9e4158ca88faf1f9c3eb80bb0fd13c4e0bb816098e3154c63847bb8b9a1eea438c3c3041221c2788c3c3039e3662787c00f00053c362c481ac909b2574415cc470fbd209641580af01522092415c82b014e21323a2c74503593c2e1048daa9e13010c783c00302ae0042779c5db191912fe1b9855d097d3b1e104889c9c87003c7794dcf88c2119419f4753800a1d4a593c4af1b9d21161df8c6c903f00f403f46fb8952390a04dc249013517b600382908a0b1414332452f847e06ea20ec845014e207a151c1790aae0dc42b68b271d8e0d64678841d0e4a1cbc6438765193e051c2b9816302c20bcc15185ed04a202d413786fb0f2614ba763c56d0b2a2c9a5f0c17d06ea22aa56acec703592b3e34c8ce300360d1c06886ed889e0312262c0c1018a13fc08c421f8dda2272108c21f0421130e5678ad5098613145f34ad597e2131c5f04acf95aa2b442608ace9e0b330c2d94f0380863622659c0430375122e65984de861300fc18480fa883f107c24584a706c932ce26e84f51a3918de0c381d9041a32ca247c69502ee123c00d406980aa) (ReplayFast.packedGroup 6 0xfc479c4ea9822a0ba227fc4ff08d53a46338828f1a2138fe57681688447002c1114e3b896e389271cc31d064e03ea195cf3b065603ea704c0af11a135b61128a3f065205ba6abc189051a05a222dc58108b534d61b881a08c5b00c43164d0b8152292a677c0a5149d276e05480a313b52796056809f014a27921e5c53107950e9e000834f074e0d92381c70305a533a615080cd01a91d4632a875108bd01e601b807899cf1444212833e99c307641748323065a06fa644c4af1dcd31f62e680ee986b0ccc19d8228968317345a049c38792073c2cf495187e20d623d9c57f0b9e1eca356c3c918f918a62a985cd0c521ab2490c1c91e1919e633c81608127092404945c98cd636bc6bd85c90cb124762ec85d3186922c61ba8d571b4920a671f80188fbb0f5453847938d723b6439a475f84ba095c33d43c782f20aae6928cbd188a321c3af816281a30434662401781a2005a0e8c55506e21b64368872d0d32338c3b2885f06b6006c62d8573082614340e883c705551db63638f028ebf09440a347098792314a21ac02d004e10d41ca40f781ee3d1233fc0a7144119ee67381468ca303f456c81008c9b072469a45bf8b06073c3d4458d87e215b2291c03f037a06ec16d82d51d21142619d833d04f113261708de0894716041de8e8c88b70ef4334445986f2060468544158e5a338c1ac839f92420d121b4c04109ae35b20e8c6d90da21cb434c8ce30eca0d641ad801900360d141a385730ae2143425184eb0cf504466928e8d0e4e247207bc7dd06d202bc0538a8f0ba61db407b8041022209541338a2d0a92150c0018a8d15163d346448c51076a32c41d88e4b097638ec549411181ee010405780a702222a2c1cf80a7015e07445278111151603dc020876d06d22a3c2e987dd197a31446438c6919623d3c1da83b11c9612ec5498cef0a922a341e48e3b121a0b046c541d1814e02bc0888a8b01ee01043b68369151e174c3ee841519c607447a78a2d076a152400183b11c962a347a684bb1526314416688b083a3029c0578369151e174c3b680f70082044454584150e5a1f741a0813f0aa207441d783e908023c7c53c44158a760e7e2aa8f4d0b8a29e20e8c3b507ba3d3c4868723039233a2088c0f700821db41b480af014e2a3c2e980a113ca1f7429e8543151a28b40888a4f1c12325454982c109ae392c3268101061a19fa088c543145a14f45468041022207440a48e390d960ed41e4877d075e24342fb8cdb0216113c02a8069003a030a0e8c543145a14f454680410382075442081bb121a0b6c16a8cdb021621843a783d100ce08fc04c82e90012340c06c8a79147a030c2ae844f0b19044632886531ace2a4a07bc76d06d202bc0538a8f014227943ee80ab15062544545853d0a862a3451683bd04ce270c527803f00062a2c2a18a2d0a7a2a34541834103a205240e081d5037a06ec486810b10c21d3c0338431047e0f8c04c85250a5603dc27a811083a30ef441688290d9a1b246718c770ef231741a283a1073e116422d8509082a148c38487930ebe13243298e390b3207442df49c386d202bc0538a8f04ce072c7048c95029238e454982c10d9a194463b89c30c9925463b68369015e029c54785d30fba25445278ce1145a099c75480031e9a337c6774ea9800200cc48683bf03923a340a48ec114f1338605380af12a2293c2af876d06d22a3c2e987dd0a922a341de8e8d14f23224000803300721c1c48689851bfe073c75481ff04123a3c2a98a3d059a2a4451f866b152525463b68369015e029c54785d30fba00fc4a88a8d077a32260018f4f1e9a33824a8c03f0eda0da405780a7151e174c2a481e719de321c65e85571e9a254451e476d815e029c3b68a830b0216242c28a8d149e2a4c2a4853d0e6a1ae45168a8b03fe086c0e08dab14791db605080af014e27946448a8b0a7a2a342c1857f149e2a4c1708ef90ed9322605780a71ea201043ee8cef0d8e1b343938ce319120ed47a74f518a922a342c1857f149e397c5494c89808214d41d783e90802322453c4f4f98b60d1453c83791a7e227a3eec369015e029c3ee8041151e29c42e985410a9e151c5458a8d19ee33bc6438f4d197a160c2bf8a4f0b5e2a4a7a6c5550aae29e40078a3c9e971a5c39383750cf20d62752c4d71c9619ac75247dd8fba3d260578f27814e2a0a764c08d00a93aa60e783c30b0232f43bd8f270d3a1a34025805d14513a4610682e88fbb02bc05387dd1cb615045454e5b814e225e0578a708fbb02bc05387dd1d91201640285f48fbb0da405780a7151e0da47548e5b015e029c3ee854f14e11f762c5855f06d202bc0538551145a160405780a704ce1f7465e8d31190e07540e5814702f2060453c8e91001e002444b4e9199b6000c01f89048fbb099c2af80af014e154c2ab8a79147a16042c5800f19b6000c01f890d1522293c0ea83c305321f743c8839f1d222a4a72dc369015e029c7548e5b1d9329c42a38a8c9d5302bc05385d3151d396e05780a714e2396c2c0855506d202bc053854f151e28b4486826703aa34c272dc5550b0232f464380af014e00cc538854f19dd33fe1da886099df0da405780a7151e28b4133814702f2060451e8d03113d2d062ac853a86d3151405780a7151a028405780a706d227923d1c3711d2a33bc1ad43699682))) (q (ReplayFast.packedGroup 6 0x3bb47d3841f8a8228ac28c86fe80bb011c7d5840109ea0174269809506fe1504515833f1af60d8c24281278ffe19cc2da83370cb102560538b9480bb011c27a8fab09ba144c37f85411f4d011e2398401075e01047d3840107563eac1d780011dda143c3b784f709e613e4296841f00823d9c09380371a3a15045508f310a9e02542a5861903ee011c4768887115e220446088eb023a073c5ea4047808e27444d489911396269447a899905a206043c7404783ee011c08e8ae3123e2b8448a80830ca61f4a023c59500ba1f143f987e50fee1fd402385e912d916563f587ed0fde1f0c2f4808312d901762ca85970ff21f243fd805d1aea1fc2239c40108e60ebc02080a515bd11ce2008beb06fe15046bd847306ca3bb428c8a2a88e72fac1e98541185210041bf8d7b0002003c00483b3168a23a4289817d14560cfc1b18471090a3aac2398c309f631f745464faf867e0f9c28783aa907720ec1a24ca5994a37fa7d6c0f717753eae2008d271f493ea60548b629f4f02945684fa59ed23e7a7d1c0a714793da605780a91ed12ad655a8a4e8e93114c3a487a694ab02a452a4fa195f22eec4678bbd1b662d527cfc0f71f3b29840528ac09f372d3c4d5820916493e660be85570ae13e5e4678e018152226a554ca37014a2aa24d3ca6301522eea4cbc2b71c0123de3dc81cb039225aa47ac8f511ee269c4cb4f95972a02b455d4f939e8a2e527c8c4010e8a144c776800107653e3e10488fa9f1b061c0c482e89f17029c5e14d1f83921b3c68f438387061952729cbc318e3029c54946298c52394c6384f8988f61e1a28ec5b30b6a1474339419783b2065a647cc8f19a53e1e0e5878e80fb060403e4f8582f2155c1048c8c9aab35544804f8381ee3caa065c0cb0035368e48380a512311b0e2e785871979168e20285a280c703140608da309fd009e000802d004e018c11f86c29a77161c69d4f818b9234722ecc5d90ab232f22d1c03b044206ec2d185b49eff0dcc6a54f7d999e2482301cec10d0605c437586031ef707fc4904f798d9a1b646b74ec18b1237ae1df8ec11bd53ab62ae8e6c9bdb03dc75645a983ca00d40de4377809e0dda185c30b0b5237b203fc03900fd3dde21880949ebf0f240ea8c831b713d2e1ee8d949bcf010c6f38d95080a378411081290376331e663807a9e8f00d40f08caa831f063c3014f3d8fae336a782c55b191e1f7a77ec0331df9354e1bc8d529dc7010c0dd8ceb0b46091c5f983fb03f93b0e2a585411af214c41594d8d95f230be0538a2c8bf719ac65c85fb0c3d2f5632987ee8b970f5c6ca436787020d9a15dc2bb1b1914162e885db17a910ce2e98c2e861b0c342824409881219542198df9099e0cfa205c6550816172a750c6cf1dc51916322852d0131245e48b81bc9c47099c37d4df1801223026b9c0f716a92ad60528ab499d30d8c30d85b0901b12141b1413d8a2e04f2211c42310191bee0c081468bf717ec37d4ce78aaa3d2a195c33706550e76229839c95ab160c56a4c718b9a31c222bc5e108ad035624e80d499c3077c67047d780663d1a05bc0b70fad22c62aa88b0878f155c1e34cdd8b0a37c264dc00d19b901a600080689387160c761491d8b06270a412c4d110491c2e2ed8ea0804b002c01244bd8e1612f2386c49719d1103e2ef891c87cb13d41f2420d841a3c12157c2af081d19562058f5e897b13d46734387895a3cf2181c4f7060504ae09b812a8623160c6b942f1870e388a0eec20d03b909ae64d889c845f072c36686eb028a05240d78a29054a08bc133826b06221c3213ec3bd039631b462e84bd0e3a1c8c62a87790d9e06bc514859f028a0524188822f05e21954152827c9eeb3d4477b48fb8aae23ea65ac1d5101106960d2819f055e1062377c0050ddd2b6e052898091eb23d40e481cb11fd269e0e481d5134d12962528ada88bb11740144a9d81060f2436947458a2e2a722dec5890e89123665a85bc88bb0cfc255848c88af27ec22b845d1729123604b8095049212325a4c0af120d2cfe32d864a94731014693447f947211fc59f847d169111fe23f848116790a06548828114c1286e0558a1a9ee702bc5244f7198de2d3a7b7c0ad15610ee61dc8cb69e87279c0be89dc903f001440f4e099c12239a4edcf43014e02944ed8ac09e8727947a18a1c9edb13d4287833e9ed702bc52f4f69815a287204fc0a9015e287404f89e08ea329840558a2089db13b43a8499d86e604ea147c28f051a0ba247ac8f5039e26727b3c03d001a1712088c3710aaa04427b2c0a1146d065e0cb81549ec708440dd435599ca05241aa86cd0e9a1e9a7b0c2dd05d13d7e00683648dff14a437f4c658ab63192343c2090d0e25727aec00f02d53d6e085874e9eb302b448c4f2b928a36de05489068d6307546db42a783963c3206ac0bb054e117c35880d48e17149c295870a8edf0eac1d7804109b91bfe2018d7a8ceb3cac4f043f98ede1cb41fc43198cea0c6437f4f5782ee05e44614f5595063d4e0538bae93f727fc502845313f5096e129825b12353d462948531091119ee2ab81790cf522162ed8cbc87f31564442437f87f20dfa7a7c10b01813d361e481d51a520d22679c53719e53cee19a833905c53ce624288389e3f3d1c1d744078b0a3ce21fec40707f93c0e23280c49dcf13ec19f4ed98b0a) (q (ReplayFast.packedGroup 6 0x464104840100820ebc1da85c50012161c44d890701061b4c532853d14c6049e0be887482333d9c4c040e181522892010c021002a037e05780a9143900860568014802f3eac2008eed06c6000400483ad07660ebc27a84dd07ce14f42ca4015880200541a0801707660eac000803706ca3bb421684a7004213ec7d780b78a8a11aa010c55f0802005c1d9800106ca0dac01b8773002a3eac05b80211d7a0b1a05bc55f0a9215ec2008017076600041b28eed094e0eac216836b076a010401b8773002a0d047d58f67016e0e6406f83d9059e29143a28241186a08a408c8335033a39dc07080c704c613f43dc81c90c09037e1da834107ce35ec27e85250a0223dc09382630aa2186430040b7802a100400b83b3006e0eac0008365085a0dac77683b500821dcc1a0853d03f60f9c0fb84fd0a0623dc1318605018e072406f89e5016e27ba2bdc401002e0ecc00083651dda129c1d5842d06d60ed40208037002a0d047d5857b073216640c5816d0a92146c6bd4599868a18142d080a515c6166455245a1952628b42ccc5871abd15ee2008017076600041b2836b07560ed402080370ee600547d5853d0a86034c27e834519c6357c188896a8abf100400b87730766010455a4017802e01047cf4473815611b60528a60882319fc560431b8af619ba010c5bb01a60d941b58d7302f60a140e78020858f05ec08f8285928a08ae053890c823f0f2465240218792008205fcbbd01562b7a00bc015068210041d784f5002e0fdc235853f002a005c20083f7075e13d41a0846d08d6113c1da85c500120e9425d8fab1ece17a466483630a1e391c77b8d85059e375c208842f0a9a16d42d88ce90bfe17e471a81ff0cce0cb41a4871b0e3a1a5c6228cb1023e02fc79f82c104560a145e18c2d1696358458d42858c82177459588cf11f63a1a115c9cd045615fc7c5422b92d630a44748ef1162d047e1a487230d9e1c743bc871f03fe067c06082bf021a084417480d302f611cc7d0822b0a3233b40a2859d0b3e0bdc1528e61101e32dc6168b4313960b1c08f8285063514660ea81cb126905ee54680a71779057e20084d307fe0e2c40640d381a630cc2c38b7e81a715fc2c18b82804321741a24017802e10041d783b50b8a0e9400a80210a1e144c26983630b72150c1b581ff09fa1d441a2871b188a00240528aab158222bc0bb827f02bd008620083a508a20084024c0f714c100862008017075e0e2c27a851909763d9c70f840106c611c42af83af076a1714004801500921a8467180a7177a233c1a4802117820a240694021802a0ed41a0853f090a2efc6eb833f08ae251401080c301061682069cfab178615fc2e28009119e10041d783b501a630e45e085bb0ab6349465e8c450f421e146328615013a16640bd8632809310041d78fab014e1edc5e18bbd0afe012461c8bc10ab614ea024c57f0a7e12145df833f0ca6173c217863d0cce16c200bc401075e0ed42e28009074a00542f48017009119b628986fe8cbb3eac20080d3085e049a024c0a71775005e2008015074a171400483af076a17a428c8fab1ece005c476888711d222e42bf85570cba01246228d250bba233a32ec1ff041216d4460842f17e606ea024c55702ca09fc4674017802a10041d285c500120ebc1da85e90a3213d41a08f6706f2358c38d871d0d2e31143b48cb10ede19b40528aab0eea16d42d880d30cce0cb432e892d0092020c00b465d9ece134c7188401074a2d147d58b4b0afe171400483af0976375c24283631596197459585dd0c820b0407d80511081197611e865c8eeb1dd42178bf307ce19767ad809d13e117a651e889f15160de46b1871b188a1da43b7451988020ebc1da85c500120e9400a83411ece183c29e83cf0b2a0b3c28c848506c60dac2f48a3d130a227c4868a8b02fa020c6a28d628bd310041d7801506821714004853d079e16541678519090a0d8c1b584b50c1e0ed47b385e90cba029c467465d802a10041d783b50b8a0e946b1871b188a1da432e80490cda1dbe47d8d771f3119764968d4104fe2512024cd630e3a1a7c38d86970106354c04e804902fa27c408280c28bd3239c4b489cb010602741a28a110e3a030c34f85a1820a01222cac5270a1e0e641b1451988020ebc2d080d2896734bc6b14473814e2be2069cfab080216d42d88f910ffd011e6948344802b0054023854714e1011e20080471f560ebc02080371a3a00545498a71151a293c4868a210a822a842a781cf05a22a2c44f8a2d1d1e324c6d24047802a100402380d31dda0d8c000842d14e20ecc2a08a2b0a2635ea069c047002a3eac2008f67152626145388fb10a8220f420f8a8b121a390c1b28a3d000200242a7854b07663ddc44f819f151e1974041817d0ca61f32023c7dd002b10047b380470c1e14f423983d5079e26fc4aa8be9002a34f47768363166e00241b5855711b60e64041817d096620ac13d82890c462fba00ac04708e60f5420083cf002a3db41d980411f2500567b3804708e60f544df84010c1e255429e8be9076a129c2428e4306ca2fbc59b80090512236c6a0808302fa1b6434c86a1002a01240698105094a282a239c04708020ebc02085471f4d0b3e1ec83cf067d049e0938d7a80bb3a0402e82d1059a2aea02ec2cf1565011e200804700ba0ecc000804106ca) (ReplayFast.packedGroup 6 0x5453c43b18682349c6b983e914c219d44d88209002a2e8c1d88bc109020a2464e4633814e293a2c7c4730c6612e623980bd158109762c180df909a09746e540bd9b62037c7b4837f1472157472583d7076a349c1f48ebf02ae16bc05e8d0b015e296c7cd8b991cba34dc4e140bd897202bc703855d015202f453244b98ada157404f830b0152294c2c7853f14a902f62c181cb1b96112422180bc86d30d141a4836b089e12e2028ce4b06d2014435c40df81be36c22d3c5a71c6d037e06f8a391ed11ede2c1877a8f5f02bc05187a7815227823d0c6cf1d09037e06f80a91691037e05480af01be3da41788541149226043368a62895307240bb8aeb1d8d037e23984a905e2037a254c0a9015e0dfc1ed8f69130219b453183b11c960ed469383e90082135c0e4855d14d20c1c392869d0806013408286508763010426b853d076238da1edc0a91ee50bc6725873505e21ae21bfc0af002e25ea185c0a914910bc61858d66822f00dc65c8e27095220946fd83db15a501e61eb803705e20dfc03c8dcd067602647194079806e01e469f81168f2b05f46a9477586e610523b7c583039e372a3acc5d3139d1d4670d8572843f05dc10f88088e9317445cd47458f56270c5e243fb87f6183c6bc45c99b2a10142e4423b8476006221dc1cb08751cce052889a8cf315740bb8e6d06e619e2381c55d1d0511ce056847287030fa472e41178a6214ac1eb8381069e260c23081168dff08244e146e78aae1afe0bc819d8b06067235ec5a50b6d1abe0bc867f8b061b9a33acbbb128a26c43368b548cdf05dc653466d83923c2a333c03b1e311976750877a8c83162429d872d197a1d94643869503020dd46d980190be62544728448f878620ca18bc3731d5a123c392412f862e04ba2ccc7db0b3118f634c872d06ea060406589008c6702bc33f46259aaa3692090c3bd024118663a08efe8637003c32a8ecd0636363a30ac00b1d3115de2bb82fa88b70604366878108b61bea302c00f0d791806007821b1bbe15dc2d945ff9d1e17e63d78f208bd316ec17d45e3988a1c9c3358def113a09ec0ff8cb91a4616e22eaccdf1c4517163468e8e86a7130429d8ce30e9a352c63f83530f4d168e0ea8e19028916861b9848e8b332b8c2ee8ac08b2b09ec3ac459188860d1a2bdc55d0aae2b5a2bac4531c2e08ba2afc5d10bbe2b1a2a8c58108a61744706450586e2316c2b6871b07d21da43ca8dae8a07072c10489c319262022280c4c11a6513861de84768883098c567437d877a072c699837d0c761ea213ec55d077a160413e84430881104606f841089a326344548c631231132e0bb886e834b08340d244b588f62cc20d0c1a1162a0b12253ccdf1969122e19c8cc4890b1abc69788fa88b7178c2b94459957e029c50f44458a8e3b0a21fc5a31ddd0ea62aa837108b50e4e2c0877682bf1344265815f07520d3a0afc39302bd10ee2c18dca868714e421f813b087611143998342887f1c943948c690e760d0c21f883287630ec46ed8ece885b37bc1b8859080531384014441f896212b40144401884a3b9a03bc12500ed0fde19b833b05c50f6617e82e2872b0b342ee8d3a80570e5401543d38a2616e21e7c1d5125d0ece0e581c912910eb655f80a514bd0eae26084c715810e9e0528a6a874b0dd447d8c9910bd03a61e181cf0b020514366878f0d4231dc074439988a620121c8c61d17ca18921c5c9c3192636ca1b1c8b911ce05e445a43619772194c5d942e785ce04a43b94313886238ba178c03700060d8441e42cf859e25ac0e48b16859f073c28c8928858f308460e8653183d06760e5868682bf0e4419f41218b021d043918dc0823316241048c470fbe1f9c65d82ef0db20c4c63b87111b4e142c2738121025e1afc05787028043010426683b2802f0054054840100421dcc00a80af015a005c2698a1c802f046400a80af080200843b984bb1a3a0ed400b838b06c611c43a4853f14cd04660af8015015e046420080211a3a0ed4689800900861ec400b8fab113628dc5358a6314ca358c2ab8e4082bf005405780a3080200843b98d1d09ea0ed46898009002e0d0429e83cf0a92165419f83f7096a226c4f08a63144e03141318458823300547d585df0bb629aa010c02102be3dcc00a409f8152294200bc0151f5610040ce82cf06fe20f416380170a1e391c77b84dd074e13e41c28119013d0b3e01082cf002a06740568ab2859f06747d5840100861dcc2458e470a52144c1b180170b7216c430785751ae9067600a80a9080201041d984cd075e134c0ce8015015e296a010c015015200820afc0a900290086167802108020ffc1fb84b51c9a00dc1d783b31bee00241d2860f034e00547d58f6705e2057c051888f13ba27b44f4897513ce3d0c10485571de50bc6167802108020ffc1fb84b51c9a00dc1d280151f563d9c17885db0ba90bc61788399014627aa1ccc587014627744ba86751e090bc605189ec859f10040108037076625643078fab1c8e13741b182f10cd90b1e20083b300023bb41b283ab07aa107a120c0af145d005e2008eed002e00042a08a09075e19b41e9819c8453177c282419d88020dfc2a08a2b067e0d8c24283d50cb9046606389970185008600a80a9015e10040108041074a06742ed8119146d06767d58a6a8233008400a80af0152))))) (q (q (q (ReplayFast.packedGroup 6 0x3b60788fa50072380439c80ed0aba0dcc18585890daa0ed41de83bf0eaa14f44a4475582ee042c430805503820204414880881db05dc078830b0b1214f43c388090f1e1b3436482c118ee31540d681ff01da003463a87550d060efc4a440ed8b120934076478783960ecc63a8ba68e7301e43e44719945e2e52272c0f110863e92132c55d09ca09921e7c3cf0dff0c2c5aa46e78072135409280fc8dcb1ebc12cc0df088d05962ae8d2518ae311412c8164888f1ebc4ff809d14c10d766928c7f0e4e111c1ae46d59116110c2258c6c8d4f02845d746a5988a321c6b745c78b8e07f2265c373099518d61318acf0db1103e2078eca8b9b05e42ab8d2a8b7702bc71445939c9e17cc43b458f8ba62e022bdc593151d13960e4825f04ae246a132c5890ef614ec35186cf19c631dc13244b9807e34fa24cc0a714e1121e05785f088530fc42508a8c879f02bc31940f181ee03c2132c1c9077e3c740a4804d06920d14272826704ca041c24c848708bd08ce05389e282330b8439a87a51dfa135471840f188e6104408c80f1136608cc3c989a2846701e408c823301e226bc4da85811366155c0bc81cb028a1e3c36686c9190e0b0463b8c55197a28a40ff824d097226c2126c66b0f1a37e2078c119046601e423984110b1e1e4c2e680f1049a1b9c5de424d8f262d52078c55702f203c410485891e1615ec3738c8d03820ecc63b80a30896280c67f883281e31e4c2ab817916b2160431a866b0d4a07fc17d85b90b7610a45f98c4b067a09341e78b4f0a9603c45ad43cf8b02028c1de89f31c223d6c1e746a58b02155c0bc8c8d0ba22d6c221844b0a963dc231acb5d0bae17bc64f87c48b9b2ecc3738b528b1f04642c78bba846708cc3f243e18efe3d3c1f08de4846708cc08c8473082217345dd8793177605e431a854516aa08242c48f0b0f56070436c86d10daa31dc6438c5503620b046fc84bb106619d45df83b51002192e43089fe8c6b2d542c48f850a8a3b2a2e6c23308e610442c787930a8a0c2c10485891e1619b47c287ab0382174405184430892112c36c894b140a33fc38c458f8232367a119c11900f211cc20889af17621e4c1198bae8aeb02744fe4233976205e42c78b530db21b44785866d19c6321c0e089430146051c4fe826310c21dfc1da83e1089e0d245c9411988e610443ed853d02320b8439a86b903fe08cc2ba89b51362192c2c0855d137212e43bd8c9f0d4e26022bac55d07e215d42e68bc1177a160431a8541172a0ef423b8c730e72182c6274635894215045ca45cd8aba02a43f385810fba29a22bac66b0c6a04ba119c73503fe1ae41708575177a2e8c2c0864b178214fc2ad8bbf0b9a37244678541001208cc5ca45758d72070439a81ff05c200fc3f3864b0aea156c5d5853f17a61a942a08b9c8d4b114c62e8d3f0e46235c36788088c9714fc097457592f614fc3a285410b0232340bb839d1a7e23221cec5811c1d09f61de880b1a6504be3358d6b0c95046629e87db08e615d408c89a3136a26c440c88170aba18e42a0827d135504662ae863907e204645de8b55041204ba08cc3f102320e743e68541169d0e762c083f10aba0ef4250844918e504662ae83f1015218e45ac8209023209ec3528bcf0cd618d42a08cb9179a2e64238839c8d4b16242ae87dc8aeb14f43ed807908e618e435288171032268c71589b50a7e26dc2a089b10aea26aa352c53d0fb611cc20886a517462ef45aa86ff03961fac3718c871012233a352c53d0fb611cc20886a50fce0c2c37f81cb0dc6321c05488090fd6226a352cba716a2160437f85410dd62e446718c771b8d0f064bc89b0825f1bfc0e58f290dca311c2de83c10e4e1a943c38061019e04ba3f5c5410dfe1bac0fd800919b60fa43aa8871127d1f9e0548a6481db2e9c5a880ed17551f9670389b084fb154413e47dd9f12175c68047db80f21f4e3e48bae8f9b08242ae843b1386112469c47c98152297a3e2cb5d18ca292231ac6351daa351c30f44458a960acc1e584448ccb084458182e88c9719ac6fc84f78c9613dc33247458bae17445e946bf8ba22ea2078c5d11c3a3442076c5d701dd03ae10480f10d4a018407580ed194503c62c486e50e7203c465445ef8b021dea270c58109c1163e5d88ebb16a515ee10486d90dd61d12078c0f10e2113fe1f4879a89db17444a5436382ae05dc1b144b98bae177c4dc43b1815e2332119c58104650bde06084ff018902f67788d071ac501e617b8079017a2be217bc079017a30ba12ec0051bcd02d6053889e80f302d451c807881bf02846be40b59e8a01e451c84b880f302f423980df01ee26c412e80b500f2392c1eb8b9480f32b442a3854100f22b7c56e857b0d7d02d612e82090c722b047258ebf076a2ef42c181cb13861bac3718ce3190e1e141a483450292167c05a849905ee17bc276425d958216bc5aa40df817a037c2c782f1076238a405e80df0b1e0bc43e28e4b041209744aa83d512d6270c3728c450f563a9a12ec0bd01be163c17887c50762392c0e480a714e20f543e4855d04ba2a323e4c0bd01be163c178801507611f1631983b08f8707546418cb487632e542a0867481bf02f42c78d271c960bc41f483b51ae60ec43e1856d1c521574053890d1516072406f85830a7a2a323e1c0bd0b1e0bc41d88015814e) (q (ReplayFast.packedGroup 6 0x36c40fd83e9077e369c39b869d071e00240e48ec1009605c4744420b83f60fa40d3815715ee24fc04281c9173e13042de8ed11f35056e2c4806f0012336c105838902b62bec2ab838d1cce151457e844b088631ba1c6c3bf1115056e1df8589010a21745e58cdd0e0e056a1c4c5890012336c4938947010a253c2ed8f850a0a23e2105cb9715ee24fc2ab8ea3010a321c4428b9e827b03dc0148473082201bc25c830a821f028c50340ff95de02145af406f8012336c5ca8af9128a02141df8bc30b0a12e45aa81c910ba2eec34186eb12ba3b444d8402980de153c239841100de03dc5788009000600e466d8541070a20e46ac85470a2e0a646b6845d01fe00a2037c20b021e03dc23980090006108c24a8f6919b600e452185890a8603dc30b806f0a9a15240ff836b07120e346db811f1ae231ec5e68ce30982174429d8bd1027a201224ac5890012150c55d8b25172e336c30b818b00de24fc2a6854903fe05b41c48b9b173235d424a81cf14521adc62a83e90f7634f42d8861b1739159e55d803f169d082e23984110416141601c8d3e854b0efc2c485048417108c2c4800908e6104466d810f01ee004c3018b25106e20d44cf8ae91256072476083bf0d061b343758149124206bc152820304160bb436e8d5d0e020b4c2608cdd0ace31ea301c5890012336c5178db70c0636c2211c42308eb11cc25c841088470f6c087c0f708e600245608b2b172a043c30b85491a0607fc66d8bbd007e2514037881916a9043e07b84731582002408783e599b62512087c0f715f200240878b550b12180a087c0f708e63cd456040ff870a20e46ac85170012336c001803908ba0cfc2a3854b1b9e043c096834f102e0f9407f82b51c7900a60048003070a20e421180290fda11d242fc0090bd5056e490815b1d8121760bc8ec0878f17741e3484d88e60024420ccdb082120a61e18cdc904b02bc7d145eb877e162429d86d719c60fa42f58d70903b07240d74817821e031a1b2c77b0be61a340b8881680df00241b28617031601ba22ec4ab0a56117240dcc770f3520661b5811e902f3dec7ae44f9806213d427c8c96901f2d142ab8c28901b174c61b8b47010a2c62141c209115904f62a6866b1af204f41c8428185060a0451e480b978e154c5e94805978a154c5e74427884e103a400ca690aa6298a3ffc2c11d5d1a061688680898f131c1688dd4896712cc6a047fb9d42298a301c3bf0c051fe615d8cbe8fef2a242bf8a868fdf1fbc22c47f5814e2ee22eac5d30ba91fce0538a1a8fe32ca40538a3a8fdf029451d47ed8576310a3f5c1e109891f760f08c670e8903c60788a628fb716042c28a9a8f9b16042c28bd0831f0ba4109818e8c7b18f455747c5844a3e3222bc3bf08ad1e4e007816f02d609ec0b886288edb16245ac456387d21db22b0c5610ac60062153c1cb0d9a1bac0a28ccf054d14062ed85008f1b1574678449f893e33ea22ac34108a91e1e2ac87dc86c704fc1b1476f8aae1dba320c5550c810e662e88398859f069c167474580663a2a195c33506550c1e2ac8306884f177c3a2413d884e04f2042c13f01091db62c38b2c845f160c11747558b0a3cba1aac45306a91ce619a8e908c9700fc001463d814a291a2f1c0a7148d15d6535809d140d141676087071ef90df62c4837c88b714a4702423b82fa0de43b588fb04763e62204c17d1dc109360e482cb0f1d021607b808481e302745004085810a10245dd8079175e1ce42ae857501e21d545aa824d128a00c42828c61119e19041ba863d0d9a116c6d98eaa8a0b10242ba8085177601e45d7875516aa09344a281790e7215741b888ab178214142f183b50d8e0514052809d0382192c20847398e7215d420480f100f22ebc3aa8b55174609343afcc7512890a2604e89fe849b16240bc8ea303921b343628dab0f1e31dc14481ff058209345e047558f261b5239cc409010a2eea36ac0a5082115d62048a608997250463188ca881302bc204440b84de207440d8cd6881302a420584090aba03c436a84cb0aea29247b4803918c2226c32085d10a96299a36aca5b0aea05e426584090aba0dc452485891e5a16442f18a688b231c6c2c88d248aeb021453144098812102e0428a630f263da2204c08501e201e436a85750816297c2c48a5d001a151c62f83b306ce298c4838a6502f203a43c7841105821022205c5750daa02140788a4d0a8e102a2bac08501e201e45248a5f0b1229740068c5f14c6241c2ba8a688dab132c36a8739010a03c4525858914da31d4539890902f2155c2f985d114ea151420547398daa132c04280f1172e2d3c5c88b9d02f2155c2c48c750bae17cc49f46d5899603c4524808514ba003463a8a6302f21aae76089068aeb156c2eb84e582f217ca265c07914bd115e341853a810b3e9404284c901e103b605780ec88ab27ec22b8454890312045e042ab8aea297a132c75f055503b60508a0e816b3bf40328f5a810b150427286e501da02d472d817701623e9407280f100b601e47a480af0c66162426585f10aba0dcc132876d0e4e1a5c6228ead133a006c00c8def113a0fac38682310d560212265c17701e2003463a8ec1045502d605780b481db1c6437284e501e201e407686d5119e2d545d7853d09962ef236ac8cf02ee2ebc5aa85891746003463a8deb1289) (ReplayFast.packedGroup 6 0x3bc15388d7129a1a843584365884e162440583651295168e07b85a30b83005c5d745a381ee167e00b87c88b1f060431444458152299a03ec9471296253403e887a879719ac2a084451caa3d441348d79079620422bbc5d31811136e1da8d6287ab1dfc2588f4e85e30f5472541a589f611aa05ec0f7017a2e8c07b897b017b03dc0d286ff0fca0bc4014800f017a0d9c5ca8d8d119e1ec46ef853d006a05c45de8f5f12890ff65da8d4b172502f6178802906ce2e546c68bbb175e233c05e8945072300d43d842f185e20bee7b48f9c834b03dc0d289a305f60e442a08b568723152c5ad8b53049a22f45aa8aef001e02b42088cdb125e0e445ae812182421eba1c8cb550ba2154c1c8854716b10e4635886a30bdd0bee5aa8f6f001e33da0d2c54b0a820bec0148367177e2eec5d7821b034a2f042a387930b022ef21b3c00f015a192c20842fb801e344a090c00f0532152c2a0854706ce3ae417d8d790e720ff43fc821302410b162ef858e849b005c014424989ae349c07e851f0ca10696007866b0436377c30081a4844f16241538f87078631dc2d1863b1065064605080a713d904f64a181c91a3617ca012c0af0f91002e012800a8243373c78180c3056a3aa2005c137001503a65dd88cf11622e8a03ec45300f901fe0548a7c80eb072c2cf400b849a002c67c807f044e363c0b8807516aa2be45d18baf01d20bec0908b95027a2ef2074cb55175e162457c8d8f02e2089c0058bc10ab203a45ca813d177a15145df84271a4a1da429e8bbb06e20b12074cd8f02e218bc2a58945084e17ca03ac07f0c6601fc2f8800b044e09346c780750cd603a4090ccf9049a15140c84075873a363c0b8807f0242162403a85450492099c0a38c87014e1764548413d8b12072c2e183bd0e86384203ac0a100ea072c09e40759b1e05c40a2878f190e0b0416585d90822285401c86fb00ea03ea17dc547100909260538a8e8447347c1df8f16824333e4793807f99f2093403f8545024206466c78d4f044e088c17d866b0492170455385b90cb6103432484db0a5639541c8412182423da209cc5550ab22f22090c62f1086064203fc0af19f209343e4830b044e002c3d086130fce363c0b88227001604e403f81210cd603a62bb8a3e80ff363c0b88227001618bc402894d01d21044421807e900b19ac2a08a3e8c272bf44028aff0cd628fc2dc854107d22bdc22986128f43363c0b8800b0a961e8440287e7024304e40e58b9d028a1b3c090480595fa04e458047a1844e002c335853f147d0ece1d98d7e8b87200c63b83108493002c1138e7b1b1e353c11182fb0cd6170a03acd8f044e00e400586fb00ea092473d810d1dfa0ba40c881951ad9170e2e18aa70f7a2cfa384c1c912e11bee113800b1bb11a0663189448b8b1e846d244558a8a11522bccb5d0e122d6a27ec1cb0b8a1eda126c1370df6205c20884fd100a002c62f8d8f02e2093467786810af109365c1896f049a2f0a27ec6fb102e13f2070c0ad01c1205e37d8f68900b33e476e47ed917e358c5b647bb9822358c46f470986ea06040d04707854a2512330cb95128a0f9c3918d708c3302a4535890714be198438384c10c311c1e5248d1f120d1bee0058cd88dd702a4330ca490b0e29aa21aca67064f14fc5314191844e01fa0b7c12509b100b615d82b5032200b407184ad0869026e17182fd091501fe005816f0cc20c9c01c800b00fe01d404d816a8dbb239437d8c1c8d6f0f9c39146878bbe176c5af4683815229aa33ac0af17550a4e00582928c37115467843e7928a347c5aa43af986e2f0c2e78bbe804300841f383ae8c072eec5ca8bbd1d2a25122d8cbbb1d1a2e522d5c37106e6238a2b4c09d014e27fa04ac09514e1159e0578a008abf001c6864505879220ea272c0671eb5046e1b9811a8973114c3844495807e340a22ec52b0a4e1362178c05105e1108e0208d02873b36c46c6438f9a4e392c1f483b509c50e266808e6c870b0f5c79e883c86070c0c418431b9aca2be2181c60f07ba1e646f981e9060616aa08dc4150a75017e08d805e8417177447640bd877e02f20fdc03f1e8906de40d82a682b70b540db413d814e2a32012c025063503fe1e4813c80df155c272402981ee1f4c004c06f0a9e11cc07b841100de15041c280290012336c001803f007203fc0ad81fb0bb6082c1c48085039226ec7858bca87130d0473e420b924e02144a741fb81ee00a4037854108e610440048cdb000600fc01c815b070a03fc2a08d9f0b12155c65e8c8703f63a8c6d841fb924e3e1447c415b8cea2be207fcb5501fe2d5c2c285db0982155c6c08c7e80df01bc01480f708e60024001815b04160e240fd8cdb0072150c7c18d9f071e0e742a68e62873b17441df8589027a15242a68bcc83f7150c01480f708e62b0c2ab81fa871f155c2c4838c83f707ec09f839d15450e260ad80090006150c55d8b9719b600e449f89ab071204fc73e4389827e1dbc2a48e9e841711cc07b802900de056c00480030ace082c01f830a841700242a1813f005203dc2398ac31562155c154891903f60e342c08aa283f715342af415b8012000c2a18ac1172a2eec66d803f007225145aa89b1077e162409e8549177904f61048557039e047c56a85690d0d01be23980f7082200a40048cdb00de04f40ad820b1b6e))) (q (ReplayFast.packedGroup 6 0x1d646488d3119e0ea41de858111a211dc39b8c6918ba14fc22988d4808f03dc3e980470bc201a407b80931f4a010403a87191f2e064c121812b177a2f442ed81111bd904ae121826d02562d541c5822e8257176c088812a84db2d7c1c5853f1795064e07b8069008e1c647cb8fa50082024c65581c10b8a03dc0c9822f8a7e2eea0c9cfa50082024c65581c10b8a03dc095c0a9064d01d6648853f1a4e392c1f483b500ea15b44d3407591922e642cf838b169d011e0498fa501ee01a47cb822f0fa61c641b9812b048601d45df8bbd17862d541368653039627fc30289451a1a089c1da804680eb1f9c12183730d0602a41858a67104e352c3298f4d0f5e1c7467189070ef20c4411383b500e904ae38c8373008232ac10d8e2d038206fc2e282db02562efc5de8bc317762984136857f07f227fc5e0819318ce02f44a281050a0904ae34187e706e615fc796812b0152299c4138cfd04da194c7a68ce502e22784483826302d2042c1468cc4845f03940498639192208bc5da884710922ecc2ec82a516a508be6488639012603946938e4b07d20ed41838373068a1c6c671872706b20d5c29a8559061a11f4425884f177e2ef41178b54861b292453283450e3a1de462a81cb13861ee42ce81ff0bd228c2183cd270806135c0208c91169e2e645ca8307173a38dc186865085932ebc2ed8bb8858708a41d7424b807e092a143c58514d501a62a58068848718045af857f16b1080e5eb857f179d05fe46785db11b103a65ae8a9f129901a607b806902fe151c467809307e23e941a88bbd050e25140198a6101d202744ff810b017a03d46e940e9806632ac0e080e882ff090c049806901ee3e942a383f104521f341ba8e0101520f2c3e68a4914d6299453388230ca613040e583a30bfe16f439b82c30592080c6438785028a0d7c2cd817f07710f2e2aa835c86eb1f341f8803f043606fc16080a914d6299453384c107461cfc79042438a8e024c03483f1073603dc7d28243119e2ef42d1828716aa251453081190ad1090e07b809300d20e6c7d283511922090c1e5842706ea146c2c487870a822f2228dcb5916ba16043c343758c8215e2121c39b01260d4446a88d3117a31f41e588d680d3151c034420d8392250a0fec0a9175d01a607b806903431f9c5de4069834203dc0498375041a2ebc0348b5507161d72034cfa50082024c1a88cab043638b403481c103fa330c2da83e901d31504074420d86ea068407b8fa5041a03dc04980a904861504531424387162922106c093007e32ac716865f0382083452f847d0c4a15045d84193851e064c174420d8382086c049806910ce07f46618243041a16d40b483e90a3622c42a08bc71796298c4a3865308fa020c3ea437581ee3e5a0d0c0f71f4a024c64886190c5206845df8bbd175e160c7258ea5076a0f5c5e0894516821a8436041a183420dd4183854117890dd62a08bb11d4a2f22183c5830ab2175c29d80a90e5a0c1c1f48d2714bd06861ba818101520e2c5d98bcd1d4a068454c462996aa2d645a98d271c963a941f483b507ae2d74497830701060754392869d0095186646a88cf119a234c45e8d271d4a160c1f488d716821cb41834613992a2a321afc58300e909b6136835e8c0b1ab4640891c8c03161c2c18bd08bdf0fc41b98c6a8bb32ed45d78f7f1725168e5d78bbf01260d442c58c7d07962f021c5c1811b660e2c67386c68b3f14fc5cb439f86e61cbc391839f1cd915862c3864c8917177c2e988ea890f177c3ac43b391de0dcc5fc409381260e72157c5870d620f0c32986a10f1201d2153ce4d1df61dfa049c093054e0482143c79b050e1ac2153c093090d092e10d8ddf1cae32ac15781be844f00dc78f411d8e8a03d60fa8e45091502f619e8509198901a601b83d7107a340c68680bd1bf601a407a8f1a817b00dc1eb883d1a0634346fd80690a223672049c0f70fca03dc00780930766092c049c017023a03dc00780bd0126089c3838bae812703dc04982a70a820252153c0a90a82296a049c0f7001e024c1d980930497003c0568840812704742cf8587034e03dc00780bd01260d0400b8029044e2eec5d7866106f2233a113c1a7001e1862049c00f002e00a40498bbb175e25145ca88cf0302089c15340938152241c2c385db06ce02a4014808314c6072400781811b4a17cc36386c90d2e31542b081ad03fe3d7458e80930496090c3e7411d823a0e4607b87e486cf00a4700412b815229a208ec59f002e0d9c6b98391005203dc4678baf001e02f44a280831e6a04ac6ef84df08220eac04987c7023a29821b3c0f706ce0c2a2cfc0f7017a163e3418bc286cb02bc63843038a8a0c0a05ec0bd07390a96671822e824325ec5d140bd817a03dc5d180bd112903be2a583ca817b03bc2a280f7024202f41528bbd172a18142e042a581ee048405e83650b3d04862a580ef81ee1f942d180bd001e03dc09080ef012a0a944a283b394c2336c36a40ef8eba0e6c01488cf001e03bc2a38bbd071607fc40240ef9782109c07782a78a8e2ef2090c5a301ee02f41b282a70b460e6c0148120854f168c07b80bd054e0d9605684110152003c66d800f14b60a9448342a78b4603dc05e85470a82109c1cd80290b12003c056841119b60d941d9827b054e234c5e7858f17890a9e1cd8029001e) (q (ReplayFast.packedGroup 6 0xe546094075802e01d204fca4f16fa35845aa40758a820e743a5802900ea35cc149811d013e3d5c65e84a7190e152c0fb8db91716051a0fbc879125e175449d411d80ea047204fc557013d04762a58c751ae600a408e8f6880eb00a43a58541073a16740fb8e5300ea0d8c0bd81450f1e1b3436482cd18ee31543bc8baf128a1d5424741f78b3a15041ce81f70aae145c2ab854b005211f41c580af17622f1c4a388d1055e26ca0fbc59d0a820e740fb85930b3f176c2ef8bd08b2700a42c941f78b3a07dc0ab85410052067c1ce81cb0b260b0c2ef817f08d22c2422187fc8b271d2c2c9459d8e9615041ce859f02f616742d3c5571f5916762a58e5300520b0c62681cb0b3a345c0068cd90821167e2a0859f0aae152c23e8029023a288a2cfc54b0e9615041ce82c30b3e11f42d18f85130d168e5e289d3072a30f22cfc74b197a321c01481cb0876202463a8889111a0f1c44144a791862e1425389368b2711f42c9859f1c9e17cc47f459f9b963e143844593997a321c0e5843b1012164a2cec363033a19fc4e785cf13a1166e2e885db188115e64c38f850a2d15d644a86428ad3090c05382688ac705ec2afc0af0fcd156626088328a3702bc28cc0ad1589145e0578bc48a0b003466c44dd859a3aba24ac0a90619116e2ae864287272ebc22d87b5072512262ae889488fb003466c8f6888b72d545df8baf15820b441d58f2088ab34146f344358a9e0e72214c0af11d9108e2ab855d1821107e2ab855d0c55103e2ab8828880f156c2ae8b6e87fb07641fcc2db05d10f9e2ab855b17910f96057868286a716141a943cb8ba212e21e3c587078d0ee62ef880c832306442ba42938d0e3b4a01cc03905250ebe403804680130e6c004400b8016011a1cfc4f509ba33dc26c4135826a34521c5c0a9152d0dd626085870bb61dec3bb84070d1a1ed42b143538bb60d4a1afc45318dd0d6e292845a847334cc11c8c56823b042c05e854702390d5e2fc8ca8868f37fc656891c864f0b542d4431187e231fa052c0a505190c363ed87f6860f023c7ad426984d2161c2c18a9a84d329642bf8a5284bf0fc41ae424b8a2a04b2111cc4b1b5906de5908af50afe2bca023c0470739064e2ef85dd12dd057e2ac855517ed03be07785870b062fea077cb670afe2da2074c0e9127215fc49e40e98b0e160c4b940938bbe174c4b64047808e1f942dd804781ee024c0778047000e3e9412580e9172a2d542118baf036e0fc411183e481d3011c0038fa50496057c07b809301de02a42118a2f01d215541b8825f0e4a1c9c6348591068e15141fe85890325097e1b885550152254452f42578e461cbc1b88e1506b5084e5348d3514c506562ef85d317d906061e48d9882bf03bc02380070126057c0ca81810426095c5ca8bbd16aa2ebc1f885c284af057c0c08093008e03bc0ca82130a6e14e4054844b08922c4452f42138a72001c1098b95177a2d542af89450792095c1f387230f160d2448e85e5160d095e35b8602842728bc2e880a90892110c6798371086906560af80ef008e001c0498181032a084c5ca8bbd16aa2ebc0e583f109421e444014213832a28bc0548a65000e02a4524831118ee138452f4195800e084c5ca8bbd054a2d542af8945079216c40ca8ca103fe047c369836b1d11084e2118f68830303bc0af8047000e024c12b8b95177a084c5d783a903022eea12bc047000e02b41344181832a377a0afc15f0bbe0604053825704be184c527426984961042109c0431a05057e04980ef008e057c0c080af000e3c9c1f880a714e210a45278d5b15190606023800704963d120afc04708463d12077c0f701de26c407b80ef1c0d04f63e8894481df151c09e809302be0d442a582c301de109a0afc13d008e024c1a8854b0abe150400382c3084e20140c0866b042614ac298809704d2107c0af42eb8ba23cca09ec54702790b3e2aa89a6836f2d542c48bae827b3e9407b804701260b3c2a08007092a336c09e855517622d5c5e2894707e206da09ec2b3027a0fc41ae8c49177a0f0c4a2413d98a2315409e8b52859f011c2118fa485670acc2c0876c856735445d942a5977a160c5aa428d9572160c2c38ae6850f177460d420b8b06161c620418185663d44244851705d501d628c82cf16fd01a62ef820a808f03dc3f28093008e03dc03485550272024c07b80a900d2011c2aa80e880d3024c03a83f100d203dc0c08f9703ba011c1c4826d8a8a0b0a0eec585050e06860548bc2830301a4023809300ea0fc407b8fa51f2e32440c083731cda33c439287290e4e113c22a8c690e7615146b881930b121c441c485910976103c4a28e370cb60a9a0c9cb5508a62d6a034c06900fb03dc38c407580ea1514023407581ee01a47cb87190fa6024c7d280f7008e01f403a81818aaa04ae09581398a7a2eea095c0a901d314f4531407580ea0b0c020839f02361b3c07486eb1786161c5aa4111929e161c49740e983ba079c655821b051e07046c9816880fb01d4161804106e614f409c839f02361a6c074811103021714778801903820204095807d128904ae3078f5b07d2186a088cbcb0b0e2d5a074c041043606fc77182db0a3901d61b98c9109ae349c7258ebf07d20ed41a2871b0e3a1c9c34f8e6d0ab2169c074404780d2024c07b804700ea06842c085ef0e31) (ReplayFast.packedGroup 6 0x67c22a8185033e10a407b8e5f1206397c2a1854902ae09ec0f08cb3190a344c1088e73002109ee7ac8519079237143d1856d08f60fa40568f811591067e214818501ee067c01d85490a9a150c13d81e11e3109ee13d82ef174e15445d442ef85de132428d42ef8b02128c5e383cb128d09ee5d08bb11766250c1e4856d0f460fa423d8eb3176d067e214818501ee15242a187c9033e0c2c4d6419f8a86152413d81e10d72067c5d38dd11579067e01a81e1037607fc35c8c8507e212845e28c670cca39cc0cf427b881209ec5d3858d178909ee2c082ef04f626b2177c25f071a25020c2c1850aae150c6d0423996ee2de425c8932830b061421480f707b615241cd80ad0472003463a8f6719b211641c68918847302b41cd86391a4a1dec622868d0a9a150c23e83310412372c3ef8ca9191a08d414f830f05de0b4c380823910b2215c6ae4239802e1dec3468dff005222a4466823910f511f6243801708f9121e5e28f8f136911f623e89b70aa226ba23ecf8f1b410e6e00b82b286630934441418581ee06142ab855d0a862e920c2c549030909f60918efc830b06141cd842901ee0acc29d8ce3066209f45d34331873603dc15984290a86383c5e28e1314c90c2e4da827b894626ca0c2c549030a10a407b854306160cc43a9827b0b0617245e28ba711a629945f08bce84f700f465e827b18d22e9446584db1b290cc65d082b31762384c52f427b8a7602a43ba889a830b10a407b854d0a860c2c23e8cbd18d206144d989ad1a9a26da0c2c7770efa3494393877b0d1a327c09f82091b961f7c6548c8d03820bbc11a827b061e05c414f815504c617ec0c28331175236fc5d543318152084a0c2cba510aa214c5e38bc906620e6425a818488fb160c3f344718a862e5a214c0f7004a28ba20fc025093110261df8f82874b39cc174419f87e20ea41d2819e864b0c9468843df86e2157433583df04f632e430f84710c4e214471043df8aba37bc36d86d108e21d943a843c798022ffc1e589568757155c1e5439789ee193a1c0c0c70182322423584b71caa188a1a7c34f16e50d8e0128e5a86bb2d8c4d284e116fd0d3e5b18b7f0cfa2302164c2c90d7e2e8a164c5df0aed0b165db8bb514be2ec420488cc855f02bc5b58583180d0a665e685d117790a4e042839c850f00c41ef8ec8804b009404284348417121c1054269976a17445d7424f9ce22eea105ce63136102e605c88ce83ef0b14061cb550ba22d6a052c0110005027e10885b880eb027c2c08585182501be0528268804b01d42a582c300de009402185410416151c1ce80f717862ef40fb8bba804714447328dcf072e0d3c01180c2841701bc1ce80250086151c00b80af015222541f28a650aba15fc3bd85410415090e6da857f015e253a105c0af0ff507de2ab857f0cb9067e05688b282870b242ef828680ff340409d402580fe3d5403f802481d300fc79b407f8a9601fc2ae854100de0e7407481430b0a0b0c3bd8fad1d4200fc7cf414b85b63d3c06c82e88287394c074c07f0a8201bc1ce82c307ca16146d08143007603a20a1c55d0b0a1972074c55d0ef602bc056835d1d420fc401f898c80ff152c03f80e90052190a074c541073a01fc03782c301d230146048c0b11ba2e8c2ab85850ba903a61b18157033e326c72980f70b0a2eec46789b10aae1dec7508001006a00fc14c894509be0eac34480830f9501fe03f8029112901fe1618541073a01bc03f80e91c12155c0a1407f80fe0f920a1cf690b0a1dec01f8c9f0d9e39e470440e98852236203fc58500fe1dec074811d815a00fc20840e98d9e327c6b7409f97fe15fc601406f8a8e01ba03fc5571b4101be0378075827e10d2037c06f00ea15041e3806f0a8215a4149839d0ef6327c1ed809e80df01d403785570aba01fc2a08c0c80ff01bc2ae855700ea0e742a08143084501be0a5806f0b3e2c345de406f8a9601bc1ce8541029607dc03f807501d101be1ce8541029607dc03f80750a9615a408e851700de02a42e58910823b168c08e8179130e3b1c7c286d10416161c1218c871c4623c20a5c54100fe0e74157841f070210ec0a587531395052e3db86cf0876160c0e585cd029613f412787531361107e1ce807f0a820abc1c0854b083d0abe1578363070219fa157c2af0703152c16142af83961edc36788090a960aba074c7530b3615e42c389a9187a304c104866d0f5603a436c883d0e5a0e04134441f887602a43a9898113163b5c4c442af8152226c4528ed7114d01fe03a854100fe0abc1e3c5570aba2db2157c54100fe1d2c149877b193e0e7404f83db00ff150403a839d00fe155c2ae8423181a050e5d28ed70a96303a03fc54b073a1d2c2a0807f02860b0c0fb874b0a2e01bc7c282af078e1f9a157c9d918c625ca0a1c1430a96072c1618cbd0876321c157806f0b9a052c27e824f0d0226c2157cc2d17763b5c61541438a960b0c357843b09fa050c0028cd91445050e4eb82cd136501fe2a08075083e150403a839d00fe152c0a141f798522ef41e38c3282870b0c0a18c2911d2301c3208c1682870b0c1b1867e80ff152c2a0874b00ea0e741618cbd190e050c03f81f70dba2ecc1338c2282871d2c65e8c87039620240a184fd01520b3444d414391b223cc0a188ee83ef166c05488a30c822a5208ecba7138e)))) (q (q (ReplayFast.packedGroup 6 0x1ddc29d877d19c615242a1817d08a6352c1a481810412372c64681c102e2055413183990e0a15ac2cb8bc4830326cc3ce888282fb2f344a589b70ede2f1a082c33b067209d40f781a281ff231c2bf88c481c3150c5dd405d8a9a150c02e85a7020a030c07f85430a921d2c02e8f55004a1dec29d817d0d1a338c07080f707262ef2070cbf1178630cc6168ae30ed60b2c4768ca918c6274202ec0c30a921d2c2a180ff0302017407085570716065407b8bc6832b13041af851681c31524061802502fa03842608d330a3501760c08105018615243a5854301fe04fc012805d0aae157458f89c117f22e5c5ed84c1059a31d41ab899a80bb04140c080c30a921d2c07f8045027e00943bb877b18a21ed4346873b02fa130c02e81af0e221a2c0d884130402075c31f80e082fb05f413a8153032906062a181810aae03dc5d84181830203dc5da4181818615243a587770efa03fc152802508a602b422c817d04c617dc057836082fb1dfc7a784b108d613cc27d811703de2182082c0c30a921d2c2a180ff004a05f45b98b6316fe2df42ab887d0a761cec67181050ed600a4460417d818615242a1872b03ee06042ab817d171106062a485430e56030c3a5853b19c606045c7817d898205f20c0c453030213045c68b89077a1dac6a488c7109a2dc20fbc02501ee2d3a0cac11710c212ec690418186be3a5a0bec0af16b20d7c5ad4117821600cc74d87a48207009420f8b9481ff030c01285490e96040c08b817d08123e0c2a18549018604fc0ab818101fe06542ab855d101e30ac5858653098e0d1c56e82090a0a272a0cacc510a761a2c62a877919c61d546b88c2906e20de4603885f11d103fe6198c2d0aae03fc25189d1181600342f541818302130466e855918f60f342ab855d0e820dac61d8c0f0d1a19540e7895d13a90606061838d0aae108c61f8c3d08a602b40e78c5d15ca1c742828c5512ba275a0bec543018605f44b0896512ce258c22985570f3a21fc0568459108623f41ca87c882fb150c2a480c302fa305460d8c19182e155c0e7818082fb150c2a480c3027e05f42ab8eb1161e0b1c22983c90e4224720bec0c30a92150c0be813f18a214ec62a8ce3032a2c4c26e8bb4832b152409f83cb1a962c3c1b88379078e00a4472417d984e30841d58c24822f009406181030a921d2c2a1813f022e05f45f88b0512aa2fa45f585571e2105f67c185430a92030c09f802502fa06542ab8bf513820f0c329855910e611ba0cac549027e33741e180af1d3d05f65fd8bf9039e0f0c2ab887d0dae315428341178a86030c09f802512a62f9c52b8be30aae16fc1668b92820715243a585430206045c49a8b7316fe2df41df8557094614ec5b58ce308ae358c6f841178a921d2c2a1811708123e0c2a1854902fa130466e83cd0aae2e1a0becb8f171a0eac5c441178472155c5ba410396ce2d945b08b631262103c5b440c38186045c081854d1cbe0bac7cf41178186150c2a68549022e040a08fceeb1989045e0fb82c902fa109c012819501ee093c05c83710ea6082c1048299023e0b141fd811707d216520bec17d0593005c164417d884e00940ca817d0bbe174c1a18c2a82fb109c01281950686093a061c0c3066203dc2a1854d0a92040c29b8539004a0654164824f04d200a464d80b9041605f41bc80c9058a00d40f08119037607fc47d86d9188a338c2c8876b017d03261bc8d531a0e35c2061c30b066203dc2a1854d0a92040c06480c30592093c134802918ea02e410582091f1e121436c844319c61dac5de40c986160cc407b85430a9a040c29c82c9049e09a41628029081202e46b1817d06f212cc38d8c7b08961a5c00d80c914c10cc607b854d0206055c198830b072e0e6c01a81e103763214154835d06a20d3a1cdc3710a6e14e42138269058a31ec204856d0cd20fa42258eb313610e5e2a1854d049d0d767398210869f0884008434382fa0f7a198c0f70a9a1524081830b069e0cc41ae8371179a0ef41a1435d8a86153412781028687030c1a18bbe869f153408184270662040c2e8830b01ee15241a78bbd020615342a1824f0752082c1ef8c6302fa02e21a7c1030ba203dc2a48bbd06160cc420481030a9a150c07b85d1049e14e40fb8c5b0e3a315439d83a1097625143ff8df88663040c2a6826886171534081802503290bbe3018ba284d309a42ef85d318310b162768944832b06543a48b94854b009407b8b9283a30efc2b684e311a1067e0be81d11f1d04165bf8b7d16e62dac1a78e9506ba318c49a4103820603dc082819f1cbe3e720cfc0f70206150c5dd85570a9204140128b95054a14ec67180171746180c3b8849b07d20fec2408a60830b005c5d14105804a040c07b8b95175e15242a18bbd17760ef42c0855710fa14ec39d8ce31ac6233c0148ba309c2180c63189b0820703dc08185570aba04142a18017174904160818557030a03dc01285490a9a150c2388bc507ce2ec45e3835f015a19ac25d879f1585040e0c281031cbe3da2081c19f030a03dc0128c9b05de040c08c8f688207326c2a1854d0a9200a413d82e10d7200fc09781c103be0e5c16289bd0812040c07d84bb020a34cc7c18bc511a60de441d42ef8a861524014813f172623245cb8e9f02fa160464681ff0e6a3e5213dc51b1e6e1544799419f830a) (q (ReplayFast.packedGroup 6 0x8246e583f10622254423b8ca90fbe3b1c49081c703860184273850b06de0db4187829f102a204c38a41078166012a075c087010a0b0a073c3f101d5021e00a831a810300541ce405f821615746288c550a761aa41048dcb1952070416080531dfa020402f404d82ee0dcc22087e88097157465e8c8718a2315429d8c770d4207242f98869077e012c0268eff103a20240a4817307d6021c07384e905ea1a3c083411584120fc479440b383920efc02680b3029104361048dcb02823232081c719004a111a002c4df09f2001426c40f38aba34946958727188a05c4669871703fe0dac48540e18b0a3c8a03bc53d177900160198089000a103403b40df84ba1d8a068c3f50ead00265d18009119d00c60188e74818f161c2c18a18818b318c4c240c38b3e2ef205cc48b017103064a785db1289005600a84470182005406f40c1814602bc00a87a6813f29dc2c38a4a804f10bc2db40158a8600542ab813f004e03dc74e40278a8600542ab8fad004e150c00a8557018615242a680af178e2f145e5801708a6382c5d84027802a15742ab813f004e2c2a03acb9f17321ecc5cd4015804a005403a8094812f2e7c2bf8b9880eb10a400ac09f002a3e7a02ecbc30afe2ef200ac01500ba341400a805d08ea00fc061802502ae025c2a68103052e047c138819901b2043415f405d802a00fc012805d03c215343ee810b10c2038406380c10962069202ec0c3002a152402e809f00ea326c0688017018903462a1877b0d3603dc467894513621e545dd40c59eaa16040bd4075818600542a4803f004a15342a1814f02a203840688335022a01d41108de102ca06ec07983e91b0e33c428e844f032a031208ac0c30a9201742a1809f004a04520a8c015029e150c21f414f802a00fc78341158a76338c07b82ee813f00540138c9b013e11d43ee8f68813f1524061809f092a045208fc03f030904562a4854d015e02a45328a670796241a086c2bd164e0bda04fc017004f030c013854d0451009e013809f0ab6157433a40e3823e131204fcf69002a038c01d809f03c23d6c0dd806719b1038e7b48015007e025c04f81e11eb621840dd8993047e0e94189409f912a150c2a48027018602bc04f8243040611ec0548d9f0f46299204fcd2501521c9c1094097807e077c76f402b8f9a2ecc2bf8bb8804f009c2ae85570a8629ea013c015013e341404f8015018600940ab854d0a86038c0138103000200d401581b502aa059c71d8381018a131408a8c89167500ae08681970a8615340a88333098a036c71d84b7063a0ca40dc861d029e3d4404b802a82a3065c174829103be0e0418081b88207038c013810d0a86153400181030345043619c80d90fd639ca081c1cd032e17b4174838103be0c040de40278a861534138827502a2054c48b8035020606e40138b231c75040e278810305c9038e2a6803f0006067c0cb81b1021a066406c80e305ee14c4256802f1e9e14ba086c5430a9a04340e6c32d064904362a1854d0bda0ba408683808363065c01f80030a9a34640dd81bf014a052c0a780d901c60bdc29884ad0a5e00ba0cfc03f04e209d40c2c211014906065d3857f1759040e1918d10813f00540618157013e00ec2a681030a8606140d1821d033e083c0c08dba8347000c2a18d19037606fc0f082e5063a38ec2624185802a027c1108015013e040c01280c30076150c2a4854d037606fc0f0843f034603ce2da8bf3086e14b4298807b08d603cc06340d181a206120d1c3e9092a2254792849b071222820c2c03b1b760292081c015013e00ec070c27104ea36ec0a981ba814b06fc1fe81ba813f0054061815701c215242a68543014a06c40c28103066e027c0d141b1866a067e19c82e51b1613140cac4b7056238920c2c33b0303077c0d140a5807e02920bec0c519120bda0b2c5ab06e216141d940e1802a09dc138827501c215240a98f63007e09ea081c21105ca0ba40ec81b8813f0844338809f039a16ca070cf09002b0054061805d8a9a0b0a00ac17d020605f402e80e10aba06142ae8014824f005c5b540e180ba005c02e80e10ea605f40938b5501862f0c2c38ba300ba00944d882090a9a2efc3618dcb191a315c63485490a8607040b882c105a2180c5dd81551582126c13a81171dfa0fa42698e34824f038402e8753030205f406180a7130a0e5454940e182fa0174061816516aa2f0c5d188cf01c226c401e8587023503860618bc30b0e082409380e082cb05f40c081650be201740618c710b0e00f4053811b113d05960c0817d018605946058395138905960c0817d00ba030c0b2888713a2161c29d80ab0eea01044c8416582fa030c05880a7032a067c0b280d30b0e14f46164195872a23b20b2c20902c90606319817d82fa15741bf805c82fb153421483db0186060402e817d0ea60f6c06180af088a152470387770efa08246e58c8d038205c40aa8263015229ac7378a6482fb0f6c061817d0303161c1f2417d87b6017405780c3004a1dec29d8c9f0e5a338c2a1819502fa011468681811ece06c4468889b1d6a132a0c0c4530ef6327c3bb877d02ae00440c082091b9632342a481c102e211f40aa88d91dd2234a0cac19514ce23544db8f6717520dcc72c417d8a76338c0be8f67088a352c4bd83731c0106c66a18d4a832b23547c78bc682fb) (ReplayFast.packedGroup 6 0x150c111413d8086078a081c043020632ac10d8543027a360c6708d570ce504ae06f854701ee1c6400a806f00860e74090870301ee04aa090c0f7002e048206fc10d01be05441f28a9282a3037c08680a70b1d037e2bf85628097043406f81dd0096037c3e9414f8a6a0d643a1857081bf012c7a4800b021a161402f85e2809701bc086814f01be3784110840505ce012a0a7cde700dd04be2c288ba821b04bc08641418c6e046c780413d80863bd42dc410d821a04f4006806e827b005403c410d825e043400a854901ce00543f8412f821a01bc31b812f027a046c6c4413d825e01bc0868339031232ac10d8c9102d207841568139856213144ed412f80de0434000812f0312377a097c06f021a150c0008637023604bc0dc8dfd03be35b4174412f843601ba08dc2d71ec10436149806f0206041e07b8af0820704dc02340e78b023b6a037c06f010e039a07fc37102f214d474284150d9e327c3c08c8b028a1eac0b1856f0ae20a7415182f3045a0c5420b848c81cf039c6b980e707b503ce0bc867b0dda10b2073c58706ca161c5358587034102ce2c18587014630ca037c0b301e6039c08180ff000e33dc03740ff8206039c07f85870431040e0738103020e23042c188e8820f040c07380a91132160c451410381e602cc081804701ce001c6868cf7075e03ac4ed410381e633e405940f381ce03c607b82b281d7001c30b82250a9a062c0b6818f04ea378c17f812f0529039e05980e18a92002a061c3b111c102ce51a85890fe228d42c18587016631645a58b4501862aac1788b3681872aac00b8d271c962cf41f483b50ada14f45a140b3815a1142044c0151249017e02f8087810a0202030cd2d1cfd017e2c280a700be0054519405f810a0d92026ca17004a2fc2025c405103d00362d7800c80632d142bf8b4a801b1fcc5544009931e171c2da4005800a021c0048557009605dc018800d0152298c4c085030a7a2992006c0a9002e00346d08a5f070631d43558a5a8063021c0258177000a00242ab8bbb006226c428180768063005c5d7800d070600c45ca404b800a00de00b80291f2d00260028017010e00dc3bd86cf0012001402580a906ce1fa408689808097021c08180370ef61b3c0048085000a012c0bb88090be632340d48c7512860dd44a7404b805223644668cdd077e31d443d40378012176c043808507c9002600285c1010e040c01b8cbd0eca1dec64f853b19c61a64042800517860d44004837d02ee2ef42f9823b027100de00285c1000a021c0818037136202141618351001205dc0ce8545177900de00b800d06a22ebc004817700633b043af4005800a22540028ba28043101410a85b4800b040c043808501d6178400280210062012c01b8447009a02a44c0805f1ed101362ae8c5118aa2f0c4d8828300be2b02025c55d02cd00c62ae8cbd190e14ec0188c63088e01347cb40318bc2008401e855d18c200c40e4811b10f500c62ae8cbd190e0542010c02100960eb42ae853b0096276c65e8c8700620134022816501ce1042025c0310066012c02f87e48097157415583c11f0a10ec12f807701e100c62ae80310162012c6e580610419012e4d7804b11f100c62ae8cbd190e14ec35082ab027a018408340218aba32f4643853b004200c44ed804d18c61ccc45440318062070405980891eb6111a059c55d197a321c29d8c77010a111c430804d076a233c46680e111b100c62ae8cbd190e314462a8809028a06b40ac80f31f2d008602d803113b602c401081c91b45008601084108063157401881c91e5500c60728cbd190e31446588c550a761a840a28149035a1ea40ba8173040e0bb401880b104de37a437a86f70df21c04387831905a619dc427870b109100c6155813d0166102a010c55d18a2315404287a91a2e248c0258bb8800b03ac0818087010a008400280c302f600c40428f0b029d04566d08e86818702140c28085022a07040e580c30c1e0f7429f83e910c235a41518a01062e05fa08ac0851b2a0ed46318da902fd00160758087010a040c08a800503090456042814302f60fc408a81cb0546030c29e8140822b02140a1817b07e2082478581150b7a030c225853d1d0d001604380850206008407581a7000a00c60e58545018500160198085088e042c0ca817f000a00c43d282ff022d06560bb8373101236a436383b50d2e343c02a4115877a14fc08a8611136500860758087010a040c060802102f619b40a7417b9cd239aa010c08502f60d04010818588e61662010c03d010a03040e4802118c2087c0bf4021807a07fc2028d950a8a16d4217802082f702140a180c1077e0724308814f8a7e050674385db179503ae08180870aba0504075853b197a321c0a78037088e01340bd87e500be0bea0bdc7531f2d053e2ae814f02cf3cac0e48dcb0fc9053e2ae8cbd190e14ec671803d18c2053c0e4815190123e5a0a7c94b128a3dfc43d41418fa6111c081808701d60504022855d197a321c29d8085009a053c0a88c6302ca097c0738ac082cb2b6c26841518aba021465e8c870a7601340a780330216017c0a889b113760d4c4db41518aba32f46438c5118aa03cc01881c1028a0564786414f919e23641a988d482831f4c058855d010a0184025894f12960d4c4a240618aba34946228c5118aa14ec63b86a90e5a))) (q (q (ReplayFast.packedGroup 6 0xa4415882ad1e9d003622980ee800b003400240ff801a0f2a07dc00d0bdd03ce006881c81e300341c640ef801a2112076c00d0ec1039e006826481c3003443440df801a31b2069c00d18a50346006868a818f00343bd40c3801a32f205fc00d18a102ce0068c8c813f00346984097801a0e82041c00d074501fe00681ae80f300340d6405f801a0e2202ec101049603ea02dcddd17b1015e006855d00fd0136006855d191d012e00782bb0ff2330479c4041801a14ea01ec00d1a4900ae085877f1e9e12c42358525099a1942006c00d005500c62a7800a805700ac01e8031146d00f60158824801b03840064031814e00ac0548b2a805700f4015808100be02141f28078805700f4018802b010202143fa403d8062029c2c2802b03f900c601580310b0a3dac5414031810202140158a8900be29aa015c04b010214d401580431ef204843ba8031007a225c52d403d8a8e0032018c05d014e00c401280a913fd00c6025808102ee00ac02180a70a6a3de409087750d32005c00680131bce0c0c4d5893f0106006429e8d428057005c040808500ba003402b805b0b0e027c671802b141a27247a58d95004a257c1da8bdf0392013401881ff1dc900ae02d809f0b0e0204042804b0a6a064404b8775008200f4015409f809602040bb8535018d025e040808500b6161c0c88025013e029c5cf405b80ae005c02e800d00b625dc4fb803d080a025c50489f480b7016c05980a9024d02ce02d8057016602a44d240b3804a016c7d4809780b6012c04081770a6a00f43ba86d902c609fc20e800d0b1614f407f8b5680b7005c20e80570102021402e800d0b162a044bf89df007a009404f80ff0a7a294202bc017010202140ab804b0026016c00880571502025c20e8d0d00960204042805d13be009404f8373104205dc29a890501063c541358019062a081434b86950d8e1c6c39288090fd204c41a28e6d133a074c14e849309d60f141fa8714812f055c0258013002e016c0088081010a161c2548d0d1225015e0ab804b0026005c02d80110102021402b80a7041200c468681c90221015e02e8057015227e202bc1570096004c00b805b0022343401280170102021404b80a900ad025e04b8fa90096020c04081770a6a0dcc4158019019e1a54392899c812f02a449a4079810202145e1406f9c6206fa02ec09d01460284530402b8b0e012c0bb853506e62654104802b0c6a19ba02bcb6b0b0e302a026c04b00261fb42c387ba8063012c29a87c0805708240b0400d805601bc01885af00ba0134037800d001600c4015814103120ce431b80430096004c0f08d8b1ba60554138864500ad0176037800d001600c4015814103120ce4021821b195605a40a98138809b01bc09b800d80620134015800d00dd00c6026802b00de040c01880a90279013600a802b00f2013400b805d181615fc603405d809a00ac00b801500f202bc0c0404d809614d4015806f008602047bc8775002a00ac03c809700ba0284026857f17d600945094097802a00ac03c80a3015e025c0128a070afe280a037c02b009614d41e7806f016602fc00a8079018605dc07780d3015a0a340208775018f1b3436c88090356058205fc0bf079e160c5a283cf0b0602fc29a806f0096161c5a6802b01662ce41c78aac816702fc1e785831db60f3c015801500f2009405980c6818700ac00a8079036d02fe0158cf9008e153c0158569079e160c061804b00de14d45f5838f017d030e1e785830abd01be01583cf0b06005c5d3802b002e0aba030c225031a35b2015c0f1005601bc06180610c6e324410d8f4701a211640df81bb19d60b7408d8f8d02d2054c15884c513c9018603087f1018701bc01580c3027e04dc7a380d10f62150c07b85810096004c29a8949136a2e9c1f881d11d3d034610d86370002150c73d8d6d02360ba40ef81b8818716040308b2f0b0201846de406f80c2002c073800b0fe20186043802a8097037c025806100be1614086858e80c304340ac804b0b0a2ccc025810d02b216142f1404b8096056409587f0809714f4076801500960e7406181650b1604ac03780d1037607fc0148849108e26bc5d08bb10f561b64368872d190e1d9407981790a6a218c1b8814505460184710849309d615c41fa83ed05f21e5c11b40d18256005403781e9038214f4076804b073a030c0b280291092211c4d78ba11762250c06880f39726009415540d19d421e0c73f872d0d8a05e429a837110c6184471082570ae60d6424984eb078a182406780d081db14f409580a7150a04ac0b280c3015e029c037812f14de0054014839d02f239fc750872d0f0603b40e08dab03fe2ff41b8814e81db00541ce816500de04ac0bc80c3015e029c0978a6f015610440f38029037607fc10887ab0da2321c0a3825101da03640798bfc825f02840128232818704ac061812f021a161402f88d882cb04ac03781650b0a059c01f83ac82cf07ec037416582ca04ac086806f007e10440558bb882cb0594037803f0822043402f83a682cb01bc01f8159021a18f403781590256161401f87ee825f0564095810d025e22da0acc00b0a92037a0a8c00b0436150c77a8df480570c34053802a827b291c2bf8a408257054405480af027a04ac51b4151827a04ac228413d80de0434081c00b0c6e04f408185290806) (ReplayFast.packedGroup 6 0x9c045806700ca0ba477e802f864616e2015c82500d5009e085874f002200cc1388d9b02460cac03d40118026042c019854f004e00ac3a7805503e207bc08b84f500a20f8c00884d30a9a375c09780db029a00bc726405189ea14a41e884d8802300cc085802b00aa153c3a781f10026009c0f7811709ea0f8c00b8d0d002204dc19a8cc504ee04f2015c02b00a2009c0098053003e13d42188ccc80a7014421880270026042c0198d0301320cdc19d81368057042c0288013004e1534019854f005609d408b84bd0a9204dc19b832b0a86016a028c10500a20264294853100a501460378860804f042c019802700e20152013c0330216009c29284f50ca1009e02c81eb03e2014466d810b0a9a00cc2a7812f04e2366c3de832b0f4a3bf477c86ef137a009c1f1407180b20144037ccdb003a054c7a7405980a200cc0858f5b10c205040018e73011e39343de804d1df23332028c54f021600cc02880590a5614c44c1865109ae15241f1405980a2014e2a7810b0066256c32884f3167501462a7810b0a4a149c023cb3b12b5004e023854f008e014c23480511dfa0b841618033021603f425d82c1089e151c012801300160e743f8882f00b20ed404b87370e7a1d9c3da806b04ce02bc2fb8b450ca62d2a035cb2f1e422cca02cc0330216014407e8013008e014c2328efd05c21364289851100d60162028c0510026336c08c810315b2147c4de806b00a6011c036c34d10c101ae028801319b604640a7810280a7011c66d8e4d0efe0adc029812b0a96153c0f282a680a739343bf82b70026042c0198efd01fa0b8416a82db08ba0ba40ed800312b501460238013021600cc631807100a603f4028845d08ca256a029c013008e336c038810305aa152c0858287024a01946e78caf054d014602880710026042c019806d01f901460098cdb00e2040c0d984e4808f004c0858033008e39347a7805102321cd464287bf05c236ec3d28efd04e6133c035846b00aa14c41f14051808e3d3c7268013021600cc058805300ea0b5416d806f0a5613ec279846710c2041407e8aed05d20ae4028406f8026011c726805300ea0b6c16a8f4f021600cc0378f5b10c2050431683e305d21e64139806b08d6117407e406f8026011c726805300ea0b6c16a8f4f021600cc0ed81e905d209cc235853108ba0f8c03780fc80a702c40238e4d0026042c0198e4900a607a41ad811080a7011c7a78033021602c47268e490026044c235827300a502c60238f4f1c9a004c085803318c6336c193810305b60134089846b04e60ba40ed8306809b14942798650808f004c0238c6319b6000c06c8119064e051c08140478026042c019804703d2013408c835b0ca2136422e8e4912b501b626c851107a50146009810b12b601d40d981e903b600cc0928051016216d4200806d00a902c65f986591d9101d63d28efd09e605ba026c04d00e31cd41708efd00e20aa202dc6590b69014663a805b00aa008c1a5833f085e15f2026c04703b607940858033009a1e9407e82db0366049417482b701ba1dfc028833f09f601be02a805b80ca0aa2028c1250066023402a8401085e16d2026c0130216013422e895a809b011c00984f309b214542888513029e3bf2023c01302163d6c430814100460f8c3cc86670625008e29584fb12b5004e085803301ea004c3d280fd0ee60c845ee401381ea00cc269801301f201ba009cefd05b60c2426680f500a234340268cb303c2076c02382e900260044113838507fe12f406e8e4d08c6380a009cefd05b60c240268cb303b60ba414d80f503c2011c1ce80510f32198c0e082c109a6133425d8d0d021600cc058801308ea052c06c82630a660ae41398e4d0586113c7ba802f1a3a01540488023067e124402d882f087205243648c871962030c03a8b451e422d2a03ac3551129016e161805b19da0524672841b0d96321c3be80c30aba156c2ab849f06f604cc2fa87e30e621f84604886b10da29fc27784790e25016e161805b0aba031c03a86cf015e029c2bd402f86ee0e1c017404d9dfa0b6c160830909a612ec07a8051021600cc02280e5016207fc0d98f5b10c208fc1da83d707ba375c18982e9094a004c23a8d0301b6052c14d82731ce603bc726826305720b0c1ce844f01ae034c02d855d009a01d40578e9281a70b0c1b480d31a121c8c38f855d02ba1bcc3be826117462e9c5d68e6f1751035e248882f08720da467680d31a121c7c11a877d0bee17d42b281830dc21b7c35a86bb0f5a035c08486310c0e1f6207ac0511a1a042c0198753044e03d425e81291dfa056403381b30e9d05666638cb2825301c4094883e81eb03f40398772817b02f407a414f836616e20a3c1db07f105067ad843110c104f60238f47021600cc0f78137066a38e41128e3f198904e662a807f146904de171805c825f1dfc6f28f4e8257042c0198f5b000601946e98cbf066e3ada093c0330e9e335402a41218216256a08dc3e30209044e295852702231364328410d825a318c4ad4105821600cc02a824510c1040e08580330f4a3bf428a84d90a5613cc27a8e4d00aa00744ad401f8066045c2a1801f0209000e0198f5b003a000a029c03f037606f416a8210803f044c19c83331b3609d40aa801f00a5040601982a702161dfc19982fd00b903be08580331c72)) (q (ReplayFast.packedGroup 6 0x41c0aa81890a45000608380470c6e09c413a82e9042e185c2a4804d000200740dd815301c501360238061020d011e0058106803b0074052401f803e32fa01cc193018100ce04982c4805f0e54002402b80d205fa00ec03f0039008e00583b88043029c002401f998212ac41c401d83be056a009c5431446150c210401193e202a44ee4003802600847ad8141003e00740088f4f0046000c77e83f7013200ac19a8052805700440108f4f0006042c0118013003e026c77e4011803a007c010814110c23d6c009802f09ea0cfc28a8efd1e760f6419b80110006014c04c4011803e008400e8861005e050427a833f0026145477e80111e760bf413c8e4d09a611a42a283e2803b007c01088610a56149c1ea802f08ba0f5c015801d1dfa00cc7268463007204b2019c01d1dfa007c01088610a4e0f54017804d073d0076015801f0042218429383d5005e0e7c7ad801100263cec17e83d904f20cdc2318745003a3932015c3d5005600be00f80130f4a0bf408b402b87aa0084293801f10c23d6c00984bd073e02d4033802f07b1007e008800b00420504430801f09ea135419f810b09ae013c1f185450056129425d83b501de00cc22784af0016188c213853d073a02143f880d101be011a019c01100420504430801f09ea135419f84d7009e0f8c2a2803307aa0a9c17e80b519b5013e019801f09aa00840a0801119b6373c05a854b05b20a9a019c0210282007c26a80110066373c2a581008067008443083b50022002c00f84d7010e1fc425d80970e6e31a40a084f507c61514080844f069210e2015c0210282218400f84f509aa0cfc1ea84d71eb6004463a884d013214242a2854b07c5007e019810b01fa008c010801f19b600ac726804d856e04aa015c02100d9008e010814110c23d6c3bf8f4f07aa13ec001833f024a026419e8cbe803f00cc08580fd0042007c0118e4d056e04ac66d40238f4a0b7c16c8033021603f4010814110c2004427d802304f2118c2a2833f07c6147c69340238042218427d82731d6e11aa00fc033021603f4010801f1eb5008600980210666008c3d282df022d008e008801300420ccc19b81f50046145428885131dfa0c7c35e80210046145477e82c10a1e135428985270a5200440098033021638e419a80550056013c0288f4f00a601344c1405398c632fa028c1c104c633442fe86211872002c0298051080e027c0448aee80a7002c51a807f0dc61a141ce4051800a01fc05786e905021bc4130404f8066042c0274023821600cc011852b09e613d4027ce4d00aa0484026c01d19b500ae63a884d1305008e015801100260084199833703ea008c16f8efd065e151c6cb8039866a0ccc0088279025d00ae008801300420ccc19b81f5066a042c0198d0d1be60f7430784cd09a601543eb842b003a0cfc7268f4f08c63342010c013021600cc010805d05fe0b8c124804d009e0ed401080110016042c019805d05fe004c1718087058208f40e087f1005612ec07e86510a3e00e409382470b6900e608580330042004c008800b0382017416082ff05c6021c02683b50fe200ac25d86510a4e149407e852100720f8c0f6865708d61832026c03900420044005810b0066017417f801305c6021c4be80ef073a070402a81051306392c0fa82e9109a336c00e87f10a8e39347a7844f009a098c15c827308d6149c25286510976191c3108149084e11fc3668c770e9a020c22683f1167900e601080110016042c019805d05fe004c17180870582070429685290a62194425d84d70fe200ac1da8055020a02440fa8547016e256a015cc791469008e00984d9022d008608580210026318c77e809b05820044005802704c607040298085029204e4364402198c6042c019802100460162010c125004e042c0198021021a0cfc143808d08d601541398425085e07142da4021804200ac008800b18c6009c0cd830504c6042c0198531094a00e42d6854505720a9c2278461095a014402cc01f00a9014e008839c80a331d40e08011076a16942be8acd084e002c1ce808519da027c023c15f166900e60088013021602f4722854b023500ae0288d0c804304940088027060a004c08b84d91a1a01cc3078e45048e0082013cc630022004c0858027198a0cf419c854503e9009e63180110026042c05e81f3004e008c1f040278efe004c085803300aa02340138cdb1b9e019437382e31df9009e019810b00aa1dfc1ea846b09e603f400fc06519b50046009810b00660044631801f0f4a03f4091809b0a9e009c0f58d9b0c1a09c41ea854d18be11ac03284fb00a9009e00f87a50216004401980fd0246004c631809b05b2153c430862d0a9a008c1748271025d007e00f8027008e14940158ccd10c100ae02385151dfa0b0428884d50976004463180150026042c0e081f103de0b8c19a8039198a09dc4178a3500fe1ba43da802a808f0044631810b008e14ac279895a808f014c4308011008e022c013801f09b20cfc1ea82710f7a09f46cd4053804e007c27a8ccc808f009c00f810b00661d3c02a81f109ea332a013c01118c6042c2968531050e011a00fc011021600cc00f84d3004e0f447644027803e1334013833f04ea0f5200fc01119f23434009810b006603f400f805180e6349a013c011099a0cfc6ca801107aa135c1388d0d097a) (ReplayFast.packedGroup 6 0xe002c002800f009e003400780050002001c0088009005623b405588af0142031c449868d0006158444040098016003c00080110012004c00a802f018900560068a92801300240078001000e002c002800d002a031c01180390392096c362803c802b001400380010022014c1154013801600840004011815e0012007c01300090036043800a800b002c00280008017041c0058009827e001e21a839d001201f43728549000e02bc003800d003a15340084007800e15d412680070aea153400785051f49003e00080070aea003c00e8019003e150c006806304ea005c0c3816b03fe005405f8c5501ee01e45de81cf1289005600080150172082c54e8032802f003c00c82e9002e08947ae817101ee0e444678baf177603244a24019867a00a2003c54d0a86001c00c82c30062109a00cc543001a0062003c543001a001c00cc0c318d23e9407b80030c05001e1a88543001a0b0c10580150032001c01680ea80330b0c05c80fb04d20e3c7d2401588662ef2008c0a9009100261ce8009073a005462c4009802a1142000c009079e000437280250e320f3c000800906c61b92004c3cf003203dc0008015073a00440008085006e15d400d866708aa0704004802b0586050c6318039077e0114308822e8013006c3338de105fe088401d80010022005402080c718ee3a8401a8027119e2eec631853d128a002427f8bbc804f000400d803b0022031c75080350cce070404f82631bc2011405680a90146104453182db007e21ec0138890807f0004022808518c614f401f40358036115400888cd175e2ec4631853d12862ecc29f80ff1769006e01a801b0f9200d400080370aea010c3818d9f015a00d4008853f0152011c29e8049920e299407f8a66808f111c0018a1c806b006c00080370aea02140088baf1786010c3818bbb0a7a2ef401a894503aa0f246cc8b06803700dc2ba8001010a004400d89b1008e251401ac46d14c200d4208404787e2000404280e1077e15b4161803d8a7e045201ac0030511006e7038ed90d0500460088575049a00d44674019879e006400d8035801a1eba00cc3cf003600640308045007a00d40268001010a006c2ed85df015a1044001810e808b03c41df8044807b00040308085007a006c028803f929e14044a4403d80c20004042801b04da04740264019879e00642ba8001007a021401f8017028500fe00081770036030c0598c8703fe05140e08cb301d2013201ec061079d006e00c8575002e006c00682588037012436a800100c200fc00d8ce31ef1006e01f800100c2021400d803d04da050c07b8bbd0ed608ba01ec04d00c1006e01f800100c20214161804c8033000400a839d00ae011c1b98011000205dc00c83171d5a017c25f87250e5e13ac34a8c87193e006c3f481451bde127415085e705e6094c02a4019800205dc0428057008e0dcc00883e900b20d141da8d1d00321b1c01e87e9028a179c179804b133a216c392829d04a61a542d0826f0036050c427884b0df212741f783b680970dcc02c834509d6004401e86c70fd2012c0bb80cf02c61b6434c80ca8097179c0bb801101aa006c34c86950db21c947898def02760c5414e860b04a6124c286804a80330fa41b98001008e015c02c8345076a3474275841302ee00443938697188a04ec33c801b00323c4c6f784930a1a0334118882d026a0eec1df86b30d4e1c3202cc17706e6004438d872319c61c9c34b8c450d9e010409d801b1bde1fa40a285e70926143405d80cd0542182c12982f309061d1c1374057808e0dcc008800100c233d4487817701da04c43c6871b0a1a1a5c622801b1e2637bc24b80cd05420c5430582530097120c14586930eb5011e1b98011008e03b40238373089233ca023c44300020dcc21e8056808b112c22180de806319ac00585490c29004e050800d1b210046009855d001a0044009855d013a3d92009c0590026155400685670146004e006855507e5003607b80130aea00340058543059d004e1268045001a002c2a18013156e154c00680130062011402380f71299004e07b80130aa6000c018800d009602b40238bc08097011c5644013801a000c009800a808f003c0058dc30096016c19989a1008d016e007800b1b860a3c20c87c510c901161268045001a003c00580311b86016c762804680b70034005854300b5011e0058549001e00a400f82e904ea1534031402982ae0004005833903f2011a006c107001a03dc002400d879e00c4006809500620902006c00d00063da400680031f3d0036006828500ba003400b80291506005c7a940299936005c03080010aae03dc1df80291362233c5dd87c300ed003602e8061002e02a40578001010a155c6d08a5f120e29ac260853f001a299a030c08100010176083848908b6041a02cc543001500c6018805880b703dc40080a91782154c5dd405980b2009462c4059804a114202ac26f08be1a4437e40538d9e1a345bd825501e50136026800080a30004027c17701cd013606186a5007900060008f410002111a023c189056a0552000c001003b000c7d24001808e15340008fa5009a011c083803f0a92150c00e81df0436047c0a88c91066a19cc28e852917e50136023854f020e011c01f8f0f0a8618dc00e81df051e38ec0be401d808e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25706 : (runProg 6 (evenMask 217) (s25706,get4 s25706 0) p25706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h75 h89 h105 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25706 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5440,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,(R Z7242 u89 89),Z1149,Z1149⟩,⟨(R u119 Z2015 119),Z7773,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z2995 u121 121)⟩,⟨⟨Z353,(R Z6724 u105 105),Z353,Z353⟩,⟨Z1375,(R Z7369 u75 75),Z1375,Z1375⟩,Z2209,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z669 u73 73),Z6898,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),(R Z7520 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2388 112),Z3589⟩,⟨⟨Z1005,(R (R Z7057 u75 75) u89 89),Z1005,Z1005⟩,⟨Z1846,(R Z7670 u105 105),Z1846,Z1846⟩,(R u49 Z2687 49),Z3799⟩⟩,⟨⟨⟨Z175,(R Z6247 u75 75),Z175,Z175⟩,⟨(R u119 Z1190 119),(R (R Z7300 u75 75) u105 105),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2047 48),Z7807,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3048 u121 121)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z6773 u75 75),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1419 32),Z7399,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2260 48),Z3378⟩,⟨⟨Z747,Z6940,Z747,Z747⟩,⟨(R u96 Z1601 96),Z7560,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2437 112),Z3639⟩,⟨⟨Z1039,(R Z7100 u105 105),Z1039,Z1039⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7697 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u114 Z2772 114),Z3852⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6421 u105 105),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),(R Z7327 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2090 9),Z7847,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3131⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6822 u105 105),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,(R (R Z7437 u89 89) u105 105),Z1466,Z1466⟩,Z2312,Z3465⟩,⟨⟨Z894,(R Z6983 u89 89),Z894,Z894⟩,⟨Z1712,(R Z7605 u105 105),Z1712,Z1712⟩,(R u114 (R u113 Z2551 113) 114),Z3670⟩,⟨⟨Z1095,Z7131,Z1095,Z1095⟩,⟨Z1932,(R (R Z7716 u89 89) u105 105),Z1932,Z1932⟩,(R u119 Z2867 119),Z3882⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6542 u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1276 u17 17),(R (R (R Z7346 u75 75) u89 89) u105 105),(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2177,Z3207⟩,⟨⟨(R Z614 u75 75),(R Z6856 u105 105),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1512,(R Z7471 u105 105),Z1512,Z1512⟩,(R Z2347 u105 105),Z3514⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R Z7009 u105 105),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1809,Z7644,Z1809,Z1809⟩,Z2634,Z3741⟩,⟨⟨Z1127,(R (R Z7177 u75 75) u89 89),Z1127,Z1127⟩,⟨Z1969,(R Z7741 u105 105),Z1969,Z1969⟩,Z2946,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5699,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z7248,Z1160,Z1160⟩,⟨Z2021,(R Z7779 u105 105),Z2021,Z2021⟩,Z3009⟩,⟨⟨Z380,Z6742,Z380,Z380⟩,⟨Z1380,(R Z7376 u75 75),Z1380,Z1380⟩,(R (R Z2237 u75 75) u105 105),Z3322⟩,⟨⟨Z695,(R Z6922 u75 75),Z695,Z695⟩,⟨(R u96 Z1559 96),Z7526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2403 48),Z3610⟩,⟨⟨Z1017,(R Z7065 u75 75),Z1017,Z1017⟩,⟨Z1851,Z7677,Z1851,Z1851⟩,(R u49 Z2700 49),Z3816⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6265 u75 75) u105 105),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1195,(R Z7310 u75 75),Z1195,Z1195⟩,⟨(R u112 Z2064 112),(R Z7818 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3054⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6782 u89 89),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1431 32),(R Z7412 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2274 112),Z3388⟩,⟨⟨(R Z773 u75 75),(R Z6952 u105 105),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1605 96),(R Z7580 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2474 112),Z3645⟩,⟨⟨Z1044,Z7117,Z1044,Z1044⟩,⟨Z1906,(R Z7702 u89 89),Z1906,Z1906⟩,Z2780,Z3859⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6503 u89 89),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),(R (R Z7332 u75 75) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u9 Z2099 9),(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R u9 Z515 9),(R Z6829 u89 89),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1481,(R Z7442 u89 89),Z1481,Z1481⟩,Z2318,Z3491⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6987 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7616 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u114 (R u113 Z2555 113) 114),Z3697⟩,⟨⟨Z1101,Z7144,Z1101,Z1101⟩,⟨Z1943,(R Z7721 u89 89),Z1943,Z1943⟩,(R u119 Z2876 119),Z4782⟩⟩,⟨⟨⟨Z333,(R Z6575 u105 105),Z333,Z333⟩,⟨Z1322,(R (R Z7351 u75 75) u89 89),Z1322,Z1322⟩,Z2182,(R Z3235 u55 55)⟩,⟨⟨Z628,(R Z6864 u105 105),Z628,Z628⟩,⟨(R Z1518 u89 89),(R Z7490 u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u48 Z2352 48),Z3522⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7016 u105 105),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1817 u97 97) u115 115),Z7651,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z2647,Z3761⟩,⟨⟨Z1131,(R Z7183 u75 75),Z1131,Z1131⟩,⟨Z1977,(R Z7748 u105 105),Z1977,Z1977⟩,Z2958,Z5095⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z6005,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u119 Z1178 119),(R Z7272 u105 105),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2030,Z7786,Z2030,Z2030⟩,Z3021⟩,⟨⟨Z392,(R Z6753 u89 89),Z392,Z392⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z7381 u75 75) u105 105),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2242,Z3337⟩,⟨⟨Z706,(R Z6927 u75 75),Z706,Z706⟩,⟨(R u32 Z1574 32),Z7541,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2429 112),Z3616⟩,⟨⟨Z1023,(R Z7075 u105 105),Z1023,Z1023⟩,⟨Z1857,(R Z7688 u89 89),Z1857,Z1857⟩,Z2744,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6357 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),(R Z7318 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z7825 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3077⟩,⟨⟨Z459,Z6787,Z459,Z459⟩,⟨(R u96 Z1445 96),(R Z7423 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2281 112),Z3433⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6972,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R Z7585 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2481 112),Z3654⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7121 u89 89) u105 105),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7706 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3868⟩⟩,⟨⟨⟨Z293,(R (R Z6508 u89 89) u105 105),Z293,Z293⟩,⟨(R u9 Z1257 9),(R Z7337 u75 75),(R u9 Z1257 9),(R u9 Z1257 9)⟩,Z2141,Z3158⟩,⟨⟨Z565,(R Z6833 u89 89),Z565,Z565⟩,⟨Z1486,(R Z7446 u105 105),Z1486,Z1486⟩,Z2335,Z3498⟩,⟨⟨(R u114 Z924 114),Z6992,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1765,(R Z7634 u89 89),Z1765,Z1765⟩,(R u114 Z2574 114),Z3710⟩,⟨⟨Z1108,(R Z7157 u105 105),Z1108,Z1108⟩,⟨Z1954,(R Z7726 u89 89),Z1954,Z1954⟩,(R u49 Z2901 49),Z4810⟩⟩,⟨⟨⟨Z343,(R Z6630 u105 105),Z343,Z343⟩,⟨Z1347,(R (R Z7355 u75 75) u105 105),Z1347,Z1347⟩,Z2189,(R u119 Z3255 119)⟩,⟨⟨(R u9 Z637 9),Z6877,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1523 32),(R Z7505 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2364 48),Z3559⟩,⟨⟨Z989,Z7022,Z989,Z989⟩,⟨Z1821,Z7659,Z1821,Z1821⟩,(R Z2651 u50 50),Z3765⟩,⟨⟨Z1140,(R Z7220 u105 105),Z1140,Z1140⟩,⟨Z1990,(R Z7753 u105 105),Z1990,Z1990⟩,(R Z2967 u50 50),Z5233⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6127 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1186,Z7286,Z1186,Z1186⟩,⟨(R u48 Z2039 48),(R Z7800 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3031⟩,⟨⟨Z404,(R Z6767 u75 75),Z404,Z404⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z7390 u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u48 Z2253 48),Z3357⟩,⟨⟨Z721,(R Z6935 u89 89),Z721,Z721⟩,⟨(R u32 Z1581 32),(R Z7549 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2433 112),Z3632⟩,⟨⟨Z1029,(R Z7088 u105 105),Z1029,Z1029⟩,⟨Z1870,(R Z7692 u89 89),Z1870,Z1870⟩,(R Z2755 u50 50),Z3842⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6409,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),(R Z7323 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,(R Z7832 u105 105),Z2084,Z2084⟩,Z3105⟩,⟨⟨Z472,(R Z6811 u105 105),Z472,Z472⟩,⟨(R u96 Z1452 96),Z7433,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2292,Z3455⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6977,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z7592,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2499 49),Z3663⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7126 u89 89),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1927,(R Z7711 u89 89),Z1927,Z1927⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3874⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6515 u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u9 Z1266 9),(R Z7342 u75 75),(R u9 Z1266 9),(R u9 Z1266 9)⟩,Z2150,Z3191⟩,⟨⟨Z605,(R Z6838 u89 89),Z605,Z605⟩,⟨Z1502,Z7458,Z1502,Z1502⟩,(R Z2342 u105 105),Z3505⟩,⟨⟨Z941,(R Z7002 u105 105),Z941,Z941⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7638 u89 89),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u49 Z2589 49),Z3722⟩,⟨⟨Z1122,Z7166,Z1122,Z1122⟩,⟨Z1958,(R Z7734 u105 105),Z1958,Z1958⟩,(R u49 Z2908 49),Z4909⟩⟩,⟨⟨⟨Z349,Z6719,Z349,Z349⟩,⟨(R Z1355 u89 89),(R (R Z7363 u75 75) u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2202,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z660,(R Z6890 u89 89),Z660,Z660⟩,⟨(R u32 Z1534 32),(R (R Z7515 u89 89) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2378 112),Z3566⟩,⟨⟨Z993,(R Z7042 u89 89),Z993,Z993⟩,⟨Z1834,Z7664,Z1834,Z1834⟩,(R u114 Z2668 114),Z3773⟩,⟨⟨Z1145,(R Z7231 u105 105),Z1145,Z1145⟩,⟨Z2004,Z7758,Z2004,Z2004⟩,(R u114 Z2986 114),Z5290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5503,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1151,(R Z7243 u89 89),Z1151,Z1151⟩,⟨(R u119 Z2017 119),Z7775,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2999⟩,⟨⟨Z354,(R Z6737 u89 89),Z354,Z354⟩,⟨Z1376,(R (R Z7370 u75 75) u105 105),Z1376,Z1376⟩,Z2212,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z670 u73 73),(R Z6906 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),Z7523,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2389 112),Z3591⟩,⟨⟨Z1014,(R Z7058 u75 75),Z1014,Z1014⟩,⟨Z1847,(R Z7672 u105 105),Z1847,Z1847⟩,(R u49 Z2688 49),Z3800⟩⟩,⟨⟨⟨Z176,(R (R Z6249 u75 75) u89 89),Z176,Z176⟩,⟨Z1191,(R Z7301 u75 75),Z1191,Z1191⟩,⟨(R u48 Z2050 48),Z7809,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6774 u75 75),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1420 32),(R Z7400 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2261 48),Z3380⟩,⟨⟨Z764,Z6941,Z764,Z764⟩,⟨(R u96 Z1602 96),(R Z7567 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2471 48),Z3641⟩,⟨⟨Z1040,(R Z7107 u89 89),Z1040,Z1040⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7698 u89 89) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u114 Z2773 114),Z3853⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6425,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1238 96),(R Z7329 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u9 Z2093 9),Z3134⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6823,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1475,(R Z7438 u89 89),Z1475,Z1475⟩,Z2313,Z3467⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6984 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7612 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u114 (R u113 Z2552 113) 114),Z3677⟩,⟨⟨Z1096,Z7134,Z1096,Z1096⟩,⟨Z1934,(R (R Z7717 u89 89) u105 105),Z1934,Z1934⟩,(R u119 Z2870 119),Z4769⟩⟩,⟨⟨⟨Z329,(R Z6544 u105 105),Z329,Z329⟩,⟨Z1307,(R (R Z7347 u75 75) u89 89),Z1307,Z1307⟩,Z2178,Z3208⟩,⟨⟨(R Z616 u75 75),Z6857,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1514 u89 89),(R Z7473 u105 105),(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2348,Z3517⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7010,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7645 u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2635,Z3756⟩,⟨⟨Z1128,(R Z7180 u75 75),Z1128,Z1128⟩,⟨Z1971,Z7742,Z1971,Z1971⟩,Z2950,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5702,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1162,(R Z7250 u105 105),Z1162,Z1162⟩,⟨(R u119 Z2022 119),(R Z7781 u105 105),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3015⟩,⟨⟨Z382,Z6745,Z382,Z382⟩,⟨Z1383,(R (R Z7377 u75 75) u105 105),Z1383,Z1383⟩,(R (R Z2238 u75 75) u105 105),Z3326⟩,⟨⟨Z702,(R Z6923 u75 75),Z702,Z702⟩,⟨(R u96 Z1560 96),(R Z7532 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2405 48),Z3613⟩,⟨⟨Z1018,(R Z7067 u75 75),Z1018,Z1018⟩,⟨Z1852,Z7679,Z1852,Z1852⟩,Z2734,Z3817⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z6266 u75 75) u105 105),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1201,(R Z7311 u75 75),Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R Z7820 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3056⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6783,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1432 32),(R Z7416 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2275 112),Z3394⟩,⟨⟨Z774,(R Z6960 u89 89),Z774,Z774⟩,⟨(R u96 Z1606 96),(R (R Z7581 u89 89) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2477 112),Z3647⟩,⟨⟨Z1046,(R Z7118 u89 89),Z1046,Z1046⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7703 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2784 u117 117),Z3861⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6505 u89 89) u105 105),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),(R Z7333 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u9 Z2102 9),(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R u9 Z516 9),(R Z6830 u89 89),(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1483,(R Z7443 u89 89),Z1483,Z1483⟩,Z2329,Z3493⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R Z6989 u89 89),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1749,(R Z7617 u105 105),Z1749,Z1749⟩,(R u114 (R u113 Z2556 113) 114),Z3703⟩,⟨⟨Z1102,(R Z7152 u105 105),Z1102,Z1102⟩,⟨Z1950,(R Z7722 u89 89),Z1950,Z1950⟩,Z2892,Z4794⟩⟩,⟨⟨⟨Z334,Z6589,Z334,Z334⟩,⟨Z1325,(R (R Z7352 u75 75) u89 89),Z1325,Z1325⟩,(R Z2183 u105 105),(R u119 Z3248 119)⟩,⟨⟨(R u9 Z630 9),(R Z6866 u105 105),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1519,Z7491,Z1519,Z1519⟩,(R u48 Z2359 48),Z3524⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7017 u105 105),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1818,(R Z7653 u105 105),Z1818,Z1818⟩,Z2648,Z3762⟩,⟨⟨Z1133,(R Z7186 u75 75),Z1133,Z1133⟩,⟨Z1978,(R Z7749 u105 105),Z1978,Z1978⟩,Z2959,Z5215⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6057 u89 89),Z141,Z141⟩,⟨(R u119 Z1181 119),(R Z7273 u105 105),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2032 48),Z7790,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3022⟩,⟨⟨Z400,(R Z6757 u105 105),Z400,Z400⟩,⟨(R Z1408 u89 89),(R (R Z7382 u75 75) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2243 48),Z3339⟩,⟨⟨Z714,(R Z6931 u75 75),Z714,Z714⟩,⟨(R u32 Z1575 32),Z7543,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2430 112),Z3617⟩,⟨⟨Z1024,Z7079,Z1024,Z1024⟩,⟨Z1859,(R Z7689 u89 89),Z1859,Z1859⟩,Z2748,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6359 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),(R Z7319 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R Z7826 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3078⟩,⟨⟨(R u9 Z465 9),Z6788,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1446 96),Z7424,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2285 112),Z3434⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6974,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),(R Z7587 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2487 112),Z3656⟩,⟨⟨Z1070,(R Z7122 u89 89),Z1070,Z1070⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7707 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3869⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6509 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1258,(R Z7338 u75 75),Z1258,Z1258⟩,Z2144,Z3163⟩,⟨⟨Z567,(R Z6834 u89 89),Z567,Z567⟩,⟨Z1489,Z7447,Z1489,Z1489⟩,Z2336,Z3500⟩,⟨⟨(R u114 Z927 114),Z6993,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1770,(R Z7635 u89 89),Z1770,Z1770⟩,(R u49 Z2577 49),Z3713⟩,⟨⟨Z1112,Z7158,Z1112,Z1112⟩,⟨Z1955,(R Z7730 u89 89),Z1955,Z1955⟩,(R u49 Z2902 49),Z4811⟩⟩,⟨⟨⟨Z344,(R Z6632 u105 105),Z344,Z344⟩,⟨Z1349,(R Z7356 u75 75),Z1349,Z1349⟩,Z2192,Z3260⟩,⟨⟨Z647,Z6882,Z647,Z647⟩,⟨(R u32 Z1530 32),Z7507,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2375 112),Z3561⟩,⟨⟨Z990,Z7030,Z990,Z990⟩,⟨Z1822,(R Z7660 u105 105),Z1822,Z1822⟩,(R Z2652 u50 50),Z3767⟩,⟨⟨Z1141,(R Z7227 u89 89),Z1141,Z1141⟩,⟨Z1992,Z7754,Z1992,Z1992⟩,(R Z2968 u50 50),Z5278⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6189 u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 Z1187 119),(R Z7294 u75 75),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2041 48),(R Z7802 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3044⟩,⟨⟨Z405,(R (R Z6768 u75 75) u89 89),Z405,Z405⟩,⟨Z1413,(R Z7391 u75 75),Z1413,Z1413⟩,(R u48 Z2254 48),Z3359⟩,⟨⟨Z724,Z6936,Z724,Z724⟩,⟨Z1598,(R Z7551 u105 105),Z1598,Z1598⟩,(R u112 Z2434 112),Z3633⟩,⟨⟨Z1036,Z7089,Z1036,Z1036⟩,⟨Z1871,(R Z7694 u89 89),Z1871,Z1871⟩,(R Z2756 u50 50),Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6410,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1221 32),(R Z7324 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2086,Z7834,Z2086,Z2086⟩,Z3115⟩,⟨⟨Z475,Z6817,Z475,Z475⟩,⟨(R u96 Z1456 96),(R Z7434 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2295,Z3456⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6979,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z7594,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3665⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7127 u89 89),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1929,(R (R Z7712 u89 89) u105 105),Z1929,Z1929⟩,Z2840,Z3875⟩⟩,⟨⟨⟨Z300,Z6533,Z300,Z300⟩,⟨Z1267,(R (R Z7343 u75 75) u89 89),Z1267,Z1267⟩,Z2153,Z3193⟩,⟨⟨Z606,(R Z6841 u105 105),Z606,Z606⟩,⟨Z1506,(R Z7461 u105 105),Z1506,Z1506⟩,(R Z2343 u105 105),Z3506⟩,⟨⟨Z943,Z7003,Z943,Z943⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z7640 u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R u49 Z2590 49),Z3724⟩,⟨⟨Z1124,(R Z7173 u75 75),Z1124,Z1124⟩,⟨Z1959,Z7735,Z1959,Z1959⟩,(R u49 Z2910 49),Z4953⟩⟩,⟨⟨⟨Z350,(R Z6720 u89 89),Z350,Z350⟩,⟨Z1360,(R Z7364 u75 75),Z1360,Z1360⟩,Z2203,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z665 u73 73),Z6891,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),(R Z7516 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2385 112),Z3568⟩,⟨⟨Z997,(R Z7054 u75 75),Z997,Z997⟩,⟨Z1843,Z7666,Z1843,Z1843⟩,Z2673,Z3774⟩,⟨⟨Z1146,(R Z7238 u89 89),Z1146,Z1146⟩,⟨(R u119 Z2006 119),Z7762,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u114 Z2987 114),Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z5677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R Z7245 u89 89),Z1154,Z1154⟩,⟨(R u119 Z2019 119),(R Z7776 u105 105),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3007⟩,⟨⟨Z377,Z6738,Z377,Z377⟩,⟨Z1377,(R Z7371 u75 75),Z1377,Z1377⟩,Z2223,Z3318⟩,⟨⟨Z671,(R Z6920 u75 75),Z671,Z671⟩,⟨(R u96 Z1556 96),(R Z7524 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2390 112),Z3595⟩,⟨⟨Z1015,(R (R Z7061 u75 75) u105 105),Z1015,Z1015⟩,⟨Z1848,Z7673,Z1848,Z1848⟩,(R u49 Z2698 49),Z3810⟩⟩,⟨⟨⟨Z186,(R (R Z6250 u75 75) u89 89),Z186,Z186⟩,⟨(R u119 Z1192 119),(R Z7306 u75 75),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2058 112),Z7811,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z6776 u75 75),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1424 32),(R Z7404 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2269 112),Z3384⟩,⟨⟨Z765,Z6945,Z765,Z765⟩,⟨(R u96 Z1603 96),(R Z7578 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2472 112),Z3642⟩,⟨⟨Z1041,(R Z7111 u105 105),Z1041,Z1041⟩,⟨Z1899,(R Z7699 u89 89),Z1899,Z1899⟩,Z2776,Z3854⟩⟩,⟨⟨⟨Z247,(R Z6449 u89 89),Z247,Z247⟩,⟨(R u96 Z1241 96),(R Z7330 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2095,Z3141⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6824,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1477,(R Z7439 u89 89),Z1477,Z1477⟩,Z2314,Z3488⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6985 u89 89) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7613 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u114 (R u113 Z2553 113) 114),Z3684⟩,⟨⟨Z1099,(R Z7138 u105 105),Z1099,Z1099⟩,⟨Z1937,(R Z7718 u89 89),Z1937,Z1937⟩,(R u119 Z2872 119),Z4775⟩⟩,⟨⟨⟨Z331,Z6557,Z331,Z331⟩,⟨Z1312,(R (R Z7348 u75 75) u89 89),Z1312,Z1312⟩,Z2180,Z3210⟩,⟨⟨Z618,Z6858,Z618,Z618⟩,⟨(R Z1515 u89 89),Z7478,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2349 48),Z3519⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7013,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R (R Z1814 u97 97) u115 115),Z7646,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z2637,Z3759⟩,⟨⟨Z1129,(R (R Z7181 u75 75) u105 105),Z1129,Z1129⟩,⟨Z1974,Z7743,Z1974,Z1974⟩,Z2952,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5705,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1175,Z7264,Z1175,Z1175⟩,⟨(R u119 Z2023 119),Z7782,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3019⟩,⟨⟨Z383,Z6747,Z383,Z383⟩,⟨Z1395,(R (R Z7378 u75 75) u105 105),Z1395,Z1395⟩,(R (R Z2239 u75 75) u105 105),Z3328⟩,⟨⟨Z703,(R (R Z6925 u75 75) u105 105),Z703,Z703⟩,⟨(R u96 Z1561 96),(R Z7539 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2406 48),Z3614⟩,⟨⟨Z1019,(R Z7071 u89 89),Z1019,Z1019⟩,⟨Z1853,Z7681,Z1853,Z1853⟩,Z2742,Z3823⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6267 u75 75) u105 105),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1203 32),(R (R Z7313 u75 75) u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z7822 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3060⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6784,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1440 96),Z7418,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2279 112),Z3395⟩,⟨⟨(R Z775 u75 75),(R Z6964 u105 105),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1607 96),(R Z7582 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2478 112),Z3649⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7119 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1919 u97 97),(R Z7704 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u119 Z2823 119),Z3862⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6506 u89 89) u105 105),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),(R Z7334 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2104 u33 33),(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z522,(R Z6831 u89 89),Z522,Z522⟩,⟨Z1484,Z7444,Z1484,Z1484⟩,Z2330,Z3495⟩,⟨⟨Z920,(R Z6990 u89 89),Z920,Z920⟩,⟨(R u114 Z1755 114),Z7626,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u114 (R u113 Z2557 113) 114),Z3704⟩,⟨⟨Z1104,(R Z7153 u105 105),Z1104,Z1104⟩,⟨Z1951,(R Z7724 u89 89),Z1951,Z1951⟩,(R u49 Z2895 49),Z4797⟩⟩,⟨⟨⟨Z335,Z6591,Z335,Z335⟩,⟨Z1327,(R Z7353 u75 75),Z1327,Z1327⟩,(R Z2184 u105 105),(R u119 Z3251 119)⟩,⟨⟨(R u9 Z631 9),(R Z6868 u105 105),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1520 32),(R Z7494 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2360 48),Z3525⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z7019 u105 105),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1819,Z7654,Z1819,Z1819⟩,(R Z2649 u50 50),Z3763⟩,⟨⟨Z1137,(R Z7187 u75 75),Z1137,Z1137⟩,⟨Z1984,(R Z7751 u105 105),Z1984,Z1984⟩,Z2962,Z5219⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6059 u89 89),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u119 Z1184 119),(R Z7276 u105 105),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2035 48),(R Z7797 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3023⟩,⟨⟨Z401,(R Z6765 u75 75),Z401,Z401⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z7383 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2247 48),Z3351⟩,⟨⟨Z716,Z6932,Z716,Z716⟩,⟨(R u32 Z1577 32),(R Z7546 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2431 112),Z3619⟩,⟨⟨Z1025,Z7081,Z1025,Z1025⟩,⟨Z1865,(R (R Z7690 u89 89) u105 105),Z1865,Z1865⟩,Z2750,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6405 u89 89),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1212 32),(R Z7320 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z7830 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3080⟩,⟨⟨(R u9 Z469 9),(R Z6799 u105 105),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1450 96),(R Z7427 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2286 112),Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6975 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z7588,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2495 49),Z3660⟩,⟨⟨Z1071,(R Z7123 u89 89),Z1071,Z1071⟩,⟨Z1924,(R Z7709 u89 89),Z1924,Z1924⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3870⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6511 u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u9 Z1260 9),(R Z7340 u75 75),(R u9 Z1260 9),(R u9 Z1260 9)⟩,Z2145,Z3181⟩,⟨⟨Z588,(R Z6836 u89 89),Z588,Z588⟩,⟨Z1500,Z7452,Z1500,Z1500⟩,Z2337,Z3501⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6994 u105 105),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1773,(R (R Z7636 u89 89) u105 105),Z1773,Z1773⟩,(R u49 Z2578 49),Z3715⟩,⟨⟨Z1114,Z7160,Z1114,Z1114⟩,⟨Z1956,(R Z7731 u89 89),Z1956,Z1956⟩,(R u49 Z2904 49),Z4892⟩⟩,⟨⟨⟨Z347,(R Z6641 u105 105),Z347,Z347⟩,⟨Z1350,(R Z7359 u75 75),Z1350,Z1350⟩,Z2197,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z654,Z6887,Z654,Z654⟩,⟨(R u32 Z1531 32),Z7511,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2376 112),Z3563⟩,⟨⟨Z991,(R Z7037 u75 75),Z991,Z991⟩,⟨Z1828,Z7661,Z1828,Z1828⟩,(R u114 Z2666 114),Z3769⟩,⟨⟨Z1143,Z7228,Z1143,Z1143⟩,⟨Z1995,Z7756,Z1995,Z1995⟩,(R Z2970 u50 50),Z5282⟩⟩⟩,⟨⟨⟨⟨Z172,(R Z6191 u89 89),Z172,Z172⟩,⟨Z1188,(R (R Z7296 u75 75) u89 89),Z1188,Z1188⟩,⟨(R u48 Z2044 48),Z7803,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6770 u75 75),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1414 32),(R Z7395 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2255 48),Z3372⟩,⟨⟨Z735,Z6937,Z735,Z735⟩,⟨(R u96 Z1599 96),Z7552,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2435 112),Z3635⟩,⟨⟨Z1037,Z7090,Z1037,Z1037⟩,⟨Z1879,(R Z7695 u89 89),Z1879,Z1879⟩,(R Z2757 u50 50),Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6413,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2087 9),Z7836,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3126⟩,⟨⟨Z478,(R Z6818 u89 89),Z478,Z478⟩,⟨(R u96 Z1458 96),(R Z7435 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2300,Z3458⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6981,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R Z7598 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u114 (R u113 Z2549 113) 114),Z3666⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z7128,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1930,(R (R Z7713 u89 89) u105 105),Z1930,Z1930⟩,(R Z2864 u55 55),Z3876⟩⟩,⟨⟨⟨Z310,Z6535,Z310,Z310⟩,⟨(R u9 Z1270 9),(R (R Z7344 u75 75) u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,Z2156,Z3205⟩,⟨⟨Z607,(R Z6849 u105 105),Z607,Z607⟩,⟨Z1507,(R Z7468 u105 105),Z1507,Z1507⟩,(R Z2344 u105 105),Z3510⟩,⟨⟨Z945,Z7006,Z945,Z945⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7641 u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u49 Z2591 49),Z3733⟩,⟨⟨Z1125,(R Z7175 u75 75),Z1125,Z1125⟩,⟨Z1960,Z7738,Z1960,Z1960⟩,(R u49 Z2911 49),Z4959⟩⟩,⟨⟨⟨Z351,Z6722,Z351,Z351⟩,⟨Z1369,(R Z7365 u75 75),Z1369,Z1369⟩,Z2204,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z666 u73 73),Z6893,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),(R Z7517 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2386 112),Z3569⟩,⟨⟨Z999,(R Z7055 u75 75),Z999,Z999⟩,⟨Z1844,(R Z7667 u105 105),Z1844,Z1844⟩,(R Z2679 u115 115),Z3793⟩,⟨⟨Z1147,(R Z7240 u89 89),Z1147,Z1147⟩,⟨(R u119 Z2009 119),(R Z7769 u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2988,Z5320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z5690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1159,(R Z7247 u89 89),Z1159,Z1159⟩,⟨(R u119 Z2020 119),(R Z7777 u105 105),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3008⟩,⟨⟨Z378,(R Z6741 u105 105),Z378,Z378⟩,⟨Z1378,(R Z7372 u75 75),Z1378,Z1378⟩,Z2232,Z3320⟩,⟨⟨Z694,(R (R Z6921 u75 75) u89 89),Z694,Z694⟩,⟨(R u96 Z1558 96),Z7525,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2402 48),Z3596⟩,⟨⟨Z1016,(R Z7063 u75 75),Z1016,Z1016⟩,⟨Z1850,Z7675,Z1850,Z1850⟩,(R u49 Z2699 49),Z3813⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z6252 u75 75) u89 89),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u119 Z1193 119),(R (R Z7309 u75 75) u89 89),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),Z7816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R Z6778 u75 75),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1425 32),Z7406,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2273 112),Z3385⟩,⟨⟨(R Z772 u75 75),(R Z6948 u89 89),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1604 96),(R Z7579 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2473 112),Z3644⟩,⟨⟨Z1042,Z7113,Z1042,Z1042⟩,⟨Z1901,(R Z7700 u89 89),Z1901,Z1901⟩,(R u114 Z2777 114),Z3855⟩⟩,⟨⟨⟨Z261,(R Z6501 u89 89),Z261,Z261⟩,⟨(R u96 Z1242 96),(R Z7331 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u9 Z2096 9),Z3147⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6828,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1479,(R Z7441 u89 89),Z1479,Z1479⟩,Z2315,Z3489⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6986 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7615 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u114 (R u113 Z2554 113) 114),Z3686⟩,⟨⟨Z1100,Z7140,Z1100,Z1100⟩,⟨Z1941,(R Z7720 u89 89),Z1941,Z1941⟩,(R u119 Z2873 119),Z4779⟩⟩,⟨⟨⟨Z332,(R Z6573 u105 105),Z332,Z332⟩,⟨Z1316,(R (R Z7350 u75 75) u89 89),Z1316,Z1316⟩,Z2181,Z3211⟩,⟨⟨(R u9 Z624 9),(R Z6863 u105 105),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R Z1517 u89 89),Z7482,(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u48 Z2350 48),Z3521⟩,⟨⟨Z967,Z7015,Z967,Z967⟩,⟨(R (R Z1815 u97 97) u115 115),Z7647,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z2638,Z3760⟩,⟨⟨Z1130,(R Z7182 u75 75),Z1130,Z1130⟩,⟨Z1976,Z7747,Z1976,Z1976⟩,Z2956,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5977,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1177,(R Z7265 u105 105),Z1177,Z1177⟩,⟨Z2025,Z7784,Z2025,Z2025⟩,Z3020⟩,⟨⟨Z391,(R Z6748 u75 75),Z391,Z391⟩,⟨Z1404,(R (R Z7380 u75 75) u105 105),Z1404,Z1404⟩,(R (R Z2241 u75 75) u105 105),Z3335⟩,⟨⟨Z704,(R Z6926 u75 75),Z704,Z704⟩,⟨(R u32 Z1573 32),Z7540,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2428 112),Z3615⟩,⟨⟨Z1021,Z7072,Z1021,Z1021⟩,⟨Z1854,Z7686,Z1854,Z1854⟩,Z2743,Z3826⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6268 u75 75) u105 105),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1206 32),(R Z7314 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R Z7824 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3061⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6786 u105 105),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1444 96),Z7422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2280 112),Z3397⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6971 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),(R Z7583 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2480 112),Z3651⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7120 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7705 u89 89) u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u119 Z2833 119),Z3866⟩⟩,⟨⟨⟨Z289,(R (R Z6507 u89 89) u105 105),Z289,Z289⟩,⟨Z1255,(R (R Z7336 u75 75) u105 105),Z1255,Z1255⟩,Z2136,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u9 Z528 9),(R (R Z6832 u89 89) u105 105),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1485,Z7445,Z1485,Z1485⟩,Z2331,Z3496⟩,⟨⟨(R u114 Z922 114),(R Z6991 u89 89),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7633 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u114 (R u113 Z2558 113) 114),Z3708⟩,⟨⟨Z1105,(R Z7155 u105 105),Z1105,Z1105⟩,⟨Z1953,(R Z7725 u89 89),Z1953,Z1953⟩,(R u49 Z2898 49),Z4809⟩⟩,⟨⟨⟨Z336,(R Z6629 u105 105),Z336,Z336⟩,⟨Z1330,(R Z7354 u75 75),Z1330,Z1330⟩,(R Z2185 u105 105),(R u119 Z3252 119)⟩,⟨⟨Z634,Z6873,Z634,Z634⟩,⟨(R u32 Z1521 32),(R Z7501 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2362 48),Z3533⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z7021 u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1820,Z7658,Z1820,Z1820⟩,(R Z2650 u50 50),Z3764⟩,⟨⟨Z1138,(R Z7195 u105 105),Z1138,Z1138⟩,⟨Z1988,(R Z7752 u105 105),Z1988,Z1988⟩,Z2965,Z5220⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6125 u89 89),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1185,(R Z7277 u105 105),Z1185,Z1185⟩,⟨(R u48 Z2038 48),(R Z7798 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3025⟩,⟨⟨Z403,(R Z6766 u75 75),Z403,Z403⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z7387 u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2249 48),Z3352⟩,⟨⟨Z720,Z6934,Z720,Z720⟩,⟨(R u32 Z1578 32),(R Z7547 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2432 112),Z3620⟩,⟨⟨Z1027,Z7083,Z1027,Z1027⟩,⟨Z1866,(R Z7691 u89 89),Z1866,Z1866⟩,Z2754,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6407 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),(R (R Z7321 u75 75) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R Z7831 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3104⟩,⟨⟨Z471,Z6810,Z471,Z471⟩,⟨(R u96 Z1451 96),Z7429,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2287 112),Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6976,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),(R Z7590 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2496 49),Z3661⟩,⟨⟨(R Z1089 u81 81),(R Z7125 u89 89),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1925,(R Z7710 u89 89),Z1925,Z1925⟩,(R u119 (R Z2838 u115 115) 119),Z3871⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6513 u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u9 Z1264 9),(R Z7341 u75 75),(R u9 Z1264 9),(R u9 Z1264 9)⟩,Z2146,Z3189⟩,⟨⟨Z591,(R Z6837 u89 89),Z591,Z591⟩,⟨Z1501,Z7455,Z1501,Z1501⟩,Z2341,Z3503⟩,⟨⟨Z936,Z7001,Z936,Z936⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7637 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u49 Z2579 49),Z3719⟩,⟨⟨Z1121,Z7162,Z1121,Z1121⟩,⟨Z1957,(R Z7732 u89 89),Z1957,Z1957⟩,(R u49 Z2907 49),Z4906⟩⟩,⟨⟨⟨Z348,Z6713,Z348,Z348⟩,⟨Z1353,(R Z7361 u75 75),Z1353,Z1353⟩,Z2201,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z658,Z6889,Z658,Z658⟩,⟨(R u32 Z1532 32),(R Z7512 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2377 112),Z3564⟩,⟨⟨Z992,Z7041,Z992,Z992⟩,⟨Z1831,Z7662,Z1831,Z1831⟩,(R u114 Z2667 114),Z3771⟩,⟨⟨Z1144,Z7229,Z1144,Z1144⟩,⟨(R Z2002 u55 55),Z7757,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z2971 u50 50),Z5283⟩⟩⟩,⟨⟨⟨⟨Z173,(R Z6245 u75 75),Z173,Z173⟩,⟨(R u119 Z1189 119),(R Z7299 u75 75),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2045 48),Z7805,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z6772 u75 75) u105 105),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1418 32),(R Z7397 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2259 48),Z3375⟩,⟨⟨Z741,(R Z6939 u105 105),Z741,Z741⟩,⟨(R u96 Z1600 96),Z7554,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2436 112),Z3637⟩,⟨⟨Z1038,(R Z7096 u89 89),Z1038,Z1038⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7696 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2759 u50 50),Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6415,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1235 96),(R Z7326 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2089,Z7841,Z2089,Z2089⟩,Z3130⟩,⟨⟨Z498,Z6820,Z498,Z498⟩,⟨Z1463,(R Z7436 u89 89),Z1463,Z1463⟩,Z2306,Z3462⟩,⟨⟨Z883,(R Z6982 u89 89),Z883,Z883⟩,⟨(R u96 Z1658 96),Z7603,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u114 (R u113 Z2550 113) 114),Z3668⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z7130 u105 105),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1931,(R (R Z7715 u89 89) u105 105),Z1931,Z1931⟩,(R Z2865 u55 55),Z3881⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6541 u105 105),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u9 Z1273 9),(R (R Z7345 u75 75) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,Z2159,Z3206⟩,⟨⟨(R Z613 u75 75),Z6855,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1508,(R Z7469 u105 105),Z1508,Z1508⟩,(R Z2346 u105 105),Z3512⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7008,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1796,(R Z7642 u89 89),Z1796,Z1796⟩,Z2628,Z3735⟩,⟨⟨Z1126,(R Z7176 u75 75),Z1126,Z1126⟩,⟨Z1963,Z7740,Z1963,Z1963⟩,(R u49 Z2913 49),Z4963⟩⟩,⟨⟨⟨Z352,Z6723,Z352,Z352⟩,⟨Z1374,(R Z7367 u75 75),Z1374,Z1374⟩,Z2205,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z667 u73 73),Z6896,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),(R Z7519 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2387 112),Z3579⟩,⟨⟨Z1003,(R Z7056 u75 75),Z1003,Z1003⟩,⟨Z1845,(R Z7668 u105 105),Z1845,Z1845⟩,(R u49 Z2686 49),Z3794⟩,⟨⟨Z1148,(R (R Z7241 u89 89) u105 105),Z1148,Z1148⟩,⟨Z2014,Z7771,Z2014,Z2014⟩,(R u114 Z2992 114),Z5436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25706 ok25706)
