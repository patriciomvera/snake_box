import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s31868 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371729708147047514152) (lf 1138821) (lf 1138821)) (node (lf 95669055742090) (lf 141298653528106) (lf 95669055742090) (lf 95669055742090)) (node (lf 12101532535098593321028) (lf 82471291109390) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1941613) (lf 909824986230177830) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 8855401021365870575662) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702673) (lf 765686706262360072) (lf 11879702673) (lf 11879702673)) (node (lf 12322920488879407095822) (lf 1126015363751493646) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 113643749955258445950812216) (lf 945849387618811946) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7822122132367603810436) (lf 9372062999808240975958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465954169010) (lf 801715507442368520) (lf 104465954169010) (lf 104465954169010)) (node (lf 9003002018649834406084) (lf 882786897804951572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145)) (node (node (lf 52231030431759) (lf 81366410862612) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 765688905285812236) (lf 1564735) (lf 1564735)) (node (lf 16846119115) (lf 909809596020375574) (lf 16846119115) (lf 16846119115)) (lf 3539313))) (node (node (node (lf 188425) (lf 9371909852132142661672) (lf 188425) (lf 188425)) (node (lf 59926403915789) (lf 1157559257807093828) (lf 59926403915789) (lf 59926403915789)) (node (lf 6040436811) (lf 107756703236110) (lf 6040436811) (lf 6040436811)) (node (lf 69826572574799) (lf 111057654333478) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 7379535399074901999670) (lf 43433863553039) (lf 43433863553039)) (node (lf 102266796671155) (lf 7231790284410349322248) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 6272568606372032331796) (lf 14027448465) (lf 14027448465)) (node (lf 139105067032763) (lf 945853785262669874) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 819742003801809042) (lf 1157554855733985288) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416622761) (lf 945830695518486536) (lf 12416622761) (lf 12416622761)) (node (lf 14430134423) (lf 1125981278891327508) (lf 14430134423) (lf 14430134423)) (lf 3424553)) (node (node (lf 1351717) (lf 909809593067249686) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 7231925394598193938444) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 945846087204519972) (lf 14832804045) (lf 14832804045)) (lf 7895918111459421437968))) (node (node (node (lf 92919001325701) (lf 9371909854331165917228) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 141304022384744) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1098971775351734286) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663525072) (lf 137447141605414) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10134659219) (lf 9372026953419035902006) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 675614718815289352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119860996235410) (lf 738671709728833556) (lf 119860996235410) (lf 119860996235410)) (node (lf 139105067180221) (lf 107759522349124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 119307280490633) (lf 1157532865769537548) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107379) (lf 76968364195852) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 945838390623125526) (lf 14564368585) (lf 14564368585)) (lf 3506497)) (node (node (lf 3154452519) (lf 1157554857613033508) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 76973196771340) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7748434241857140441124) (lf 14967070879) (lf 14967070879)) (lf 9150503878454858579992))) (node (node (node (lf 1663115) (lf 9297996778346138517550) (lf 1663115) (lf 1663115)) (node (lf 104465417232554) (lf 630578717172793352) (lf 104465417232554) (lf 104465417232554)) (node (lf 114912724033677) (lf 107759522054158) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355885252788) (lf 9224173771055123808298) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46181367611413) (lf 9371900864724097204300) (lf 46181367611413) (lf 46181367611413)) (node (lf 9002857885867424645268) (lf 1062924286098194440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 1125981278890672148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1056895)) (node (node (lf 14698373267) (lf 141298653020174) (lf 14698373267) (lf 14698373267)) (node (lf 4094074925) (lf 7453151215494289850380) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185290) (lf 7453286328980669349910) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3359067)) (node (node (lf 828759099802157192) (lf 129749620146209) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 117111747289221) (lf 1062930883167813646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 945846089083928612) (lf 1810641) (lf 1810641)) (lf 9372080982320913285148)))) (node (node (node (node (lf 9463472261) (lf 9150404808059149271080) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 141298653642794) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 801730896981164046) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 97863917256742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 9150666020136072118318) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 945830694041534472) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 7919697934) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180837560) (lf 1125993373519118378) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237015) (lf 9372081028500401651824) (lf 1237015) (lf 1237015)) (node (lf 104465887019158) (lf 9224173752363426136072) (lf 104465887019158) (lf 104465887019158)) (node (lf 9003002017000365523092) (lf 909808495971876884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833)) (node (node (lf 12819095703) (lf 141297177133076) (lf 12819095703) (lf 12819095703)) (node (lf 8523341883) (lf 945832893064986636) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 9002956946363166375958) (lf 8389369947) (lf 8389369947)) (lf 3473785))) (node (node (node (lf 319511) (lf 7527055302971760164908) (lf 319511) (lf 319511)) (node (lf 97318390292645) (lf 141300801126474) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593524939) (lf 129749620146190) (lf 119860593524939) (lf 119860593524939)) (node (lf 69276749652046) (lf 111058593857574) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 26939175854093) (lf 8855337975369133785142) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 8707529810309797806088) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7748308132271480815636) (lf 16174948553) (lf 16174948553)) (node (lf 138555311210682) (lf 945853786202193970) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 963870386419851410) (lf 76974471102476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622825) (lf 945830696458010632) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 7231862349700968775702) (lf 5973401685) (lf 5973401685)) (lf 3506477)) (node (node (lf 3489988645) (lf 141297311399958) (lf 3489988645) (lf 3489988645)) (node (lf 516145) (lf 801717706868277260) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1098968476816818212) (lf 14832738461) (lf 14832738461)) (lf 9371729694952907980816))) (node (node (node (lf 110511187435657) (lf 9372080991117006307372) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 1157562559026380908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 909824986230177806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 1126029657402867750) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 9372026955618059157562) (lf 1237139) (lf 1237139)) (node (lf 99517816152213) (lf 6567779555349635563528) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610195) (lf 738671710668357652) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445872510601273245884) (lf 111058057232458) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10671595667) (lf 1157554856002420748) (lf 10671595667) (lf 10671595667)) (node (lf 105015911276715) (lf 909804095508955148) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 1098960780235423766) (lf 14564270233) (lf 14564270233)) (lf 3424585)) (node (node (lf 1384489) (lf 93469293232166) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 1098955282677874700) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 7748515306650433257508) (lf 17114587343) (lf 17114587343)) (lf 9372026936926361485336))) (node (node (node (lf 42333143965709) (lf 8855337970971087274030) (lf 42333143965709) (lf 42333143965709)) (node (lf 12752117930) (lf 7453115184498247565320) (lf 12752117930) (lf 12752117930)) (node (lf 130306960629901) (lf 945866977925742606) (lf 130306960629901) (lf 130306960629901)) (node (lf 69827109511223) (lf 8707746001783609655338) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117110136283283) (lf 9372081008709192351820) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 1125974681820905480) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 7748398204264028389396) (lf 134705007206611) (lf 134705007206611)) (lf 2105599)) (node (node (lf 981886983952629906) (lf 111055640731662) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 8389107757) (lf 675616912469835788) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 801723204426416150) (lf 138003542139083) (lf 138003542139083)) (lf 3375457)) (node (node (lf 101166882300040) (lf 8657944614) (lf 101166882300040) (lf 101166882300040)) (node (lf 116561924366468) (lf 1125981278890524686) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105561) (lf 1125990074984284196) (lf 2105561) (lf 2105561)) (lf 9371864810638310735902)))) (node (node (node (node (lf 10000375941) (lf 9371846801737359360040) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1157554858552557618) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 90166933094414) (lf 14564270217) (lf 14564270217)) (node (lf 68177036410924) (lf 945863679390810150) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 112711552966797) (lf 9372080992216517935150) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 1098953083653832712) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 1126029657402867726) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 7453367409167124955186) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447000599) (lf 88519812956168) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639465) (lf 8707745983091911983112) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 8707809040083765051412) (lf 65427317907539) (lf 65427317907539)) (lf 3490073)) (node (node (lf 270367) (lf 1157515274254319638) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 1098955282677284876) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 1062931982814380054) (lf 6241820701) (lf 6241820701)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 9371765739143089799212) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 1157554860700041298) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 137447141064718) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 115456103563302) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 9150512902146787754038) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 6051207670890045292552) (lf 64325524299827) (lf 64325524299827)) (node (lf 5772050515) (lf 9002686729286012026900) (lf 5772050515) (lf 5772050515)) (node (lf 68727329366077) (lf 9224434984231558283314) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 738678858970333196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638576115755) (lf 1098953083654569992) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 738672809643114518) (lf 5973385289) (lf 5973385289)) (lf 3408183)) (node (node (lf 99517145063557) (lf 141297311465494) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564861) (lf 882782500161093644) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 7231889378995314442276) (lf 8523604059) (lf 8523604059)) (lf 9372026932528314974224))) (node (node (node (lf 900803498022609028) (lf 7896026214343152943150) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941189349391) (lf 17247944814) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 97863917256718) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329169461) (lf 134148338384934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1728659) (lf 8855401035659521736776) (lf 1728659) (lf 1728659)) (node (lf 134702591025317) (lf 738665113061720072) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 882786895388786708) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138711704186634616894) (lf 115456103743570) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550643851) (lf 88520752545806) (lf 12550643851) (lf 12550643851)) (node (lf 138001260109995) (lf 76973196034060) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 7231889371298733047830) (lf 51133398278219) (lf 51133398278219)) (lf 3490125)) (node (node (lf 57727649128485) (lf 107756703236129) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 738671705165299726) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 882795694837497892) (lf 761945) (lf 761945)) (lf 9371720694350722990108))) (node (node (node (lf 41784394776589) (lf 7896134300734210031662) (lf 41784394776589) (lf 41784394776589)) (node (lf 3288703017) (lf 630578722004631560) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 1098989367538040846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69277286588470) (lf 9224254835848416624682) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 99516071190661) (lf 9150666037728258162766) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258023) (lf 765686710423339016) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 7453286327881157722132) (lf 134704470319253) (lf 134704470319253)) (lf 3416479)) (node (node (lf 1286173) (lf 17247830030) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9224047653772882788364) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 7748515298953851863062) (lf 138003676356819) (lf 138003676356819)) (lf 3490145)) (node (node (lf 31888924573739) (lf 7919157281) (lf 31888924573739) (lf 31888924573739)) (node (lf 1761487) (lf 801723200399654926) (lf 1761487) (lf 1761487)) (node (lf 66528037642313) (lf 945849385739436070) (lf 66528037642313) (lf 66528037642313)) (lf 9372062969021915398174)))) (node (node (node (node (lf 13221666949) (lf 9150512894450206359592) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 1157562555134066738) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 90167872618510) (lf 1663051) (lf 1663051)) (node (lf 138554573168812) (lf 1098986069003108390) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7527046286980976582794) (lf 9150548929844295155764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3892740147) (lf 6051198663690790535176) (lf 3892740147) (lf 3892740147)) (node (lf 7583965201) (lf 134148338384910) (lf 7583965201) (lf 7583965201)) (node (lf 69277555056698) (lf 882803390882021426) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 100615985504407) (lf 74775448043528) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 9224254817156718952456) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822102) (lf 9003074038853966594068) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3440925)) (node (node (lf 1319071) (lf 141297310810134) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 7453250294686092181516) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 765702099425345572) (lf 14832853205) (lf 14832853205)) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 9371864818334892130348) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 141303082745960) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 945849385739436046) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695761) (lf 129749620686886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155217544) (lf 9150548930943806783542) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339638464533) (lf 7231799291609604079624) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211795902611) (lf 6272631656766815633428) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792886373586534460) (lf 945863681269973060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 119307280507029) (lf 141296639721484) (lf 119307280507029) (lf 119307280507029)) (node (lf 11585104751533025091634) (lf 9224470989938833129480) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384981) (lf 765694402843951126) (lf 14564384981) (lf 14564384981)) (lf 3375425)) (node (node (lf 94569275629700) (lf 1157518573728776228) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105535) (lf 8707809035685718540300) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 8707628904894762926116) (lf 8523604047) (lf 8523604047)) (lf 9371648634557661675544))) (node (node (node (lf 1155211) (lf 7600896323561772761134) (lf 1155211) (lf 1155211)) (node (lf 61027123585067) (lf 141304022384758) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629963) (lf 909834881834975246) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177573347380) (lf 7453286339975785627690) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 46731190542357) (lf 9372062992111659581512) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 882780298319020040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1062930883167961108) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603163838) (lf 9224471030620763357266) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 14698143891) (lf 2550407182) (lf 14698143891) (lf 14698143891)) (node (lf 4094124085) (lf 6051198665889813790732) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195851) (lf 9002776802378071228438) (lf 67626341195851) (lf 67626341195851)) (lf 3391829)) (node (node (lf 89464347826477860678582280) (lf 115454224154657) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5637767237) (lf 882786895388639246) (lf 5637767237) (lf 5637767237)) (node (lf 1827037) (lf 909817292601770020) (lf 1827037) (lf 1827037)) (lf 9371900838335818137628))) (node (node (node (lf 112709673787531) (lf 9298086850338686091310) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703081) (lf 666607512983814152) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806795) (lf 1062964968028782606) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528440393833) (lf 909820591136653354) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525670533) (lf 9372081013107238862932) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 9224137723566407106568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 801722105451659284) (lf 134705007206597) (lf 134705007206597)) (lf 3547567)) (node (node (lf 10537312397) (lf 17247944718) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 7453223273088327909388) (lf 16980091061) (lf 16980091061)) (node (lf 16846151899) (lf 9224254824853300346902) (lf 16846151899) (lf 16846151899)) (lf 3441009)) (node (node (lf 96218878664843) (lf 137447611514918) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535120437257) (lf 82470351585294) (lf 44535120437257) (lf 44535120437257)) (node (lf 65978214719560) (lf 1098971775351734310) (lf 65978214719560) (lf 65978214719560)) (lf 7600842277067709333544))))) (node (node (node (node (node (lf 1204357) (lf 7379517376979811090472) (lf 1204357) (lf 1204357)) (node (lf 102266125508746) (lf 1157554858015686698) (lf 102266125508746) (lf 102266125508746)) (node (lf 12101460473106039078920) (lf 1125982378402168846) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930637) (lf 945853783786012710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743109) (lf 9150548926545760272430) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 801715503818194952) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 129749620686862) (lf 14027448523) (lf 14027448523)) (node (lf 113643749955258445145505848) (lf 9002956957358282653738) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7822230218758660702340) (lf 9372081014206750490710) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855785096552530070) (lf 8707664918298619166728) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8117540287063797563540) (lf 8707745989688981749780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440913)) (node (node (lf 10551816850933027094542) (lf 81372517810196) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228341815) (lf 801717702841647116) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 945838392099880982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408249))) (node (node (node (lf 319497) (lf 9372026945722454507560) (lf 319497) (lf 319497)) (node (lf 90671650296583557193433100) (lf 141300801011786) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 111055640772622) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 1062960569982205990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863667727) (lf 7527109351664846848054) (lf 43433863667727) (lf 43433863667727)) (node (lf 100067639189650) (lf 7453151213295266594824) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027432137) (lf 6567716511551922028564) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 8707809056576439468082) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 963857191877664914) (lf 141296371875848) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622745) (lf 8707809033486695284744) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 738672804811276310) (lf 14967038103) (lf 14967038103)) (lf 3457321)) (node (node (lf 29140078370853) (lf 945838390623084566) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7748434228663000907788) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 90166933110820) (lf 16980353237) (lf 16980353237)) (lf 9371657637358869921808))) (node (node (node (lf 110511187370117) (lf 9150666019036560490540) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 141303082762348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 93466407550990) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663525040) (lf 129749754937382) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1220755) (lf 9372062982216054931510) (lf 1220755) (lf 1220755)) (node (lf 101716973740197) (lf 9224047651573859532808) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130453138) (lf 8707601874500905631764) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445872513900345131196) (lf 9003074065242245660740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7969822190145161576596) (lf 1157536164304470028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001394393267) (lf 765688905285615628) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 82470351716374) (lf 16711885013) (lf 16711885013)) (lf 3522881)) (node (node (lf 3691323431) (lf 90170758905892) (lf 3691323431) (lf 3691323431)) (node (lf 1515681) (lf 1098955282677825548) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 801730900605157412) (lf 14967038159) (lf 14967038159)) (lf 9371864807339775852568))) (node (node (node (lf 13624500363) (lf 9371783754641110941742) (lf 13624500363) (lf 13624500363)) (node (lf 11812593834) (lf 6272523563778688778248) (lf 11812593834) (lf 11812593834)) (node (lf 130306960629957) (lf 1098986069003108366) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554908508340) (lf 7453367404769078444074) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 46182978224149) (lf 9371927886321861476428) (lf 46182978224149) (lf 46182978224149)) (node (lf 1499191) (lf 74774172975112) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 6567806583544469602324) (lf 119311307530437) (lf 119311307530437)) (lf 1056893)) (node (node (lf 14698373259) (lf 97859890585614) (lf 14698373259) (lf 14698373259)) (node (lf 4094074909) (lf 666609717644263436) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 7748434234160559046678) (lf 121510733439179) (lf 121510733439179)) (lf 3391835)) (node (node (lf 101166882300068) (lf 129751030005798) (lf 101166882300068) (lf 101166882300068)) (node (lf 116561924391109) (lf 81371242594318) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 9002956954059747770404) (lf 2105565) (lf 2105565)) (lf 9371720695450234617886)))) (node (node (node (node (lf 10000343173) (lf 9371765736944066543656) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 945853783786012705) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 882795691481792526) (lf 14564270277) (lf 14564270277)) (node (lf 68177238007884) (lf 1098976173398310950) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 95118293049477) (lf 9372026949020989390894) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 74773770125320) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 129749754937358) (lf 5436465225) (lf 5436465225)) (node (lf 140754200232120) (lf 9003074050948594499626) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 30238650343447) (lf 9372081032898448162936) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 7453367386077380771848) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 9002920916466635718676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375385)) (node (node (lf 14966579351) (lf 1157554856539291668) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 76972793577484) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 945838393039405078) (lf 6241869853) (lf 6241869853)) (lf 3506553))) (node (node (node (lf 1179963994568507400) (lf 7600842279266732589100) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 97318390292621) (lf 1126010965704917025) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263389532298) (lf 7382286350) (lf 113263389532298) (lf 113263389532298)) (node (lf 69276749652014) (lf 1126010965704917030) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 44531361898509) (lf 9150485880549023481910) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 666607519023661064) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 675621314945531924) (lf 14027399313) (lf 14027399313)) (node (lf 139654822838458) (lf 9224317890641246437426) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 13745439023113) (lf 141296639524876) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9224317867551502254088) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 7453223278585886048278) (lf 5973401673) (lf 5973401673)) (lf 3375413)) (node (node (lf 3490021413) (lf 1157559254720086038) (lf 3490021413) (lf 3490021413)) (node (lf 499769) (lf 9224173754562449391628) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 90167872634916) (lf 16980353181) (lf 16980353181)) (lf 9371765723749927010320))) (node (node (node (lf 110512261177481) (lf 7822230230848925761582) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 134148204118049) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 945853783786012686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 134148204118054) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 9371864833728054919240) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7231862342004387381256) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369429) (lf 9224110708565712601108) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089087) (lf 111058594103370) (lf 2089087) (lf 2089087))) (node (node (lf 10671595659) (lf 141296640311308) (lf 10671595659) (lf 10671595659)) (node (lf 138001528610995) (lf 945832893064790028) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 82471291240470) (lf 16711884953) (lf 16711884953)) (lf 3457353)) (node (node (lf 22542605918217) (lf 141298653020198) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105505) (lf 76973733691404) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 882795693897973796) (lf 14966972575) (lf 14966972575)) (lf 9372062965723380514840))) (node (node (node (lf 42334217707533) (lf 9150485876150976970798) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 7748263089678137262088) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 111057654333454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528440148023) (lf 882798992835510314) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86321931657349) (lf 8855401038958056620110) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307680295) (lf 7231889363602151653384) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785941) (lf 9002776801278559600660) (lf 121510330785941) (lf 121510330785941)) (lf 2105597)) (node (node (lf 981886983952629898) (lf 111059332055054) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8389107741) (lf 6272568601973985820684) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 9002812831175090257942) (lf 14832853195) (lf 14832853195)) (lf 3408225)) (node (node (lf 828759099802157192) (lf 17247879206) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430101705) (lf 738672804676943886) (lf 14430101705) (lf 14430101705)) (node (lf 2105553) (lf 801734195516096550) (lf 2105553) (lf 2105553)) (lf 9371900839435329765406)))) (node (node (node (node (lf 11074117765) (lf 9371864816135868874792) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 141299190448178) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 1062939679260966926) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091597) (lf 107759119400998) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6346382602072256233604) (lf 9150404814656219037748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 74774709649416) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 134148204118030) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 7748515314347014651954) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 87421443301523) (lf 1157506477221642248) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639541) (lf 882780301137838088) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 81371243282452) (lf 65426781003799) (lf 65426781003799)) (lf 3522841)) (node (node (lf 270365) (lf 82465922490390) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 76973733101580) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 9224434968838395494422) (lf 8389369933) (lf 8389369933)) (lf 3441021))) (node (node (node (lf 4899282953) (lf 8855337969871575646252) (lf 4899282953) (lf 4899282953)) (node (lf 130303739125925) (lf 141301337931858) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 801734195516096526) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946281) (lf 1098993765584617510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072140) (lf 9371873831031705026614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 29140480991253) (lf 675614713446580232) (lf 29140480991253) (lf 29140480991253)) (node (lf 6040485971) (lf 675621315885056020) (lf 6040485971) (lf 6040485971)) (node (lf 114852675792889672658419772) (lf 1098976173398802482) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107194376) (lf 1157515273583230988) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624193450027) (lf 9003074032256896827400) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901717) (lf 9002749780780306956310) (lf 8120901717) (lf 8120901717)) (lf 3359035)) (node (node (lf 99517413499013) (lf 1157562553255018518) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564857) (lf 9002893890470824935436) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 7453250307880231714852) (lf 6376087583) (lf 6376087583)) (lf 9372062961325334003728))) (node (node (node (lf 900812294115631236) (lf 8855256906177794457646) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026184060971) (lf 141304022384750) (lf 61026184060971) (lf 61026184060971)) (node (lf 121509793849541) (lf 1098976173398310926) (lf 121509793849541) (lf 121509793849541)) (node (lf 68177774944340) (lf 1126034055449444390) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14161436819) (lf 9150548940839411433544) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 9002749773083725561864) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 909808493555662868) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711704186097745982) (lf 1098993765584797778) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14698127499) (lf 141297310679054) (lf 14698127499) (lf 14698127499)) (node (lf 16845856947) (lf 1098955282677088268) (lf 16845856947) (lf 16845856947)) (node (lf 67626206978131) (lf 7453250300183650320406) (lf 67626206978131) (lf 67626206978131)) (lf 3359055)) (node (node (lf 57727112224777) (lf 107760797122598) (lf 57727112224777) (lf 57727112224777)) (node (lf 46184589230149) (lf 81366410756110) (lf 46184589230149) (lf 46184589230149)) (node (lf 761937) (lf 9224254832549881741348) (lf 761937) (lf 761937)) (lf 9371765730346996776988))) (node (node (node (lf 41784394874893) (lf 8043708253324154880046) (lf 41784394874893) (lf 41784394874893)) (node (lf 3288702993) (lf 9002641686692668473352) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 111058593857550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 65978684325942) (lf 7748542331546732412970) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 117108257235077) (lf 9372062995410194464846) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 8707628889501600137224) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 7748434233061047418900) (lf 134704738771141) (lf 134704738771141)) (lf 3449251)) (node (node (lf 10478164998020239958036) (lf 141303082745870) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091067) (lf 738667307253137420) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 882787997316579350) (lf 14967070931) (lf 14967070931)) (lf 3514795)) (node (node (lf 3087368235) (lf 8658010150) (lf 3087368235) (lf 3087368235)) (node (lf 14362984648) (lf 882787994900283406) (lf 14362984648) (lf 14362984648)) (node (lf 66528037642281) (lf 93465468026918) (lf 66528037642281) (lf 66528037642281)) (lf 9372080983420424912926)))) (node (node (node (node (lf 13221798021) (lf 9371873823335123632168) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 141300398358596) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1125990074983677966) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957301805228) (lf 107760058925094) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7527046286980775231620) (lf 9371909858729212428340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3892756531) (lf 666607514191822856) (lf 3892756531) (lf 3892756531)) (node (lf 14027448525) (lf 1126034055449444366) (lf 14027448525) (lf 14027448525)) (node (lf 68177976049722) (lf 9002893911361545863218) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 118208171548823) (lf 909801900177178632) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 7748542312855034740744) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 9224434967738883866644) (lf 14564384979) (lf 14564384979)) (lf 3490077)) (node (node (lf 1319069) (lf 801723200399745046) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 7748398199865981878284) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 801730896981180452) (lf 14832853197) (lf 14832853197)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 8855364991469339918380) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 17247879272) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 93465468026894) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991998988336) (lf 7382827046) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936845490254913676) (lf 9371909859828724056118) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 64325524299797) (lf 7453160220494521352200) (lf 64325524299797) (lf 64325524299797)) (node (lf 119861130461395) (lf 6567779561946705330196) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094462601) (lf 1157518572118163468) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751533025091626) (lf 666609712007069708) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384969) (lf 801723200399786006) (lf 14564384969) (lf 14564384969)) (lf 3408193)) (node (node (lf 98967322140804) (lf 882795691481792545) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548473) (lf 945832894944395276) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 765702103988781092) (lf 14967070935) (lf 14967070935)) (lf 9371720692151699734552))) (node (node (node (lf 11476770955) (lf 8043618181331607306286) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 630578715562180616) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849485) (lf 945863679390810126) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664330421) (lf 7748434245155675324458) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 9372081006510169096264) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 909801896485896200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045637) (lf 81371242741780) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153061709118423230) (lf 129749754937448) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12550660235) (lf 10804838414) (lf 12550660235) (lf 12550660235)) (node (lf 4094124077) (lf 666609713215078412) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 765694407944257558) (lf 67626072694859) (lf 67626072694859)) (lf 3424597)) (node (node (lf 89464347826477860678565896) (lf 115459526115366) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747322053) (lf 909808493555515406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 9224281854147646013476) (lf 1827033) (lf 1827033)) (lf 9371909845535072895004))) (node (node (node (lf 95118293049483) (lf 9371873826633658515502) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703057) (lf 675614712372772872) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330891) (lf 115456103563278) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528440393785) (lf 9224281857446180896810) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117110136348821) (lf 9150666042126304673878) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 7231925392399170682888) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 9224173758960495902740) (lf 121510330671253) (lf 121510330671253)) (lf 3358983)) (node (node (lf 121506572181645) (lf 137447141023758) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 7748371178268217606156) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 7748542320551616135190) (lf 138003407855819) (lf 138003407855819)) (lf 3457393)) (node (node (lf 102815948431499) (lf 141304022384678) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745221) (lf 1062931982679457806) (lf 57730333745221) (lf 57730333745221)) (node (lf 65978214719528) (lf 93466407551014) (lf 65978214719528) (lf 65978214719528)) (lf 7895990182247599030312))))) (node (node (node (node (node (lf 1204363) (lf 7896026211044618059816) (lf 1204363) (lf 1204363)) (node (lf 102266259726474) (lf 141298653577258) (lf 102266259726474) (lf 102266259726474)) (node (lf 12101532535098593320968) (lf 90162503909390) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930605) (lf 97863514603558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112709673787525) (lf 9371909855430677545006) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 882780298318823432) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 7382827022) (lf 14966972619) (lf 14966972619)) (node (lf 113643749955257345633878072) (lf 9224317886243199926314) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7822230220957683957892) (lf 9372026973210245202010) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101167352135830) (lf 9002812823478508863496) (lf 101167352135830) (lf 101167352135830)) (node (lf 9003002018649834406036) (lf 882786898207604756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 10551960966121102950414) (lf 141297176592404) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4228341807) (lf 882782497342275596) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 8707809041183276679190) (lf 6241869909) (lf 6241869909)) (lf 3424633))) (node (node (node (lf 188431) (lf 9372062974519473537064) (lf 188431) (lf 188431)) (node (lf 90673421238059478307651596) (lf 1157554860163170378) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813212455051) (lf 115454224154638) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856700463) (lf 111058056986662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187857) (lf 7822257256844736544822) (lf 1187857) (lf 1187857)) (node (lf 102266662445202) (lf 7748299118475156291592) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948557) (lf 7231799298206673846292) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217658) (lf 945853785665323058) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 963870386017198226) (lf 1157559253780561928) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622837) (lf 945830695921139720) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176150) (lf 6272631657866327261206) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522857)) (node (node (lf 28590255439909) (lf 141297311350806) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325151) (lf 801717706465624076) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1062939679260983332) (lf 14832803997) (lf 14832803997)) (lf 9371720687753653223440))) (node (node (node (lf 110512261111941) (lf 9372026947921477763116) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 1157559260491448428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 1125993373518610446) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663295664) (lf 1099008059235991590) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12013707411) (lf 9372080996614564446262) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 738665108229881864) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 738671710131486740) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 1098986069003452484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7969822190145161576584) (lf 1157540562351046668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107371) (lf 801717702841450508) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 1062931982679588886) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 3691372583) (lf 141298250924068) (lf 3691372583) (lf 3691372583)) (node (lf 2105529) (lf 76973733642252) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 801730901007810596) (lf 17114587351) (lf 17114587351)) (lf 9150539907251877609496))) (node (node (node (lf 1155085) (lf 7600959373956556062766) (lf 1155085) (lf 1155085)) (node (lf 104465417232554) (lf 6567671468958578475016) (lf 104465417232554) (lf 104465417232554)) (node (lf 121509793800333) (lf 107760058925070) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982617780) (lf 7748515309948968140842) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46182978256917) (lf 9372026965513663807564) (lf 46182978256917) (lf 46182978256917)) (node (lf 31339772796967) (lf 1098953083654029320) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 7231889370199221420052) (lf 134704738771155) (lf 134704738771155)) (lf 1056889)) (node (node (lf 837756402579685514) (lf 97865192325134) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 8389107765) (lf 666609718046916620) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 801723204023762966) (lf 138003542139091) (lf 138003542139091)) (lf 3473755)) (node (node (lf 96768365985928) (lf 141303082745894) (lf 96768365985928) (lf 96768365985928)) (node (lf 112163609419908) (lf 1098959680723648526) (lf 112163609419908) (lf 112163609419908)) (node (lf 1810593) (lf 9224317882944665042980) (lf 1810593) (lf 1810593)) (lf 7895990176750040891422)))) (node (node (node (node (lf 11074084997) (lf 7600959370658021179432) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 945853786940391474) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490495625) (lf 909817289648668686) (lf 13490495625) (lf 13490495625)) (node (lf 68177238007852) (lf 1125997771565187110) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 112710479093893) (lf 9298276001523035996206) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 1062924286097997832) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1099008059235991566) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 1098971775352291370) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 141303619682337) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 7748515291257270468616) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 909808496508747796) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 14966841503) (lf 141297177182228) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 1062926485121449996) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 9224317875248083648534) (lf 6241820749) (lf 6241820749)) (lf 3375485))) (node (node (node (lf 1122313) (lf 8855220876281263800364) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 1126010966175072330) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860459298954) (lf 134148203528206) (lf 119860459298954) (lf 119860459298954)) (node (lf 61580100878382) (lf 115455700910118) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 26939175854089) (lf 9371846809433940754486) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579221) (lf 9002677715489687502856) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 8707538824106122330132) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 1062947375977168946) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 1157506477490077708) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 1062924286098735112) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 7748371183765775745046) (lf 8120901719) (lf 8120901719)) (lf 3391797)) (node (node (lf 99517413531813) (lf 82471291199510) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 7748515293456293724172) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1125990074983694372) (lf 6376087639) (lf 6376087639)) (lf 9371864802941729341456))) (node (node (node (lf 110512261243017) (lf 6863008546213539004462) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 134149076582510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 97863514603534) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 7919747110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 8855365006862502707272) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 7748371176069194350600) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995625029) (lf 765693303332323348) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243729007) (lf 1126010965705162826) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12550643859) (lf 1157559254048997388) (lf 12550643859) (lf 12550643859)) (node (lf 16845889723) (lf 76972793380876) (lf 16845889723) (lf 16845889723)) (node (lf 9150562459341049888920) (lf 1125982378402299926) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3539273)) (node (node (lf 57727112241189) (lf 97859890626593) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 9224470992137856385036) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 882795694300626980) (lf 17114587295) (lf 17114587295)) (lf 9372080980121890029592))) (node (node (node (lf 42334217805837) (lf 8855355985369596788782) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 630578721601978376) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1062960569982205966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975031351) (lf 9002893906963499352106) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339658901) (lf 9150548944137946316878) (lf 99516339658901) (lf 99516339658901)) (node (lf 65425170161715) (lf 7453250292487068925960) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319301) (lf 9224137730163476873236) (lf 134704470319301) (lf 134704470319301)) (lf 2105593)) (node (node (lf 981886983818330250) (lf 141300800765966) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 12685107381) (lf 7231799293808627335180) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 9224173760060007530518) (lf 16846135515) (lf 16846135515)) (lf 3440993)) (node (node (lf 1400875) (lf 134148203528225) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 82465922400270) (lf 1695945) (lf 1695945)) (node (lf 1712289) (lf 882798990016725030) (lf 1712289) (lf 1712289)) (lf 9371909846634584522782)))) (node (node (node (node (lf 13221601413) (lf 7896134297435675148328) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 1157559256599134258) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 90167335747598) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127393965) (lf 1062957271447273510) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7526974222789667537028) (lf 9371765743541136310324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32439284441139) (lf 1125974681820708872) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 7919747086) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 882803390479368242) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100615582834835) (lf 1157507576733286408) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639529) (lf 9002893888271801679880) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 1098959680724336660) (lf 65427317907479) (lf 65427317907479)) (lf 3375389)) (node (node (lf 270361) (lf 88520752676886) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 1125976880844161036) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 82471291830294) (lf 6241755165) (lf 6241755165)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 9371846803936382615596) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 1157559258746617938) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162635) (lf 882798990016725006) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856946225) (lf 115456640434214) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82209907429036952849072136) (lf 9371900852629469298742) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412517) (lf 6272568599774962565128) (lf 64324987412517) (lf 64324987412517)) (node (lf 6040502355) (lf 9224047658170929299476) (lf 6040502355) (lf 6040502355)) (node (lf 114852675792889672658288700) (lf 1125997771565678642) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 76968364351500) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949035) (lf 1062924286769856520) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901705) (lf 738672810179985430) (lf 8120901705) (lf 8120901705)) (lf 3391803)) (node (node (lf 810742502202318980) (lf 90162503909409) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564849) (lf 9224281840953506480140) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 7748398213060121411620) (lf 6376054863) (lf 6376054863)) (lf 9372080975723843518480))) (node (node (node (lf 900812294652502148) (lf 9150404811357684154414) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 25841409253391) (lf 1157562559563251828) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 97864454127630) (lf 130305886871749) (lf 130305886871749)) (node (lf 68177774944308) (lf 137447141720102) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 1220629) (lf 9371909869724328706120) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 765686706262556680) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 945837291111497748) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578693311) (lf 9003074072938827055186) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 14698373277) (lf 90170758299662) (lf 14698373277) (lf 14698373277)) (node (lf 16845856939) (lf 76973732904972) (lf 16845856939) (lf 16845856939)) (node (lf 67626206978123) (lf 7748398205363540017174) (lf 67626206978123) (lf 67626206978123)) (lf 3457359)) (node (node (lf 57727649128457) (lf 111055640772641) (lf 57727649128457) (lf 57727649128457)) (node (lf 5100863557) (lf 765693303332175886) (lf 5100863557) (lf 5100863557)) (node (lf 729169) (lf 8707773020082839044132) (lf 729169) (lf 729169)) (lf 9371846795140289593372))) (node (node (node (lf 86321394720907) (lf 8855364992568851546158) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703085) (lf 630578722541502472) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 1126010965704917006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69277219209270) (lf 909820590197129258) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 117110136316053) (lf 9371909876321398472788) (lf 117110136316053) (lf 117110136316053)) (node (lf 65425170161703) (lf 765686710825992200) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 801722104914788372) (lf 119311307415701) (lf 119311307415701)) (lf 3482023)) (node (node (lf 10478164998020239958028) (lf 17247879182) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058221) (lf 6272631652368769122316) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 8707745990788493377558) (lf 138003676356811) (lf 138003676356811)) (lf 3539297)) (node (node (lf 3892674603) (lf 17247944742) (lf 3892674603) (lf 3892674603)) (node (lf 1646665) (lf 909809593067159566) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1062942977795899430) (lf 62129453998121) (lf 62129453998121)) (lf 6420241649148895789096)))) (node (node (node (node (lf 7231862348606289805445) (lf 8855401018067335692328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 1157554859760517188) (lf 59926672416781) (lf 59926672416781)) (node (lf 5235114059) (lf 93461307244558) (lf 5235114059) (lf 5235114059)) (node (lf 138554371571884) (lf 1126007667169984550) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7527046286980976582788) (lf 9372026952319524274228) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816619602099) (lf 6272559592575707807752) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 6051207677487115059220) (lf 14027448521) (lf 14027448521)) (node (lf 69277487677498) (lf 7748542335944778924082) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 118209782161559) (lf 1157540562082611208) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 909801898902110216) (lf 12416639129) (lf 12416639129)) (node (lf 14564384919) (lf 1125981278891261972) (lf 14564384919) (lf 14564384919)) (lf 3522845)) (node (node (lf 1319065) (lf 801723205701484566) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9002776796880513089548) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 882795691481808932) (lf 16980353243) (lf 16980353243)) (lf 9371630615761105649680))) (node (node (node (lf 324281165013975049) (lf 9371873825534146887724) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 103915460010125) (lf 141303619682408) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 1062942977795899406) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279995991730552880) (lf 134148204068902) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936845490254913672) (lf 9150566945342316298294) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 64324987297813) (lf 7748308125674411048968) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380739747986) (lf 7231862348601457147924) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067245757) (lf 945863681806843972) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119307280507017) (lf 1157522970164740108) (lf 119307280507017) (lf 119307280507017)) (node (lf 11585104750433446281258) (lf 675616911396028428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16711885015) (lf 882787994900414486) (lf 16711885015) (lf 16711885015)) (lf 3440961)) (node (node (lf 98967590576260) (lf 882795695575695396) (lf 98967590576260) (lf 98967590576260)) (node (lf 1548465) (lf 9002956940865608237068) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 9002776810074652622884) (lf 14967070927) (lf 14967070927)) (lf 9371765728147973521432))) (node (node (node (lf 13624254603) (lf 8855274920576303972398) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 5460866824533992112136) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 107759119400974) (lf 130305886871693) (lf 130305886871693)) (node (lf 138555110105300) (lf 8707664936990316838954) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 46732801187861) (lf 8855365009061525962828) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 945830694041731080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1098959680723795988) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754602934462) (lf 134148204118120) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 14698143883) (lf 8657354766) (lf 14698143883) (lf 14698143883)) (node (lf 4094124061) (lf 6272559594774731063308) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 9224137731262988501014) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3359063)) (node (node (lf 97318121808009) (lf 115457378631718) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713432342661) (lf 945837291111350286) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 945846088681275428) (lf 2105567) (lf 2105567)) (lf 9372026939125384740892))) (node (node (node (lf 112710479093899) (lf 8855392014166615818286) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 738665108095483912) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534031) (lf 1098993765584617486) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528440295513) (lf 945849387216158762) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136283269) (lf 9372026971011221946454) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 7453286321284087955464) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 7453367392674450538516) (lf 134705007206549) (lf 134705007206549)) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 141304022384654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091053) (lf 738667312084975628) (lf 16980091053) (lf 16980091053)) (node (lf 14698569931) (lf 909809595080851478) (lf 14698569931) (lf 14698569931)) (lf 3482023)) (node (node (lf 837765199746654346) (lf 1157532867782803498) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166948361) (lf 82470754238478) (lf 48933166948361) (lf 48933166948361)) (node (lf 61579698176040) (lf 1125993373518610470) (lf 61579698176040) (lf 61579698176040)) (lf 8855220874082240544808))))) (node (node (node (node (node (lf 9799024772) (lf 8855256902879259574312) (lf 9799024772) (lf 9799024772)) (node (lf 1417261) (lf 1157559256062263338) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 765702099425329166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 1062947375842476070) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293082253) (lf 8855419035764380090414) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 909801896485699592) (lf 11879686289) (lf 11879686289)) (node (lf 122059751022794) (lf 134148204068878) (lf 122059751022794) (lf 122059751022794)) (node (lf 136905641107641) (lf 1098971775352242218) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7822230220957885309060) (lf 9372063014101892137072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954168982) (lf 801715508381892616) (lf 104465954168982) (lf 104465954168982)) (node (lf 9002984002601856041108) (lf 909808495569223700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490065)) (node (node (lf 86441664369572614550765582) (lf 1157522970701611028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 909804095509151756) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 945838392502534166) (lf 6241869901) (lf 6241869901)) (lf 3449251))) (node (node (node (lf 319503) (lf 9372080988917983051816) (lf 319503) (lf 319503)) (node (lf 90673421238059478307602444) (lf 141300801060938) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 6979633166) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826438094895) (lf 1098989367538040870) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9346855575561) (lf 9371783759039157452854) (lf 9346855575561) (lf 9346855575561)) (node (lf 102266796662930) (lf 666607518621007880) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027432081) (lf 7453160227091591118868) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663316666) (lf 9002956961756329164850) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386419859607) (lf 76968028651532) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 9002956938666584981512) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 6567779563046216957974) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 2953117733) (lf 1157554856673509398) (lf 2953117733) (lf 2953117733)) (node (lf 516153) (lf 8707664920497642422284) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 90167335764004) (lf 16980353229) (lf 16980353229)) (lf 7895990169053459496976))) (node (node (node (lf 92919001391241) (lf 9372062976718496792620) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707655931444491223180) (lf 141303082827884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 882803388063301646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011597390000) (lf 129750291808294) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14161191059) (lf 9371864826031473524794) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 6272631650169745866760) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369477) (lf 9002749779680795328532) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445872513899808129212) (lf 1126007667170394180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822190145161560200) (lf 141296640262156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845873339) (lf 882782497342078988) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 82470754369558) (lf 16711885001) (lf 16711885001)) (lf 3408201)) (node (node (lf 29689901285415) (lf 1157559255659610148) (lf 29689901285415) (lf 29689901285415)) (node (lf 1450145) (lf 1062926485793112076) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 801730901544681508) (lf 14967038111) (lf 14967038111)) (lf 9371909843336049639448))) (node (node (node (lf 24740957921293) (lf 7896107279136445759534) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752126127) (lf 7231754255613330292744) (lf 12752126127) (lf 12752126127)) (node (lf 130305886822541) (lf 1126007667169984526) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511255) (lf 882798992432857130) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117108257235091) (lf 9372062994310682837068) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508531) (lf 74774709846024) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785989) (lf 7453250299084138692628) (lf 121510330785989) (lf 121510330785989)) (lf 1056881)) (node (node (lf 981871590655541386) (lf 141299189956622) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 4094009373) (lf 9224038646573628030988) (lf 4094009373) (lf 4094009373)) (node (lf 14832853203) (lf 8707664925995200561174) (lf 14832853203) (lf 14832853203)) (lf 3539291)) (node (node (lf 101166412497032) (lf 7382286369) (lf 101166412497032) (lf 101166412497032)) (node (lf 116561655931012) (lf 81371779465230) (lf 116561655931012) (lf 116561655931012)) (node (lf 1777873) (lf 1062939679395774500) (lf 1777873) (lf 1777873)) (lf 9371729702649489375262)))) (node (node (node (node (lf 13221568645) (lf 7896107275837910876200) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 141299190399026) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399305) (lf 945846087204503566) (lf 14027399305) (lf 14027399305)) (node (lf 61579966644268) (lf 909834881834975270) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 112711552835717) (lf 9372062977818008420398) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 74774172778504) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 129750291808270) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 9224471008630530801706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 5838675991) (lf 1157502079175065608) (lf 5838675991) (lf 5838675991)) (node (lf 8120639543) (lf 882780300735184904) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 945837292588253204) (lf 65426915254355) (lf 65426915254355)) (lf 3424537)) (node (node (lf 999903581619609750) (lf 1157559254585868308) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228243487) (lf 76973196230668) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 82471291781142) (lf 8389369941) (lf 8389369941)) (lf 3391869))) (node (node (node (lf 2751602697) (lf 9150368781461153497132) (lf 2751602697) (lf 2751602697)) (node (lf 103915460059301) (lf 141301337882706) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593516682) (lf 7919157262) (lf 119860593516682) (lf 119860593516682)) (node (lf 69276682272814) (lf 1062964968028782630) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 44531361898505) (lf 9371864823832450269238) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 9224038644374604775432) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618231379) (lf 675621315348185108) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084845) (lf 1062947376514039858) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210772) (lf 1157507577001721868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487979) (lf 74774173515784) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401625) (lf 8707601875600417259542) (lf 5973401625) (lf 5973401625)) (lf 3424565)) (node (node (lf 95119098552453) (lf 82472030093334) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788214909369626001440) (lf 882782499758440460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 6567806592340562624548) (lf 6376087631) (lf 6376087631)) (lf 9371909838938003128336))) (node (node (node (lf 756688309946753156) (lf 7600878309163263246382) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1433647) (lf 141303619682414) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1062947375842476046) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528305913909) (lf 137447141654566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466515) (lf 9371873840927309676616) (lf 1466515) (lf 1466515)) (node (lf 101716973625493) (lf 738665112659066888) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045651) (lf 801722100888158228) (lf 64327672045651) (lf 64327672045651)) (node (lf 69826975227967) (lf 1062960570653573194) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14698127507) (lf 1157562552583929868) (lf 14698127507) (lf 14698127507)) (node (lf 12550824107) (lf 1062926485121253388) (lf 12550824107) (lf 12550824107)) (node (lf 1794139) (lf 6567806584643981230102) (lf 1794139) (lf 1794139)) (lf 3391821)) (node (node (lf 57727112241161) (lf 141299189956646) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 675621309442588686) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 9002893903664964468772) (lf 778329) (lf 778329)) (lf 9371657643955939688476))) (node (node (node (lf 41783321034765) (lf 9371864819434403758126) (lf 41783321034765) (lf 41783321034765)) (node (lf 3288719377) (lf 8707493781512778776584) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 111058056986638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69277286588502) (lf 882798993372381226) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 117108525703317) (lf 9371909873022863589454) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 7748398197666958622728) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 7231925398996240449556) (lf 117112149942421) (lf 117112149942421)) (lf 2105585)) (node (node (lf 981886983952547978) (lf 141301337702414) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 12685107373) (lf 9002686724887965515788) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 7453367393773962166294) (lf 122610245066955) (lf 122610245066955)) (lf 3473761)) (node (node (lf 32438747504683) (lf 141303619682342) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761481) (lf 765694402843820046) (lf 1761481) (lf 1761481)) (node (lf 9445732885817342951584) (lf 909820588183601190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9372026940224896368670)))) (node (node (node (node (lf 11074183301) (lf 8855364989270316662824) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 141299190513714) (lf 59927477723179) (lf 59927477723179)) (node (lf 972891882211803272) (lf 1098968476816801806) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138554573168844) (lf 107759522054182) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7527046280383705464964) (lf 9371864822732938641460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3624304691) (lf 5534689829625983565832) (lf 3624304691) (lf 3624304691)) (node (lf 5436416017) (lf 137447141654542) (lf 5436416017) (lf 5436416017)) (node (lf 69277555056730) (lf 8707746006181656166450) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 118207768879251) (lf 88519813152776) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639513) (lf 882780301674709000) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 1125981278891212820) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3391773)) (node (node (lf 270353) (lf 82472029437974) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 6567806579146423091212) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 9224470997635414523926) (lf 8389369885) (lf 8389369885)) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 7600977387255553949740) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 115457378926674) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 909820588183601166) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856913457) (lf 1126015363751493670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82209907429036952849055752) (lf 8855401025763917086774) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64324987412501) (lf 6567716504954852261896) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 738671705299648532) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672121417788) (lf 8707809066472044118084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 76974471299084) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455804051498) (lf 1098953083654619144) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901657) (lf 9224110709665224228886) (lf 8120901657) (lf 8120901657)) (lf 3522875)) (node (node (lf 98967590600869) (lf 90168610832420) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 945832894541742092) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 765702103586127908) (lf 6376054815) (lf 6376054815)) (lf 6198808653873847435288))) (node (node (node (lf 900812294652559497) (lf 9371765740242601426990) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810471) (lf 137447141720097) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1125997771565187086) (lf 112713566560397) (lf 112713566560397)) (node (lf 65978550091828) (lf 7231925411090868355114) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 29139004497941) (lf 9372026963314640552008) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 801715503818391560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158293) (lf 81370840088596) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754603163870) (lf 1126015363751723090) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 12550660243) (lf 141298250317838) (lf 12550660243) (lf 12550660243)) (node (lf 9224227824150620029098) (lf 1125976880843964428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 8707628897198181531670) (lf 52232909905995) (lf 52232909905995)) (lf 3375445)) (node (node (lf 57728185999369) (lf 111059332055078) (lf 57728185999369) (lf 57728185999369)) (node (lf 5637734469) (lf 801722100888010766) (lf 5637734469) (lf 5637734469)) (node (lf 106390194915959185433296928) (lf 909817292064899108) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9371864809538799108124))) (node (node (node (lf 95117487743115) (lf 9150512897748741242926) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288670225) (lf 9224002615577585745928) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 115455700910094) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 9002920928561263624234) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 9372026969911710318676) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 9002776794681489833992) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 9002812830075578630164) (lf 134704738771093) (lf 134704738771093)) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 141303619682318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 6567779557548658819084) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 882787997719232534) (lf 14967070923) (lf 14967070923)) (lf 3408241)) (node (node (lf 3892690987) (lf 137447141064737) (lf 3892690987) (lf 3892690987)) (node (lf 57729796874309) (lf 945838390622994446) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 93465870680102) (lf 66527500509225) (lf 66527500509225)) (lf 7379481348182792060968)))) (node (node (node (node (lf 122889) (lf 9150548923247225389096) (lf 122889) (lf 122889)) (node (lf 33538124849165) (lf 141300398407748) (lf 33538124849165) (lf 33538124849165)) (node (lf 6040420427) (lf 97859890626574) (lf 6040420427) (lf 6040420427)) (node (lf 1135039063399170220) (lf 945866977925742630) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43432789811215) (lf 9372062981116543303732) (lf 43432789811215) (lf 43432789811215)) (node (lf 837769598330101906) (lf 6567707497755597504520) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948559) (lf 675621310516346900) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140443) (lf 909824989183164466) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118209782210711) (lf 141296371826696) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 9002920909869565952008) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 9224470996535902896148) (lf 14967038163) (lf 14967038163)) (lf 3408159)) (node (node (lf 1319057) (lf 1157522970835828758) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 9224137725765430362124) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 909817289648685092) (lf 14832853149) (lf 14832853149)) (lf 9371648630159615164432))) (node (node (node (lf 110510650499205) (lf 9371900847131911159852) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 17247944808) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 93465870680078) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279994892218925104) (lf 7919697958) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674638256168252833928) (lf 9150666024534118629430) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93091568025198314593337380) (lf 675614718278418440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117661972979858) (lf 7748371182666264117268) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067180253) (lf 9224317900536851087428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 119309428007063) (lf 882794047046451212) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916399648939) (lf 738667307118739468) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 909809593067290646) (lf 14564384921) (lf 14564384921)) (lf 3473729)) (node (node (lf 30239724216359) (lf 141298250874916) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9224317869750525509644) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 7231925407792333471780) (lf 17114587355) (lf 17114587355)) (lf 9371846792941266337816))) (node (node (node (lf 1400971) (lf 9150422825756193669166) (lf 1400971) (lf 1400971)) (node (lf 104465417232554) (lf 5534653800828964536328) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306155323589) (lf 1062957271447273486) (lf 130306155323589) (lf 130306155323589)) (node (lf 138555110105268) (lf 9002812842170206535722) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 28589181566997) (lf 9298086866831360507980) (lf 28589181566997) (lf 28589181566997)) (node (lf 9002857884217955877012) (lf 74773770321928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 81371779612692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105473)) (node (node (lf 14698373279) (lf 17247289358) (lf 14698373279) (lf 14698373279)) (node (lf 8389107771) (lf 6567707499954620760076) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185298) (lf 7231925400095752077334) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3424599)) (node (node (lf 101716168319113) (lf 17247830054) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 81370839941134) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 8707809048879858073636) (lf 1810649) (lf 1810649)) (lf 9372062967922403770396))) (node (node (node (lf 112711552835723) (lf 9371900848231422787630) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 74769340940296) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 115456640434190) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440295481) (lf 8707809052178392956970) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6641530511650192507012) (lf 9298276023513268551766) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855785096552530070) (lf 7748434226463977652232) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134704470204565) (lf 7748515297854340235284) (lf 134704470204565) (lf 134704470204565)) (lf 3375377)) (node (node (lf 34636696838159) (lf 1157507577538592788) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091037) (lf 9224110704167666089996) (lf 16980091037) (lf 16980091037)) (node (lf 16846119123) (lf 909809595483504662) (lf 16846119123) (lf 16846119123)) (lf 3506545)) (node (node (lf 102266259734699) (lf 1157536166317735978) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259970569) (lf 1098960780235292686) (lf 57729259970569) (lf 57729259970569)) (node (lf 65977744687144) (lf 882803388063301670) (lf 65977744687144) (lf 65977744687144)) (lf 9150368779262130241576))))))
set_option maxRecDepth 524288 in
private def p31868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d445687bd09720f6c0a3850b0086001c77b807f054e07ec78245d59436137c06a86e90dde23040d2880b04f21bb4461831501d6180436f85e907960f147c686850baa14dc31f87bd0ef2051c379802d0e42076a50dc4df01aa1bbc3758619040e03ac37486ed118623141e283bf0c92193444a82db05c2034c1538f15065a07d450044df8dd21bb446181a510160c5425686eb01d6231436f84df14353d662f583cb07923d627c6c6e90dde230413c86ed11860c5437586170c3203ac30086df0bd60f2c1e487850f121bcc37a87790e4618fc0ed8499005a1eac7acc089017d137e32585330b1e1a1426f8f590f05286e37786eb0c2e10c407586e9116a2624277879387b2286a0d2c6ef0dd6186410380eb0dda07243c9865f055206923c9c6e90dde07243758619040e03ac3c98f7d912a06960d681a5137d1e4e37486ed11861bac07588c50c9a28f2075c6e90dda230c37788c10dd617cc4058f8b0f261ba437688c30dd6231437788c10be6202c1e286191e9a22543268f7d01d51e4e07586e90dde230437688c30be222b42f9880b01a60a9c15186ef0dd60f241e286190c2e06b40f58045000e07ec03f8f5281d71ba437788c10dda230c2f888ad0be6202c30086eb118a1b7c1e483c51f1a3e3c14986190c2e03ac1ed88b50c96163c51081eb034206b444a836506260afc35c872f0f0e1e4a510c6e90dda230c37788c10be2103445640eb8dd21bbc46086ed118617c445685f310161bac46285eb0bd2178c1e283bf0a02105c51088b5008a01340d6864b05c2031407581008e271be43894f8f9f1a1ba437788c10dda230c2f888ad0be6202c30086eb118a1b7c2f183cb078a0efc30c86171e9a2254326836514420f3c23383db116a14cc2c786b90f261bcc3ad84e101aa037451ac17d0fa5288637486ed11861bac46288950c9a28d437788c10be222b42f9880b0bd617a42f185011442105c45a84d5008a01344c78107020602444864f8d8dd21bbc46086ed118617cc40586eb1f1718647c4c6ed0dd60f241e2865f035a078a7c3c2d50cbd3e162cb81769e0b1bac37783c9077e281e12186189383280c4a482111381271e37786eb0c3124362f183cb077e030c0be48578dd2178c1e583c5077e24344c7817d0fa6215c0038f05138e0b845038895056628547c0c34f053d3c1637485e907960f14782800d116a051c06c87bc940f281c4a686e907920efc7c089c6921b1ba437788c10dd6231448686df07920efc06a80eb0fa6165c1b581730e361bdc3ca86b90c021814418824d0492005c7c1c05f000d03ae37481791f0a03ac7c187bc9f0b215c0034f838dd217ac1e583c9078a002c00b8925017e1eac01a81e110153e06121821110613df67be88571eff0344003485793de1ba41e483b900be281c4bb825f04aa215a7bec6e90bd2178c1e583c5077e3df400680171e0a004c0a3898f02fa22d43de80d90fa53df64f78a150dd20f241e283bf138e0b6444a82b3131e002c49281e10396202a7bdc353019e0a9a7bcc5eb0bd2005400484169eef1bac374857f0d453dd615e81aa9ee7081c0f94f718dde1bac30b47998dd217242f746d18dca14b42d685d682a305440a68006812f016404b46958dc2161434a85d70da21e643b44f6f8e5a0b027b2c059000d05ae2a0850482d305ac0028168928316f47b58f64927f24fc4a083cc9edb0f6c2d0846c8c8f1bbc3234f6b8b32166c1f44f698e760eba7b3c6330c593d9624e840b0bdd3d5e7ab83ae9ec706b40f54f6185de337a7afc05901253d7637c87749eb7175c38b87910ed53d663c887588ee31bdc3b885d68ea3164c304822708961ca43b987509eaf1ce43ccc79b0f313d563c8872c92670b041d7872d0f221cea1d5c5330b2213843ac875b0de21bcc3c187190d0a0eac0bb4931926624c41e64f53850a0dd40d682429ea306740a285e907993d3e0bb82c10e321e1c3974f4d835a0dd416c4f4b8a82128c7a4c3db082d3d1e2d386c8939327244e583cc9e8b15140a2c19d02893d0e3cd87329e830d44102477b8f221c5a39fc3af0ef61df439f4f3f8dc61b9c3064f3d8f221dda79dc0c5000d1d763cd875c8ea71e6c3a94eed84ae3bb2448c6ef0dd61ba4448888b0c0621ba79cc5eb0bc6001c007800908e93cde1e483bf003600541264f3584aa07da47dc6ef0dda23ea799c52102513cc600681b89e5f003c1f24f2d801e001a795c017000d22fe37786ed0bea17dc45f48fb8bea17dc47d487d8c6621f2794c43107b13c9e00a845707d13c9626284b29e470cb47704f2189a612ca78fc019000d3c5637786eb1e2903a607480069e3b1bb437584b3098a197401389769e23005c7884f1b8be628ea78cc64d05313c5e00d83e89e2b08cc30c48b18dde1bb437488c3117e18844584f1384ae07ca788c0c1000d3c3e22a86169e1b07340d44f0b85e23bfa784c015000d3bce77986169e0f005c0824f058bd2178c00b801b0a153c0e00381fb03793c0600d81ba9dff0bbc4d84efd89da197277dc2f105353bde37686eb078a0efc32f8ef705ad3be615a82989def1bb437584f10cb93bd615b82989de710c420f4ef18cda223a777c6ed0dd60b2c32f4eed84ba2582775c439083d3ba60e481c69dcf032c0034ee5843207d2771c52109853b8612b81f69dbf125413c85f50c79) (ReplayFast.packedGroup 6 0x193444a80f50a16286c16d8f3701a622cc15383e500fe07ec1244f058dd21bbc46086ed1186100445685f101d61bac46288310c0a28e245ac0650dd21bbc46086ed1186100445685f10a6a125436f83170d0a1e143798705032a1c0c3e980870f5609ec05b470580ca1ba437788c10dda230c20088ad0be214d437588c50dbe175438286030f56022445748b38bd20f2c1e28ee702851ace32486e90dde230437688c3080222b42f8853501d61bac46285eb0bc628e43028603106222bc359847500ca022404887ab0fa61c1418a83131efa202a359c6e90dde230437588c501d61bb44618401115a17c451c8603115e1814418864908d614d42f483cb078a0efc27f86b300ca0224048807f0f561f4c382865f062a0c5c40587bd035a051c0a182d701963ce2359c6e90dde230437688c3080222b42f889890dd623140758a390c0622bc30288310bd617a42f183cb07920f141df824d049211c40be80630fa61acc3de814702861c8e0648f388d67068437486ef11821bb44618401115a17c429a86df062e035c34288950f1206b437a880b0e4609e401d81da88d71ba437688c308021bac46288b50c9611ac1f38003002a288442b446b8dd61ba446286ed118622d432586ef1182100445685f101d617ac2f183c5077e1acc457846b08ea01740328a21148a18144188089011e02443d587d311660c54189880b112a3d340d68f3b05c11ace30183d11439163e0d682e0880303ac37486ef11821bac462858f115e180c200802d0dda230c1e483c5147217cc0f4880a8b1f100401685eb0bd23d2437486ef11821bb446186b3101617cc18a8401005a03ac37588c50dbe17ac2f485e307960f1445a864b0a66163c34287830de21d64782860510623d643d580350f7a051c0a280d5018213841e7846b08ea017404780069e0b1bac37488c50dda230c45a864b01d628845224a358192001a510c6ed0dd6197245dc05d000d1c1637586e9118a0dac2cb81970dda230c36f870491671bac37488c506d6165c0cb86ed11861b7c32585330e0b1a147cc87828d671004016863b87920f140f4440181d61ba437688c30dde230437588c50bd617a41e483c5080217cc405863b1242105c0f586050c0620c445781ad07b62254332864d124918ee37486ef11821bb446184010be6202c07586eb118a1b7c51a8f05009a012c02287bd0f56065429b84990d6622bc2c986031442019405b87010e061c1438386f10de61bd437b874f0e1e1dbc3bf84490262175c31d847b11660fac45d8515148d288637486ef11821bac462860301d60f241df894900d201ac3e98831121a3e0c12446b38dd21bbc46086ed118610042f9880b00961eac02687bd008a3c1451a80eb0bd6178c3598a2108e9229e03080068d671ba437788c109321bb44618537032a03ac37588c50dbe019405b87010e061bc437987170e4e1e3c387813301aa3e3c3e9809100fa20c400380d1019e05343028369044a286c50888a7066a1aca7c7c6eb0dd223142cb836b02e9100607586e90dde230437588c50bd6178c7c786050c0620c44578f971f26100423a8065011202443d587d3032e09ec2cb836b034a1c047ccc6f10e2e05d27cbc6e90dde230437588c50c0622bc302883101d61bb446185e907960f241e283bf062a0c5c1898f0510161ef444a81ad028e0514078824d01823e5603f80069f271ba437688c3116a1bac462864b1f2619744924f938dd21bb446188b50a661bac462864b0dbe1a143c486f50e461e1437987030dde23047c78603115e181441880eb07920efc51a81a5049a068451e81db0cca06b440541a580ca02243d5819703493e3e0758a389e0b0c5418b880b009a1ef251ac27904f6202c02587aa880303ac37486ef11821bac46283db075b22bc3018a38834b126405b40eb8dd21bb446186ef0dd617a42f18617034a03ac29985350a6e22d445687bd07b6140428180f50cbd03ae0d286ef0dd6185c07586e90dda230c46285e90bc628d406a83ad0c92192c32688b5112a140407a80fb079e0f6c3de87d3115a06542cb836b08021bc438b817288031ba437788c1092a1d1c20043ad946a035407586010dd21bb446186ef11821bac46286df0bd60f2c1e48f050fa6064c2cb836b0baa1ae41d68315062e1e3c3ca880b0f7a1bc437b87770e3618fc0bb84950932019445687ab009a02fa782ca3501aa1bbc37586170c3203ac30086e90dda230c46086df1e0a1a143c187850f161bc437986f70f1e1de43888f8f0f7a0654099802d1eb21eac7c8c27b093218fa7c7c6eb0dd2231436f80ef01da22d444a858f1f1b0d9435c4f05862e0c4c3de80ed112928d60d286ef0dd6185c30c86e90bc60f2c1df8a1b146a1f4c048817c946b03ac30086e90dda230c37788c10dd6231436f85e907960f142cb836b0d7217543c783ad062a0c5c378880b0f7a1ddc0a3863f009a12544564a1b8dd21bb446186eb118a17a42f186490c96141445a45d586d6165c34286b90ba71e0c26fc7910f1d069637786eb0c2e186407586010dd21bb446188c1118a1b7c2f183cb077e0694405831504f2137c06a8a1b0baa1a143c187850de21bcc3c787790c7e174c24c86b90f560dac0448a348bab17540d084df01aa1bbc37586170c321ba437688c30bd2178c1e583c50a5a14cc29a85371176)) (q (ReplayFast.packedGroup 6 0x1c0c37e86f30e661c3c099813101aa04240678151029e0b5c18188c711c6225c075835f052a1a4c19e4045813a3dc437486ed11ce1bac47486ef11ca0f241e288390c0a28e42f885f31196204c0f5804b008a1eb40fd87d7012e27044868f82813b06c4009809d037205240bf8eef036208c415486ed0dd2239c37788e5013a204c2f986eb11d2283c32e84c504ea1a8c3c2857f145d09d65078a010dd20efc1dc8a4106ae0cd4463417f836208c410386ed0dd2239c37788e5013a204c2f98f710dd623a40bf8a0114721abc52086eb0dd21a94113c32d03e905fe37686e911ce1bbc472809d102617cc51e4149813a06c400981ba813b06c403281a10dd21bb447386eb11d21bbc47286df013a232c24a85f1029220e40d688970c9a1c1451e414984ea18141b482270c7e3cf4393409d836201940d086e90dd623a437788e5013a00b402587ad032e09ec24c80b70e021bc43938149112e06b441c860506d2089a0a4c6e9013a01343e1804b0f5a1bb447386eb11d219340a4409d8362004c37486ed11ce1bac47485e90bc60f141df817f0c921934325889711c206b404e80fb0a0a0b6c02c838781a6001a04ec5eb07960f2405e809c82ff1ba42f583cb079205fc05e87ac857f064c7a7417f8362004c052817f035a025a0bfc6e9032e06c403281a10dda239c37588e90bd20f2c1e2889706ca0c4c0a487c3028e0354160872f0de61c640bc8f850fad052637686e911ce0c4c37588e906ca06c400981a1078a0ee40bf80d70fae01640a486f10e5a0afc1498151000e231c0648295060603aa0a4c6ed0dd2239c18986eb11d20d9437788e504f6065c36f873b075e054400388c702920e1c3f4417f8dda1ba4473853706261bac47483650dde239424c827b032e06c403281a10dbe17741e583b905821cb437887010e1a1cec059812f075e04240bf818f0fd106c60d086ed0dd2239c37588e90dde23942f183cb07920f141df87890be217cc46588130f7a1eb40d881970fa606b444b83650fc605f43eb81e9062600b402687c30a6e035c09982c11eaa1c323f1c6ed0dd2239c18986eb11d20d9437788e50be6204c2f888cb01aa0b0439686f10e1a18ec016804d0f8614dc09947d383621ba437688e70dde23943c485f1119617cc40987bd0f5a3dc437588e90bc60f2c1df88390c0a252452280670fae05f43e7c2d5002e06f20d8c6e90dda239c37788e50f1217c446585f310261ef43d68f710dd623a42f183cb077e1934325889711c206b40d8883903f61f5c07d817c8f7b17ac1e583c9009602fa3d5c9e506021e4e17880ea8f130efc7b883c90dd21bbc47286eb11d228e4302883904921bb44738789147a1934357879314811e8e14b866b09611e4e37586e90d4a0cb41a88299141d1e2637486eb11d21bb47778a0f0cbe197415484c50f0a28bc27687928f0b1bac374829909660cb434986a514811d3638b87910e19175629b85d48e970f241df824d00b609120fdc171040e1814033809d1291021e08480eb021611ac06a830d0dde1bb437586e90dbe178c1e583bf03f619243a587f30fde1fc42f885d50d0a1f3c3c2817d0de61de431f827504f61f8c04387a28e9704242ee83cb0772063a3a4c77d0e951c1637686eb0cbd07ee08480eb021611ac08880d50bba0f2c1dc81fb031e1bbc37686eb0dd21fcc3f787f10fd617c43258a3c8d67004c003446b8dde1ba42ee83cb07721254200c18f0fdd07ee2f485e30a16141437786e90bd617741e583c9077207ec0c787ed0fde12e413a827b0fc61e8c05e80bb00ee0eb6004800683f70f3c2ee83cb0772063c37786ed0dd21b7c3f787f10be2101c31f87490f0e1de20edc6ef0dd20f241e281fb0be217dc0ed882283f71bbc37686e907920f1448385f5104a076e003801b001e07aa0d2c00d000d03ae37786ed0dd61ba436f85e90bc6231446088c3080222b424a85350be211ac35981fb0f7a065418b81a5106209d4302863f0ef21bcc387874901d604cc0ed840681d703ac03286e903f61ef420088ad0bd60f2c1e4802d006e02fc3d540eb8dd21bbc4608401115a125437688c30be21bac46281a51062181436f82750c7e1ddc37887270e2e1acc0758a450c9a22541b481fb0f7a065423583c5077e089c0d082e101f63e3c3e941a58dd21bbc46086ed1186100445685f101d61bac46281a507591bd602d800683b70f3c06a850a834b1ba40fd87bd032a1bbc460870503b6019404880890fa61eac13d81a50e021bc438b8f8e83b71c1437486ed11861bac46286f50c9a22540fd87bd062e1bbc4608401115a17c429a849501d617ac2f183c9077e11d412683cf034206b4203880b0e9a09e40ed87258df21c9237ac6e90dda230c0fd87bd062e1acc37788c1080222b42f88535092a03ac37588c50dbe17ac2f18a450d0a180c3c488af0dea1d2c3828407116a0f3c23a47058dd207ec3de8401115a00b401b8f590f5507ee23586e90dde230437688c3080222b42f8853501d61bac46286df07920efc78281fb10ae035407a80ef112a1f4c1b283130d0a1c143c1824d0de206847b748578dd21bbc46086eb118a1acc07581fb148a180c4578f0508d617a42f183cb078a142c28281431e6e0334003807f10ad07ee78286b308d6100407586e90dda230c37588c50bd2178c1e483c5077e) (ReplayFast.packedGroup 6 0xc4c37589090c9a1e0c38081930dbe17a41e583c50d021a1415f80d501ba051c0a188f7005a010c08a8007030601243d888ad112e02da456c0770dde1ba42498497008a235c1ed880a912f1bbc37483c9077209cc1378845111607e412f4049808e01243e1418387960f1437486ef0dda241c38688390f9217a415f80d502860c4c37589090c9a1b7c3c186810e761c7c1b5819300ee17ac1e4889511fa046c08e87ef01d60e340c183af0152212244ac76b0e3e1bac37486ef1212165c0c980770dda241c36f85eb07960f2433580eb02321fbc2db85d7030a02ac424c0bb0f61045637486ed0dde045448342bf8dd21bb4377890706261bac484864d0dbe1e0c342870d10721f2415482bf0e0a263a08ac117022a23f433580ea8087010c02087c2857f0afc37586e90dde242437689070c9a0aa403b83c9078a0efc1dc88491ea226ac0058665007613fc07388579016001a424c6e90dda1bbc48383130dd6242432682a906d6165c0c9817100ee17ac1e583c9078a04d406080bf0f6201a402288490f8607ac0d082c10e5e1bcc38c8172909317ac2f4841700320f6c08242bf8dd21bb4377890706261bac484864d06d6165c03b83c9078a24b449782bf026a068448781eb03a6208a41cc313032614dc06b812e90630dac3f948278dda1bac77e48138f0e1c3a3ebc0110973030c00341e18e7a0eba03bc1e100ee064602c8a3480ef078437486ef00ee1f241e283bf0322016400380c310261f5c25c80cf05b512e637786ed0dd61ba42f485dd078a0ee477782ff0cba03ac08888fd097214923ebc6ef0dda1bac374889d0cbe1bac37486ef12121bb4483864d0fad204e37486ef00b2078400380c30dd6242437689071026227432688270faf033c3eb482780b2078400380c30e0a204e1e283bf019e0b5a1c7c3c5077e0b6406282e083c301dc1e483c5002600240f08f790df106464cc802712a5060637786e907920ee412a881280f723dc07d889c80ef01dc064807a80ff1bac37486ef12121bb4483864b0c9a23dc07a889c80f701ec7b2407d84b627aa03dc5e907960f140088009028d01de1e483c5077e0ee47a8800900ee001c1e583c50bd2030c0a1407787960f142f4814301aa1bac37486ef12121bb448385dd0772063c3f780770fba03bc3c4807d00f623dc022861f108a192c3048a4480ef064402d80650dd61ba437789090dda241c36f83c90772165c1b587f10e2e1bc439d8077108a01fc411831504e20ebc1c7881280ff1ba437686ef120e013402388d70f6209cc0c040778dd61ba437789090b2e064403287f10e2e1bc4380805b005a0f241dc807700fe1ec40228493016e09bc409c25f1115060637786e90dd624242cb84970dbe14d40c9876b0bae16dc47e873b0e020dac2f483c5016e02cc016803703021f241d78145061e047407548119eb605d2405c5eb0bc6018423647f38dbe17ac2f187170f1e1fc435c80650c0211d23c5c78b0e231dcc38847858bea1e123f8c36b02ed1fb606384be8fd719347c647e989fe19723ebca1513de0f141dc89ab05fe025a3e1c6ef0dd21f0c2f887d68f871bbc37487c311ad1f8e1e483c51ec505fe2f9817e8fa70574003470380320fa201dc03b14410c0e4d38a11078a0ee41818a470dff0bcc075403b8dfe00ea0d8c5e90bba1494381827480771f8407584f1008a1bbc37585e90bba06c401d85250fa506c637686eb1f0d00ee0fd803b0182002c02286ef0dd6185c31d81b104891f861e283b906011f4e13a87030c2e18ea399c13501820492381c6ef0dda1ba439942458dde1bac37482450e0624223d5c06304911bfe37686eb059a197a31dca11148e0f141dc87aa875702fc3d8403b8c92035402286ed0dd61ba436f85eb0bd20f241e283bf0772105c7b8803b1ea21e24060863b0fa61fa416a80f101ea1f8c301890b11b61f8437f88f90be2064c03283d107551fa637686eb0dd2199407981bb0fc6180c30381b110911f8e37786eb0dd224240d882448fa717ac2f484170dde1bb437487d31472241c46b87d78bee208a01dc3c9078a07a42f585e9082e1bb437586e90df21f4c301890b11b61f3441385f100751f4e2f585e9082e1bb43748a39143a24841ff88d90f8717cc40847898dda1bac07780ed0cc91e1601c891e8e971f2c33587c68e671c2430189070cd623f2384c6ed0dd61ba4485866b12051c0e30388488dff1bac37486ef121217ac1e583c9077e02fc12687b5109201ac3038948848b1bbc37482448df31bbc37686e9120e1f2441188d70bee00ee01d891e84eb285c77f89f4848b180c304884483f713fc510414984ce081204ec6eb077e1bb41e282d70cbd025e17780ea81071be43844045813a3dc437686e911ce1bbc47283c9077e01141268097102617cc0a48f790012020c465891f00721eb20a4c149013a3dc402281b18e96001a0a4c0cf018605220bfc035123d052637686e911ce1bbc4728097102617cc507809d137e0f141df898905ae052204bc09d0dda1ba447386ef11ca01141e483c503d6025c46585f1137e3dc41df824d00121d2c00380c3019e262416b8a0f02930acc44b40979ee20efc1e4809d049a00243a586e9000e0194016824503da1bb447386eb11d21bbc47283c50772012c02687ad012a1f0c0cb827b093202dc29b83170dfe))) (q (q (ReplayFast.packedGroup 6 0xefc1dc824d08ea11c442280ab01d224c4109893b00c6045479c8049008e23dc1ed88d6822b01dc064892e81d302ac37486ef00ee0efc1e480a5049a21142f185eb02ee11c41e58067043208843d889b9132202fc031872281571ba43778077077e0f24052824d108a178c2f5817708e20104378878f0dd624241b585970dda241c36f83cb0fd6252435c89c1113a019c3248063071e1ec479c80be814b1bac37781150c2e1bbc37486eb12121bb4483836b00821bc43c785970dbe045430086b90c9623dc32487eb113a0294055800d00ee17a42f183db101603a42854115814a02ac00680410de21d6437586e90dde24242cb80770dda241c2f585e307920efc0bb847508e20f3c1ed88f70c9614cc27080d90f9204540268f390f5606e20c2c063000d060e03b86ef0dd206062f583cb079206020bbc0410de2011438b86e90dde01dc2f583cb079205dc0c0c069109105de37586e90dde242408cc36b0b2e044e0c9817481cf18042f585e307920efc02f8061049202de238824500890296055800d03420104378878f0e4e1bac37486ef1212165c03b86ed120e1b7c1e483bf014a044c073889d0fd6035c30087c9022a001c02f80b70492211208ac3cb078a03542f480c90285044e055800d00ee17ac1e583c90176014a073c1a100821bc439386e90dde06b442280b78dd61ba4377890906d601dc2f583cb079202ec3d8806704e624e4111892b03da0602052c0ab03420104378872d0e2e1bac37486ef12120dac2cb819300ee1bb448385eb07960f243f880af113a212437786e9014a019c0568844815f193418982c0815b00340d680528157010437887170dd61ba437789090b2e064c03b86ed120e17ac1e583c9017e1ec402488f701561924326889d015a1fc40338845035a02bc46b86f901ea02a2057c0770dd21bbc2f583c9079602fc3d886eb1212165c0c980410de21c5c05586490dda241c326889d015a1fc40348045009223dc2f48f48815b1bbc374804911ee17ac1e483cb00ee02fc3d8874f0e2e1bac48485970bd2178c1e280d5015a051c28587c9079e0f6c0228069092602bc22540ab8dde1ba402086f1009223dc2f583c9079601dc05f87b10f1e1c5c375890906d6165c36f85e9078a1ae405580d5028e1f2406b889d015a105c1ed804500d202be122890f035a00d441140ad8dd21bbc1e583c50bd203540a387c901ae22742f583c900ee02fc3d888d70df2011c0d68067108902ae37486ef0dd624241b58597032605ca054c6e90dde17ac1e483cb00ee02fc3d885e9078a051c48980370f91012637486ef0bd60f241e58077017e1ec43c787590e2e1bac484836b0b2e064c37689070dbe178c32585330d72180402187f109c201a41e784750089010e37786e90bd20f2c1e280d501b2010a023c6e90dde17ac1e483cb00ee02fc3d886eb12120dac2cb81930bd20f140bb890f01aa00dc021c1470f91010637586e90dde24241b5819300ee1bb448385eb0bd20f2c1e4870d0152227402087c90a6e0c5c098812f005a036405f88f70f6200d401b882311ae010c0d081ad108a019c20b8273079e0f6c02284930ea1010e1e483c503d5010637486ef0152227437686eb0bd20f2c1e28041028601fc07a865d135501063c180770dd21bb437789070dbe17ac1e583c9015a23f429680410f6202fc024804710460c544a388950d05010637486ed0dde241c05688fd0a5a1dac38f86eb1212165c0c980770dbe010c1d38315061e208c0758041023204d43f785b70bae061c05780ab121d010e3c186e90dde02a444e86ed120e02b447e852d0ed61c7c37589090b2e064c03b86df008601fc09a86810cd603ac08c87ef0b6e175c44a8185015e243a021c73b03261bac37486ef12120dac36f87830dda241c29680b7075e1dac2f483cb078a0efc0a3804101ce003402182e10c921a12073c3cb078a17a40a380a50dd21bb437789070a5a1b7c1df805301ce001c459811505b6192434040e78dd21bb437789070a5a1bac4848597032601dc36f80e70fde16dc2eb8493008a103440540e78dde1ba408c80eb0706056c464404187960f142f481470dd21bb437789070a5a1dac37589090b2e064c36f804d0082235c24b85d70da216dc48287ef02261f4a05bc0770dde1ba42f483cb078a0efc13b827304de208c422888b035a3d4c0fc80b7028e0b5c02088b2816f04d43f140ad8dd21bbc054889d0e761bac484836b032601dc37689070dbe17ac1e583c90236045c08e87ef01d60c3c1c683af015a04d405f87b104ee09cc41187e3108902b637486ef0152227403b85eb0bd20f2c1e483c5028e212403b86ef0dd209dc139826f1046211444580411ea607e400340a98e761c7c38686eb0dd21bbc484836b032601dc37689070dbe17ac1e583c90c9a0c4c41c87c9016e173c29685330a6a23f447b88d701ce060c08d811d0fde03ac1c683af01761ec405480ac830701dc2f483cb078a050c4d580f30076051627f885681cf17a41e583c5022e039c0a140a98dde1ba42f483c5075209dc0548823030e01343f7811b028902b637486ef0dda241c05b853511ae14b447e85cf0e1a20e43e483130e761c7c375890906d6064c03b86df125e046c08e87ef01d60e341d7818704ee02b4411804d121d02de37486ef0dda241c38688390f92) (ReplayFast.packedGroup 6 0x1bbc01b87dd077e01dc2f183cb02fa03ec510407f8dda1bac07b80f90cc9010e37486ef0bd60f241e58077017e1ec40208043124901ee37486ef0bd60f241e58077017e1ec402085e3077e00dc3ee817d007624944a68043814e25da020c3bf00ee178c1e586e90dde00dc3ee817d0dd6242437689070c96193403d403780ee1bac37486ef12121bb448385eb07960f241e283bf07720104084807f017e3d443d887c9006e0114034890f025600d4496882300762534326889d0086012630f82451291010e1e483bf035a3dc412640378dd21bb4377890707920ee41df83c50082042403f8f510f920c5c29b85eb079601dc05f87b100921bac484836b0b2e02ac021864b0c9a23dc44e8f6d11ae1be401b890f015e019c06a858f1089010e05585eb00ee01242f1846d00861ba437783c907720efc1e28041021201fc7a887c9079602fc3d88171124a25340958037006a019c4c788d7104621147b687e3020d02ae2f580770092178c23684710c021ba437686ef120e0f241dc83bf078a0104084807f1ea21f2418b8537079602fc3d886eb12120dac2cb81930dbe17a42ee8649104e1ae43c786f10ed61e0c340852511fa144c28a8945123a02c42eb407f8092010408486eb0dd21bbc484836b0b2e01dc37689070bd6178c1e283b9005a02ac47b807f0f9214dc18b80af016e01147b6847111ae18041838086816f064c37586e90dde24242cb836b016e05d403b8180816f1ba4377802d015623dc03f87c90dd624242cb836b0dda241c29b8317015e035c44e80d50092010408480770dbe17ac2f485e3078a0efc38b871b0de21bdc3a38795016e1924282850b05b60f3c0698133008a0f6c23888d70c02021c35b829d11921a4c48284b711fa04343f7846b02ba076c2034133816e01dc099818308623dc44a441338dd21bbc37589090b2e0dac01680ab11ee01fc3e486ed120e14dc18b80af01aa17a42f18649078a035c44e83bf0a0a0b6c03b83c90c021abc12281830492253c1a7857f0d4d02de38d86f70f2a1c5c37887830dd21bbc01680ab11ee01fc3e486eb1212165c1b586ed120e14dc18b80af01ae227402480770dbe17ac2f183c9078a0efc1dc86850d021ae43008471008a091412681ad104617dc1eb80b7129a24fc77784ed127a1e8c4a240b780ee01242f185eb0c0211c40c18044815f064c099407f8092010408486eb0dd21bbc484836b0b2e064c03b86ed120e1b7c2f585e90bc60f2c1e483c5077e050c03f80f501aa22740b987190e361bcc37b872f0f2a02bc35c81a10c02093405b40ab8dd21bb437789070a661bac484864b00920104084836b0b2e064c03b86df0bd617a42f183cb078a05dc3e4814301aa05cc38c871b0de61bdc3ad879509c21ae41e7846d008a00ec223894c8093010408486eb0dd21bbc484836b0b2e1bb448385e907960f14024802d015623dc0bb87c90286030c0ac41778a66064c18b80d9026704cc3a6817282b30124030810b8016001a055c0490dde1ba405589050afa018402086eb12120dac2cb819300ee1b7c2f585e90bc6042c79685030a020354324803b02e611d438d86010dee1e5435c410b82121bbc37485e907960f1406780c302b2050c3f7810b0f91012637786e901562414020810907920f141df83b91ea21f2402480cf02b21fbc085c10b01d3045407540498dde1ba402480e911ed012637486ed0dde241c1e483b9077e0f1402081091ea21f2418b85370bd60f2c03b80bf0f621bac484836b0b2e064c2f4864b01b201240b986f10e321c3437981330eb600dc27088d7079e105a074c061000e131437486ef07920ee41df83c5008204247a887c90bd60f2c03b80bf0f6202ac482857d01d2235c01b84b3123903f62f485dd0a4903a637686eb0bd2178c1ef85030a0203f432f40ab8082042437486ef0bba0f2c1dc80ab0b661002055c54f00c205c437586e90dde242405588c902da1a4c06780e88157153c0308041021201dc37786e90dd617a42f183cb07920f141df8177019e0d3c0f5814301561f2406c88f7085a07e422a850b1dde281a0f5c54f00c205dc067834f08321bac37486ef12120dac2cb819300ee17ac2f183c9077e03540b987150e361bf437b87610f2a157425681eb049221140038017003211d402341f980c201dc2f585e3085a11d4021800683d7018437586e90dde24241b585970dda241c36f85e90bc6180435c842d0c92192c22a850111ed05de0308041021205c42ee83cb077210bc0bb80ab0186061e0c781668157010408480770dde1ba42f483cb078a050c49680ab0f9105de02081090dde1ba42f483cb078a03540a187c9022a03ac08883f111f904561e283b905fd03a620c86eb0dd21bbc484836b0b2e064c37689070dbe0f141df85610ec21bf438a878d02e61ad406a86490c9a0b6c44e40ab8dd21bb43778907062e14dc375890906d6165c0c980770dbe17ac1e583c902e61c5c378870d0ed604cc2eb802d01620eaa054c4b70a4902962e9868080871bbc3748019001e0f741f088d711ee010c0544047877e0f2412186ef0dd6011430f82451381010637586e90dde24241b5859703261bb448386df078a0efc02086f10e2e1e3c05280470c021fac35c889d0c920b8406a8172808f05dc05280410de21c5c03b86ef0dd217ac2f183c9078a)) (q (ReplayFast.packedGroup 6 0x178c30c8471149210fc02241598dde1bac0b981591406185c22a843113fe28144b0818388fe10720c0c6eb0dd21a940b186a282b301640b9800100c205620bfc3ed07c9056650283c9077e1804124893b0bd6178c4ff8471087e0f940ac83ed008b011437786eb02fe23720acc159140105fe31088370c0a237a0b9c05902e505d643288cf0c4623320b9ca0113fa1bbc37585eb0bc60f241e283bf077224ec03089ff08da10ec30b8a03140a272413086331dda21b20acc6ef0dd6185c501804507920ee450286330c4e098443641498dde2224375888d07920efc3008605049a20ba07cc0f906f603f2099c287017504b62df86dc825721547788882823b128c2cd85ee822b1b9c31e4111895602ea083c65b0b461b1207ec19b02f903ce1e682c3048503c606984c281d30dac35b40b7823a0c7405b40e787820ecc13340d983260d740b940d78c2a1c0a05fc0c709e2130205bc53f0285029651d825713bd01de2f585e307920efc124847100ed025e00886f480d725dc4b8867912f101a602f807e80cf1dfc024c7730e0d011e02c8f7e808313fc00c83e6807f160c21384b8807701643eb40358dda1bac01a803f00761fa404b403f806a010437485eb0bc60f2c1e483bf02fa00fc0648047008a012405d806a808f011c04b40498dde1bac0248044808f1bb437583c5077e01a400383e100360b5c332403f877e178c1e5817d006a010401f80eb008e019c04b811500d31bb437580cf0cba0f84003406787960f142f48143077e178c0be86ef0dd61ba42f583c9008a187c122898b134e25240348067010e02fc490812b0f39021e007840d07c9019e1228a3113161ba42f485e30a06287426a87d900da20fa023c03500821bbc37585dd07960ee40688827012e011430f82451292287421d8a250afa061a01fc3cb078a17a40a1803500821ba4171806701a2209c04b8045048a011c3dd86eb0dde025c30f8045077e178c1e5817d0dd2011c4c58303134e2524777812b025a01a4003801d010e1e9401f8834812f17ac2f189c708e9011e37786eb0c3e0c0c77782a7069e011a033c3cb078a17a40a183bf0bc605f401a8649006e1bb437485dd0a4a025c05280d70c0a019c3ef80b70fb5035e37686e9108e210405bc66b016d019e2f485dd0a4a192401a83bf0bc60f2c0be83c50286025c05286ed0dd2019c4808111138e269a052c6eb0dd21c2405b890280cf14dc1868195006e1ba436f85e90bc605fc2cb836b01fa036435c85f30be21e3c3ca86f10dee1e0c38d868102ea19ac42088f510422354033806d0a061ef41ed87ac812f00dc37686eb0dd21b7c3dd87b90f961f343e3813306d2165c18786050a5a029435c40358082192437686eb0dd21b7c2f485e30bba0f2c1e483c5077e00d412482430c0201fc0be8107000e032406880d70286025c3dc87cb0f9a165c1b586b90f1e1bc43c180e701d60c3c29287c7026614b434040e780820efc1e480350486041c00380c901cd035e02083bf079200d41218107000e032477780e9077e0f241218eef133e3c2c4cc4097877e0f2401a82431dde010403f8107000e032406880970bc60f2c0be82490c02192401b86ed0dd61ba436f85e90bba03c407581110a4a240c48087db01fa035c2f9889b1ea62082078c3bf0792090c073ceef0229025e4bf89870fc2025c4c2407f81863caa01ac0410c9217ac2f485e307960f241df803501aa00ec0618007002e01fc0058019049a02fc236860101ce04240788417006e1bb4374815902921f2c2f887be81e31bb437580f301e219920acc0370dda1bac37486df032a06040bf890b0f6a056446d4181806e1bb437486df0fbe1f543cf8159862e17c40ac8f9082ff165c1b586b902e605de3ca87730e3505660ca86ed0dd61ba43bb87790de21bcc387812f0ba214dc48588310fbd052601b86eb0dd21b7c3ce87b90f9a065c24c827b0b2e0dac31f8f3d0fe503f618b85d481cf039c217857d01fa05162f585e9082e0fca073c5dd07960ee42118186806b01042f585e90bc617741e583c5013a3bbc11987e101d618ec083800701920344073814304ea149402284750e0a06b40998035021b103402a40358dd217ac1e583c9017e00d408687ae806b1bb4374866b022220943d98035122904ce37686e90e95043601b86ed0dd224040bf8820820f06cc38240e7819203440d840b7822226c204ec3c907720274058c34f029102be2f585e3138e209c23a40ad819a3b8a03bc6ef0dd6011430f824500ed02ae2f983150e7e18fa021c40d00a501062f585e307960f241df80e700c2017c05d804102fa010c0228f7100ef1ba41e483bf12920924035c0690f3e01b43d2406980d201ac3e840438bc60f2c030805f0bd60f2405d86ef0dda1bac2388a211eda186432f83c9077e090c7a98eef015a1f8407580430f86277c51f82f1141d010e01b86ed0dd223643d98785104901062f585e3007607ec23640378dde1ba42f585e307960f241df8077006e1f740be890d0086002c02087890076001c40580bb00f710340284041877e01dc2f183cb0dd21bbc01b87dd02fa010c0058041121a1bac484800702a2054c46489050d261a9c52a4043808201dc03d8043129901ee03d80770dd21bbc01b87dd121a0efc2f183cb02fa1bac376807f0156051433240ab8dd2) (q (ReplayFast.packedGroup 6 0x5d6500832d1e69045e51f8a3b07720f2413386ed0dd61ba41e2887b10ee1b343348a41022e213a0abc3b90792099c37586e9078a22141868a3b147e1b340958a41022f0d7418040a380d60ee41e48267008a0f2c2f585e90bba0f14100820502ea07e40f181e9046206b40d780bb1e06055c08b8477014507e60ba8477008a01ac1dc83c904ce07e41f78265030e11fc18a8a23145e0eac217426587de0f141dc8a5113d628ec058830114260bc415f41f982ea0ee41e482670dde1ba40fc81871102188444241f987720f1452889eb147602c41808a1305e209ba0dfc34f040905d602283b90792099c1028201079617ac2f485dd078a05d40f181e91f123c540068231000e02ec13281bf022f0fbc292811700a106fe0fc81be84cb0f241e585eb008a0ee41338201078a078c11880bb03d2003400383ed0447014402283cb0bd20f140648406837f1bb43758a511476293c521867911fe1abc1aa8a5282eb011403583b90792099c10286e90bd217740be827507de14940df817513be28fc12e887b0d9a0d54520417582ea1bbc376838f04c106fe1dc83c904ce01141e289eb1476099411181bf039e073415f8923138a09cc18042758dde1bb440a88eb11da07e478d417d80d60ee41e482670dd20f141f683f102fa277c51d8a3f04ba04ac44283010d9a09d4520409f8f52027c3f3438f84ca0e3c111440780fe050a051c04b0142028c3d043158dda0c521c7c623071d099637786ed04c909be37786ed04dd0f76013806a80971bbc37686e9079617ac1e488711102221444187e50c42027c51d87a7061a17c405e804b10cd0d761a986a4862b0c541ae87ff0be21fda1c6c34f054d01f603e825504ba281203ec07d139507ee02283c9078a078c13981e882fb1bb40be81fa86d3084c0fa42758dd61ba41a886a482fb1bb413a88fb02f90c4e01389ea83f709d446985f3101d01ae03586eb0dd207ec1aa86a483f7109c18941458bd2178c1f683df028a0034005836883630ee41e2830107de14840d8838d057e07ea04ec43107720f1418080450bd6178c4f58a1314760bc415f83f507de3de41ee8475028a3c54005809d080d100636689eb142628cc51382f1080111ae36680eb04c2277c17b89a4884f01ac058c04507920ee40584407931a287c52784dd07a5076e20383b9078a0c0406481b101d6076c4fd86cd13e9076e1dc83c5060206c40ed80291365076e07586cd03b5101e1dc83c50602294c4f58a511426289c178840101a228ca200c0eb0dda156c45e866709690eae2a784b487531abc34d41758dde1ba40ba43a78d9a1a721c7c5f711e10c5637786ed06290e364fd8a41057e286417789b286d33bdc28541f98dde1ba40fc887080d701ac4b042ff842207d213ac6ef06d106c617f899904ea0bcc4e7406b8dd21bac0d886a30a9e1a941e483c50772097c4af89791eee16041a9896f03d60c044b3897505e212d412b806b0cce22c21b4c81d11f62342130c6ed0dd200dc3e182610bea2362186c6ef0dda0c321aec5f30bea21aa18ac8890ffa17dc434431392fa0ee41e2830112ea257c4bc89670d9a1e4a0fdc1fb147d029637686eb0dd2283c4ef80a5066a218c430885f0d1e216c2be8a2f1e323c72186c8830ff617cc44043038dde1bb4374885910c6217c42e884d0cd2188452842bf8dde1bb415f88bf115217cc45542ff84ea0bc417b899e857f1bbc3768807101217c44014277801e3b9a139c00d1dcd020606780450796178c1df8081054909be45b88050be622e2132c817103217c440642618dda1ba43e18824848b1b34317412b8dda1ba409542238dde1bb443b88750be221920fdca3b134a283c36686fe83f323bc31188ea825704ac0fc86690cce21420fcc6e90dda04ac075866b1109076e01489b083630f241dc897d12ea25e413286cd00d63bb44af406b806e1bbc37686eb0dd2223c4b8806b0c6617cc4b98f8b100105f62f8881e82e719b434e408182ca020407b817c82b3004c0dc4077802a0f92022c3c902e60ee402f8265008a056437786eb0bd6178c02c8061128607ac513825b036218642388a251122086403b41b180be05640228061144e05cc0c0c25b1ee501de4168621105501160b9805f02b21bbc37586e907920ee420c81f904ca01640c0807703f6186412281b103b6096c022887b10f21a3c43941b18dd206c441e41fb80b2017c37786eb07920efc12486170862107402f820702e605640fd815384aa07ca03bc17307920f2c2f58059017606041dc805f083209940fc81590dde1bac0a981630446186403b82450362076c022826104b62162130c1ef0d2221e20d8c5eb0832178c23886ef106e20ec41586230361091602c85eb0832178c37786eb0c3211c41e481730772017c132815908fe07ec0d881db04aa20a2111c54f00b2017c37786eb07920efc779824883f711fc4f541f9883207ae2f585dd090d05ce0b9806112d9076e4a58219148506c64a5843f148505ce0b9805f02b20f241dc826512ea016437786eb0c3225cc20c85eb0bc6257c238892b04ae086421f882882e7016402f84190dde1bac2f585e307920efc1248617086205cc23641878c4e189401b417380be056437686e907920ee41328975030225f420f855b12de209c4af897900d6095c366888e808b253c37786eb0bd6) (ReplayFast.packedGroup 6 0x174c10c841d03e630ac05080708bc70b2c2c745dd8d5a1a9a2ebc29903ea175615482070379174e218843f08723c5c5c245d18a26351c28a8b8f0b6f086421f85b703ea107c356832d0a9e1aa22e7c43907b116de10c843f0c2116ce33c86530c0617e2051c0a31b4d163e1a9858d819e0a922c5c01b037914ce21883e48a4b0164061817902d914560098190892710e41ea40a39c86028c346821309260b8c0f981f51e7e145429981ab07160c2c292455d9ef63822299cf7b139914961ac83391e8605d40e881a68a2b3dec70244e181960a9a249c213014607d41968149042607d419685131a8e124c70444ab855206aa249c0cb0356122615482a48147390c051821303ea0a540d540a384261a3405181f2807f166c01f40ab84f202aa079c37501e511ae1c48694821b003c0864043801e010a074c6e301d1109e3728682832f1b8436940b3832e02ca097c195025d04c60ca8130882f1b8c35a44078dc61ae2200c6e30d6d0f7e3a2873687bb1d1438e43cb8efa1d521e4c7870ebd0f163c88762877f1e443a743b98f221cd2015c79b00550ebe3cd8760871f1dd42eb435d8ede175a18ac76d0bad0c4e3b585d6861b1da42eb40f98e820eba015c6fb005502d60cb80b48117022c07c412d8dd204b2083c6eb020d04ce0cf81328223067c088430380360f9a06cc58b01b10afe2518f6c84eb1bac7a340b9833e02e205ec19f017902ee0cf80ba831f06640c742738dde1912137c6ef0c8509a6377864084cb1b9c76f4147833a051a0a1c19d0285098e37586c884c31ba436e425f8dda1a2a128c6ed0d11090e37486da84471ba436c41fb8dd21b5a0fcc6eb0d8d07ae37586c483b71bac361404580b6011205bc19d016d06c6031842e835f07641d7873d0f0e1c820c3c6ad0d51028e109829705560ad4159829705520a6c198832f1c96028c2588673098a19dc33040a393d2279c288850f014615446158251075e061c3a186110e8a1e5c35a40a38966107c051858d04a2061e21884350872061c0d6c3af0bae3d743a1418793a227b44c0817d89fe1c0a0a4c675096a1b2c2a786aa814b052475680a51b8a084c0f940a59b8a084c05241758e720eba0a4c1491bce0bc40ba81c703e6068c14b417582ae3b6a0b9c3af0e8a1d0a0abc1cd1df607bc0d34149816205160138c148257095460a4117805234c2075c027182102c610980af83e602960e081a68147107c25a84210146122428884810ea61d5a051c41f096a12cc21e84390a1e138204ec1cd00fb084c0d3406b853605cc25a404b84c60ed41344045846a080a01bc009032100d61e483c5008a00dc01a81e303d200347bf4035806a02c4035403587920ee4025806b04be00dc1e283bf006a028c03e831507da28241808a171eee0d5c04e8a58814700d41e483b9009601ac12f8037008a17ac2f485e3077e034c03e8a51062a0fb41f7800702ea12fc7bc83df08fe105c514800b001a10ac2858243015d00d61e483b9009601ac12f83c5006a0c0403e831507de04aa01ac3c90772012c035825f006e011437786ed0dd617ac2f485e3077e034c051807d062a05d41f7800702ae12fc7bc83df082e002c006850b048600d430c81170cce052452140a387920ee4025806b04be0fb403e8314813f115c215404b87920ee4133804a810319e4339404b806e01ac022804b13ea28fc528825d062a0fb40ba847f013e28a2025c0370102012c7bb80a280970f141dc804b0601028e01b812b07de148418a8a3b08d6290204fc57d085d0206022820500d6012c04089eb013e0d54051409f93d601141f6809f02f902061dc83c5060200dc03580451eee09740d88a3b1426034425f82f1057e0514003404b808a06fa01bc06b07920ee4133804b0a1a020403e80a5006e0f141dc830103f60c1a04ec335060500de03583b90792099c025808100fa027407583dd0dda1ba44ef89f502ea045c01b41758dde1bb43fc88770be621d208bc6ef0dda199c3108888806f00dc44785f3100103ae035808100fa0ee41e4826707da0c54058c02713bd0276189806a8103012c28683b90792099c02285eb0bc60f141008205010202740f181e91e2a08c40d7800707e6103423a842b01620d540b081da813b01141dc83c904ce08141aa83b9078a02c4180809d010201ac1e482670096143405180a58256009c4fa40a38dda1ba40c3825d13be27d44fd86cd006e23cc2f9881a813b020402283b90792099c102804b0a1a0f1452889eb1466144c4d480b10602284c1788355019203ac5298007025202740af842b0801020602283b90792099c1028201079617ac1e283ed0102078c0f48231035a06bc78180bb04450206022806b07720f24133804b0102009c04fc3c50772277c4fa82610cda1b3415f89fb1e820c02040c04507720f24133820500960f145288a3b04c219b415f834f0601012e1e480450bd217741e280a30102078c0f4800d000e029402580c90a49012e035807d07720f24133809f009502961e585dd077203240c7409f80d60ee41e482670dd201f444286ed11061bbc44086eb03d60fb443385f1147628fc3668a410b021a8a040c06b014601f41dc83c904ce011437586e90bd217740ab83f107de149418a89df147628fc500811708fe288c0ba86a514821b3406480a5054e001c08f8081013d))))) (q (q (q (ReplayFast.packedGroup 6 0x361c2708ea48e971ab43a147278d561a942ce8464828b02843a58145014a07cc10c872703e6085c1068207037206f401381c9038e0bc43a68c6108721b4c1ec83d5083e134c26384cd0916155c5258a4d0db51d3616582d51d32187c67a474b814a006c0a2802903e6081c10c81b903921d040e382e31ef62ea40c88d688e4f004c00b87268cb7196c354474789a619623a2c2f1052d1d0e33c86548e830bc40e3473f8862021a39ec4d319b91cee21f843917091ce616383428e6f15140a142278596089a39acdff05e634f2397c02315fd1cb65db81911b051c9e5d8861f16c91c8e10382c9037902860508e310e1f095463d41979eae065a050c6010e1e0282390c3ff0925089e0de82a5040e089a38bc32103d11c3e12a80a50e1e003438b471f8606131438ec41d096211dc38dc50d07e51c3e2db80290e1d1c6616582a28e2f008c547470f96a206445fe42d185a206ea386c4c50a9e12ca384c4a702651c1e0618cda8e0b030c66e46ff88723082378c4dd0b9d1b7610c807087571074303862c822f034c15340a5814a1b7408b83ab0e0a107420f854f0dfe07dc2ee832d0de218846d180d109861434290867505c60bdc17882a71a4d1bfe20f854f04ae034437f8d9c8e0b0eac08b86dd0872367412b81f30c0e18b423f843918150eae08b86dd0e0a0eac08b870503e6086405286dd0c0207b421886070c5a11fc20d804b12aa2cfc4ab8077081610241348435110d1c1608b86dd04ae096c60240a58dba02946d086dd014a1c060138c0e8dbb045c36e821303e6189421c825b04ae308236ec117042607cc12d82570db91bfe26086fd898a173a37dc5a304c51bbe2e282608daf1aa4352839f02591b2635586a306e6098a232c37904c50c2606982a4860b0c241d9830487db107c2a784c1098a0f620abc2f30535045e0ab80a50d920fb421c86d308ee37841ea83f507e6148408b43ed8d92055c36b8dcd138627142db8b7d002a0fb437d807707ce0fcc232846109c6147c2f743ed88ee0fb437746fb881a1b7e0118ad08daf02946f046c982ae369a275c0c709d6130235ac4ed07d1055e346821302ae10e420f86110c1e0f541ec81ab034e16141b286510d9117a628684c28ae31b5c26044358aca15c42f7415782ae0fbc35a86fd08621b7c04384348b671aa413183b104c110d610984ab013a2cba0abc21303e61ad421a86fd0862055c04386fb07e617a41fa85b28ddb168c35445b39eea1bb426284ef0b651bf670b809d1d811bee27686ed897e1b5e00183e882af11dc1f684210a9e130c00180d307ca055a2d9c5b31a2517a659b863d1db9055e74c8e1702ae3b0221ac0a51c62027476843d386a614921c2c6330bf90ae626b84b082570bcc2e940eb80560c32052c38501d60ae4052812b04ae0eae2ee841d08fe30421c2c2b901d6029409586d7087226ec4de850f0a221bac6e5412b9b9a10e43698477083e153c1c285e9198a04ac0f981f704320cb42928b7c870b10e420f850d095e0fcc1fa83d2814b029415cc0eb0572369c6ce84390dd90ae60758213028a07cc312821303e610e44e8843f170a10d421e81f5065a094c12c8f3f0de60e1415c8cd10756149215cc4b10356132c15c835903590e1621c89d10de6143c3758e12828b180405040eb870a029407581448bbb18cc315841f03ee182c365854f065a177237cc4c50def003c20683e681d703ac12b81f7065a1b5c20e841f08fe153c378863318211bc6305862b0d5a1b2c35346d784ae07cc30386d70c5903ae12b86f10c6603aa378c50d0c5a18ac23b866707e6008c1fa840d0bf22b3a377c41d086210fc1f2801516f9051605281448957072c0d340a5842607cc12b860109560292374c25b03e5100e24d83e4870b1ba46d386ef079e368c6d386f3136e26d431986cf0de20e14375820d042e107420f84790aa2100a379c55708f61082378c67d0bf214c425846ef936e26d41e7850f0a22368c37686eb8c660e14367820d042e1baa376c41d08fe3012375c43d0dd51b3e12c86cf0c550e1631981f503e61834307838504a6164c1af86eb886a100e0d6835d0cfe1d242fc85fb03ae100a374c21303e61804050825b0db9189620e86250c1d1b7e218843f07ca00545c746b584261ad236ec213184e1b7431980870862183a36ecc270c7a29fa36dc2f505d206b236cc3cb06b91b5e20d84b48da710e420e46d1803e2b62364c265082e137c3bb46c7826a1b1600580548d870fd426283e68d731b2c35246b7865a0b8c15344ab8956163a35ac1870d2b153c20f468b842606aa0c3c1f50c220cb40c34689883e12cc342c431098a0fa2340c01b040e1a04341c1c903711a06218860707ca0fd42fe4669803610c41f483e5098a0fd42d9464d8cf2195a325c6ad0c210d0e1a182a48c830d1c3204645856e0a5a321c4a7017919061a683cc8b570b4c0de437f8b560dfc07e463f873a063a053c0a700e118f610985f28c770aa43304623859a163a30fc4390c0b13541ec45f383a6069a2f8c1f50356122619684888bd70acc14b45e989aa12c22e9c2b5052d028e02c8f088143390c71d80a1014517461b782488abb134c25840a18ba20284704855d0b1e0b8c16586730cf2392a050c5d1096213140508d4705e60a5c33982a90cee19e43308e4a814312c42628515171e) (ReplayFast.packedGroup 6 0xd5435447e38eb208043f0c3950fbf09fc16f47dd8b5203f23edc5a501f91f660de832103711f5e00681df03711f5600681df03751f4e1ff83d48fa308c40098159064206f23e6c4a904e51f2e0dc837503751f2611783bd0762099c0ff47c780c610aa239c49b090d11be23985e108dd1f0e2e482608f7f15ec261436f840a0dbc100411d8a7604723dec47f08411eee236861a8f73166c2364099846a01140aa80988f6b114c20583cc8b8f0c6c3da411f873a047c2e3818e8f6b0a141b782de8f670064080461380360de4309810707d11ec630c861b06f2169c0f547af893e0a0c13947ad8c3a18643d5c4a504e51ea625482688f4f14e42e1c5c307991e962bd842c8f470b2c15047a18a7a097a054c53901511e7e19482508f3b0e0c1858f688f370814100836f050e09323c9c45508551e461be861503f11e3e2a5832b028d1e362a581428f13004407f47878a9609423c2c46700ed051602d8201072a080a05ec59b0b42130204ac09b012a0a1c05e4035806a051221ac0350869190601a8640823b00d408e40f3806a03ca2f7c03512810f3601a85ee85bf00d41e642dd85be0eec16e478384e609a4141822d04011dfe19a82988d0717f4341860e8efb07240dd477989ae12ca3bbc35504051dd60e485fe8ee7006c0dc476f83ea182434d41ad86be06b23b6c05f019e05ba3b5c05902f2026a3b4c5f5034d1d8e0318203085a0cb42a7869a8ec300440bc80c302091d7e28984b48eb7096c0fb475980c6080a3abc0630409027e02e809e82b308c40ac467385e619ca1b3c01907c901b60c9836700da2042337c6cd0cdd1d5619a81f68ea70af40d4475189a60f5a3a7c35500891cd633c866e8e3f081c0d346ff846a016c10046fb88761072379c4df06251bae26283d68d9f156c25a46818cf21b34338467d80be0d541024669866a3bea225c3bf0895058e0b180068bd3017422e842a8b6f08440d34535866a0a6a275c31f04bd119600080bb01720a2c02a443d818a105e16482a48757006c1f242f586f60922174c04d064e051a12cc6330c1d094e01180291571085e2bf8752841b19e42fd41b580462c320bacad9004234f2050c0a104a605d411381b5087208342ee8c76841b095c61241b5844e316a0bac0a104a6029412c81b504a60eac050825703e607dc10b8219041a081c11380a50d1a06e401481c9038e16dc17182f505d2001c7bd833901923d0c4cd899d02e90eae0508227014a0eac20b8207043206e40e485b7000e01fc0678dff0c3e333a1d5c6ff083906d60508253014a06d412cc013002e003412c8257004607cc10c8a5d0c3e299a12cc2270dfe107420b821909d62e2a0dac0a104a606d40e48259052602843798227014a0eac20b8207043206f4154829705320bcc0f7843d0192030c39a861f193d10f600386ff00b217745a644178de607cc79f86250872106c4e88e13096a143c37543ab8da610744e889d31c2618cc1c285fb0a6a1baa0dac0a1014a0eac12b874503e60aa410381b4875702841138253014a06e410381f30dfe189212cc2570e81094e05080a507561194129801b040e06e40e48217041a033c0648259141a3a8450586330d0217ec367860b083a107c33f867d0b1211ec23c81ac84b3006c10381b9039209641c2868107ea1c7a12ccd650a2612c42628303081a0084580425388ca0eac05080a50d1a07d40f9825904a6189400d843107ca0fd41f484c5087a3cfc06780c90bd23a8450586330cd217e4306867f06be105a2f4c4b10966144c20d85e91ac911961d580a1044e029400d800708ca081c10c81b9039216de02c8b4d168a18cc2fd85e30cf22d4a232c0a50036001c23280a087570284052801b0b6e1bec10383ab037a0aa414b82f105e6006c003873f8192350a20bc4170e5b137c7b447218a2612c237dc0a5003602840f9862508620f941fa843d087e094c0fa8331065e3cfc2db80070d1a0324390873f0df61cb40108b208e7f029400d80a103e6189421883e507ea0fa42628227096212cc289841b0bd22fe2390c1f30e7e189237dc633070a19a42fc860d039219fc20b81bb0f2e0aa40b9829705e6268a2f4c6330bf2199c31445b7814216dc232c1f304ae11922dbc059014a089c10c83ab1699119602c80a103e6189421f822716810eae00d82070d0206f42ee82a903de0a62113c47f04b60eac0f9418788720fb2050c0a1014a1d442db81870026003400d8a710e422ec20c3c0a501421d44300818703ea07dc10381bd05521d3c232841f0a9e1d540698739044e17a426186fb06961bba3aace0904aa3142232c43908ca1a0430482270e863b123a7c0a5030e175a34fc2a90531061e05280a10b6e180419681870bd2011c5d44465887211922f4c0d3044e0c24153872705c61b5c365869f0bd219d2232c4311d3219a41f484ed1d65061e19680a501421d442db860105261d3c20f854f0d52061c10381bd03720c84232865b0ea70344260474f88721d3c0238bb08ea31d4400985b717811d462db804717811d3e218843f0cd20fa4276804717911d362bf80d109851a0e10386828df71a8c37d84c089d72e143908a60844f034c11344e1850a0922232c37908ca13ac16d414586ea09f41e640a1828a028405281f303ee081c10c832d1776004c71881b90392071c01482e305e2)) (q (ReplayFast.packedGroup 6 0x259e06780c319e125860678e9c92bf03440648d2c92af0324695495581a203246b8493d92aa033449e49559aaa031c650495392a603340608cd492a735040638c9e929f0734480494d8192030c650494b8192030c64f49498442044a4a3c0c301a233524a2c4d507ad250e06880c91b05250606880c91af51e2e0c9819501bd079e0f3878b026109960618264927f030c49f492d81a224b21efc3df0675248e0688922927f0324653493d818233a249dc4d30b9d24e649c80c1019633ca49ccd63018a32a2498cea301963612497c0c91b1124b60648d849257396c0658d54924b03240678d629247030c0648ca89213030c4844921839a16da48fc0c91ad524761108f74922f111c1ec437b86f6080a48ac05100aa0a2c2504111809e044402a490b89aa242a3c0c4d509a63462392c0c916dd09960648caa83b309940ec87250f01244e59d844717c1243e6fa8221170124361d785609217134c6754909819e33ca483c0cf1d4d24160658d70920716042174901856606a2272c4e5097523fe33b85fe91fb0acc345462f8d9618ba47dc0c9194523e615481a891ef030c0648cac91eb03246b4460989a60ad430448f39b86073c6cd488f83a6223a3b4c76907a923c615b80e28c0f17cc30383d491df137476a48ed86a2080a43cc87900a523ae0148abc91d307340e98adc91cf13741ec48e584ea1aa23b4c7690c1d238e40386d68c0f181c2fe48e197ea008454348df839a072c545445180ba11441e684830855190e24284508127024c321809a8337066c0cf809291bb1abc32c48db865a06ac103875888d30e6c01a414f829e026a0bdc01108d205ec04d445b825a1a92228c45108b5221e43888868b8710bc41d85c28a1717642ed850a91b317842f3850a91af0c740a148d3897e234c26148d58742063a467c8cf17ca0acc62948d38b32142a468c207065a1d62467c2b5057a2f5a466c1a907ae17dc32b48b7886222da465c02917f9232606982a2918f095c61c48c5804629f2461c5990b4210b245fc023152122f60118a8891730ad43a248b78a9e218a45ac0cd018e2f3a459c351061122c62bd87a5115f1e9c21748ad80522fba455c50d096122a60118a8c913b153c078489b80522faa44bc02917f522561a7858c8a1300a45fa45078a12177c283489186aa1aaa447c1a90c9e17fa304c3d90cb218240d546958d2a13021b4c33506d12236794842c88b7116c1e6488b97d603045e8488980522fda443cbdd09ba31f2442c05d0af61e9442d845b0d91220e07f8f45020921c626984d517c92166259859587b2153c42c406d8b2a01b2055c6e5015511ae2d8846a909f01744274841891621023cec3590f39026602d809882b30e540ac47b588121ed23cdc0630f351fce3f9842a9043126c438480d863620323b6c4551041105e0678416862f0304085414d800a05320f3c537062d07960f383c103c91dae008876a815316ec0544597869e1db20dfc05f037d03a62cb80e8907f0dec41f4243874a090a3cfc5470f3d1e1e19587868eef017c3bb488181a612fa3c6c32b0f191e462d3879085d31524174408b8b4a022a43dc00700a2030c0648879864e050a250c4a1017521de031842c90eb0df42d181f890e711540434871893a0f92435c00307cd21a613f826690cf032c15148658b3a07aa3cbc28d106d109e009824103710c5e18b8426889305cc3cb8400877f0c4c1df844883ff08cc0ff486380ba10b2430c21103550f7e1ef879690bf1b3433a485d866a07d242dc05d08ba10b242cc43108591c5619d8f430e29215e154866290ab081c10148518ab6107a427c457002a027c21685ef07c9093613e824c909b213466384d51b9d213626984d719790d0606783410549212619f82a5000a080a423c32301ea15140a3484584b618b2420c52b0b6a0e3a41fc0910fb914062a2850089f313cc27c83cc907b1154216483b885a126c21748398d761aa241bc49f04e5184e30d86130c39105e1a78416906b13140824831869e1d62121c5cd048520be269864c905b166c18184a30fed20ae16586629053033c1528319054d0536001814d0135209e159882583560a64103832d0405171e1c981bd0b8e06ea411c40b07cd1e9e24d80bd09861e9c26048218f2616f4216481f8d761aa435283a30259207611081a690370b2c0dd481980ae014400681e2902f135425948158d5e1842408c027122d00c6071803107ad203e1ff83d68b3f004c12081bc849705942cf80fc848f091c1de824a901b0c640dd411584f6126408a480b886610dc18a407788ae01da11fc23f04720b7a11bc237047a0b7a377c39f0ddd041e1bc81069013127c134480783b6098c2ec859d04c21aaa402c59d03f120060fc86628f5f08c44004647893e1ebc10082290466191a401c2330c3520061008203028a05621b9c5a706e51ffe1d183990ead1ff62a3854306051fee1cd83930ead1f0e1d187c28fc7006c03187d9037a06e4101836d0fc50dce3c881f906e6080a3fcc0630fe61f1a3fbc5bb079a14ec29c83028fe7006c1f4842d075615042de8599093a0f323f8c0c91a7504762dd811c8fbf10ec1ea47d1846618720acc013046205643e887df03791fbe2ad84208fd7017c10147e98ab612ca3f0c203040206e40de87d906da1f823efc36d0fbd1f9e1aa816c8fcb) (ReplayFast.packedGroup 6 0x1f86001800504661f8250ecf2117fd280e2ad8f209403007c57447b18f6206f24dec6630cbe26862a1850292c335040658e02928334ec0128c1e925f009c628468b804e3122304c4d509660ab64de83d882e70014412409b81a2026c345892500520ab204dc0d102e61824159809b0d162344159892f10560a5a04dc0d1013523460d588d1053124be4dc89bf1342280a483c0c91b151a2e04d860907a313544c3409b8c1205cc345809b125e258450082ad0b9e137448383d1019e3a82497c5eb10570bbc1798e34855b033c701409b8d16182426a809b0b9e0ab4415409b8c1213540b983d90862111c21c82b30006001407281ab052e05c410382ef01362e1a345c60902e61a2c4a085cf137226fc4a184dd07a224ba4dfc0c91a811a2e30489bf0d1605cc30489fd800a209a4e0c0c91a8d1a2e304868b137f187c4ba496f92de032c517468b8c1213540b982b30b9e1a2c52849a184263c4a304c609111a182449fc0290f5122360678a4a8c132234014888d0c12031c0128bd28c13182444680291321223630489228c9700143254855804e3202333c1cd0c973bec1968855034d182632581730c12199c014851305e61c1444687208ccf252c3338a3f04ca0f442e78987127d223614b86730c77131431d46e1804a256a333c0c91381192e5198b6e8b2b009c64d43d1839a0f42235c0c31999110e3908e28872334fc0658e00855f009c61b426d804a30ba0b9c46b13fa05cc13682ad89aa001430f84b30e42153c446897484db1354002861f0966165441541738c9627f423584d5000a251430f84b109660fd428685ad0a9e0f641f98431088611dc216898f0e4229343198f670c520e4437086cd0cda199c2b082970bf603243b382af055a09b44d08172931f38a401480c91b0123d606788f48c97192c4fe846b09aa187c4b3c005096212cc289854f07b210c42168a4e8c97393406480291b2911ae4fe846b143e26fc50e898f1446144c1798efb065a052442f8a2088d727f42358b7d12ce289c3d4864b0a2610c451e84b492cf289c4b384390c952df64fe8707148329045b7c0c9018632ca325c7a90a2612c426284d30c95295e06780c319e9289e0018005148226364e7894a8e0f033c513446b93fa1c1c002846b131a290452b85130e4212d426284d30a9e10b4218864b8052000c525864b0e09295e3838a331319290601486830a261c8426284d314ad26363d4894d1296095c520471b87ea1c6a235c9fd095a11ac51985130e4212d426284d314ae259c4c680a10ab6289252bc02905e619cc38282970c7719dc31d4a3380521a0e0618cde88d727f438380030f5225344a5893f04ca095c3698f130872107c31985dd03ee11dc23c82070ab618ac34181bd07ea0fec15483f30e8a143452b846b09611c1e0648707005228ca5b2c0c91a6926f62a789bc965f007c5714b218d5a198a580c021004a29fa568cbd3159f007c54d4abd803e2fb22d5c22f0b552a5e5fc80c117bd2a360648bec94b3007c5594a55804a351a529c0c319ad28e60648a3894a303246a94a4f819235fa526c0c91af9292e0618cce949318cc3414a47819e366a522c0c91a49290e0648d369483000c01381f3040e06f4154874501923002518c0c9146128fe0648a32947b153c43b4a3b8186009c0648bce9473030c54b4a33818632ba518c0cf1ad928be0678d4e9453009c5fa4a27818633e2512c0cf018633ea4c6c0cf131920ae0678e9e8c970b2c415864b0379288e0618cc89443030c6654a1f818633124dfc0c9137d287606780c31975286e0138c0c9433009c5fb4a17804e31a250ac02315dd284e56e801f184928460138c4c941f00840148ada94131a8c503c39904c128162d3847493fb03444fe80c913d127f6014802713f9280e0648d549403033c75249ff8f5e08c40cd49fd81922fda4fdc029124927d60138c7a93df009c62549ed804e22224f5c6630cba0c943d049e9932235024f3c7011b4127961fa83f292ff081c4bf49df804a00a460f48578d5a215a4e7cefb05e20cb414b82050552093c77481ba939b081c0fe49cb8cee197a3d4c0cf0f5127260138e00938f033c6b34975819e25d24e2c0271a7d270e6b080d31af527060618cb0937f030c64e49bd886221da4ddc0c91a6526e606480d11b0d26de0138c79019a2fea3b4c44704421da24daccd3018234fa4d9c02718e126c61b682da9357009c5ea49a984ba3d9a4d3c2f719f126960128c28919b137415e88cc93471374674499f879a10d427484ba933b074c480499b87f613641eb49998b02216a4c8c0251849263e0618cb6931b030c671487b88760f62029c87b00a5244e2c0842c91231f0c2c0889090e3244c43883d88d7312b405046438d5a1ae2228c6430aea15a4228464b840e192a4c2c0291309190e21786430859262e33c85130ce526260138be4930f001442c4985804a308a4bfc43104b10f462628633070a17ec0d483d10cee0aa4305897d8d5a19924bcc3ff03a60e1249cc4470442096241fc83f02d1241649c80d3120925b64b680c5019632924b6cd5f018233ba49ccd5f019a3a4a47dc93901a625b23d4c0c311f50a3e13787a9051e0a3402949779ac2033474e4975819235824b9c0cf0192357a4b8cd6f01963a42492c0d1124925be0648d4e92db24e406680c71945))) (q (q (ReplayFast.packedGroup 6 0x6e2518c2cb14610bd614282f4850f0a1c0dc4a4d853a03c452280fb023f047c0b444e989d21302234c31911da11a47a04a4b81ea050a523ce231c1e111c5c34a4581a61302521c06304010dee16581b682cb017c1bd816494831cf47088e1909ae334239eca410e7a3352520c4dd09aa38ca51fc0051e8128ee11782029463171c15245478cc619742a38a25864a097a504c61b0c2e27fe1be89fd8b4607aa4f9c4ed097d22be457842c83a307440d449f18b3214e42dd83cc823b04741f346878d0e152c0928123073a0c0234bc55b0d2d277e41d8799085d276e18c831f0cbd0d5e1ab839702cd04761f4811d0981273e2de83cc938f115c1f249bf9cd609746f649bd84aa096c71849a389a6268a3f0c7e1120526ee16a81ba8b5320ec2d48474812705e404940f7811a03dc3ee456b80c215aa416c82d1e2d16ae00b85aa80f7003c03d491380c2244a481c061120526e61d08266936f05e40b249af850a0df412449ad8d761a8a3d7c05b0f5d264602d89fe931b00a46164987856a23424bac02718e925be3578c2892bf36b44a1c027183524fe23b8724829f000c002814e92471aec30c48918d5a224247ac4d310b12246103861c911b081c0cac6bb0c3903860c9819501c10bde17982f690af156c775464b896613141e8c29910ae1a6a0a6c4ad029a0f4432547f1804e30223f0c8910cf91ea635d86168e0f009c627464b821e1f8217bc51310bd066e3668696829b043c0cd864b05ee135404d87a9096a033c26a814d021228c43f48974829b135447a814d1d3e1c846b0414d89aa00141ec84b3086210ec2ad87071756053410147a9819e1fc2383c207046a069c5c181cd17490bde5128707111a1ea452b851305ed247e18d83068c97033c0cd810f01361f8426a87f1096a135406483550eee259c10388f50c96247c4668d6491eb349c3908dc68fe33abc0648721138d1f8649f888c8c9700a47058f75148d066e067819b021e277a0a7c85b08ba09040a742f785ee217a317c55b102d066e0cd810f0f520f444ba446b804e30ca20dc023150504b641c86a50f5a0ed4096419b819e066a132c2cb0b3d066e087819b09aa25bc47a87f104ae12cc2a7855b03ee0f64518832d083618bc355419b8f52043e0cd802904ca066c235810f0fc2192c0e68907804e31da3f0c19b021e009c63f4265833611ac0878265096a1c02132c09b021e26dc0cdc46b033627f404d810f04ca11ae235802908d6043c3f0888a90171aec40543638cbe1f541b1488b804e30e23f0c46b0336043c4a1894f0006241c4af85d513711df612b877d052d15b626e864c88d7066c06a810f01360f3c235882b1be238d471781570a6a0a5c322832d1c6e0aa471988390d7615b44de446b821e26fa0cdc19b0052043c4c8819a84cb276c71787e11b41066e491810f821e00a44c6826513fa043c0cd826511160bc42358645137511ae0cd809b08d6043c132888b09aa26b44c38956935b12cc77d854f0ab626b24c6c265021e066c01489af05661d1448081cd131926be04d89af16c927060138c06935f0bc426a846b148a19142598efb0a6a26ec2a789ad865a20e4521494d8192356a445c02718310996087888b04ca2904014864b039a009c54b43a5874a0982132c9ad0052253451f826504ae07343a049ad80522dba445c10f033600a4013888a93431aec39585c90d45263e15b864c92cf001440f8204921b0094618480b8cc6197c46189a08d07014414581e28bdb0ad432645e597a603045f6414182820142087c5ed0bca0f4408746298e4236aa2f2c5e50bdb066c4a589c10f7617b439f862907a228f2314c2b309aa0f64259894509620a5c20d866d120217d431445ed8192348a235c0c91a5d0b06103861a833717b4014819b096a026c4d285ec8337066c1e885ed0336106401481a108d6294c16086828f2f009c61d472b8d76282441c4725885e1c162a788168bdb17b41e8819a8cff009c5f745ed9476252a2d8c2d50cc1133635d8662896b00143f08233076e0f1c13382008583144c17987211316055c14b85350ce61334197867f096a19d416085b1121a1caa1b1c54304bd066e0cd80290bca043e26a844309aa1c8426a89f113e638fc4a284b30962266c1ec810f07ee155c2a8843b01c2038c1c7836307ba044a2f2c68314a6144c179872113160a5c33984c5055219dc3308704879310ec5c6419b8136000c00287250792066c76789cf1c450f2639285e507921e5a0cdc0050fc2066c2f687828793135400180050966251425889cf0aae14ac1e483d88f2f135404d894509620fd428683d907e610c421d8a4a8e4b179426a809b128a12c425983f50a5614341ec83f30e4a000c4c78a5112ce175451e477d85521df43a04725886216b4001855b0876292c1e4874505520adc0dd81c90f2e1d04064880b0b3e185c5b886bb0e49202e6ab82571b210f2628c83c9019226b44d7880a949703246a28b690482109c3cb861a947b032469f498d8192363a3ddc0c91a9517962f2800316de25344a58a3f0bab1d142ea8f128bcb000c002898d16dd066e1e78003000a1f8411985e50bda066c3dd406b866a156c0354a339552007c5f04a2f856623422b5c483090a0f3422c856b0859289e21d841e91ff0aa447f866094471d7428c4a21804e2f7250fc02717d1) (ReplayFast.packedGroup 6 0x182a2facde711223dd224ec70306ce12745b741598bea056469e45f5801a17d44c88d388beb003420680870f0a271c2188d451a7e352c0238d41014221446a6414f80ba004c0a7800682b326540a680d11a81011602281590dfd07662fa81d89dc705e47af4edf8022004c16b4a5386a2294c7a04d33890a120c00c8b6f1a661ed41f44a518d760f940ca8a510c2d3b7609a8cc4979300140008bc88117017c0458006906b01cc1ec817110693b6e0e581d319ad3b563ae870a9da301842154cc580020142565ccb31945073e5658dcb039e367254ccaa7198a2a622a5c39d05bd0cae2a5832b04bd3b3e0e581cd15e13b166d48ae503a638f2760c25704ba2fba759cdb51b7a134c6d84eaf837206dc00b8ca899ef0ad432a49a380462b32485c9a312163a0a677ccf319ee134c67740f786ee03da756c0cf024d3a9e22683cc9afb027c4e38f27093a35f274fc02715013a7627684c09783120c5e04a4585aa1f3c4dd8a450cc11e260bc878882ff034c290817f11013a4626184c11c6b147c273c4e70799379e26b82bd0cb136460628019059236422e5c5cb11a9378e09a81209b9b017467a4dc7859a0a8a6e2c02914f5370e164859e9b2b0b241528d918b8e0a8a6c7c0c5024d362606981269b0f0ed40f4479d98be319462c86b918b50b1623f8f66806b0b0c01a429f85f60b1414f433986b20a543ce83b9067115262a485450bce177c1f3846c88a301742284517861a1d7428b4d858b7a126c1e64d8384520b7c1cc83a304093606291848507e535f627c83db0aea10b26bdc447043218426adc35110430a946ad82a69033131440c437180060014688416782de059c1b887dc8afb01842be88ae820b006406282a502a204122f4c85b0bd216f422e8015033e20841f485411ed60f326b8c6790bfd359623f86fa9ab70c643ab87590ff600d216cc31906020ec416c429d853a1b5a525cf0100aa292c18149bb802e26ea6a7c05f102308cc4088203040206f43ec827f1a25046e0a5811b020134de19381e89a6b01842164d3380320f941f3849b16dd34be1ed813500f6015c253807901751d8e1038762831f01640bc8525031e059a696c1d30351022e02f82170afe1ddc1aa808b02d91f9e03085810fcd1dbe19a876e9a4f15ec2604d25887e205268cc0cf054a20a401a446980be3dec234889499e30c6c16f47ed8192229a077c3b3076203bc0a180fd006e051a1c4c48b07111a461a586ab073e0a9a2b8c5bd090d09ee6598cf1193d0456273857080cf0454033827a824f049c38c462189e21fb22dcc28d0f990e5e00183e4831f0e5c0c7416382c2058a1c4c5b50901065e37383890c421a442dc819684f7126413d425184a207940f482850f9d26f661289bd1be1344e1b6839505bd194614c84b30ca21a6a688c793107a17bc0cf4cf989c60f323f2c5810fc933d622b87f299e30bcc7b04cc99c960ad47044cc795ae2b9415a8ac491e723cc0e581d31c09330665b81cf198133160e68a9a99670bbc1788cb2997f2dbc1f34cbb804e310a658c46707d121364268dc91bc6137465f4cad804e311a4d1c9a31cca135c672490b921639b23c0cd030f023442655c211171909ee13d80b499530ef41e082da994f031c650c01909de0472526c57f1ef629342c744038b7a166427183cd0bde100a1a2c005097d05fe09181290a8a05fa0b2c34502c93276319862a95a7030409a8122959332745648ad3056e2a6264ecc9d160a0af454f4c9d856a0acc5564be19502016c52d4bc989da0472563c0170b8d047608e84be9463301c00f8ac6824f049c518411d824e04725b7c12716dd2a5e0938a9693bf049c4ef45c3824e170a457c127115d11a6093846893e3049c4f8456b824e15aa3d7c1270f5d267e093899e88a3049c22848b1824e22c227cc12709f1213e093884e846f049c11b423f824e08fa416c1271059171e09385c68f4f049c3d347f7824e1fda0acc12702b11f8e09387e28ff3049c3fc47b5824e1ed23f9c1270fe500d60938034886b049c21a4641824e1902079c12701e517be09385ee8f33049c3cc43cd824e0f3216fc12705bd2f062268bc1000210aa5e0c409089a0f925ddc12708aa0fa41f18001081610243b6883d079a16745d4c6170c3a294614487cc939f08e414681b8858318c4160499580123d92099c0bb026629424adc12302ff0c740a340bd824e0334007840d0a420fcc0bf83e7015a02f424d84e3139d254622a879300020f92225c44b06251b860058100824f2544370812692a300a40934911865a0e9a093c127132a254240cc3f50605204611981b8878f0ad40d443c386a20a9a0cec4d5122d049e1e1812703390f0e1e1802712210f0e408895a822f0b8c1968116876f0bc4322419f88aa0f920cec3c3033e0f1c0ce8818833311fc12d8244824f0f0c0cc83b7033a0fbc091812701960c025bec32d05492dc60478f94932b009c01289949223008c4884811803e20425b7c4f509f60f32522c3290e630a140f445658b421412143c3b90e61015e00d81dd050e015a0edc1db04c615942d18a44900b076c40284e903f12d9619188c88a7f14fc2a284be949715145254a978a72168c1e64a5787360e541d983b1054e0b5a2b0c3e50a050f1618983c50ac1294e00282a494a30a0410044b9801612e2527c22903ba)) (q (ReplayFast.packedGroup 6 0x21145c18b910cf224d434a81ad09621934329850d0a1e144415482b11e0207246b885fb07ea12541f98593068506b65248819171221145c18b91003619e449b8935098a13242678f17060610c41fa8d710bf2072413c81bb16820aa420e82970caa0a64246847d05ce0bb40d646959722292440c8b89108a2e0c00d84190fd21a5426281c906060fd46b84845949220645c48b91108a2e542ad877916b60b2478081c91ae20fd41818f47898a1fa2422ca4910322e2400d8b911ea2144c5b480cb000e3bcc2348845170129265c88f47172a29247bd874b0b1d3d4604082e31ef529265248b829e8f2e445248b831e8e2e242ad84b30ab61de45ad8019098a0fa47a4c43110a129265c88b73056a322c32686f914c120665c88f471706106400d8819172a1a540e48d7107ea0c0c26284ef0c9a0adc5ad4695837606e434a8207171a08cc42e8b8090332e447a38b83194e29245ad8f01056e072432688191ae13d1e0698f470036329c08e8b5b098a3d243264f4781a62dcc7a884c51102143404082e305460aa46968f4714c13d4632682bd19422d6a7a7c02516d13d36119858a9e930aa415e88c906122dcc00d85c694932e441548a489e8f003c08e4a498c9a131410b4695970e0aa434a8b8500361934262830307ea3c5c2188a49171d1a5632684c509ba10e44178b5b1712031c34a4b0f94460c1a422cb8f04b611fc5c58f67171a10743748431040e2114318861a839f103402041cb961e073c0e581d31c25330661c80271be123be0138da08adf08841098b9a88b315bc660444f88b2113c1e647818f0223bc75b84d71d8523be26a88ee9e8b1b446104f3f804e323279ec32116e523a647481a88397072c0e74f3b803e2b124d6c793168626b46034f39896239fa79bc02718bd3ca60138c5a82ef008c5954119859a0a92074c0e902ee0462599c01f16653c9e1f3856507c93c760658b6d80522db278dc02315f53c6670e855b1c213c560138b4a9e171b3464e488f87fe223c40746e1826a1b822b1c56f0ac633e444040fb81f61f6a1a1c47708390c860138b3e80ab04d476e80550516078c190814b01fd076e06981db06f20d0a082c2cd020903de001800106a6163c489858101ee05b2784c50d10bd22c603080d111613c16030858102dd0d9632b865306ca1002371c6e30dca194a781c0091175024e00880928e970aa43a5829c8e1302243844eff86fa185412645178b6a14ac28b4efd86360c844644ef78cc618742628f28936f01644db4ef380b22d02778c6790ce1272e35689ca9ddf1a2c7004eed983e3ba600f8ad6960b008c5824edf9dbe2c060148b009dbf3b7c5f68ee3804629ea76fc02714b3009452c4d95804a350a514c0291451362e0148bf09b0f007c6134d85819235d26c1c207132135f60148d6e92e300a44b84973805225ca68cc21913212416014890499df395c0658d50937f009c5ec492d8186040a3ccc14d1259095612a8799184109564df825504b6385a660c5630799322e15a8d2c89d7197c331854309d52a660138c348b232d2c1088c0e87bf1a4c1ef84008327064c2c8830c949f005c0628d948237000408d4a4b801e292a0c7c0c3031d065e1af81968e5719243954a3b80ba35f2194c22f1b05094619482508c27184c2c54a25801e3462511c3b31b0d15f6068857c820b13fc082478981861e22503c0111dc5273e0678f80853f032c14f438d819e0e322dcc01b139d0e960068a4e867f0cfc51d43838b9a0e92091c0c902450d663c284670482109c2dc861a866f00340c242f9800e014402e846485030884255414580960a040a28266850f0e0c1ac829505f20a1c19b42f9852a0be23c9c7930422084c5a749ad8422088461e47fd84223c4a3ccc79918c11ece17882f31a8d1e6612b8c348e5733bc26b84dd1d25079e17782f103cd1bce10c8f128dcf13dc080460398de009c71245478b6a151a19cc3830671164e2c986e70c061bcc20045df804e2faa2dfcd8b05e2358a2cdc25504b638ea2a3c52b09161336511830c82c3322c5a8844718c104b62bc83cc820304b408084cd0d761974192816086eb1714503432b935a171439542d78d5216fc352423b893636143cc89ac82ab0a7436b83930601040635d8617099a1974192825f0656151c0aa823b1206040211dc6bb099a0a747bd41558d76151c266865d06560c9412f861704761aa421181010dae3dea080c4cd025a0dd435d865d064a05541b682411dbe024416b80c3020108ee11d86bb0cba1334192825f0bb6281a11dc6bb0cba1334192825f0a8e185c4d686bb0d4a133409683750cba0c942c083530c82055411d836c88db2a6476d8cc086db177c2f3846c851b0a241394161851209cc2f3825e82ab010418182d6825b1aec09686bb0cba0cac14684cd0d76197430c8195064a3bb4252816102aa1ecc774428d86a6065426686bb0cba1864777836d064a0b5c51287fd0b361294139828d084e16042364eef864a3bb612f85db0e553ba62cd816102aa1604080801108d9289635d865d144a1332587c1cf161e073456c45698b7a15a424183cc994303146504de79d2215cc1e64d19882a0c0c2a28050938f017c1a781bf1a32080a32dc57f042e163c1a9865a8f272cfc10c8c12893b11543c9876d0939264621f8258870b0fd41c2460b8c66) (q (ReplayFast.packedGroup 6 0x31ea047c0c90b02240c48987a71115021604280b91226115c1cc408d8052177a042c0b90b02240c07b8085090a063c7ab40858172244c22b8999006e032404881e5093602140e581910096095404787f504263cda042c0c90122244c21885811332240c02e8451032214740258809011e0214046829102da190409f8125063e0f8224dc0c9012200dc7a843e187aa0f641fa84c50a99024648987e701221dda0b3c0150bde01da05cc16707c2244c22a80b9004e30543c98f1287c302e41ccc91300c20e642188027181618145e84399818609a6013810b1189059e05c87e5138103de03080cf01ed02e633f85c912261f94481849b00c20a4c1cc804b1e5a02e476f80611226240c242847d1e5a1ed422a84530fca091c24d85810a3a14dc003826903ca059c1f0829107061a1a364c0c91e59172633f89030b02018477f85c91b150e664898903090a1ed422984550936160443584f907321b2277fc91308a61154481849b00c2160406480f70fca3cb412380b9090a012c29b800708fa1ed40b383e10a3a0e0c13481e505221a1e36486ab0d0e19042a683230cc119fe77f8f5b1dfe00a433f8027167a1ff45fe467f920601842c0814d090a3d2433f45c9819e17226c5c0271b1517261a98f790b921aaa7bccf7b06a618fc0b74f4986aa19f446a816e9dff3bfc3f28f489dff01844898eff1ef20c5c7aa4f7d804e2a3a7bcc431004e3de43028b3a9ef3009c1088f130c0a2f8a77fc91308621f947a88317004e18145ea441b804e106a3f2c7e5122503de07b80068fcb19f43bb8eff0fc91256102820304fa099c1d884949987009c605484d99861314080884c9eef08640a94eb3898a04047594a7d804608060138a7c811302241004f7195260c5c6004f6f804e2d127b6c5c50d9131e65a5844718f13d8e63b892116953d860118a8a840305141004f5f80463d760138a849eb700a44004f59839a20727abc029004e2fe45e7894f17e13d5601180271ea72a3c3fe8a5a9ea3008c74f4f49804e30d4799cb470ffa3182797c02717bd267e109815292cf004445d486380c6218a472c6bb05c1230e0608096910b008c53548639ab60d444768f41018a09f413380e707621fec24a82a112ce0b82264c90117b911d624285750361108e3df84c90a3e146c22743f187e212ec461847508463b7a2edc57b08a2221442d88630bb60e62272c57b09ca10bc41d83f1090a267a272c51b09c90e6613083b10732239276ec4f1094e014476f48ad804e22f2264cd270f7e15ec28f84c88b47009c45644c98992168c1ba46f98df21fa2753c55b074d23e60e688f89bbf0cb40a44d9189fe04021b2c67906c934be218836699f308442f84cb3898a1c82658c01508ce294247cc8f905492f26278810096f702b4290854f097e2d9621084c513cb11dc4f283d695a713b437b4acb802a32c2524c41d084210c42a78397098528ee16b8260940b11fc3f749f189aa203a4efc05b075914de0608f1e83cf14dc0f3439d89fe3d243814055873a0152342c8510d0a1fa2315c2e31de10cce262864c85b30b641ce810a81571b3412b8f130ce218ac0fb81c7041e0ccc05543ed88760fb2446c431111907be0f781c6937b026c0c349b187ae131447f81a88d330a9415184eb065a1ab434c404d85aa01040268914934f364421e495b810e1bdc697831692a3179c23844a1801e103437b80871e4e1474512854507e601e402b84a0925b0e7443348d7881a235a48ac01b09fe24b21cecedd073a1b1a46bcedd0d8e0b641cec28b0636078a16cc10b0016015602a8de2822300340934075802e0b24464404f80162b4c09a83170e660e7402782d9060203fc1e0807502210e1e5e48386890f121c1f948c99192171c18446c591920c241c9830706360c7436248c7859e1f52457c09b000d1b4e0e48d70882b11fc3694413882a104a43cc42d10762812028c87900a121962a2854100a111d623a847109da138c4ef86c8835b2e2c5c381ad172514f629e8686908b0cd479a482d9966269c56548199e32383a0fdc5c903f520060138bf28f6f009c6224791945234fa3c7c2071e2517660a6809b021e3a8a273c477048912a6066852107e602b420485c109ce12fa1e8c54f07a1127e24f84a912a10df6787883d0c360df4432440b8816097412d8dee8817308c12b8c36822b102c08a426f906e254413745d1937a0974463453b819a3cca282c5410a76220222cc5d90bb61412205c4e308160f8a08acbc10ba2116424281148cbb256c09445718ae202b221ac5a119f1109600d8d4e864b10d425d425f884a097c1dd83251001109633084250cb91a8e271845883f31e440fc83790b151a5663c863318ed10961bc81f888471214212842308ba113c20888af0976000c2a289148cab162c3ec89b087d7195428f851b08fa120c1f58e3507c5195628f851b08fa17465e08459085116ce2d98bb90422377a2d9c2190ade2dea2c9c5bb105a14e44f8847d08120eaa2b4c2850ba1133e00988ba88c311841d543758d520dd435144c98d920dd42d942f9801e0be2209c41307991256123824d0409123600a8a3a88fb114c753442b8f8e15a443b42b180c215ac215414391ae2d940a14115822a0f3206ec45f08263cba06dc4c501aa0aa406e80db0cc2198c3c7837f0f6d06b652488191712) (ReplayFast.packedGroup 6 0x265c6a48679056a3be4326808119ee06ac1ad84db05ce0bb44de840103a21cb22e9c4ad004a166c06689531a963524159856c8b37130c2a787bd082a351a05fcd951d2202b2027c0bf009e30bc20a8e1b003e02f4573404f913a166c05f80cd0a42013c60f8c21180a02f44f98a7f191630b2027c59b113a02fc0668521003e013c1a2c0ad13e6153c121c7bd1c2d013e29d84ef009e0d1416e8679048514ee6ce80bd158913be6ff80bd15ad090e0668521056a174c171853b024a090c3c3889f0cda22621a2ce19017a2b92027c0cd0a42013c29b84ef0689013e56c804f1c31227620a80be8da7153c278c7bd1b4d013e2c4804f07ea1b4a20ac0cd16f509b64f28420817f02fc1368d3d17da0f4676f80870862060c6a340bf879e09b46918d3b1a9a2fb476f80bf193e0acc14c8335082a34e205fc0c70216227477c8d49017e13c41e8489d866a017c69c426d913a09b44a082f3004a0a5c60282b317a5227644e86210a1a2434136894105e6009442f8c2a9b0b250417980250a6a307244ec94104da0bcc0128c050ba630b208bc1170a1a22743de41999c3a386c0cc8e168f33004c093458981820b6228bc48b0a2d0f7e2c483de85f3103417c45b383da16ca1bec45514110a1e22a837c81270164049427986160a1a0ecc27903b1046e002811a827f031409f45a789c638d2137c7cd04dd07e62d381f88b4b1e646c240ef8b4a03ba026c04d1375371e22a861c936f030c4db44958182378a1bbc0c51b8d03ee1bb80fa8233031408c430f834212520aac31902a9079e18781e68acf03442b3459b8b36379c613459b8b3637cc6138e411c2638ec23f8183087610e45c58e390dfe093c1228e3e882b352c6a3841508fe091437d824f0dfe2da220ac4151a8d355e0128d569bcf009400f8d43017a2b7a4e3c38d138e0e6c0df459b8b36309c6f380f11d23153c3de8e3a9bcf14846ca411790be045c3ad49a5934a35122b3cde70ace3a42786cf3b18093bfe5008c308b3738146138e41066a166c0fb4ab1804a348a274c0d109d110565f68d3d082a3512274c56709d11d2e152874b054d177e558849500521c040a68cc3092a001436485de8e0312543804ab1892a008c01480c91561022e068808a9def0cac1f94af1804629924e1c02315e125560878cfe8c5b00a44aa42c18c5a10c41604977938600a44bb49c3819600a44e14d7387061a926a9c4d3155931de0118b1a9877134c1ec4bd58552163a58fc023153925ae2d0850292d300a45b54891886222424b2c0231629258e0118af691ab008c58548bd80462c7a40fc4c919cd172601185c89013008c55147e7805235423d3ceeb1d15176e0118aec892b027406780c901863d5a1e3c51302910a760148d72813b0f1c013829d013a028c0e08b54813b0a7401383c7013a0bc401180a31ea600a414b81c109920ad43d381cf16a50f1e013829d078e310c02f8023000e003c54943c7813a009c14e82f1078e017c1aa867d0eee081c2e98809190e207c24a83ad1ec10f1e1498c3b039a0f1c2ed8c410f6b073c7a847a796762f3c3b5c01503211bae0148d52853b009c14e86eb00462a144ca8f328dd70a7404e8027004600a40e084c90e3e0aa437580590ed51bae52d8b3d16760b64005813507ea1bac081476b80760eb453c471f8f4e0a5a264c2b31202070c14b41c1842216dc0e081f2853b009c3b5829d18ba30d40e6871e853b027414e87b500be022c63b81cd0046001c544800b09911ed661c857f005202b45f7429d8fce01643da88bd00220a7245ec74f00b2008c1d688a90c3e29e23f3c09d0fce017c3bb8207117a20240858f60917b1ddc10388bd0bd61814178843b16a922f65ef8809839a069a3fac74117cd1f9e5a1843b004618140148a8117aa2fbc16c83f507a90a760c8829c8f6b0eb40118a80853b0d5414e867c8f4f070c0d4476b804e0214346896912d630dc62c805f011631a43b58bdb0046042c543476b89aa15e61ec83d7096215e425947278ec21c3429245798b5a161c295849107890ce6125816e853b14944db857911a905ee2bc863e813b05ec14e8027013a30cc02f835500462a0c1d68494813b05ec14e8027189e0274626429d8b1e0aa40138f0d010a11a46358c3b19060294644417b853a009c626817b1896022c10b84c50e9a15fc6198c511e260824628850d12ca258c3468c550656314c040864d06723b820bdcc4d039a05ec38fc71f0eed140626a887a82f712b462681cd186616dc5a280590352069c15482070e4e233c0bd876b0ec21e2423385008e4f1aec0ca8ef708ce311a343c9230c6218b214ec0270b1e3dec18c82a908d20a7435d86c105c23c3461d802310c22a2c5a68059021519fe1aa881f0cf9076e2bf865b0b1e3dec1a98a4d0d520c6417086c103b5190615a8bfe8bdf2fe4600808117fd176e6198c3b129e2f522cec4ef0ded098e352859d04c517260148aba8a9b006402a831689cb3b8463d449b80462a1a228cee118dd0e660118aea863f1c9c152429180462a4a0c7cf250ded04fe6e382cd0d7613aa047c4d509a6342a042c08f010a02e602e84e50bb5021604780850172009c489845718b6043c78188bc8173009c07b8c4a811f021404789130b02240c4f680d10f4d023e04287e5011e03242c0890312261e9c01385911e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b45f941078666092c1a2810717fe05fc4de8bf2820f191445a8bcf030e329c5f940eb868a03ac08382430801041e19981f907da041c20a8c64820f148406684bf06660d14015841518ce311c17881070a6a30d2083c23300462a1400683a5037a041c3d643ed866600ac125834517e2300460182f1004629ec00685351a9e2fba0fcc0eb068a07e41f780ad0a9e0ccc20a8c6118ce319462f8c5d0d9a3c2c34e824f04aa0cb402f820481d70ccc015824b068a0fb425b83330056092c1a284a901d6119225bc3330056092c1a284b707db090c5f88bfd1802300c5ff83ed17f112de199802b07de12a620a8c6118ce31946238c630d9a0bc47788c5c87df0ccc015824b17e22ff45fd8c0118062fcc178809b07dd11965f88c01180619a45f740eb97e230045ff82f10c8a03ac5e7440f81a61c64165830907260c1c1dd880513b50fbe775885f0a9e143437e84bc83f3006c35a84ed03f2208c4f584bb1ed6097a0ffc0d311660f0c1a882c3060e0e6c0ff432582aa13aa0bfc01b0d6a13b4181882309460fbc192415f83761cc40de407b815a057c0bf4079881a021c03d8007094e01e423243e381a6148444088d311b215042b883f284870334290801b017a130c121811c85eb3c1c0dd82f503790d160158345061e0ccc12580bf17d50d16199834501a60f8c60c8c15183630441258beb0a4202b4440854f098a0e9c19682a50552193460b89f304da302a1f1c33300560d141f18c951912034c4e388f91e46310a1f1c333068a092c1f1840f068a148444084c5015a153c06989f3005609b462e8c6718c2108648888f8881f0f8c01580d317f22ff460181cd0d9a06a4154869887c700ac01183e30a4202b4440854f098a16642b9842104da11dc1f98505079a10242078a8487c700ac5fc8bff14f607343a98d7103522f3c1fa82a90d89050e06984ed13e613a40a14345868a0f8c199802b00522fc429080cd015a27cc25f854f16ca311a1f1c34500560ccc1f18c19182a306c36682f1082f217c28686710cee0a5c154865f01a21ab4261854f03350f8e0158029082e073448088b507c61484056862113e612fc2a78b6517b1105e5fc8c890a420bc431085eb17bd0f8e5e78bfd1806300431082f11e110d1601584ad068a0ccc62a8c4d18ae30246298c510cf2073433785ff03521d4c014850d07ea233c47d8bf1097e162465384c51506203c62343458056009c1f183451832305460b8c1b07db0bc43404345805607341a281a90a42033405688cf056a12fc2a78ca716ca318a1f1cc89182222e46434345839a06a401486408667009c015424b805200aa0ccc34f00be105c2cb833f049505ce08e811785520cca015c117005615fc3a683531ef61bbc35541438a360fbc12f856708be0f8a08bc1170a4200ac056854f110213144e3826d0ae6148444080ad0b32153c210847707e614141e684090331045e01589c7022e0fb40698edf132a050c00688c9024e0aa40b98c2f184230b419986f6828700ac06983450a7e050c6538199984206646f64117984e390471f8df3022e38ea1f6c02b01a63b7c4ca83ec868b3b7c1a28c0518422d042548c1c868b0d140128d3916d234f4254c5b703920432201c1d1185d0fb6201802507da2da2201c3ed16810f460e983ff1361090e653840309c612a432e41ad84863082075c0171a9d02060528c12808f004c023404f88761f4a015c0eb0102307c617802b184202fc6538bed1dbe2f4c1798ad30c8a30b2015c04f010203ac60f8c2f185600ac1798157052e0cb415481ad07a226f461443d19072167c2a78305944e2d020d6cc2f184e307c0d68c2c8057309c4ae895917da148406680ad097e153c262841f0842203c1eb8433086e11ec01583fb061906b633c86730a1a1d32075c081184e307c0278c2f01d6308400d81ad09da2b4c08e80cd1dbd06b6610801b185a329c5e982b70c8a193417984c5151a0472075c04f0102307c6188c2f12ba309c4ac81ad185a30ac366830517da148406680ad0c4212fc2a78bd3098a107c210899b101e10cc21b847b01d50c1608482f31b0a2c0414b8671001a0aa433b81bd0cbe19846a78874835b02046188c1f184e30bc33c8c2b0d9a19bc778850d05e62fb406680ad097e153c26283a7052a1932040c04f003e02040d68173804a0f4469e4081882a009476f8d4702b235945b4404f809e02040b98c21017e0c14200cad31dbd0c16027808102e6308405f8c27185e30b433c8c1f180a30b415a8c2f060a3b7c5f6859d05e60b740d4889303921e340864173810205cc1a2c025003e14ec6914173810205cc01284010a4203341a244019dbe2b4c69e4173809e02040b98941003e13ba0b9c1731c36007c57380bd03a300946a54173803e05cc0d6c0ad0a9e1ef470b80bd15c505ce01284191dbe34f46a482b503a2351405281ab1a7208840b989df03590746007840d01ba0f9c6a385a708fe2922040c04f0102307c6028c2f08020bcc0e8440188020a5c4de82b318522f245e94401985a04ac0e8c0bf17d9020604080251a461b4c0564081809e02044a080bf8a421d32040c081009e02fc2908025137a351408084b7065502fe01284ad0b36033404d89531a8a351c159847f0356223420e4081810210544a04081817e013c34685d30a1a14840128d4b1326) (ReplayFast.packedGroup 6 0x37da1f8c02b021e37c402f84b9000e00341f18da083a300ac7088e1b1c2e384c1f88ded03a210d42308f191c3a0cd41d344619bda385c70d86b91c2a308412a847f1ee61a1a0e8cded1c2e00ec0e88c2104aa0b0623f86e9058210721f8ce131c3600ac708805f097210d42308f191c3a0fc40068d4f0f5e385439d885088c3385c3bb867d06aa19fc103824f0152385221accd11c3229044c7442389aa332a210c95b094108ee2d084f304761aec27c83f30b760dd220bc02718e510560158a16881f30940c18e30881714cc0c1440190a23ad21f8cd9d1c361d7c4138d3d062e33421f5c755038a14d21f1c82719a90f2641585bf1a810e1e1f88c0a86671004604426d8e02368204ec09d0201090e0118b18844706ac696821115a907fe4138cd083f31cec1e441d19c2e38546f68e131a322e120a1c0211a9504766b78021161504560148d2a81e300a40118ac281d708641108d98819b07343a081a7049e273205fc633118102b60068810815318cc64e86430c19011e02382b301d50276054832a81170774798407b85e60a5c0108ac8805715f40154075801a229a015c08b0056027405680d300ea006c08e8387119231cc2628c7105521934635407580560274056808b04da01d45fa83e300f63622056c09d005631cc015809d04da2fd40568c23019a022c0118a87017300347c140ad813a00ac624826d17ea308c61b80bf0cd231d204ec02501160274121802b1389027601381f9011600ac04e80ad01a601d47128e2b0d9a009469f83e305961a62056c09d005602e47128e011c56031c0568dee817b007c56d40ad8056383c0668521011602b425f854f098a1ebc0cd83d90d5a10c43e88a468173027401580b91c4a34fc7108e011c4e38ac36682f31de102e604e802b1c4a34fc7008e2b0d9a0bcc20b409d817e00ac111408b8172022c04e80f11dbd022e015808b0172308c0148bf5017a126a045c027011503c608a83eb1782003c20683f307ce121421a408b8172022c078802b028638a2078cbc107d6158c07841438056074404580b91c4a00ac71586cd1c42034c20a82e31de2050c71341d1817e07fa045c08b0172074404e8ab083a3022c0158d9e811702e40458333013a0742199c08b03f300ac714408b8afa022a04ec3eb1782033405686a3097d022e0158e25013a022c06880b9005638047158e2103f234fc29080bd13e62b6c6458e2683f30bcc0fc409d81a2102c05c802b013a103c1998e00881f39ec37480a304222ed204ec0b9005615fc10b8e9d098a0274700440b805638921bdc3a718550c26031810a84cb084437440b98afa02e2111c0251a7d02e601582230056180c05c8265015a153c069802b061231cc1258c2318ea10846354309817209942908881098a00ac0ed89c708160dec184840f13ca091220ac2a7071a0cb43ad8dee84cb00ac132802b004a27120ffc02b03fd103e0138e28817300ac05c840f0afa3122207c57d017200ac4e440b98056103c05c857d18dd02e6207802b017215f46eb40b98172000420780250afa00ac6bf8ec91c4a253c0118d09062e2c72207c02b081e10542be8c0c882b103c05c8001082a15f40158bf518d6308c4a7802317b60c5c54344158afa103c05c802b18e60bcc6118023052e2a1c159800b17b5103e013857d004a02e40018001005638a47078d3f0a4202fc7158333015a12fc2a784c5074e0f5c19683f5040a0fcc12784e68803009c6cd43f1804e36721f7c0291aed02e606880b887db00a46014345805235e2063c3350eb502e6453802b0172031c0668eef0f2200946118c0d17b60bbc2f540b98056088c0158eef068a00ac05c8c2318de2d243fe800700be30da05cc02b01720c24013802b000e017c199437b804e383a111c22318190d160158eef017200ac136834503222fd21a2c6f500560c240158027066738946f7840b0ea90c260138e2a84db00ac4c242659452308a0fcc85f004e0a5c28682b50566389c3108cd2830f009c62c40b98172061c2bd80ad03f20014217883b07e21e920fcc1870af602b469387bf0a36147c1ba8a97090610a421184a31db9061e132802b03f202fc0c341f9804a092a05cc0b903f20996015824b019a07fe01281fe8497308c1878c0c83ff34ac1878d3e83f306440fc409d813a38a471085ed1c4d07e601580b903f207fa111c0271b3d07fe611809d181907e605c802b004a061e695809d1a7d047e08f82a682ff1024230410795c22b8c1138ad481d70adc6d44047996e0ad466e402b81d6011c05f80eb01a6092c19983451802041c5ff802b17e6006c08e8bf9022e2322083c0d3024e003476f402b8666092c5fe8c0101d6011c069802b068a061c5fd81ff17f21d2c7918bee808f034c1a2841900ea011c12183e3024e01ee165800d00f60c22023c33300560d1403a80d3049630045e7804717e6006c08e8127119213145ff82a90c9a2fe2023cbfd1802300c36680d3020e011c5ff8719059609941848b3d072610ec111830707823bf44ed826706f608cc30a8ec110dd011e26e83d90876011c59e410797f6103c3788bfe81d703ac05f80eb00560ccc125834517e23004178810717f607e40bf810117e613141ec829708760aa42cf8b3c83f3092c199802b18020bc45ff85ef0a1a191445a8bcf098612fc653854f098a)) (q (ReplayFast.packedGroup 6 0x15450d432b80aa081419583451d9607344808d0c868b0cac1a282f10bd6341a1a2c94f19ce017c333432b89720c8602f82ae840b02e402a8e0f1b3e00ac08781e3932a2e1c61182651c4902e602a80b900be12e46cf882719a502e602a8dee816f00ac70f406d81ba08ea02ac0b900aa01b40f18205064207b44ad840d075600ac181800f009603243648079094204f409d80ef09f211cc06e84a507e602dc4fa8257004e31fc34a82f110a50c86206830307561684015800f0326222a102c05500de00ac4f6806c8327017c6a787af0325078e05c806d00aa078c102802b081a003c01b80c90d92235c1f38079027a04ec79380ef09f203742d98f1302a631ea077c0c901dd081603681e300561c0450c82ef004e14d464041e380da015401581e301921b2446b805f19d239f44a78db483c7015401583c903c5014e432805283c7021c015829b19820cb402f8205040609f4073870903c6010a077c52303160fcc09485bd06020e4c077816880db01b405cc05500df003c20683e7010e13140374051801e10340e784f300a2129c05d83c105161cdc086406f88621c72036c055081a01b41d58431086901b6037806d0056368461282651c6101be01580b90186032466a83c900dd02e60158995171101b602a800f081a00ac036806501720c0c1d58df10b42017c6a7819388e205962f384a700a502e6007802b0106017c00386c91b42251c1e485ea810700ac6f8406d801e00ac03680c3019233541e48df117121ebc037c5eb1b4101b60158007132a017c5cd405580da02e40b2806f00aa020c0c942f585aa0bd2041c43b07d621ec20f841d09a613542a784af004e11dc3ef83f507e60c8464d8c9701062fa2190c3750d5a35ec1908c990656323a190c2f11bbe3bea16cc0271699082e0138b568327059405c806d00aa009c015810f001a26545aa8745055206f41038f1316a1020e3c787ce80ab01bc0b280b900da015404181c1087621444a1408380aa01b405c816507e2009c1f58b5680ab01b405c816500de0fc4041843b061e00ac087841f00521074013854f08ee1f7c1ec83f507e60dd43568d7b05b2002c25c805517d5020e187832080df059401580b900da0fbc1f88083068a241c015806f016b0cd479a84e4810700ac21189070d1a01be21d802d0056107c20e85af07aa0f6401383f707f616142af87670eca0ebc04183cb0902095c789820704163cc405a81c900de1d0451b8192884700ac78a43f18056043c4ca43ef82ca00ac05c810f00da26541f883ef0056108c6f283351dc23782211c02b04220fac7898ed687df00ac1a2c3eb177d059601580b9021e01b40b28995068a108c006800700be0fba211c34501720594036846100be12e4015810f132a120c242843b10a2108c1ec448596b218bc5bf4483804e132459d843b10a22fa2230c02b021e26541f7c027188a11945a14345805602e4087899507de0034003805f06890fbe03683ef08c2017c25c802b1bba00ac38f82b31a1d11861f7802b1cf90fbe03683ef00be12e4013802b08c111be178885e88c3303c4a78bdc87df02e4015810f132a0d165cd83451871059601580b9021e01b41f78165001a001c02f879687e300ac38043ef805602e4087806d02ca0034003899500be0fbc0068027168610ec20f87df083a0f642a783f508ee134c25783f318820cac6218c3f051e012c2378c3d05e219d4319862710d90fbe015810f001a001c02f888a868b00ac6b28e8082cb01b40b280b885b31354426416580561c040878995061e059401381d19e7a14045e841658972017c4e040b980da059405c83eb053902e60b2806d07de003416c80b9068a0fc406481d1000d0fc63f38d4f16da00a404e8d74868b39c41a2805f146902e60d080b885b31ebc16c43ef80da074425c8027181613245ec429d804e319a0b2c16500da0a74006802718ca07b43a282a90376072412a8740853b0c3c661416580da05941f7800d1cce017c00380c905390fbe1878dca82cb05940068a9900be1ddc3d78d4f000e081c0648b6d07e226441f743f18052169216cc0370fcd02e631680b882cb0c3c0158db10bbe017c4ef84b9197a00ac2ef830f1ba20edc0b28dce83a3017c54c40b98056372405c8e64813b10fc428406d83a20fc4230806d0056043c4ca806b0876214420e8e4f08fe30c2035cb9300d62e52036c06d0056043c4ca8b8b1c763594613406d8056043c4ca806d08760b6404e88c7083a11dc3ef83d907ea131426983f309061e842d842d9887600ac1ec84c509aa290466f81010d72336204ec43b083e10742a784770fbe0f641fa84d305b20fcc1ba86ad1af6120c04e89a4890730b46b28e4a80db00ac0878b930d722e34036800d000e3bcc5c782c184b60b02036c6b9171a24dc015810f16e6120c1fa83f707f612145ad84d5102e0acc1ec80e50aae01b40d5448582160b647a78ef289070f5c3a884c502022e42230c02b021e26545c4843b086b00ac20743f183a200ac087899507e210d4230848300be001c0068485087621441ec84d519c112165b9882716b5120e5c08dfd08cb10ec428446187e200ac087899508c2017c3bb8007040e00340b2873d008e21ec0d58b7282cb0d5433e87770cfe09340b286bd1ae511865c08501199910d64ca810b00be30745c0843b0306) (ReplayFast.packedGroup 6 0x1c1442d404184321ba201ecc1b0d9a3062018c03d0046020c01e802700620c3c20c829300aa2a54545894f0d0a006453c403d808200f400f8c2e808300f420c829300aa2b9a01ec03d0166010401e8031019a020c618855b0fd213140248edb03520aa466d819b0d5a198c0234041808200f4059c90103a6361a020c041056a00f401880b3003e00844a581ab014608447798f1f16b502ce020803d0166322c66b40b3807a02cc01840cd803e00f2059cc8b040a37ca020c03d00620104052801f185a007c0598edb19b216dc6588b5a816736446144041808233741028df88083007c5e982051b2237cc6fa8df7008201ee0e98384807b00f404184190526015403d82b312021e2c14b829903560bcc17382ed04e20d6c48c8ae91ed207842ad87e90d9e137c3bd877910261344265866d02621a5c06f8949080d01ee018808308320a4c02a8ae91536012600c8684807b1a3401884190526015401e82b312021e2c14b81ab0532246417982e705da09c41ad8ab31ed206bc1dc804903da0cea024c2230ed6298201ec03108320a4c02a803d040a2a6a01ec03108320a4c02a803d15aa029410881ab15362b846c88cc6807b1064149805515aa0294530841905260154051803b147201ec6588aa8806300c401e804900461064149805500d7009c54940498046020c17884190526015401380490ab614d442884c91df63bac21d832d17c201ac0668203165a08d4536406b94c600ec54e404988320a4c02a8027061e2a5201ec03108320a4c02a8f5e8067134c43d4031806200cc03580831b0e07b401e801f185500f61ff849313e2074c1eb801f098e1f4c3ef85f31a5a17f42198361055618dc112872900921c44059803d004204ba035c2c100671064149805500622b7c56c808308320a4c02a803314c210ec3b4887b10a22b8426284d315d2040457240338056043c02d8097104e2a6a018c08308320a4c02a810700620e4c1e4806b171616dc01987de80d7074c1ff8c8b0fa617cc2fe85b7172207e41038631124601aa1e4cdf3009e2e021c9cded039616dc5c24031820e0b0404184190526015401d839305661354018439399ae11b41ff8c8b13623372160c01f1841041e08384190526015453f410788320a4c02a8ae308320a4c02a8ad50582041a041c02b08320a4c02a8083159a008c01580831b410cae01588ac8107020c011802b08320a4c02a821f804e2a22102c05f01863c7a041c02b043e020c71681d300560a4c20c8055133a322c66a8e33008213fc47483f511fd020e10281ed08320a4c0158e11021e020a10fc419052601540158adc840b00ac10f832b08320a4c02a8393004608121c9c02b08320a4c02a8a12868b00846a0432b805637c401584190526015450a432181462d2a10fcda1005610641498055134508160158add061e0fac59541939dc22c92041c02b0112064c041820515ba2e2421d821b8fa638b2017c02f00e108160158089012e368456e8cd5133a38b20c9c02b1c2102260448eef022b00ac04480b9022a01bc4f741158172022408a8973029a27ea08ac0b9011204ec08a8cad132a3dbc508843b10a2009c20f841d18ae153c23b887b18a21f7c26982570bba0fd46298ef7189d045604480b9022a0034003805f08d504ee01589ee822b02e40448115027605960a689728277022408a89fb0171045604480b9027604544ca816503261fc4108830f08763c4c2004193932a3dba0b2ce951b7e24845d0413b811202e409d8115195a10ec428816500be042c0c9830f0fe1064e2808cfa82cb36bc1878e60827704544ca8ba116ee2e5c187805f1756042c2ad881716bd04564ca802b1d2637045d181151cb608440158f131d490456015899500be042c6798ea1005637040e6830f1d562e8c21d8a0d14163a9475486fb083e0f6423d84790b0a13640d380290fbe087c10d85170db6217a05cc0b9001e10340448c1f0816382205cc089017203bc0448dff132a2e0c60f843b03063822077c14d1bfd02e6044802b1c05022602a80ef082e015404480b9081a00341d583030b42064c0778165055d03be05c840d01120c0c02a84c50056387c71480ef0e4228f2077c055011202e4206800d07560c0c08a802b1c3e13144ca80790a8a3c9c028813b01de11cc45583f2822b10340158e291c3e0c0c262895b072502e602a808901720454006841702cb0bc4013877d18dd04560158115021e03246be4115801a0c8400340b98112015408a8995017202dc0b28e0f1c422e1c6118cd309aa27544eb8e251c52031c1ec83d7096212cc222844107f614441e241e389ae263a0b2c0550112045405c80b7001a383c71083cb1c52081c0de87cf055220bc71341158056043c70740b9801a0cac003408980aa00ac10280b9011204546d981650bbe255c6ec8ddb066a055a0b2c00f081a26545bc8c0d1eee375406e83e507ce118c03c854900520f34695813b01dd045602f86c90229022605c8055068a02e4102800f081a01540f183c90d92001c375839710d60594029808902650f2602f881e83c7030c78f854d00be1baa05cc0551b3e08142068055017202dc0f1886b01920f221e5ce250dd2308a1e4c4c5075f38a41c9c7211a7d0cae02f8dee840b01541958a1b04090cae02a820506560d16187802707d631d2195c2050656))) (q (q (ReplayFast.packedGroup 6 0x3b7a05ac53712b60a7c0ad82f9111602d420d42f99ea2006420d8027066a1a14228429f92b60776013834882b7030400c82c91e02057c19382fb053e056c09040f5804e00f402682f900322f04699836f081a256c04386f7118e213c52583f307da10c422984c509ea077428685930b8602ec66280f5037a081c40a84b118f90dbe17c8019081600a4771435f8032102a190c3351dc90136026811485f3081417c888905f200641f686850a110be630080c105f20d7c61c8c4b19020cd4772832086bf180400c82f912b60d241af8685186e0cd4772851516910d7e3428c488693008c54a431f86920a9217cc019018a0b2417c81bd1e02021c5b88569054904563e789bb022a0a1469b42f980320b240de8f0102be0a1419383bb0f120922162c2c507561c0c27d8412858b0064229844d082632fa143c0cf063d074601581d083f30f3c0fc4079801e01e2134c01b0ca9092e1af83de8333033c0cc414597820be2018c1a1006102e620c80b8822b0b5448a410f80561762068c0c10dc102ce0688908810300ac087403d822a00f40158c0e807b04546028081010a108c4e3803c810304542038115180a0204605814d007a02cc606806304d102ce08a80811836156c01e8115181630145138b3f1186226a040c081022a306c01e80b3073a3032040c03d022a02046068c1704960514605424b822a306c60a8c17050e304c60886af0c1618cc21887630c19020608a8c1b0ab6105c08a8c1b022a30144288431010e231201ec115080e0454602803d010a108c01e8115180e0dbc1628c05010a092c09f8080858b04546028085084604546028085049605ec1628b3e8847022453e436f807a0454602808506de092a01ec115080e0454603803d0846306c602842b07d63022215c115180e301408c832d1dc23052211c115180a108c606838714f9108e08a8c1b0ab6105e08a8c0b1e42305a01ec115007a101e0368c14807b04546038c05007a302420381cf1189101e00c8115183630142038c0d00522fac205c0c1114d101e08a8c17066a0f4e2ad8650807b04546038105022a301460a8257182e031460c803d182207dc35b8ef0822b00ac4778027022a09c60368da6822b09c401381151b3e018c2058422822b1064013827107a611a408a427187a6009c20382711b32106408a813f1b4a02946d54407804e101c138cd9f04e20e1c5624407804e0f4c6d48419080e3674269841702f6045220bcd9d10f62dca203c02700de3c32059c01909fe208c05943d3880e009c1e98d9f00c6105c211cd9d029a042c79d4417804e101c1e98d9f0817018c29b8ab0822b045479d4407804e36b46cc83d31b3e369c203810d00163cea203c0c71b350f4e0138dad0ab613c2059cd3301650c760618011032201640bc878902160c74441417b802206441a98f7b07a605ec4db431f86a60c7a1bec46309f61c0a137cbbb06fa09bc10083bd13f90a1e5e080630f060a1a200c55b0ef10fee0368d3087e306fc2cb85cb03610f2e1e582a687df007c59b43cb865a1d6a1e4c5c10b050806787849f04010ee602f86c8876315bc2d98e7e872f0184688428b94f606440088a788127024c1458a0687270cd417f438780c212e204bc09716a50e16060896686c3074c1ff860686131154489416d8b02244c03085a902d90bb6625814d188d059e57f814d15f5027e002809f08ae059c21642c5981600ac6078033182d0aae00f8b3084db113c215425d8612022211ac6d70541088e27586a110f108066e3828d1e1d07860368de883a3396c0418e72819b084c2f8408d847e186a036c02b019a01b423482aa80db01b413681e080db0d840468201143601b40a68027132a0742036c06d198608061b0806d011a367c6ce8223046a21ec01b8b72811b29f4176806d83c209b41b08201001e10340f0808d1b32301c6d98db704ba177c1628db907ce0f94036837980f21514793408d86c208041bc808d070a0784066836104020de4007840d0196021c37b8079027a3c9c03680270103020460c406d881a01b21c2c3610402286c1bcc06f1b3d0d8606680f703c10aae0f089c701990936427824c83c3279c0f0837906c20aac4a180270c5e302a1b0c3611b590de64af836106df01bc53e43618ab61ef460241e183c20d844af836f14360aac0308257004e3064605893f04890dbe1118d9d180a096c6d5824509620f5c23b871a86c30d8450d805314f90d866cf80531e190d6e26a885886670de4472410d819e229a066c02b021a0804044808506b60ccc6cd8d9d021e0332199c20101120434042835b083236641998d9b1b3a012c6d0822304b6043c7818b7305ba12cc0fb89170a9e0cb441c8da485bb0b74283804710950d6e100833b80a60222199c24b010a3012176cac504463674173c80f1b45043601589e7021a08040448053055a18241c342ad996e0aae0138bd084030804138c01f0046301211ac2230c52348a100c2011589089620c8114844732dc26a8d9c821b0ccc08681e193823662086c95f066a031c7708c0480a701845e0800f0d921034427800710d60e5c029805101763c9c1458545021906be00a86f4828b134c1568f20825f134c48b409990b608d422e86ff028a0262083c1bf049a20c206fc06307620ef4133836e819b02443f240b38f8e06c42bb847c80ab) (ReplayFast.packedGroup 6 0x2560a480271896024c3e78207012a21740da40958292025404987cf040e0b5400b804d01aa2e6c732843b005224f441a41b581ce052404a80930f9e081c16a8017009a3afc5df843b005236340608834829302540a480930f9e081c0da855b047a053442e808913760b5400b815f064e040c2628a27174a203c532423d836a024c0a487cf040e217422b41b58112009c07383488293025404981b50ab626ec3e7828505aa005c0a4814d0fd21314081832703d204d45138968836b02240da40958846024c3e78207047a009c42e8c488127024c04a8017059206f410380c516fa07d204ac243012a27ba121c09306ae05de19a80170bad025604a809306ae05dc50183eb048505de4d98095029a05dc26980d105a50d5e1ab80e710a90d5e04a817706ae005c07383a9005206446cb43a981ce134c0138c570b3e0aa425982990a9e0cb42924357812605dc04a823d01ce1654073801709a60d5c0fa8207037a0aa414c85cf1d610d5e19684d30966153c292423d81ce25d2049ca4f012605dc01485151aa9024e11e809502ee0d5c1d4855b01263c8472f40938b3e0aa421382410ab600a47908d59052e0b8c367850d0e66024a1d4c55b1e421e9a1abc09502ee034473b84d3029a0b4e07384b30a9e05e211ec177012a039c74280e7029a008c2158af882f305e402c83570a49034600b82d3047a06f204ac40b012a01340bb80d10752167c15482c90efe32b21d4c04d004e316c0268017004e156c42883a9059206f410381f5065a1c9a1d4c3a91d361dbc76143a987a6311a068c04d01ce0a7204ac40b009a39940738e710ab639b40bb803f075219447348dc31cad00fe0268e6501ce39c42ad832d009a39940738017005212cc0bc8059136e14946a884c5031600fc2c180d10bc20252205c04d030d0f4e19a8650836b039c1f64177949e05dc0da824381122c120dac177036a102c345803301122bc20bbc1b501ce0f4c0bb824307d63b62121c0e7082e090c21d885101ce02240118b38882f022445e4177836a0f4c20b80e707d602240bb441781ce134c1d880330fd2008c0448a7687bf022455d43d387a602244b143d387a6022450a43d381ce134c21180330fd22e7a121c3eb179906d622b804d036a02244b241b58292013412180890369090e121833507a601341ef4243809a039c044824282930134044839881cf00ac52780e7029227ba205c0890e5d039e20b80e706a210f2073c417002e039c2308149089d039e0a484170112005c20580e7002e353c239440b8112102a239c4810e0d11860a68184882f293c20b814908c211cc241802708ba2a0a241c251004e314c269880f189912060138c531276312223ec02308c511ce0a6802308e3009c231cc4f150610ac5a286f318a111860a4846a88bb0e1c0444457809a022478d4451805225b220bc04d0292105a227c04d1959105e5278cac829305241498417044a22b2215cf030111105e0a484170102005c013800700c231a220bc04d1e51039e16a815f01ce19f20a4c4170292005c149822503223b7a0a4c41708560a4c112802700460a4452d82f11df610ec20f887b065a12bc0a4444d809a0e62215c293082e089420544178856105c1c38ede885b01347ad442b882e28a2214c0271685105e0608017114e105a211c0890bb5105e14983b0881701347af43df8112235217cc63305f10d8e2d583a5118e0b7a128c9bb05aa1aec080865f09ee0d8c12842f98c1a272c2fd42c5829a3552131c2630d5502d60618f04809b02d4187803d07be0be405a804d134e0b1420d44078112106a1efc9a701120be420d43bd803213d441143b181120dba17cc205016a0be46998902858b34cc1af86f7081a0b1427d83f30aea3db21afcbc1177611545b7857508510be61af82f9134e022400c802700461754547435f934e0224148c02705210be64d3840683d7119c12084270fb2186c2dc81e883a3095c387415398da31bc3798b48816b329c10280b481eb04dc08140b581ea180405a80f506be07ac0a982f903a205f4218808908150be60f58153007a006417c80891d9e270c1d881a9077a0ad43428e76877b012472c42f982a607ac0e8415381ea0d7c0a941eb81ea041413781eb111607ac00c82af0d0a1eda0f5c0f5020a0df400c815308aa067c3818a0904021f341de81ea82a700f401d815300320be4490802716921a145ab42f9804e32143fe8b4c82a7054c013859081eb0be40d080f501690ec67308e8f19162be21d5c6770cc90be601e82f907561ed44278f51081a021c37b8431098a34cc1f9850d1e7212c42b78e85102a3a0a1d5c03d05f2213c1d5840d0dee131469983f30a1a12c41ef42f985f20ec4203441380462bca205c3ed10a2176a203c0891ea10fb60118af887630be4044802700462a541f58a8285f300f4082803b05f20fb473f8e851ce63a0c5cd83b11a490fb606280191ea20fb420381cd0816069c40e8d571359102e5cc8685173d101e73a86851d110f7e1d8815382a63d8a17cc03d07be03141f682f9018a0fb4109899f1e26232a1f6c13500f10f7e01d803d07570eac01388df0b6e2d3a1d5c213133e12ac7a9439d804e22a21b7c023053f009c543415182a203fa05ac0b5053e0d7e22a817d04dd0a7e14f82f9804e225a14fc35f016b02d44d3815b8112)) (q (ReplayFast.packedGroup 6 0xaa41424165899e032c1cc411d87b222dc259410d861a047408682cb02ca000c00682a5065a009c0118ee1151d05961498165024d04761b6810d811e0474086420188aa08041f489ff0c25043601f810d03f7009c0118a78821b0774186808f005600fc1ae8507021a000401380231ebe012c1488a8f1522135436682571e4221fc2a781fb085d0436086808e87330534129435d811e006c08642858b163c0414284e1077607a21abc02314b905ae1f2816b07d10cee5a984d706750c4e0148930861b023c195811d801a043205dc02b13d902ce0068bc100af103437b8f27144a151402b408f811e0abc059808f007e02ec08e814d024e003458f80bb016604740a68127001a023c31783ec823b023c05d802b0526008c577800d023a049a05dc30d011e00fc01580bb12161fa43db430d811e064e015888a823b00a449540b3811e02ec73880b3052604740148cee823b049c0068398816700ac732803f12161fa4731408f8176023c059811d03260534093800d06dd064e0158193001a31da0c9c29312ee049a08ec11d001a235208ec29312e2049a059c08f017600fc08e8193016605340938013001a008c52e8465155d02ce015803f016600341e440b3852602cc0934193807e064c006829d80462a820c9c29308a2049a08ec08f023a064c0a684d5024e004c00680230c5e21ec53b4193811e0a7400182cb054a0cb4006802b0046064a14ec29313f6049a08ec08f017604741658003054a0cb40068023030f3b84589411d852625cc093408f823a023c1ab814d030e009c02c8515075a238208ec187011e02ec02c80cf0a2a0eb408e4187811e0d5c01f829d030e26240c3803f1406287a0c3c4d50fd200a401385151805023e205808f007e009c5ed408f881626cc1ab803f0816061c047830d176a245c5158a2d0aba3c841ec83d7005216b42c384410a56133418984df06ca3b32186c14d11ce157479083d70b5a154c248852b01c21b8c186835d0eba1d240118029080a14642b686790552194c151868f0c55061e20580bb030d102e1ab803f053a102c20a803f13111056269887b0fd22d9a205c4d50fd20f64013843b16ad0a761ab80bb053a0fce01f89be853b0a741e9c02718c50a76200829c8793008c552435786ae0cac1d4c0cf13290d5e1ab802b004e31f21abc415017600fc015823d1442137401583d908763c521a1c4dd07b210ec5db880f14d508f60158f2881e30b0c3ea40bb86da006c01580bb06920dbc05d801b00560d24078835682ff008c01f823c81e30de40ee40bb803600ac01f80bb02fe03c420686f71e4e116429c84868177006c015803f01e210340438f270bce1524512805780ae02ea078c5c906ae006c015803f01e2103404386f71e4e10c429c834307e503c6078837980361a121abc35706db006c756435786ae0cac00d802b06910d5e1ab8363803600ac01f80cf081a0de437b4357804600ac475434988423b9a10bc58b0ad23c0208fc7db0fba0fa2069c0d306a6085c2bf874d0fb6047a1a0c2c706810cee5a6864d16a90c7e21d88e685df0b7c11f808a8493092438b81b883d7004c0f5423785be08dc04542d3804e2d0c61e891718690b166c084f8851b0b146a8424382f200fc121802b0675090e0bc8243011200a400687ed1001090e0bc8089001a02044534179804606440118e9f004605e47ae801b1efa009c2ea8a9284833aec67f83b71d7907f6355838302d106ce35d810101ce06543d481b30cbe150c28185e1051906d622a87f282f3008c0c8817900463a7c01f81b5047a07f426a821f87b210c448941fd8056087a0dac02b079e00fc0da81fd14ba29a430f8a6f14ea0bc43228a7302021aec53880e70f1e18720fec03f03fa08f60138a7883fb06d434684d507ae12cc25883d9092214ac2d6843b088a038448d83c4836b00ac01f8a6b154a2c6c21d8b2905e202841ec8645164613140808b2682f3008c0bc8191804e2a0a0bcc02302f23a7a073c36d12d500fe0158191007e0d8c07382c9018a0c7a073c03f01ce06440448063062e10b207ac017059e03d20c8c04d1ebe039e0c880c501ce00fc164831f06c50646073803f032212d412e4191807e039c087825c81cf039c4564177845206e413f81fc81cf005c0a68f83007d02562e382a4807f293c01f89ef007e039c04a802707d6320204ac88b007f05dc04a87cf040e00fc789892e807f05dc01f80e7005206d40688190836b05dc0738179804e008c1488669152905de2d1803f01a23d4204ac04d02ee32b40bb809502f2039c026829d108a14d41778bf282f300fc068804d1ebe05de01f817702f203446c54179812a039c01481790323009c1f58c0282f300fc0688177883600fc04a841901ce009c45f84d31e4215743a886e307b216b42c3852b092205dc4bd83c4829305342674095807e0254226804d0fce03460308316812b005c01f8093829a229a01fc0170126363c01f80e701261f3c04a80d1040e0b540a4403f807e025400b80290322355201fc0e701261f3c04a80d1040e0b5401f814983ea0cb4061876102f226dc27e83c8807f039c04987cf012a0904026803f1cae396473088571cb900fe04987cf012a26ec14282d5029200fc0a68789064e10ac0f4403f81ce024c0268e71007e156c32541498dd6008c57681350f11) (q (ReplayFast.packedGroup 6 0x2ee43788bac80cf019c02b83b081c7135c15b87790572191432b85ad05e20b9429688f10a323b54098406780ce015c0118027044a2a42070c225164d019e02b80dd003600fc0708067056e015c01580e3005203940e180230e8a089459a411385d6044c14c41c389ae0adc3bc82b9087e191432b85510aae1074178802303861b94296878b11e213342a381e70c7217f2072c0570c8a0bc401182251651038e06e81ed0056019c07280e281f30edc5e340e380ae0894442406780ae037400d803f00ce03861198f4d04d21f643e482da80cf085c02b8027004600a40338071844a2c0a033c0570056088c26b87e901ba07b401f8779057210fc2a88557083a03843718237046a08f407182a90576162c7808207039201c4307849900ce189431a86db038d038e37180e10036195c32c80e30cf619ac35881310e161c4440987131e860c54420833d091e01c4103821d04d21f6407c83810602228c45283db114108f621f864d0552162c7808207039226440388d710712125c36c42378036149c296852f1e4e195c1548f0105d21e7c3e285650f8108d60448b068447089457f421780ae064e1128af08227092c32c40e589ae1fa415b87790c8a3bd42a882eb01ca19641b587150225059e3d780dd80ae00fc06e81670326338c121884f03d633920c9c19302ce037402b8243109e085c0f58e6c842f059c06e819300ae090c01f884f0056242c0f582b70056399432b8645057219ac737419382ce015c235416781ba059c0a7805702f2090c0c983e500ae04ea0c9c03f01ba059c0a78057048600ac0bc80b31959059e06e805702ce090c0c981eb8102133a0c9c05701ba059c12181779b9a00a4013851517e5059e015819302ee0f3c06e805703d6008c0b384ce83d7015c0878f028327015c0bb8179005a043c238417780ae32b406e8dcd0056015c0bb8e97174208647898e9882ef00fc02b80dd016605e2074c65901d203920b2c11d0e2d037602b808901b9058601b8c0281bb037401380290046145453d415380ae02240a3c057083504761e08ca902bd043619a85d681bb015c0448178811f2d7c5d18ba70c3e2e8202bc08f0bc6023c07b8056817703c4065810d0e720bba02bc08f023a037406780bb01e20d0417786910a9e043402b8f5b004e00a450e40bb811e047406e80f106820bbc08680ba81bb047406e859f0586109c0478f7b0a2a2c3a06ec05701ba008c0138f5f06de2a440198a5a81bb015c01f802b00460d0c5864057811e0474015803f0036015c22a837102d6054c7b586bf0d2208fc6e34057823a006c015803f028e03741ac8056828f033c00d8153007e006c08e81eb011e1ce408f858f06a607f40a38edf02bb006c7b58739021a0b7c00385b902ba0234091845f0fed054e161880d054504760478153023a0d446ad806304921d5c001817702ca098c0b087c30f8d05963d1881b0ff633c20b0c24906a2098c13a87ff147504760478153023a05940b080cb032605347ad4193823a023c0a9816502c200ac1498313013624120b2c2cb091a162c7808217135e08d20b0c2cb024e1c6415284cf0002088a08ec15302c2064c01f802b1216059454c811d05a5064e01f815302c200ac6e680b31ea105960c98161847a0a1c0b28153007e05841f9814d1e06009c4384161847a0594006828f050e00fc0158507011e054c0138291029a135440b87391e060f642a781610d223b8419682368523012c62f8c6304aa317463084d710f908f601f802b02a60a1c0b28029004e08f45fb830d01963c0a0b2c03f03f60cac143815302ca008c013829109aa0f641ce844714b50a465898b110de6299a143c153005600fc6e680b302a6373401f832b03f60a14154802700460e7419d86f3151d054e047815306a2092414382cb054a1e8c529800500060e6c0bb8cf110350a1e047815304920d44131828704c2201c16b4287873e0e8c51f83c284930b1c1178848846f238c1534153811e178c04781530b1d04361a5810c82a7023c1618249058e054c11b82871ef5054e0a9803f049200ac00682910731054e17e824905520d74013815286bb023c006802b007e0a441b186b9004e320c1ae8c8c86c7009c3ce8c9916aa04bc647435d8f02193217ec08f1ef6092416182c705fa08dc143c39f050d0bf6015803f004e0d8c17e835c8493033c124838d80263d92124c08f06560924011838d15ee298c579812f15d50e360138a8f073a1bcc52d424986a63dec163801b04920ed4471435d9d6e2eb475c86f31cc90d0e58d8b2706862a9219fc34f0fd50c3601382fd910e31e41ec403580c60cfc0cc8831037e08a41d082df006a273c17d863f0aee0fc217cc2c305f6219a047c9c7011d0a4620680870dee3c9c2d08950851b0d3c1c688290a950436065810c828f211c0a3854907d1043617e82a6811f0a44086808f00560c34006812701960be41f6828c85f30a44186800d024e032c086802b05f20f3c146c02905190be614882cb061a00340de820710360724086835d1cd2399c17c8e6a87db006c1b881268523023c148830d019e3c0a186c10d1ea10a46047810d061a0a441378f5115320f960a68074852300ac086803f05220e6648582d2852300ac047803f0166043401f89ab021a0e6414883ec873304344b14291861a043426b841311ba) (ReplayFast.packedGroup 6 0x1b3434e84b3033609e426286ad075619c2098cc2f003e2b9a095ca9b0bea2b92089c8731dd9043e0a6825d1dd903e600f8adc81d311d413640e5978209bc3b684f9177502fe03180bf0102261c071c25d01c32b9400f8c2c817f386470d8c210256007c059cd3d062e2b62058c98719b902ae05980bf01ba02c40a680ab01c23c0c20d40e181563dba059c1c1016502fe0558406816304ec055c0b301ba02fc013805581560384011814d1e0600a4058839d00aa0a2a070c0ab061e3d540e08b5716a2095c5aa824500c20e1c23b8725167502ae013814d01562654055830f004600a41b78a950c5e0a2a055c30f015e02c40e0820f04122d5c5a48929124e1b3c42887ef0fd22d4429485b5086e10cc5aa86db0155037606e8cad01c2005409d80b3061e213c044802316121a1457e40e18166009c5a287fd18a1037605980bf01ba0ea4070803f0046094c06581cb03520aa4152832d030d03861d4830f004e0054011884f152a1a1454340dd816602fc0e080dd01c22ec412b8f1d175e07340fb8489035103860e0800f061e00fc16c81cd004e069c5ab87930d0a21cc5a440dd81ba008c0e08a6c81bb008c0e68029124229c452f81a904ae07dc0658488817f02cc19583a9005607440338f14816700fc01e40a780da1b7a038c03f1ba601340f0406b809a01b2033c21103e5015e15e88dc807f01c4035803f03d6019c02b803f0f5e11aa033c06700d600fc0f5807180d605dc01f406780d600fc0a7805700ce00ac01382ed08f9019e0358dcd007f01ac01f806700e208cc07081fb00e2019c035823314861d641ca857d04ce0a0c401843101c21f8c7af8605115901c602b824300ae01ac033817910e6009c02b806b00560bb403a406780d6019c01f80710166029c06e80bf00a20cdc0408d0281bb00fc038806700d6029c03180bf001a014407240bf807e07ec038c06b00ce02cc01580a7004e008c06e807101020cdc1ce819d115901c603580a70fc2009c03580a700c602cc03380e3001a038403883a500a20a3c117832905be1fec6338c5f18ca317463086cd05e202fa071c023004e01ac0538063151e3d7c3f987e30862081c54582590739037606e8081066e296a06eca5b00a22d1a053c0a70167015c03580b301ba038c0878337028d038e02b8cac81bb015c0598179005a037401380e3021e118c61940e380ae395c74c86f31d2d037602b8f6e8167015c033806b083601465e080870dee1034162805080d7015c044817f00ae0ec4059851500d6015c044802b00ce00fc0bc82331a9e000400d820303660cb406e80230056038c074843b07b23bec26a8b2881d33bec58b40e39df629d206ec0570046299457f8afb08ca2c22035c06b02a6015c04480230a2a004c3d78029156a2b042ea8abe80d7008c02b808902a60e74195803f004e296c21f809d083e153c54a806b1df60cb4354837f03f902ce01180570112009c6e240a780ae090a038c1df05a1019e06e87af00ae0374071808f00ce00fc03880a71a06043c19b81fa814f029c03880dd01c6018c033803f01660034072c8af1a023414070820704b210c43e3847713522f62059c29d06ae111c09783d5155a0ffc68a40a780e2015c0158067007e33cc4aa803f0056019c06e80e3066e0f22038c0e301ba018c0158067007e1fe43f180b3036a10c41038071146609645b18aa7014e2f7a071c0dd0f5e00fc02b80670112202401f806700ae022407180e501d20d5c0118d5310f503a601f80670539038e074803f00ce015c04480dd01c6008c55440e9807e019c02b808901ca03a407c8d0b16c204bc67e40f980462ab449d8aa081d3019c00d805701120374014805f000e008c51c40e5807e00ac033805701120f22071c2330112006c7a681650ee503861d2800d14861d643eb8d13037901c6555801f17c5019e0b380dd00ce015c038808f846603a2038c08f1e7e00fc04780dd00ce01c403180e101c6039400688af07a50396304896481c7019c01580dd00ae3b4c75d810f088e0cdc3e98b2681c300ac5de8bc31766053426a880f066e29ca038c02b0ff21f8c0598431040e03840388b33191903861558c86811f03e4072808f01ba019c07080e302260cdc0408f3682270e74071c113005a038a089c4d7122e3d7a070c06701ba023c089806701ba03e402b80e9040e0382089c43110ee153c3bc40f981ca019c01580dd00ae051c19b802705d903a65218759072a099c13f8eae81cb00ac033803f003602cc3f68ede81c3038407c82590c8a0bc45e240e1876e2f2a047c0670056037402b803f011e0384072810f066e22b2072c02b048103860158057007e2e8c7498ea30e56245a047c02b00ce00fc05988ac80e309641f78c9280b7016c359406782ce015c1d8806700e200ac02b802301c2023c28082251629023e1128a7280e3019c01580dd03da023c038860104660394074802300ae089418f8b0c81cb00ac06e8057007e1cac07287e9004608943bb8b0881cb015c011822280e3023c02b8067005603740f680710052008c07281c301d3135c15b877902261912072c0e5044a2c8a072c64505e21bc475e407180ae009c011822300e2187c623408f80ae019c015808f0c02064c15b802301ca135c3f480e881cb0894535408f80ae00fc04780e50046038e01480e281cb))))) (q (q (q (ReplayFast.packedGroup 6 0x154613802b184a30bc018898b007a14545f641bb80aa089453f802b184a134c0c941b18d1a18041128a7f0056309460f895912ba30bc018803d002e06c46108edf0a6e309c3448551084a024c60e815f0bae0aa41978331021e1d0c0eb81d5089106c660f8031007a089476f802b184a134c788887b1de500460158c25029a0eb453f800700222f4c26a8193901e309a0c4c02b184a053409383d7002e13545e94187830e00f40158c25029a3c0c53f83d1184d061e0158c25029a1e6402e809682ff00ac61284d3043d059e0b38061012d059e0158c2500c2059c0158c25029a0e1c53f817f00aa0b341528377065a0d3c18e8c1d05fe2d020bfc88f184d05e60158c250ab60c140bc8055005630940bf8bd305aa167c42b8c2882ff00ac3178c2482f300ac5018c2482ef00ac612855b06f630ba04bc02b184a025c0b3c35b17a5025e61780970056309460f8a7f02ce01046158c270fa60bdc21889131861059e0158c25029a0e147958b41007a011c60e8211016717cc6134097805602cc6124055812e01540bb800f02ce00ac63e803d185a0c3c3428c9a82ef2a440118c2c8253148c094416798e2059c64d81411859059e04b898d17fe015401e8c2d009a2f940b38c4100c6209c0118c5304ee2a420b3c055185a00f40558369066a323417f85e916a5025e01f8c2c80ab318c616802b18fa053402a8c41012e31c4304806317ca042c45f4097805601546208c2d0282326c6318c7d029a156c3178a27012e2f9202acc2d007e00ac01e8c6300aa31f20b2c0411a75056e1ca886882b313140808a40829734cc1af411d82be047416d81e90f9503fe19183270375024e000880d01920b3c09b80ff02960482048c0930fca032404841579c8a08845c84085807e02120a3c14711b213020a3c4c10986142c54b414391620c2470840a78112029a0a0c03f061e00f206ec0dd0f6e009c0118029152a0ee460140dd80e20f3c06e829301120772038c141109e050c13783cf00e2082c0138c9b123a32420a1c84f00a207720a0c3cf00e2013468b8d1d039a050c68d86330282347c1068d20828305044278050828301341e780710286346c0a0884f05022d9a0a1c04d10e607ea0a0cb19009a2aba09eccb5009a35e2099c7751e01044e01f8dd11cde0c3c76383eb0155025604a8866816b011c01e40939226160448183550cfa1ddc2e580b5107d010614980930082348c0a38d3f1a8e011c69c884f027a2da2020c29302b6024c00d83970126351c6a281331a7237345b4804117d9024e69e8113012634e40a1802b1a82053419b81408127044c69e802b1a82051c69f81571a92024c5598d43101e131426a8a45193d055e6a38d3d02ae031c5f641579a7e00ac6a0814d02ae351409784cf16d1055e69f802b1a82134c4c98997029e2da46a58f210aba0f642c3850f0b5a11041e241478832050e14980890281044e69e81131a45050655e8ab2822700ac6a0814d0526044c2158b69008e34e46a3813d84ca2fb2089c113006234fa089c02b1a820a4c0238d39156605346a189f103a6327c2db811282770a4c02341339a861f8c3fc897f1a8d044e4b38b68821f19343618d70812700ac6a08159001a01440498d3c81d330ac6148259184d020e01580831c3d038e0c482668167053408540478166011c0448eec8167011c018808901632b6c00f8c22808f007402380b1199e213c5c181a10226381c40e891d1c1601444798ad68163018c29b8940808f00746ff8047199e00ac3048e02808f0074015810f1c0500760318047003a385c0748e4d0a6e1ecc61582971992073c597401d808e018c074804701020074721825d15c60d8471d4047803a018c0588047026614dc20140478166213c03181a1104e209466c8b5b008e2074028846c816700ac03181a10a6e037c0598d4102ae0cb43ab824d0eb102ce03185370342209415482b5028202cc3908165098a1bdc66340b39a92073c55940b1803a018c0588133003a02c470d80811c8e097457380b31726230c0a140b3927238fa058c02b00c602c47088e2f010220941598cd504ba2b741b08e2c8163018c41380b319a23364058882501020aa40718a9b085604ec5ad40e399a20d8466b40b391a20ad40598e190102038a059c2a902ca04f4031814711860c5c0b380b314c224e456f416785820d846c341478282051a0b2c0630e42144c3af815705e619cc262854f065a19d433b88770d9619943558372828f34f4559808104b905060168ede827b3854040825d15c20f4471c413b922e111c11084c51642184200ec063003a00ac09d8e11093a0f8a09dc02b00c6020441282b3056a3354719825d017f2b7401583d11c590076031801d107a1c345dd401d817e026403180e900c604ec00e8132827712b403188270162202c1548824803b018c0ff81a100c6020441380b117a633840128461193e007409d854f036221dc2b584310a7a04f40a34133904e337a074c82719b502fe04c8063017e03a42f386e7026605940058411028105964c380e082a7007c5724139803e298205fc063093a02fc6158e170102097459740bf80c602fc25c8ede817f018c18b8eff0262018c18b8109093a02fc09d854f02723d1209dc6cd03da1a7409d88da827303040d888770ad610c429e8139028f14741f0413b8552) (ReplayFast.packedGroup 6 0xaf40a4c17f1c4d02f671081031c1e052471380bd1a5a2b6a0a4ce210206383c0bc8cd309ae05ca081c1491b3e38840818cd309aa27c456d8089012a0eba081c1491b3e053400b816709a6389c093810282cf38844078adb02f60222081c0891c422b6c40781491b3e053426284d519a6005c16a810301fe057a0a4c1490312283c0b38d3e83130ea40c4416782ce2b6c01b8189970e05344e38cf91bdd059e71083ff02ce074c4078d2d0bfe18ec71341499c42022456d83ff03a6052426989b11c4d05fe05880bd82fe02f4044840d0f32277c3c28d9f1bde033471140bd817a2e1a0bfc02b0112387c149817f0721061e149808882ff10344358cb31c5105f615a886082f7030c0bd817d170e225415182a51bde2b1c67c8d9e82fb0c74151417b80760b246cf82a9170e045c56d84b900be21846f7416789a6059a0bcc179194e387a0bcc1051c4e38a40628e210162042c20686f7098a193439089a7055224b469f4177802e0bd20a4c08902ce2b6a04ace210196025400d81490162049c1a440958196388470780951c4e049c00b800d19a62b6c01589f11c3d025605b8e0f019638842698177101e2b6c006809482ef0aa40b9c64d1c510526065801b024e052471340bd802202f40088173138e37bc0078173052600941c881271c4a09946cf4173803e022456d4167901e38820a4c8c902e638a209dc6e90021045e00f8010813b027470f4115804a0042059c31b0249027621c8e2e812f00fc0d28adc80df00940148010803b06340b44011803a308c0378c21002206ec04e8c31012e0404262801100de308400e8089032629fa04ec011183e01bc610801d184605e4018803c802301bc610801d184600ac612809d00aa00445018c30802301bc610802b184a027402a84d300222f4c00e8c2310f605ec5a0409d80222f4c04b801d184604641968177027e30c2008c06f18420074611802b184a135443d8b411de6004204bc06f18420074611802b184a30a404b861f17a5025e04b8c1f0056309400e8c2300de3084614809d00aa3bac2ad8c3106a6153c269852510f62d0204ec097183e01bc6108c29003a308c21c802b184a187c4288bd30c4630c204bcc2900de3084149801d184610e461380890fa629fa037c01d184600ac612806f1862025c61480b3013a2d02059c015005630940378c31003a1a14611409780de30c400e8c230056309404b801508ce3d1c1f4409780de30c45a08115007a025c1c9813b1839025e04b80b3183d04560158c2500de30c400e8379184501be04b801d184602cc60f806f185204046588031007a006c52882bf01d3117c11d406f803a025c059808914fe307c6158c2700de2f4c611899d007a03a43d787771b062d02074c01d1846309c04b8c2b0166307c0378bd3011229fc4ce803d183a34645a085151dbd025e037805517a600ac61284d7184e007461181b1185e19343f482a903810076030801d1842025c074803d005630940a681a514fe309c0158c25101e0ffc269818900a903a600e81671841007600e80e9000204540728c28822b03a400d803d000600746188115183a0da40668c1e822b03a400c8bd3003600f400e8c310056309408a8c1f00ae02cc02a411581d200645e9801b007a0004413405789ae015a074cc2f01d2045426283e908aa114c00e882304bd04560158c250e421fb45f640e98056309400e8c3100aa045c5e98c2709ae19e4329826f12dd0076030801d005630940748b4119ea052461040e9803a045460f80e91842178c0bf805481d303a400e4115803a0a4c04b8c2101d31fcc0da84311852045460e821901d1045600e87e3040e03a200ec03d022a307c0be801d183905f608a8061012e308401e8c1f061230a447e806f17a504560158c25022a2d0402e884f18422164269818700a90456617803d00ca04544318c1c822b00ac61282ff10c20cb415482a50542032c17183c717d902ce08a80b3185104560be8115184505f65dd845509e60ac208ac02b184a0454618810517a6309c3f484c50dee29fc1b6803d03ca34b40e98acb01b5045635d83251ef502ce61380b300360054007803d168229fc07ac2210be502ce07a8c23109e014453f836d016600f207ac0f51d5a00f207acc27005630940d080f51862045453f86f7185e131439080a517da0ee460e411597aa34b207acc2b184e00ac61287e9098a1bdc1f3807b14fd02ce4278b41044202ca037c06f020a03d402a406f983e309c617806f00aa05f40e7811514fe00f401881d30076308c5a08455103a30a207acc27185e01be33c811700de308c53f80f5183e065c2ff83f5134e00f469682a9033e07062c78c30833f00ac6128d2f10a1065e0e481d3007a0b247804117803230bc3248c2b184e19e40378a7f022e0fd46b885f903a618cc01e8c290296080208bc19f185218cc10681c903a600f418181171e0101be0158c25081a01bc6118bc10dee2dbc26287211b022fb2037c02b00de309207ac649052606ec6108225036200ac61284d717a600642628c2714fe256461780310cf2262c01e8bed0bca3c5c18180f508620fd40af841f083a35c42fc82a9095e075c0ea87430532065c39a41b1984e19240dd8c21044a307c0158c25038230bc018898b03c6193401e87e917a617941548c3103623cac02f82848383)) (q (ReplayFast.packedGroup 6 0x25402180110da200ac08184d3003e0232025c01d018a008422e802b00c20304021807f007a0ad40d481cb11ea23a471640218056022c00e80c502b20084052809112260304218804b07b209540544021811600ac00e80a702021aec06080210366039c11c87a9175209cc2f085e70ac1030648185811341029e015801d02b2022c0628043014a244c21880a700ea00343f680810182050c3908e1a814f00441ec86d0814b02540448117011b2b6443d8a60811700ec4cc8095011600c41c68270811703144cc8089003a02040648174804304040ca87cf01cd0076184808b012a0074018801d018a0c24045808915ae38142f982070eee37ac108802117061dac69d401d803a00f2045c01d06120314026830f014d007601580a506fa0c240628089077a032c1e6801d03163b7a00ec01d014a0df406583bd079a00fc18480c501860254045834701a60b7c18085b9011a10c4094801103062952069c08b0036029406182cf01fe0542045c03f0036029400880cb077a022c06283090112030c0b780d301262962069c0a50196006c1de808b018605a400e803f00220314184808902be0c04076812114b10076052837d01960ef41e6801b01160c24062808900760ecc1da834d0daa00740af81e90d4e03ec06b81b88183327c6a0873f03c61eea052c03f00220c2406280890036030418480c501120d6400d803f023a0ecc1dd87d9101a03fc08f80d3014a2964064812502c60dd2069c6bf0c2a05aa052c0a503fa185422d40c5818a11a407b83530526034c01d843d149a0384055830f16ea3acc6d9887b1b6103860698353087a00ec2c782a908d203f407080d3149a0d4c311804301ee0254085803b0b1e3dec154846908762e2407486ad0e8d03a635486a501d2185c1cf828901e503860698a4d06a610f401d8623008611a42c782a901c1042e0698a4d06a610f4311803b0b1e0aa423482930862042c02180e181c203f66ce8ded10c22e12070c46901ee02542c782a906a6033c20f854f0d561aa434880e10d5a05c43a38da101fa2e22085c0ab061e3acc1ec8db081fb1d1c6f8821100e503a630e8619094a1ee2069cf7b0b1e0c64069833302a9034e2f1803f01a603dc07480950086153c00887bd01f9040e5c48d651c6103f666d87791c6103a61a980cf0d561aa434886bf0d82038407e8059070605ba070c35302d2173413040d386a6033c32d857f028e1aa2062c0cf018a32840ed873906b2034a062c0c50032163c7bd835302aa1afc18c80cf077a032c04583cd0d561a440fe83830b8a0c1c07681228197102422f8366818b163c7bd831906a6055435d86c101ee033c170801b06b2029408f845f0c2a07f404581b90a92057403c8a23123d02960b583e90b321bb204dc09b196e02940188cce814b337c775802b19aa156c67080a508d2333204dc41901360224568409b8056335404d80c51276010a062c02b19aa1e645ad8a270ab6178c670408381563962022c09d008a020c008802512c2277c07c40c1820229447a580e8816702546f9843b01660f6442887d309aa37f456a8ccd0c46022205ec01f15a902de6f9802b1be2135c0088025003e34e456a8dfb03c619346f582a9057a032c43382a51b3200342e340b39876010a045cf6b0259010e7258043022a3522021c08b1b52010c6fc80b3016e2e44108813a816f00ac7198e19019201641d6803b15ca33744f88e3c81670044064808b1b52010c6fc80a304ca2e42054c29314820b72047c0310129022e0088153011e022c04a8e1900560f94719408b808637e4008825b08fe045c57282251c7a022c7b38e448117023c0158e330116293c05d8e5102b21c846a4408f811e02a404480e08153022c0218df91b9a0c24059813a811f022c07b808f1c8a02540158e33008637e435c8e50811f022c008801f15ca009405d8d48811700440608e530152023c70c814d008637e400f8ae50116391405b82191e062e4205bc0430dd237e2045c01f15ca010c6fc8181001a022c3d887ab106e3b42047ce53011e02a65028094811f006c0218df904021ba442780b2808700444e38043012a007c1128ae48087010c6d4802b1c66023c70c814d066e0382047ce4b005638cc0478601008636a43fc884f016610c412c8e3c811f391405b808e8087018c0628e0b005638cc72580b70086394c1a888ed1e82081c12780a91c79010e0628e0b005638cc05b8601017a337472581a11ca2182470c884f1722207471e8ec503923c2c021824f0f35031605e8a2f19b903060158e32817b011c03180c5018102de72284ad016e356c1378e45095a02dc05e80630183042c07040bd9c3212b40318a4110b102de719814d06e23862047c08f008e36a2059cb911c8a081c0ab82191b521f8c6fc40b1921e084c6554095816e040c70781491c42025470080b11b3e322c0c38ada8163388404a8e01016234fc4c58e288163025470081031c1e38840598133052e0b8c26280bd19a602c40608f2d092a046c3994133898a0c0c1fa82a90c9e04ca059c1031c1e006c71080bd19a6025470084b10a1a38a44c5864d1a7e26d4154895b1e02057c09b80b2817b025470082b70ef2135c32c82990a9e1ab419686930d5238aa04ac1031c1e05e466980bd1b3e02540bf8d3f1c4e135c22140bd8206383c0bc8cd3017a) (ReplayFast.packedGroup 6 0x2c01f807b1cce07340148d711aa20fd409a886705f61a0c36340e39bda034c666803b01662e0206fc85118763a3a069c02b1cca39cc0158ce91d0200ac01d8b9b1aca30e2052c2131eea05f4022409f8156382204cc6ad0d3502160558dfe80f7367403d8db080f33dc45f3405785e217aa002c007007e00f402b8007000a018c04280990056039403c809f0c12038c625409f995a001a04cc0df000a02640318831069e06fc11689b901a5001600280df014a20c40df809f04561fec13340a5800e00fc083409f800e037c002803f106206fc08389cf045602941334005800e027c011800701c62a0c004800481c7009c003409f80ae001c01f8a2f007901e6031882700af001c02b8f2e80df008c0034057800e00fc15681cd00ae069c103833e80af001c01f82ad039a069c10380270046015c521824f17ae009c0e687f480af022454f8031154501563f48094808f10e40fc803b19b101165c7803b19b500ce668803b1709001e022800703da011c019820504e10116022805508620044015808701f1015602b84350129011602b809503da0154015840f0056015c04a843b008a2e2202fc0890dee01e40788736800f07b40d0806f0066006c02f80068123006c048800680df00ac02b81ed1c621ebc5c4806f00aa00446b2809480df00ac02b801b000e0044037801f1a822b74048c42101ba022203fc01b000d015e015807f00ae384404f8b890f5e36840488e2f1c5a0024718897915b9015e03f809f00ae2e22001c0030719025e001809681c3000c0bb40dd8006044206bc0030f31034e0018338819f000c21540cd80060f2a065c00302d90326001825c818b000c4b340c3800633e2060c003019901d6001807480f3000c03c40b980060eb205ac0030d3102b600181448153000c5b840a780062652052c00314ad028e00188a6813f01fc0488e2f008e3684718809f014638443f1820704b238b2051c07f008e368404f80630006086c04b409f80fe02447178431088e1fe47084047938e011a048c07f0056271c04880471b410246015807f00c602b456e81b51c2238b43e984310f8e191c401407f80fe0d3c048407f80fe00f402380031041024603f80b48117005c54d407f800606840f68185003600ca03bcb890076335202dc02b005b00b404a805b00ee36b403f808a80ef01dc034805a80ef00b45ca8011003e2ba404489c71c9e09946fe405b9c3a38dc02d8ce109aa00b404a809110f62e5202dc0031c3a00b402d8dad002e01dc0218011024e0224500405b80b63834016808e80b7028c0488b94805b3bfc0158e37005a387404f84d5070e3382016c02b014e00b4574805100b500b6016808a8013002405240a780d2024470e40a5800622ea051c00300ee010c16682a5065a0d3c17f8dfc813f10640158e3713f227dc2bc4077805638dc04884d300ed026e00184ce81233904048809f0752026a04fc003012210ac04dc80f15d1024600180910856022a048c02b1c6e135467084d3008613141668760811b050406e408b81163bfa029c38700a5022e0a081dc810300fc04a407b852602aa03bce37172a39544fb89f90aba1444287812f1e420f5c61d84910b0e1dc4720879506c9016e001826f1c92393c03b805b001e229a02dcdad1c822ba42f9807b0442016a03bceff000638dc0d280770ded01fe001802b034a02e437b8e37022201de2628e5508421c846a640698006028a02dc0771729001e001800680af000c0d740338066012a01ac09b19b100ce01e8033006a08bc1188229051a066201ac00304620044119803500c63cac00183370022007c5708a61033a2a6a01ac095011201a400f8a610a022a6a019c03d0022015c00f8033012a00d4001833715ae290c3ac815b065a1a7c0db4033867e10640448a61011a00cc26a80430f9e2a6a02bc00300b600f2025c0031bda0154025801100fe011c02b8d9c80ff153c19f81bf07e2165c13e80e280af0cdc368404b9c26386c70b89c70fc238740238d9d00961d5c3ac824f04663c2c70a404b8fc238740258e1a80ab37b44e380891e89000e03780c9000501063bc8042800b00fc01e8c4d168a3d64627400380060014067804101122ae401181648083020400180cf1abe053403f4003819e0594026803f07f60c3c00280cf000601046b08d6d0d0a01fa020c005019e008c1ef804d007e00c41fd400580560154002803f0081001602a804101160f3c04f804d00aa0dc41fd8091019e001402b82f1105a209c4a640578116013402a80571a6217ac65740578116013403680270bd62f3a02ac0cf013e022c1b88d6d1ad2359c6b18d3b007e01340368ca300ae008c6b58055156d027e06780851a7602140204091812223dc09e8caf04260cd412b81f081230acc3bf88fd1b25022e04580c3194a033c6af8d3d007e34a415980851af200143bf88271aa1022e0a68081124901fe0158d6280ab027c028404f804e0152025c32d074e385a010c75b002100760a080c50042004400e803d006e37ac3a787e501123ba201bc0251a7600dc5c182651c1100de01b8ee8803b00ac00e80c5007e00846ff8e0500960044027838d1705013e01f807f114e022404a804f15ad01fe01f800d1dd1012e0778e028043022c00e80c5004211740258095006201fc0808251098a36741738ac480ff))) (q (q (ReplayFast.packedGroup 6 0x26004803c8017002400d8017001628c200dc009003600fc0368dba803700246cc800d003200540738ccd13e22b5200cc02b198100560158cc1002a00246d8803f1bd9005600c8009003600546dd401b807e007c69c801b007e0044011884f00a202f2011c02b007e024405e401b805600fc00f8d3900fe006c021842115aa008c3b98f01040e0aa46fd810f0c9a131478b8431015200bc5c04023805600fc00f8d39004637ac021807f084207246fd807f003600fc0f1810f199a0aa4049815e804700ac03f8421007e010c00d8dfb00460be40af4023807e0aa4164864d09ae333200fc025007e004200cc0091b6e00fc0734015801201ac6cc400980123d4400740098012007c00a801900c20d6a00cc015001e0e1c4d540158012007c00a8088801300640078009009a26ac264846a801300243cb800e8013003c02689ab001e32ec0078009039a0c3c0d482bd055200cc0118b9d04de20747454023801e0c3c038800900a2008c05a86cd15e900ce007801f039a06a415e82a90046009c2c6832d006600dc0438431011a214461b40378342003c0e6801f00120c3c0f28aed15f2036c3f44033803e003c1878e8d1d1e3a9c73b401f8056007a004c02b003e0024007830f00663114011884f15021be461b4033804e003a00fc88b001d0026015800f1116006400f805d06b6003c062802300122a7200fc00f002a007c73c808300ae00ec673401f802a003c01380311865006654c800e802b003c157801502120f3c007830f00f6135443d862f00462e7c57c802702c100561e7800f061e01ec26a80150fd2357200ac029001f003c003801f1bea006400a8deb003a00c404a806101ca37b41ad8ccd070e045c56a401f8022007c00a8036803f00540078033066a016c00e8e430022096c00f806715c2033c5c6403385fe0a641598021008900660158015001e001c6f88e2f1c06007402d8e31018e004200ac019009200e402a8b5b1726005402182bd09ae19345c5401580920054007803900322d6c49a893708322e2c0258b8509aa251440b84b113360f641fb8032809701440254055802a002400c8011159e005401c80490032015400885e900ba00241ad86d080ab003c66c800f00122b844f189e10832213c70a84d5128a205c1ec84b107f20ff4019c5870b5a0efa00cc0150072012400c8043006601f40628b8509a62e4c3908b6901a2012e09c8010803300540248033027e006402d4033801e03145c64019859a035405a804500761b345c940158072025400a80550066016c2ad80190086019408c82cd06ee012c275406599b628140084019802a0254019805b00ca280c01c4015803201a401c809900d200e404a808f022e012401c8015031e298200ac0390f0a119c00a840d14a2004402d87ef08fe2cba034c049001e01a45c6409981321e14233840d0022007c09540998072023c02180490ef22d6a00cc095009200e4007801900762e34047868880cb025401c855b0359015604a803300b6012401c800f0c5e27444e9805509a2132c70b87ef10a211e423d844a80970cb404c805a8093001c0618065008602dc0328043013e016c01c80c3000e039c0078df5199a012c04a804901c5012e003807d0096134c407838715a90196061800700ca3334082804b01de0e1c05940658072030c00380e71bee027c02d80651bf61b3405a82a91a5a2b5405287e9012a0184028835b0095029600384c509aa1bdc6f6409f8186001c007801d1be9023e04a855b01d901f60a5810504dd00e601580391c22001c6f8806901862e2201cc02b0072010c0038df101862e2402c80b9017d00e601580071be2030c0158077005623347164033806600ac007801d1c5d00ce0198039003a10640078cd901a6011c20f403989aa003c00e887b171a016405c8ae1101e38e2019c00f003a3852007c07d013e003c01c808511fa3344019803b05fe0c84196805b0196023a04fc00f0426027c47e80110dd2007c0528cdb15c6073c021409f80fa003c109809e80fb0304007c00700fa2e04073800f01ea2b52007c00700fa2e040738df70c6606843008247016200e46f6800f081a0a3c4198991034e02542fb8051015a1e1c421407d8022001c02c80b9017900e601580eb012a00e4003807d170237c430085cf0076037a075c07d000e00e45c0800901e501f60608039034203ac47e807d01e22d6c067846c81e300e401d845d14c20d845c540eb80722e0c067860101e102ce0158007016500e60d0800701d603dc22381ab07aa183c0d3831103b200e436e8df681ef019430080f6816702cc6f840f7800e02c409d893901cd03ce6fb80e712f22b52078c0071bd6381c702863d15ad03be0038ded01ce0f4456a409f8276027a076c01d00b5038626280e081d3018403f408b801a022a073c0071be5037e26a803481a700ac04a80d50ab600b4311801d0086011c61d40cb803a032a03dc0e3007e034c03d8cb9061e008c6768a9d0ab6289c0538b5c80f701ec07186230f6e038c01d80d30ab6289c214407b81c600fc069807b19ca32e4675830f140633b203dc03f00f6037c6db8e87061e3c842ad8e8881bf00ec01f80e71b7a2e74187843b01bd039e01d803f09a630ec3a88029101e10ec1fa8b6b0b12298a03dc03f00f639b473381cd03520aa40118aeb0226) (ReplayFast.packedGroup 5 0x22006c02b00823842003c02b000a00fc196800b010a007c0218007012a38440088cd108020032008c005007e002c52780848017001419a800c801300ac01f8007012a007470e88190056001470881f510a2224434d4007800a00fc0038dff0012008470b4007807e001c021800b001b007470e400b807e384c70d8e170d9a3bc41718005007e03340084007807e03747a24003800200f40018007010100260048004800f00fc0038e1480130cb419a80cb1c39001e002803f01362e1410c81f3000e0952001c03d0002001401f8e151c2e089c0084001807a00240018015007e020400580190002003400b801306b6336454d8b5b088e1f4c66b4003805600f401f8009005a007401e80090016006c001861f007e00d2001c03f19b213541ec800303f1006e003803d0012002c01f80d50076011c61d83d901c2010a00ac02b007e0074016400b805600fc016800b003600ac01f8add0112025400a809d017627a200ac02b007e103a005c02b007e01d400d8adc801300f4005802b007e0054004401f85961632004c0090033028c040400b807a0024040800b002e028a005c03d0012020400583d9086212cc2a78d34801700ac01e8009010200fc26a873d09a6002c01f8b5b1306260400c8ccf1d5a045c0454019800a0cd43bf85350eaa07d4185826b07160854499400b800a00fc00980d7199e14d43f6827a801300ac002803f0012002c232862f16b6004c3f4873d1d5a0434667400b800a00ac01f800b1c06043400ac00d1425002e015803f0012002c0218cd5063e2e240158059007e14541a2809680170014003802b05961634196803f1c6217440fb4009800a00ac01f800913ba276400b80d500ee10ec51387df07b210742aa85590a62122c1c783dd00160cd406c8e030e4601ca005c005005600fc00b81f5040e06f4164810d1c050026428843b0ab600fc01d80110f7a2e3a003c1ed000b00540048007000a013400c80c91ebd00160048005003e002400380190112009c0058a82803f0024003803f007a00240038019000a00c41d84019938e002200ac009138e002c0048019000e00540c840198012002c003803f007a006400a802b115a001a00cc031002a001c013830f0032018c5178029130e209442c8a8f152a013c15484c500f20bc4366846f0ce212bc33b897d0335006614f8006802b02240648004801701bc004c009007e004400c800b1702033c05e400b801200fc008800b002a02cc01287ed1a710066004803f0022002c00c80151d5a010c269801f170202cc0738025016e203c69c8ccd01a22b5200fc009007e007c0538ad4803f002400dc03f022d)) (q (ReplayFast.packedGroup 2 0x2040158007007e000c1bc802d0016045c004400b805600fc1bc802d000604c401580a10009002600e8ae0800f00ac01f8a13000700ac00180890122269c02f40038056014a000c005005600f401f80010006001c0a7859f0012021406b82c919a2007440c800c801300fc003859f0552002c14c4007800e) (q (ReplayFast.packedGroup 1 0x14004871f0016068c0f7829a801700040018007000a1c7c0e2829503ed00260018001015e0012003c00301560012001c00f000300f400080e90002) (ReplayFast.packedGroup 0 0x80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31868 : (runProg 6 (evenMask 217) (s31868,get4 s31868 0) p31868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31868 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z6472 u116 116),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1839 u35 35),(R (R Z7066 u71 71) u123 123),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2734,(R Z7580 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z284,Z5573,Z284,Z284⟩,⟨(R u96 Z1235 96),(R Z6736 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u35 35),(R Z7157 u71 71),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z3075,(R Z7669 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z507,Z5861,Z507,Z507⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6833 u116 116),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2183,(R Z7251 u116 116),Z2183,Z2183⟩,Z3393⟩,⟨⟨Z744,(R Z6181 u83 83),Z744,Z744⟩,⟨Z1572,(R Z6959 u83 83),Z1572,Z1572⟩,⟨(R u77 Z2341 77),(R Z7375 u123 123),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3832⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5407,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1114,Z6560,Z1114,Z1114⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7097 u71 71) u83 83),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2795,(R (R Z7606 u83 83) u116 116),Z2795,Z2795⟩⟩,⟨⟨Z310,Z5653,Z310,Z310⟩,⟨(R (R Z1302 u81 81) u121 121),Z6754,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z7176,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3141,(R Z7712 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z559 u67 67),Z6012,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1450 96),(R Z6863 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2230 99),(R Z7292 u123 123),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3510⟩,⟨⟨Z883,Z6261,Z883,Z883⟩,⟨(R u96 Z1606 96),Z6982,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7494 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4778⟩⟩,⟨⟨⟨Z181,Z5498,Z181,Z181⟩,⟨Z1140,(R Z6672 u116 116),Z1140,Z1140⟩,⟨Z1937,(R Z7115 u71 71),Z1937,Z1937⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7622 u83 83) u116 116),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z434 65),Z5704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R Z6777 u123 123),Z1333,Z1333⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7209 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3193,(R (R Z7755 u116 116) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z606,Z6064,Z606,Z606⟩,⟨(R u77 Z1498 77),(R (R Z6888 u71 71) u83 83),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2279 112),(R Z7325 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3618⟩,⟨⟨(R u3 Z942 3),Z6384,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1652 96),(R (R Z7023 u116 116) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7515,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z5026⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5540,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R (R Z1196 u83 83) u119 119),(R Z6718 u83 83),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1963,(R (R Z7133 u71 71) u119 119),Z1963,Z1963⟩,⟨(R (R Z2996 u114 114) u121 121),Z7642,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5801,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1359,(R Z6813 u83 83),Z1359,Z1359⟩,⟨Z2162,(R Z7226 u83 83),Z2162,Z2162⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z663 77),(R Z6124 u71 71),(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1530 32),Z6909,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u13 13),Z7345,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3733⟩,⟨⟨(R Z1036 u83 83),(R Z6429 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1756,(R Z7048 u71 71),Z1756,Z1756⟩,⟨(R u112 Z2478 112),(R Z7548 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5360,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R Z6488 u123 123),Z1096,Z1096⟩,⟨(R u99 Z1845 99),(R Z7084 u71 71),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2754,(R (R Z7584 u83 83) u119 119),Z2754,Z2754⟩⟩,⟨⟨Z289,Z5581,Z289,Z289⟩,⟨(R u96 Z1242 96),(R Z6741 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R (R (R Z7161 u71 71) u116 116) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3101 u123 123),(R Z7677 u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z512,Z5871,Z512,Z512⟩,⟨(R (R Z1412 u83 83) u123 123),Z6838,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2187,(R Z7268 u119 119),Z2187,Z2187⟩,Z3399⟩,⟨⟨(R u77 Z762 77),(R Z6212 u116 116),(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1576 32),(R Z6964 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z7380,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3862⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5422,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1122,(R Z6624 u123 123),Z1122,Z1122⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7102 u71 71) u83 83),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7610 u83 83) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z356,Z5668,Z356,Z356⟩,⟨Z1307,Z6759,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z7181,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7716 u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z564 u67 67),(R Z6031 u71 71),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1457 96),(R Z6867 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z7310,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3533⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6280 u119 119),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),(R Z6988 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R Z7498 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4825⟩⟩,⟨⟨⟨Z185,Z5508,Z185,Z185⟩,⟨Z1145,Z6688,Z1145,Z1145⟩,⟨Z1948,(R Z7120 u71 71),Z1948,Z1948⟩,⟨Z2946,(R Z7626 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5749,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1341,Z6795,Z1341,Z1341⟩,⟨Z2139,(R Z7213 u123 123),Z2139,Z2139⟩,⟨Z3210,(R (R Z7804 u116 116) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u77 Z645 77),Z6084,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1503,(R Z6893 u71 71),Z1503,Z1503⟩,⟨(R u112 Z2286 112),(R Z7329 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3654⟩,⟨⟨Z989,(R Z6402 u83 83),Z989,Z989⟩,⟨(R u96 Z1656 96),(R Z7031 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z7524,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5053⟩⟩,⟨⟨⟨Z262,Z5547,Z262,Z262⟩,⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z6723,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1970,(R Z7145 u71 71),Z1970,Z1970⟩,⟨Z3006,Z7647,Z3006,Z3006⟩⟩,⟨⟨Z495,Z5816,Z495,Z495⟩,⟨Z1369,(R Z6817 u83 83),Z1369,Z1369⟩,⟨Z2168,Z7231,Z2168,Z2168⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 Z667 77),(R Z6137 u71 71),(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1534 32),(R Z6919 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z7349 u119 119),Z2329,Z2329⟩,Z3758⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z6435 u83 83) u119 119),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7052 u71 71),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R Z7563 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5381,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,Z6516,Z1101,Z1101⟩,⟨(R u99 Z1853 99),(R (R Z7089 u71 71) u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7590 u83 83),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z293,Z5586,Z293,Z293⟩,⟨Z1250,(R Z6745 u71 71),Z1250,Z1250⟩,⟨(R u48 Z2041 48),(R Z7166 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,Z7689,Z3109,Z3109⟩⟩,⟨⟨Z522,(R Z5958 u71 71),Z522,Z522⟩,⟨(R u32 Z1424 32),Z6843,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,Z7273,Z2201,Z2201⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6240,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),(R Z6968 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R Z7388 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3875⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5453,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1127,Z6636,Z1127,Z1127⟩,⟨Z1924,(R (R Z7106 u71 71) u83 83),Z1924,Z1924⟩,⟨Z2840,(R (R Z7614 u83 83) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z366,Z5684,Z366,Z366⟩,⟨Z1314,Z6765,Z1314,Z1314⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7185,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3176,Z7726,Z3176,Z3176⟩⟩,⟨⟨Z590,Z6046,Z590,Z590⟩,⟨Z1477,(R Z6871 u116 116),Z1477,Z1477⟩,⟨(R u48 Z2253 48),(R Z7316 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3574⟩,⟨⟨Z923,(R Z6288 u123 123),Z923,Z923⟩,⟨(R u96 Z1643 96),(R Z6997 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z7502,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4900⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5526,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1151,(R (R Z6696 u119 119) u123 123),Z1151,Z1151⟩,⟨Z1954,(R (R Z7124 u71 71) u119 119),Z1954,Z1954⟩,⟨Z2965,(R (R Z7630 u83 83) u123 123),Z2965,Z2965⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5775,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1348,(R Z6802 u119 119),Z1348,Z1348⟩,⟨Z2143,(R Z7217 u83 83),Z2143,Z2143⟩,⟨Z3234,(R (R Z7819 u116 116) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z652 77),(R Z6106 u71 71),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1510,(R (R Z6897 u71 71) u119 119),Z1510,Z1510⟩,⟨Z2300,Z7333,Z2300,Z2300⟩,Z3677⟩,⟨⟨Z1002,(R Z6409 u83 83),Z1002,Z1002⟩,⟨Z1723,(R Z7039 u71 71),Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R Z7529 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z5101⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5560,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1212 32),(R Z6727 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1974,(R Z7149 u71 71),Z1974,Z1974⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7651,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z499,Z5832,Z499,Z499⟩,⟨Z1375,(R Z6823 u116 116),Z1375,Z1375⟩,⟨Z2172,Z7240,Z2172,Z2172⟩,Z3331⟩,⟨⟨Z671,(R (R Z6148 u71 71) u116 116),Z671,Z671⟩,⟨(R u96 Z1548 96),Z6931,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z7355,Z2333,Z2333⟩,Z3762⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R Z6441 u83 83) u123 123),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u115 (R u99 Z1808 99) 115),(R Z7057 u71 71),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨Z2645,(R Z7571 u83 83),Z2645,Z2645⟩,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5394,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z6532,Z1105,Z1105⟩,⟨Z1871,(R (R Z7093 u71 71) u123 123),Z1871,Z1871⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7594 u83 83),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z297,Z5640,Z297,Z297⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6750,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R (R Z7170 u71 71) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7693 u119 119),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z544,(R Z5979 u83 83),Z544,Z544⟩,⟨(R u96 Z1440 96),Z6847,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u35 35),Z7284,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6244 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z6974,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z7489 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3880⟩⟩,⟨⟨⟨Z160,Z5480,Z160,Z160⟩,⟨Z1134,(R Z6656 u116 116),Z1134,Z1134⟩,⟨Z1930,(R Z7111 u71 71),Z1930,Z1930⟩,⟨Z2852,(R (R Z7618 u83 83) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z401 u71 71),Z5695,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1321,Z6769,Z1321,Z1321⟩,⟨Z2113,Z7203,Z2113,Z2113⟩,⟨Z3184,(R Z7750 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z595,(R Z6052 u83 83),Z595,Z595⟩,⟨(R Z1489 u13 13),Z6882,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2269 112),(R Z7320 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3614⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6356,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z7017,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z7507,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4920⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5534,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1163,(R Z6712 u123 123),Z1163,Z1163⟩,⟨Z1958,(R Z7129 u71 71),Z1958,Z1958⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7635,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z472,Z5787,Z472,Z472⟩,⟨Z1355,(R Z6808 u83 83),Z1355,Z1355⟩,⟨Z2151,(R Z7222 u83 83),Z2151,Z2151⟩,⟨(R (R Z3259 u119 119) u123 123),Z7831,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R u77 Z657 77),(R (R Z6117 u71 71) u83 83),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1520 32),Z6903,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2309,Z7340,Z2309,Z2309⟩,Z3708⟩,⟨⟨Z1014,(R Z6421 u83 83),Z1014,Z1014⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7043 u71 71),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),(R Z7544 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5177⟩⟩,⟨⟨⟨Z277,Z5564,Z277,Z277⟩,⟨(R u32 Z1219 32),(R Z6731 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1980,(R Z7153 u71 71),Z1980,Z1980⟩,⟨Z3054,(R Z7665 u123 123),Z3054,Z3054⟩⟩,⟨⟨Z503,Z5852,Z503,Z503⟩,⟨Z1381,Z6828,Z1381,Z1381⟩,⟨Z2179,(R Z7246 u123 123),Z2179,Z2179⟩,Z3339⟩,⟨⟨(R u77 Z702 77),(R (R Z6164 u71 71) u123 123),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1558 96),Z6951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2337 77),Z7361,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3828⟩,⟨⟨Z1071,(R Z6447 u83 83),Z1071,Z1071⟩,⟨Z1831,(R (R Z7062 u71 71) u116 116),Z1831,Z1831⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7575 u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z6476,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1840 u35 35),(R Z7067 u71 71),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2748,(R Z7581 u83 83),Z2748,Z2748⟩⟩,⟨⟨Z285,Z5574,Z285,Z285⟩,⟨(R u96 Z1236 96),(R Z6737 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2004 99),(R (R Z7158 u71 71) u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3077,Z7670,Z3077,Z3077⟩⟩,⟨⟨Z509,Z5862,Z509,Z509⟩,⟨(R Z1409 u123 123),Z6834,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2184,Z7252,Z2184,Z2184⟩,Z3394⟩,⟨⟨(R Z745 u13 13),(R Z6183 u83 83),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1573 32),(R Z6960 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z7377 u116 116),Z2342,Z2342⟩,Z3859⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5414,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1116,(R Z6608 u116 116),Z1116,Z1116⟩,⟨Z1899,(R (R Z7099 u71 71) u83 83),Z1899,Z1899⟩,⟨Z2796,(R Z7607 u83 83),Z2796,Z2796⟩⟩,⟨⟨Z320,Z5654,Z320,Z320⟩,⟨(R (R Z1304 u81 81) u121 121),Z6756,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z7177,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7713,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z560 u67 67),(R Z6016 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1451 96),Z6864,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2233 99),(R Z7307 u83 83),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3512⟩,⟨⟨Z894,Z6265,Z894,Z894⟩,⟨(R u96 Z1607 96),Z6985,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7495 u83 83) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4783⟩⟩,⟨⟨⟨Z182,Z5503,Z182,Z182⟩,⟨Z1142,(R Z6676 u119 119),Z1142,Z1142⟩,⟨Z1941,(R (R Z7116 u71 71) u123 123),Z1941,Z1941⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7623 u83 83) u119 119),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5706,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1335,Z6778,Z1335,Z1335⟩,⟨(R (R Z2135 u97 97) u121 121),Z7210,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3206,Z7760,Z3206,Z3206⟩⟩,⟨⟨Z614,Z6072,Z614,Z614⟩,⟨Z1499,(R Z6889 u71 71),Z1499,Z1499⟩,⟨(R u112 Z2280 112),(R (R Z7326 u83 83) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3619⟩,⟨⟨(R u3 Z944 3),(R Z6386 u119 119),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1653 96),(R Z7024 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z7516 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z5028⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5541,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z6719,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1967,(R Z7134 u71 71),Z1967,Z1967⟩,⟨(R (R Z2997 u114 114) u121 121),Z7644,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5810,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1360,(R (R Z6814 u83 83) u119 119),Z1360,Z1360⟩,⟨Z2164,Z7227,Z2164,Z2164⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z664 77),(R Z6125 u71 71),(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1531 32),(R Z6911 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,Z7346,Z2326,Z2326⟩,Z3735⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6431 u83 83),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7049 u71 71) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),Z7549,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,Z6505,Z1098,Z1098⟩,⟨(R u99 Z1846 99),(R Z7085 u71 71),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7585 u83 83),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z290,Z5583,Z290,Z290⟩,⟨(R u96 Z1244 96),(R (R Z6742 u71 71) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R (R Z7163 u71 71) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3103 u116 116) u123 123),Z7679,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z518,Z5872,Z518,Z518⟩,⟨(R u32 Z1414 32),Z6840,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2188,Z7269,Z2188,Z2188⟩,Z3432⟩,⟨⟨(R u77 Z763 77),Z6216,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1577 32),(R (R Z6965 u83 83) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z7381 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3863⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5423,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨Z1124,Z6625,Z1124,Z1124⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R (R Z7103 u71 71) u83 83) u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7611 u83 83),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z357,Z5669,Z357,Z357⟩,⟨Z1309,(R Z6760 u119 119),Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R Z7182 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7717,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z567,(R Z6032 u71 71),Z567,Z567⟩,⟨(R u96 Z1458 96),Z6868,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z7312,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3563⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6284,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1632 32),Z6991,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R (R Z7499 u83 83) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4848⟩⟩,⟨⟨⟨Z186,Z5514,Z186,Z186⟩,⟨Z1146,(R Z6689 u119 119),Z1146,Z1146⟩,⟨Z1950,(R Z7121 u71 71),Z1950,Z1950⟩,⟨Z2958,(R (R Z7627 u83 83) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z446 65),Z5760,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z6796,Z1342,Z1342⟩,⟨Z2140,Z7214,Z2140,Z2140⟩,⟨Z3211,(R (R Z7806 u116 116) u123 123),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z646 77),(R Z6088 u119 119),(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1505,(R Z6894 u71 71),Z1505,Z1505⟩,⟨(R u112 Z2287 112),(R (R Z7330 u83 83) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3656⟩,⟨⟨Z992,(R Z6404 u83 83),Z992,Z992⟩,⟨(R u96 Z1657 96),(R (R Z7032 u119 119) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z7525 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5055⟩⟩,⟨⟨⟨Z263,Z5548,Z263,Z263⟩,⟨(R u32 Z1203 32),Z6724,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,(R (R Z7146 u71 71) u116 116),Z1971,Z1971⟩,⟨Z3009,(R Z7648 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z496,Z5824,Z496,Z496⟩,⟨Z1371,Z6819,Z1371,Z1371⟩,⟨Z2169,Z7235,Z2169,Z2169⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 Z668 77),(R Z6139 u71 71),(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1535 32),Z6920,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2330 77),Z7350,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3759⟩,⟨⟨(R Z1041 u116 116),(R (R Z6436 u83 83) u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1796 99),(R Z7054 u71 71),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2484 112),(R Z7567 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5389,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z6520 u119 119),Z1102,Z1102⟩,⟨Z1857,(R Z7090 u71 71),Z1857,Z1857⟩,⟨Z2774,(R (R Z7591 u83 83) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z294,Z5595,Z294,Z294⟩,⟨Z1254,(R (R Z6746 u71 71) u123 123),Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R Z7167 u71 71) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,Z7690,Z3115,Z3115⟩⟩,⟨⟨Z539,Z5964,Z539,Z539⟩,⟨(R u32 Z1426 32),(R Z6844 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,(R (R Z7279 u116 116) u119 119),Z2205,Z2205⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6241 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),(R (R Z6969 u83 83) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z7391,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3876⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5469,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1128,(R Z6640 u119 119),Z1128,Z1128⟩,⟨Z1925,(R Z7107 u71 71),Z1925,Z1925⟩,⟨Z2841,(R Z7615 u83 83),Z2841,Z2841⟩⟩,⟨⟨Z377,Z5686,Z377,Z377⟩,⟨Z1315,(R Z6766 u83 83),Z1315,Z1315⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7186 u123 123),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3180,(R Z7727 u119 119),Z3180,Z3180⟩⟩,⟨⟨Z591,Z6048,Z591,Z591⟩,⟨Z1481,Z6875,Z1481,Z1481⟩,⟨(R u48 Z2254 48),Z7317,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3589⟩,⟨⟨Z926,Z6292,Z926,Z926⟩,⟨(R u96 Z1644 96),Z6998,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z7504,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4902⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5528,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1152,(R Z6700 u119 119),Z1152,Z1152⟩,⟨Z1955,(R Z7125 u71 71),Z1955,Z1955⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7631 u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u65 Z452 65),Z5776,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1350,Z6803,Z1350,Z1350⟩,⟨Z2144,(R Z7219 u83 83),Z2144,Z2144⟩,⟨Z3235,(R Z7820 u116 116),Z3235,Z3235⟩⟩,⟨⟨(R u77 Z653 77),(R Z6108 u71 71),(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u77 Z1511 77),(R Z6898 u71 71),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2301,Z7335,Z2301,Z2301⟩,Z3680⟩,⟨⟨Z1005,(R Z6411 u83 83),Z1005,Z1005⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z7040 u71 71) u83 83),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2462 48),Z7530,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z5137⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5561,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z6728,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1975,(R (R Z7150 u71 71) u123 123),Z1975,Z1975⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7660,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z500,Z5836,Z500,Z500⟩,⟨Z1376,Z6824,Z1376,Z1376⟩,⟨Z2176,Z7241,Z2176,Z2176⟩,Z3333⟩,⟨⟨(R Z694 u13 13),(R Z6152 u71 71),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1549 96),(R Z6946 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),(R Z7356 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3763⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6443 u83 83) u123 123),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z7058 u71 71),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2646,(R (R Z7572 u83 83) u116 116),Z2646,Z2646⟩,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5396,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z6548 u116 116),Z1107,Z1107⟩,⟨Z1873,(R Z7094 u71 71),Z1873,Z1873⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7595 u83 83) u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z298,Z5642,Z298,Z298⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6751 u83 83),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),(R Z7171 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7694,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z545,Z5999,Z545,Z545⟩,⟨(R u96 Z1444 96),Z6856,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2217 99),Z7286,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6249,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z6975,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z7490 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3881⟩⟩,⟨⟨⟨Z161,Z5484,Z161,Z161⟩,⟨Z1137,(R (R Z6660 u116 116) u119 119),Z1137,Z1137⟩,⟨Z1931,(R (R Z7112 u71 71) u116 116),Z1931,Z1931⟩,⟨Z2864,(R (R (R Z7619 u83 83) u116 116) u119 119),Z2864,Z2864⟩⟩,⟨⟨(R Z403 u71 71),Z5697,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1326,Z6771,Z1326,Z1326⟩,⟨(R (R Z2130 u97 97) u121 121),Z7204,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3189,Z7751,Z3189,Z3189⟩⟩,⟨⟨Z599,Z6056,Z599,Z599⟩,⟨(R Z1490 u13 13),(R Z6884 u71 71),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2273 112),(R Z7321 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3615⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6361,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),(R Z7018 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R Z7508 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4965⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5537,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z6713 u71 71),Z1164,Z1164⟩,⟨Z1959,(R Z7130 u71 71),Z1959,Z1959⟩,⟨Z2991,Z7636,Z2991,Z2991⟩⟩,⟨⟨Z475,Z5788,Z475,Z475⟩,⟨Z1356,(R Z6810 u83 83),Z1356,Z1356⟩,⟨Z2153,(R (R Z7223 u83 83) u119 119),Z2153,Z2153⟩,⟨(R Z3260 u123 123),(R (R Z7833 u116 116) u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u77 Z658 77),(R (R Z6118 u71 71) u83 83),(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1521 32),(R Z6904 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,(R Z7341 u123 123),Z2312,Z2312⟩,Z3710⟩,⟨⟨Z1015,(R Z6422 u83 83),Z1015,Z1015⟩,⟨Z1749,(R Z7045 u71 71),Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z7545,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5182⟩⟩,⟨⟨⟨Z281,Z5565,Z281,Z281⟩,⟨(R u32 Z1221 32),(R Z6732 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1991,(R (R Z7154 u71 71) u119 119),Z1991,Z1991⟩,⟨Z3056,Z7666,Z3056,Z3056⟩⟩,⟨⟨Z504,Z5857,Z504,Z504⟩,⟨Z1389,Z6829,Z1389,Z1389⟩,⟨Z2180,Z7247,Z2180,Z2180⟩,Z3340⟩,⟨⟨Z715,(R Z6165 u71 71),Z715,Z715⟩,⟨(R u96 Z1559 96),Z6952,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z7370,Z2338,Z2338⟩,Z3829⟩,⟨⟨Z1076,(R Z6448 u83 83),Z1076,Z1076⟩,⟨Z1832,(R Z7063 u71 71),Z1832,Z1832⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7576 u83 83) u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6480 u119 119),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1843 u35 35),(R (R Z7082 u71 71) u83 83),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2749,(R (R Z7582 u83 83) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z286,Z5576,Z286,Z286⟩,⟨(R u96 Z1238 96),(R Z6738 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2014 99),(R (R (R Z7159 u71 71) u116 116) u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3078,Z7672,Z3078,Z3078⟩⟩,⟨⟨Z510,Z5865,Z510,Z510⟩,⟨(R (R Z1410 u83 83) u123 123),Z6836,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2185,(R Z7253 u119 119),Z2185,Z2185⟩,Z3395⟩,⟨⟨(R Z746 u13 13),(R Z6184 u83 83),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1574 32),(R Z6961 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z7378,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3860⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5416,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1119,Z6612,Z1119,Z1119⟩,⟨Z1901,(R (R Z7100 u71 71) u83 83),Z1901,Z1901⟩,⟨Z2797,(R (R Z7608 u83 83) u119 119),Z2797,Z2797⟩⟩,⟨⟨Z353,Z5656,Z353,Z353⟩,⟨(R (R Z1305 u81 81) u121 121),Z6757,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),Z7178,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7714 u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z562 u67 67),Z6020,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6865 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u123 123),Z7308,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3515⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6272 u116 116),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),(R Z6986 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7496 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4812⟩⟩,⟨⟨⟨Z183,Z5505,Z183,Z183⟩,⟨Z1143,Z6680,Z1143,Z1143⟩,⟨Z1942,(R Z7117 u71 71),Z1942,Z1942⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7624 u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z440 65),Z5707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z6793 u83 83),Z1336,Z1336⟩,⟨Z2136,(R Z7211 u119 119),Z2136,Z2136⟩,⟨Z3207,(R Z7763 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z616,Z6076,Z616,Z616⟩,⟨(R u77 Z1500 77),(R Z6890 u71 71),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2281 112),(R Z7327 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3620⟩,⟨⟨(R u3 Z953 3),(R Z6388 u119 119),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1654 96),(R (R Z7025 u116 116) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R Z7518 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z5039⟩⟩,⟨⟨⟨Z247,Z5543,Z247,Z247⟩,⟨(R (R Z1198 u71 71) u119 119),Z6720,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1968,(R (R Z7135 u71 71) u123 123),Z1968,Z1968⟩,⟨(R Z2998 u114 114),Z7645,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5813,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1362,(R Z6815 u83 83),Z1362,Z1362⟩,⟨Z2165,Z7228,Z2165,Z2165⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z665 77),(R Z6127 u71 71),(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1532 32),(R Z6913 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R Z7347 u116 116),Z2327,Z2327⟩,Z3738⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6432 u83 83),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7050 u71 71),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7551,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5374,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,Z6507,Z1099,Z1099⟩,⟨(R u99 Z1848 99),(R Z7087 u71 71),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7587 u83 83),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z291,Z5584,Z291,Z291⟩,⟨(R u96 Z1245 96),(R Z6743 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R Z7164 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,(R Z7682 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z519,Z5942,Z519,Z519⟩,⟨(R u32 Z1419 32),Z6841,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R Z7270 u123 123),Z2189,Z2189⟩,Z3433⟩,⟨⟨(R u77 Z766 77),(R Z6220 u119 119),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1578 32),(R Z6966 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z7382,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z5427,Z141,Z141⟩,⟨Z1125,Z6627,Z1125,Z1125⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7104 u71 71) u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7612 u83 83) u116 116),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z359,Z5671,Z359,Z359⟩,⟨Z1310,Z6761,Z1310,Z1310⟩,⟨Z2083,Z7183,Z2083,Z2083⟩,⟨Z3158,(R Z7723 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z569,Z6036,Z569,Z569⟩,⟨Z1466,(R Z6869 u116 116),Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z7313,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3564⟩,⟨⟨Z920,(R Z6285 u123 123),Z920,Z920⟩,⟨(R u32 Z1636 32),Z6994,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z7500 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4875⟩⟩,⟨⟨⟨Z187,Z5521,Z187,Z187⟩,⟨Z1147,(R Z6691 u119 119),Z1147,Z1147⟩,⟨Z1951,(R (R Z7122 u71 71) u116 116),Z1951,Z1951⟩,⟨Z2959,(R (R (R Z7628 u83 83) u119 119) u123 123),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z447 65),Z5764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z6799,Z1343,Z1343⟩,⟨Z2141,(R Z7215 u83 83),Z2141,Z2141⟩,⟨Z3222,(R Z7807 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u77 Z650 77),Z6092,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u77 Z1508 77),(R (R Z6895 u71 71) u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2292,(R Z7331 u83 83),Z2292,Z2292⟩,Z3660⟩,⟨⟨Z993,(R Z6405 u83 83),Z993,Z993⟩,⟨(R u96 Z1658 96),Z7035,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z7527 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5056⟩⟩,⟨⟨⟨Z267,Z5555,Z267,Z267⟩,⟨(R u32 Z1206 32),(R Z6725 u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,(R Z7147 u71 71),Z1972,Z1972⟩,⟨Z3018,Z7649,Z3018,Z3018⟩⟩,⟨⟨Z497,Z5825,Z497,Z497⟩,⟨Z1373,Z6821,Z1373,Z1373⟩,⟨Z2170,Z7237,Z2170,Z2170⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 Z669 77),(R Z6140 u71 71),(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1546 96),Z6922,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),Z7352,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3760⟩,⟨⟨Z1042,(R Z6437 u83 83),Z1042,Z1042⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R Z7055 u71 71) u83 83),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u112 Z2485 112),(R Z7568 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z6524,Z1103,Z1103⟩,⟨Z1859,(R (R Z7091 u71 71) u119 119),Z1859,Z1859⟩,⟨Z2780,(R Z7592 u83 83),Z2780,Z2780⟩⟩,⟨⟨Z295,Z5597,Z295,Z295⟩,⟨Z1255,(R Z6747 u71 71),Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R (R Z7168 u71 71) u119 119) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R Z7691 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z541,Z5968,Z541,Z541⟩,⟨(R u32 Z1431 32),Z6845,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,(R Z7280 u116 116),Z2208,Z2208⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6242 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),(R Z6970 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z7393 u119 119) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3878⟩⟩,⟨⟨⟨Z158,Z5472,Z158,Z158⟩,⟨Z1131,Z6644,Z1131,Z1131⟩,⟨Z1927,(R Z7108 u71 71),Z1927,Z1927⟩,⟨Z2844,(R (R Z7616 u83 83) u123 123),Z2844,Z2844⟩⟩,⟨⟨Z378,Z5692,Z378,Z378⟩,⟨Z1316,Z6767,Z1316,Z1316⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7187,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3181,(R Z7729 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z593,(R Z6049 u83 83),Z593,Z593⟩,⟨Z1484,(R Z6876 u123 123),Z1484,Z1484⟩,⟨(R u48 Z2259 48),(R Z7318 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3591⟩,⟨⟨(R Z930 u81 81),(R Z6349 u83 83),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1645 96),Z7015,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z7505,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4903⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5529,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1160,Z6708,Z1160,Z1160⟩,⟨Z1956,(R (R Z7126 u71 71) u123 123),Z1956,Z1956⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7632 u83 83) u123 123),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z459,Z5778,Z459,Z459⟩,⟨Z1353,(R Z6806 u83 83),Z1353,Z1353⟩,⟨Z2145,(R Z7220 u83 83),Z2145,Z2145⟩,⟨Z3253,Z7824,Z3253,Z3253⟩⟩,⟨⟨(R u77 Z654 77),(R Z6114 u71 71),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1512 77),(R (R Z6899 u71 71) u123 123),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2303,Z7336,Z2303,Z2303⟩,Z3684⟩,⟨⟨Z1008,(R Z6417 u83 83),Z1008,Z1008⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7041 u71 71),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2465 48),Z7541,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z5156⟩⟩,⟨⟨⟨Z275,Z5562,Z275,Z275⟩,⟨(R u32 Z1216 32),(R Z6729 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1976,(R Z7151 u71 71),Z1976,Z1976⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7661 u116 116),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z501,Z5842,Z501,Z501⟩,⟨Z1378,(R Z6825 u119 119),Z1378,Z1378⟩,⟨Z2177,(R Z7244 u119 119),Z2177,Z2177⟩,Z3335⟩,⟨⟨(R Z695 u13 13),(R (R Z6156 u71 71) u119 119),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1556 96),Z6947,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,Z7357,Z2335,Z2335⟩,Z3764⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6444 u83 83) u123 123),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R Z7060 u71 71),Z1818,Z1818⟩,⟨Z2647,(R Z7573 u83 83),Z2647,Z2647⟩,Z5313⟩⟩⟩,⟨⟨⟨⟨Z87,Z5404,Z87,Z87⟩,⟨Z1111,Z6552,Z1111,Z1111⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7095 u71 71) u83 83),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7596 u83 83),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z299,Z5649,Z299,Z299⟩,⟨Z1281,Z6752,Z1281,Z1281⟩,⟨(R u112 Z2061 112),Z7174,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7705,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z548,Z6004,Z548,Z548⟩,⟨(R u96 Z1445 96),(R Z6859 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2224 99),(R Z7289 u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6251,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z6979,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7491 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4750⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5487,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨Z1138,(R Z6664 u116 116),Z1138,Z1138⟩,⟨Z1932,(R Z7113 u71 71),Z1932,Z1932⟩,⟨Z2865,(R (R Z7620 u83 83) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R Z404 u71 71),Z5699,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1327,Z6772,Z1327,Z1327⟩,⟨(R Z2131 u97 97),Z7205,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3191,(R Z7752 u123 123),Z3191,Z3191⟩⟩,⟨⟨Z600,Z6060,Z600,Z600⟩,⟨(R Z1491 u13 13),(R Z6885 u71 71),(R Z1491 u13 13),(R Z1491 u13 13)⟩,⟨(R u112 Z2274 112),(R Z7322 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3616⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6363,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z7019,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7509,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z5001⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5538,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6714,Z1167,Z1167⟩,⟨Z1960,(R (R Z7131 u71 71) u116 116),Z1960,Z1960⟩,⟨(R (R Z2993 u114 114) u121 121),Z7638,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z5792,Z478,Z478⟩,⟨Z1357,(R Z6811 u83 83),Z1357,Z1357⟩,⟨Z2156,(R Z7224 u83 83),Z2156,Z2156⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7837 u116 116) u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u77 Z659 77),(R (R Z6119 u71 71) u83 83),(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1522 32),Z6905,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2317 u13 13),Z7342,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3716⟩,⟨⟨Z1027,(R Z6423 u83 83),Z1027,Z1027⟩,⟨Z1751,(R Z7046 u71 71),Z1751,Z1751⟩,⟨(R u112 Z2475 112),(R Z7546 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5189⟩⟩,⟨⟨⟨Z282,Z5568,Z282,Z282⟩,⟨(R u96 Z1229 96),(R Z6734 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1992,(R Z7155 u71 71),Z1992,Z1992⟩,⟨Z3060,(R Z7667 u116 116),Z3060,Z3060⟩⟩,⟨⟨Z505,Z5859,Z505,Z505⟩,⟨Z1398,Z6831,Z1398,Z1398⟩,⟨Z2181,Z7249,Z2181,Z2181⟩,Z3341⟩,⟨⟨Z723,(R Z6168 u71 71),Z723,Z723⟩,⟨(R u96 Z1560 96),(R Z6955 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2339 77),(R Z7371 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3830⟩,⟨⟨(R Z1089 u81 81),Z6456,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1833,(R (R Z7064 u71 71) u119 119),Z1833,Z1833⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7577 u83 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5359,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1095,Z6484,Z1095,Z1095⟩,⟨Z1844,(R Z7083 u71 71),Z1844,Z1844⟩,⟨Z2750,(R Z7583 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z287,Z5577,Z287,Z287⟩,⟨(R u96 Z1241 96),(R Z6740 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R Z7160 u71 71) u116 116),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z3094,(R Z7675 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z511,Z5870,Z511,Z511⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6837 u123 123),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2186,(R Z7266 u116 116),Z2186,Z2186⟩,Z3397⟩,⟨⟨Z749,Z6192,Z749,Z749⟩,⟨(R u32 Z1575 32),(R Z6963 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z7379 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3861⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5417,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1121,(R Z6616 u119 119),Z1121,Z1121⟩,⟨Z1906,(R (R (R Z7101 u71 71) u83 83) u116 116),Z1906,Z1906⟩,⟨Z2807,(R Z7609 u83 83),Z2807,Z2807⟩⟩,⟨⟨Z354,Z5662,Z354,Z354⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6758 u116 116),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2071 112),Z7180,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3155 u117 117),Z7715,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),(R Z6029 u71 71),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1456 96),Z6866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z7309,Z2242,Z2242⟩,Z3528⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6276,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),Z6987,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R (R Z7497 u83 83) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4820⟩⟩,⟨⟨⟨Z184,Z5507,Z184,Z184⟩,⟨Z1144,(R Z6684 u123 123),Z1144,Z1144⟩,⟨Z1943,(R Z7118 u71 71),Z1943,Z1943⟩,⟨(R Z2892 u116 116),(R (R Z7625 u83 83) u123 123),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z5724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1338,Z6794,Z1338,Z1338⟩,⟨Z2138,Z7212,Z2138,Z2138⟩,⟨Z3208,(R Z7768 u123 123),Z3208,Z3208⟩⟩,⟨⟨Z617,(R Z6080 u116 116),Z617,Z617⟩,⟨(R u77 Z1502 77),(R Z6891 u71 71),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2285 112),(R (R Z7328 u83 83) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3653⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6392,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),(R Z7029 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R Z7520 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z5046⟩⟩,⟨⟨⟨Z261,Z5545,Z261,Z261⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z6721,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1969,(R Z7136 u71 71),Z1969,Z1969⟩,⟨Z3005,(R Z7646 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z489,Z5815,Z489,Z489⟩,⟨Z1364,(R (R Z6816 u83 83) u123 123),Z1364,Z1364⟩,⟨Z2167,Z7230,Z2167,Z2167⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z666 77),(R Z6128 u71 71),(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1533 32),Z6916,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2328 77),Z7348,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3741⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z6433 u83 83) u119 119),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7051 u71 71) u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7557 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,(R Z6512 u116 116),Z1100,Z1100⟩,⟨(R u99 Z1851 99),(R Z7088 u71 71),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7589 u83 83),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z292,Z5585,Z292,Z292⟩,⟨(R u96 Z1247 96),(R (R Z6744 u71 71) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R (R Z7165 u71 71) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,Z7686,Z3108,Z3108⟩⟩,⟨⟨(R u3 Z521 3),Z5956,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1420 32),(R Z6842 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,(R Z7272 u116 116),Z2192,Z2192⟩,Z3434⟩,⟨⟨(R Z775 u71 71),Z6224,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u32 Z1580 32),(R (R Z6967 u83 83) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R (R Z7386 u116 116) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3874⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5428,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1126,(R Z6632 u116 116),Z1126,Z1126⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7105 u71 71) u83 83) u123 123),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7613 u83 83),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z360,Z5679,Z360,Z360⟩,⟨Z1313,Z6763,Z1313,Z1313⟩,⟨Z2084,(R Z7184 u119 119),Z2084,Z2084⟩,⟨Z3163,(R Z7725 u123 123),Z3163,Z3163⟩⟩,⟨⟨Z588,Z6040,Z588,Z588⟩,⟨Z1471,(R (R Z6870 u116 116) u119 119),Z1471,Z1471⟩,⟨(R u48 Z2249 48),Z7315,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3566⟩,⟨⟨Z921,(R Z6287 u123 123),Z921,Z921⟩,⟨(R u32 Z1642 32),(R Z6995 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z7501,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4893⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5524,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1148,(R Z6692 u119 119),Z1148,Z1148⟩,⟨Z1953,(R Z7123 u71 71),Z1953,Z1953⟩,⟨Z2962,(R (R Z7629 u83 83) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5767,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1347,(R Z6800 u116 116),Z1347,Z1347⟩,⟨Z2142,(R Z7216 u83 83),Z2142,Z2142⟩,⟨Z3229,(R Z7810 u123 123),Z3229,Z3229⟩⟩,⟨⟨(R u77 Z651 77),Z6100,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u77 Z1509 77),(R Z6896 u71 71),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2295,Z7332,Z2295,Z2295⟩,Z3672⟩,⟨⟨Z999,(R Z6408 u83 83),Z999,Z999⟩,⟨Z1712,(R Z7037 u71 71),Z1712,Z1712⟩,⟨(R u48 Z2457 48),Z7528,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z5072⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5558,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z6726,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,(R (R Z7148 u71 71) u119 119),Z1973,Z1973⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7650 u123 123),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z498,Z5827,Z498,Z498⟩,⟨Z1374,Z6822,Z1374,Z1374⟩,⟨Z2171,Z7238,Z2171,Z2171⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z670 77),(R Z6144 u71 71),(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1547 96),Z6929,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7354,Z2332,Z2332⟩,Z3761⟩,⟨⟨Z1044,(R Z6440 u83 83),Z1044,Z1044⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z7056 u71 71),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u112 Z2487 112),(R Z7570 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5393,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z6528 u123 123),Z1104,Z1104⟩,⟨(R Z1870 u116 116),(R Z7092 u71 71),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7593 u83 83) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z296,Z5624,Z296,Z296⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6748,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R (R Z7169 u71 71) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7692,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z542,(R Z5978 u83 83),Z542,Z542⟩,⟨(R u32 Z1432 32),(R Z6846 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2211 u35 35),(R Z7282 u116 116),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6243 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z6971,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),Z7396,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3879⟩⟩,⟨⟨⟨Z159,Z5473,Z159,Z159⟩,⟨Z1133,(R Z6647 u123 123),Z1133,Z1133⟩,⟨Z1929,(R Z7110 u71 71),Z1929,Z1929⟩,⟨Z2847,(R Z7617 u83 83),Z2847,Z2847⟩⟩,⟨⟨Z379,Z5694,Z379,Z379⟩,⟨Z1317,Z6768,Z1317,Z1317⟩,⟨Z2110,(R Z7202 u83 83),Z2110,Z2110⟩,⟨Z3182,Z7749,Z3182,Z3182⟩⟩,⟨⟨Z594,(R Z6051 u83 83),Z594,Z594⟩,⟨(R Z1487 u13 13),(R Z6878 u119 119),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨(R u48 Z2261 48),Z7319,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3596⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6351 u83 83),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),(R Z7016 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R Z7506 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4905⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5531,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1161,(R Z6709 u123 123),Z1161,Z1161⟩,⟨Z1957,(R Z7127 u71 71),Z1957,Z1957⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7633,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z471,Z5785,Z471,Z471⟩,⟨Z1354,(R Z6807 u83 83),Z1354,Z1354⟩,⟨Z2146,(R (R Z7221 u83 83) u116 116),Z2146,Z2146⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7829 u119 119),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R u77 Z656 77),(R Z6116 u71 71),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1514,(R Z6900 u71 71),Z1514,Z1514⟩,⟨Z2306,Z7338,Z2306,Z2306⟩,Z3707⟩,⟨⟨Z1009,(R Z6419 u83 83),Z1009,Z1009⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7042 u71 71),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),(R Z7542 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5164⟩⟩,⟨⟨⟨Z276,Z5563,Z276,Z276⟩,⟨(R u32 Z1218 32),Z6730,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,(R (R Z7152 u71 71) u116 116),Z1977,Z1977⟩,⟨Z3052,Z7664,Z3052,Z3052⟩⟩,⟨⟨Z502,Z5849,Z502,Z502⟩,⟨Z1380,Z6826,Z1380,Z1380⟩,⟨Z2178,Z7245,Z2178,Z2178⟩,Z3337⟩,⟨⟨Z697,(R Z6160 u71 71),Z697,Z697⟩,⟨(R u96 Z1557 96),Z6948,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2336 77),(R Z7358 u119 119),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3827⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6445 u83 83),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1830,(R Z7061 u71 71),Z1830,Z1830⟩,⟨Z2648,(R (R Z7574 u83 83) u119 119),Z2648,Z2648⟩,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5405,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1112,(R Z6556 u119 119),Z1112,Z1112⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7096 u71 71) u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2786 u114 114),(R Z7605 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z309,Z5651,Z309,Z309⟩,⟨(R Z1301 u81 81),Z6753,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2064 112),(R Z7175 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3134,(R Z7710 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z557,(R Z6008 u116 116),Z557,Z557⟩,⟨(R u96 Z1446 96),Z6860,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2226 99),Z7291,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6252,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z6981,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z7493 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4767⟩⟩,⟨⟨⟨Z180,Z5493,Z180,Z180⟩,⟨Z1139,(R (R Z6668 u116 116) u123 123),Z1139,Z1139⟩,⟨Z1934,(R (R Z7114 u71 71) u119 119),Z1934,Z1934⟩,⟨Z2866,(R (R (R Z7621 u83 83) u116 116) u123 123),Z2866,Z2866⟩⟩,⟨⟨Z405,Z5702,Z405,Z405⟩,⟨Z1329,(R Z6775 u119 119),Z1329,Z1329⟩,⟨(R (R Z2133 u97 97) u121 121),Z7208,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3192,Z7753,Z3192,Z3192⟩⟩,⟨⟨Z601,Z6062,Z601,Z601⟩,⟨Z1497,(R Z6887 u71 71),Z1497,Z1497⟩,⟨(R u112 Z2275 112),(R Z7324 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3617⟩,⟨⟨Z941,(R Z6380 u116 116),Z941,Z941⟩,⟨(R u96 Z1651 96),Z7021,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z7512,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z5020⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5539,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R (R Z1195 u71 71) u83 83),Z6715,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1962,(R Z7132 u71 71),Z1962,Z1962⟩,⟨(R (R Z2994 u114 114) u121 121),Z7640,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5794,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1358,(R (R Z6812 u83 83) u116 116),Z1358,Z1358⟩,⟨Z2159,(R (R Z7225 u83 83) u123 123),Z2159,Z2159⟩,Z3264⟩,⟨⟨(R u77 Z660 77),(R (R Z6120 u71 71) u83 83),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1523 32),Z6906,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2318 u13 13),Z7343,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3719⟩,⟨⟨Z1029,(R (R Z6428 u83 83) u116 116),Z1029,Z1029⟩,⟨Z1753,(R (R Z7047 u71 71) u116 116),Z1753,Z1753⟩,⟨(R u112 Z2477 112),Z7547,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5191⟩⟩,⟨⟨⟨Z283,Z5571,Z283,Z283⟩,⟨(R u96 Z1232 96),(R (R Z6735 u71 71) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,(R (R Z7156 u71 71) u123 123),Z1993,Z1993⟩,⟨Z3061,Z7668,Z3061,Z3061⟩⟩,⟨⟨Z506,Z5860,Z506,Z506⟩,⟨(R Z1407 u83 83),Z6832,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2182,Z7250,Z2182,Z2182⟩,Z3392⟩,⟨⟨Z741,Z6172,Z741,Z741⟩,⟨(R u96 Z1561 96),Z6958,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2340 77),(R Z7373 u119 119),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3831⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6464,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1834,(R Z7065 u71 71),Z1834,Z1834⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7578 u83 83),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31868 ok31868)
