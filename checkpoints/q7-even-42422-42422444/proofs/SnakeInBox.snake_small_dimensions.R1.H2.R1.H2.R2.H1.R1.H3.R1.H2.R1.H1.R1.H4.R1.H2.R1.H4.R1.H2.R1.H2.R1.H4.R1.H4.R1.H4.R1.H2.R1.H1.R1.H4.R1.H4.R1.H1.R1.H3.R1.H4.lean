import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s37114 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3227987) (lf 7748542328248197529636) (lf 1138821)) (node (lf 22542605918217) (lf 9371720692151699734552) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105505) (lf 666607520298729480) (lf 2105505) (lf 2105505)) (node (lf 1876131) (lf 8560172030501967134728) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 900809545336029200) (lf 8781560004074392862770) (lf 95117487743109)) (node (lf 34637770743847) (lf 9372026939125384740892) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 84671052595222) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 801717706734059532) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 981877088682983464) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622771) (lf 7379535391378320605224) (lf 12416622771) (lf 12416622771)) (node (lf 117661972979858) (lf 945847186716147745) (lf 117661972979858) (lf 117661972979858)) (node (lf 1711438235534458940) (lf 8560199058696801173524) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 121506572230805) (lf 5756068777307456864272) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550824091) (lf 9371864822732938641460) (lf 12550824091) (lf 12550824091)) (node (lf 14698569931) (lf 630578721870413832) (lf 14698569931) (lf 14698569931)) (node (lf 3473695) (lf 7748371185964799000602) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 8781415882289246978086) (lf 13221798021)) (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649892996) (lf 1157536164036034568) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621357445551554600) (lf 6272559594774731063308) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 13892837521) (lf 918823944382414872) (lf 1044946171472969802) (lf 13892837521)) (node (lf 16040452267) (lf 9150368773764572102686) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 130852689133590) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980582629) (lf 909808493555531796) (lf 16980582629) (lf 16980582629))) (node (node (lf 13745439023113) (lf 1135001675037114412) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 7600842279266732589100) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 1044928582843695146) (lf 14295916693) (lf 14295916693)) (node (lf 1056895) (lf 765702099425329174) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798358) (lf 9297861653864642740240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107357) (lf 9371864833728054919240) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 882780298318888968) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 8560054946807259938842) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 8560235097389424853030) (lf 110511187435657)) (node (lf 129204361732267) (lf 8043537106642709839900) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638012101) (lf 747686058225090572) (lf 15638012101) (lf 15638012101)) (node (lf 1925323) (lf 6051225687487578062860) (lf 1925323) (lf 1925323))) (node (node (lf 14026940553) (lf 918823944650850332) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 9297996769550045495326) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1044919782924886042) (lf 5436465229) (lf 5436465229)) (node (lf 16711868599) (lf 7453223277486374420500) (lf 16711868599) (lf 16711868599))) (node (node (lf 50031738724379) (lf 1135006073083625524) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 8855355984270085161004) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1071954578654478386) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 882798990016725014) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 8855211853688846254096) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 6125057697579801018376) (lf 8523604047) (lf 8523604047)) (node (lf 3359031) (lf 909811794372542490) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624369291) (lf 3473789) (lf 7748542331546732412970) (lf 13624369291)) (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 765700457271476244) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740367253582) (lf 7231871351402665394188) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1243039678521868309) (lf 927831144039825438) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 102816619602099) (lf 9298239963929923944478) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 1157536165915082788) (lf 14027432081) (lf 14027432081)) (node (lf 17114833115) (lf 7748398204264028389396) (lf 17114833115) (lf 17114833115))) (node (node (lf 6862900449933387776138) (lf 1135019267223158860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 8855337970971087274030) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1044950573076250706) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 1071964470836232214) (lf 3408153) (lf 3408153))) (node (node (lf 8412490009117514285188) (lf 9297861658262689251352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499769) (lf 9298239996915272777818) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 8781397851398063046664) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293509) (lf 7453250307880231714852) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 8560235096289913225252) (lf 1335435)) (node (lf 57727112224777) (lf 7896017195049270280216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459212463857270853) (lf 725164211529007112) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638241477) (lf 8560199052099731406856) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 981874338628845584) (lf 1044932977333436466) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 6641602572536254922782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 141298653020182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184944) (lf 8560172032700990390284) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7822230220957885309074) (lf 783720904101576748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 9371846801737359360040) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 1044926381672955942) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072797) (lf 8781596016378737475604) (lf 2072797) (lf 2072797))) (node (node (lf 103914386137229) (lf 9371630615761105649680) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124085) (lf 8043618185729653817398) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 6124985639985762959368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195173) (lf 6272640667264605274138) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3244397) (lf 8560090982201348735014) (lf 1122313)) (node (lf 6789194545579406164104) (lf 6641539521041959993372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1687752) (lf 1157552656710696968) (lf 1687752) (lf 1687752)) (node (lf 136905372803273) (lf 666609717912698892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113260302041226) (lf 1080953530968047640) (lf 113260302041226) (lf 113260302041226)) (node (lf 8781505959783715651750) (lf 8043591150937750011934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262754990161999) (lf 1157516374034399258) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 16711852213) (lf 1071938082556788756) (lf 16711852213) (lf 16711852213))) (node (node (lf 84628054252200188107210772) (lf 963865988708352046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957927) (lf 9371756731943835041836) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1071950180607967274) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105599) (lf 945846087204503574) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 7526983229984559317008) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 9298276015816687157320) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 74774038626312) (lf 16980353237) (lf 16980353237)) (node (lf 3326251) (lf 7453286331179692605466) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900803498022609028) (lf 3408249) (lf 8781695105466144456742) (lf 900803498022609028)) (node (lf 8633859947400709554314) (lf 8855211860285916020764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 1157532865769537548) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930605) (lf 7453178237092054122508) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 8855355976573503766558) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 88521021685786) (lf 5436448841) (lf 5436448841)) (node (lf 16644751542) (lf 8781388850795878055956) (lf 16644751542) (lf 16644751542))) (node (node (lf 87421711769747) (lf 1144014371850010678) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 8855392013067104190508) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 1157540566109143108) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 93465736462358) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447624741) (lf 8043618164838932889616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819325111) (lf 9298276018015710412876) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 7453223270889304653832) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 8781596019677272358938) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 8560235099588448108586) (lf 42333143965709)) (node (lf 103915460059301) (lf 8043681221830785957916) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398221003) (lf 1157532866306408468) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507192090799) (lf 8781397853597086302220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 1116982328389730334) (lf 99516071190675) (lf 99516071190675)) (node (lf 837769598330101922) (lf 7379472340983537303592) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 8855378520966094717072) (lf 90170758889508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980336827) (lf 7231925398996240449556) (lf 16980336827) (lf 16980336827))) (node (node (lf 8043618171440365453450) (lf 981902377450422358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 9298077843139431333934) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 1071972170840522834) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 1071967769371164694) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 6862900447727854010392) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 9372063014101892137072) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 7748398197666958622728) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 8781415881189735350308) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 10000343173) (lf 3375457) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 97318121824421) (lf 7822338305145354944536) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 765700456466169864) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 945830695786921992) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 734172511369134104) (lf 909834884116725828) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 8855211861385427648542) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 141300398063638) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 945832894810177548) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 900814494413422636) (lf 2080579607) (lf 2080579607)) (node (lf 12416622757) (lf 8855364989270316662824) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731860) (lf 1157555957258895398) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1720445434923434046) (lf 801725399422943254) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 6936696433977169445004) (lf 6715317483540607893520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 8855419042361449857082) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 7748299118475156291592) (lf 8389369947) (lf 8389369947)) (node (lf 3326245) (lf 7748380193164053757978) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 7748515307749944885286) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 7822131141761518780444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874309) (lf 725160913262510092) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 765688905285681164) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187857) (lf 734173611149213724) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 8043600158137004769310) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 801729254693158938) (lf 14966972619) (lf 14966972619)) (node (lf 15369674933) (lf 7231817312605183361044) (lf 15369674933) (lf 15369674933))) (node (node (lf 828750302635262088) (lf 837768497676632116) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292339) (lf 8043618180232095678508) (lf 12819292339) (lf 12819292339)) (node (lf 1761367) (lf 909824992068845618) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 765703198936973334) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 9297870661063897497616) (lf 270353) (lf 270353)) (node (lf 9298010295745849426076) (lf 9150512914241415659596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353181) (lf 6272586614173472079880) (lf 16980353181) (lf 16980353181)) (node (lf 3359023) (lf 8781451904489196240922) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155211) (lf 3506553) (lf 8560090984400371990570) (lf 1155211)) (node (lf 59926672416811) (lf 6862999529118679597084) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 1157540562351046668) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441600868396) (lf 6567779557548658819084) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14161240211) (lf 1144003926019784732) (lf 14161240211) (lf 14161240211)) (node (lf 16174686377) (lf 8855364983772758523934) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157516374705487908) (lf 5436416017) (lf 5436416017)) (node (lf 1693423836756508728) (lf 7453232284685629177876) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 120407060603027) (lf 1135009371618508858) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 9150666019036560490540) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 945866983227408458) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 945853783786012694) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 9372026932528314974224) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9298276019115222040654) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 8781388844198808289288) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 7231871364596804927524) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006484530069517) (lf 3539327) (lf 7453367409167124955186) (lf 1207006484530069517)) (node (lf 103915460010125) (lf 9371864809538799108124) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398212746) (lf 1044923634168954900) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773255855) (lf 7748398199865981878284) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117110136283283) (lf 810740302842593320) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 9150359772062875484200) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1157518573862993958) (lf 6107603027) (lf 6107603027)) (node (lf 15772377275) (lf 801722104780570644) (lf 15772377275) (lf 15772377275))) (node (node (lf 33537051025421) (lf 1135026963804553306) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 9372026949020989390894) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 141303216980076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 127550597431318) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348211239) (lf 6346436649659320827928) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548465) (lf 88520619204628) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 7231925392399170682888) (lf 1810593) (lf 1810593)) (node (lf 3260747) (lf 8560090981101837107236) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 11074117765) (lf 3490145) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 97318121824393) (lf 9150566928849641881624) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 801715509120090120) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 1071931485487726600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046286980976582788) (lf 810737553325326360) (lf 1044942872938086468) (lf 7527046286980976582788)) (node (lf 105015105904807) (lf 6862972508620426952734) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989769924) (lf 127554154201110) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9445818464106941382832) (lf 747678904554274836) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447000599) (lf 963864889196724268) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148056213) (lf 9298275998224501112872) (lf 12148056213) (lf 12148056213)) (node (lf 14832804051) (lf 909820594022334506) (lf 14832804051) (lf 14832804051)) (node (lf 2089183) (lf 1044919782924828694) (lf 2089183) (lf 2089183))) (node (node (lf 8117414157133615890572) (lf 7895909104260166680592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 9372026955618059157562) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 738665108095549448) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 6567806586843004485658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 7748542329347709157414) (lf 92919001325701)) (node (lf 163830319906859) (lf 9150296715071022415900) (lf 163830319906859) (lf 163830319906859)) (node (lf 12101532535098593320968) (lf 725164211797442572) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1117024664621220008) (lf 945832893064855564) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9731940489) (lf 810737553593761820) (lf 9731940489) (lf 9731940489)) (node (lf 7583703085) (lf 7896044219945569435678) (lf 7583703085) (lf 7583703085)) (node (lf 16040845519) (lf 909815645750247450) (lf 16040845519) (lf 16040845519)) (node (lf 136354744402100) (lf 6125057704176870785044) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 7969822190145161560200) (lf 963869287243235380) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 9371846803936382615596) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 1044932980890206258) (lf 14967038163) (lf 14967038163)) (node (lf 3416479) (lf 945847186716147734) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 6862963493724590800912) (lf 1319057) (lf 1319057)) (node (lf 4228341791) (lf 9150548943038434689100) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 7748326140072920563720) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 882790196608270362) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1269899) (lf 3375485) (lf 7748515309948968140842) (lf 1269899)) (node (lf 59927477723179) (lf 7379535384781250838556) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486237360290627659) (lf 1157555955514064908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 738667311950757900) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004497941) (lf 810737553727979550) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 9150566932148176764958) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 1157522971775352868) (lf 16174948559) (lf 16174948559)) (node (lf 2040041) (lf 8781397857995132813332) (lf 2040041) (lf 2040041))) (node (node (lf 102815008776339) (lf 954875282128011340) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 111061479817290) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 909834881834975254) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 7453232278088559411208) (lf 778321) (lf 778321)) (node (lf 3178821) (lf 747687705345048612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293049483) (lf 774708755769425936) (lf 8781532982476628590642) (lf 95118293049483)) (node (lf 846773498580123788) (lf 9150566931048665137180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 42336231399437) (lf 1071945231933227028) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 7231925394598193938444) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108257235077) (lf 918826693899681832) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363464596172608782356) (lf 8855220874082240544808) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211795902611) (lf 1157522971909570598) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554170359994) (lf 8560172037099036901396) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 85837127663781805736280084) (lf 1144046257687216240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325099) (lf 7896044232040197341236) (lf 12819325099) (lf 12819325099)) (node (lf 14832853195) (lf 6124949611188743929864) (lf 14832853195) (lf 14832853195)) (node (lf 3522845) (lf 6272631660065350516762) (lf 3522845) (lf 3522845))) (node (node (lf 100067236438178) (lf 7527046284777389129752) (lf 100067236438178) (lf 100067236438178)) (node (lf 1515681) (lf 17247862817) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 801715507710803976) (lf 2105553) (lf 2105553)) (node (lf 3490125) (lf 7748515306650433257508) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1204357) (lf 3277139) (lf 8560199067492894195748) (lf 1204357)) (node (lf 57727112241189) (lf 6715425574329711493144) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 74769005461512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925283) (lf 882780301003620360) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 918823943845543952) (lf 8560235103986494619698) (lf 95118293082253)) (node (lf 61026049810471) (lf 9372062967922403770396) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 90170758299670) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946225) (lf 8781451896792614846476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 1080956280485314600) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995749) (lf 8043618178033072422952) (lf 103915996995749) (lf 103915996995749)) (node (lf 119860996235410) (lf 1157540564095877158) (lf 119860996235410) (lf 119860996235410)) (node (lf 1711438235534327868) (lf 909808495837659156) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 103914386186381) (lf 6346364587667236257808) (lf 103914386186381) (lf 103914386186381)) (node (lf 12550758555) (lf 9298239976024551850036) (lf 12550758555) (lf 12550758555)) (node (lf 120410684874907) (lf 666607513118081032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 8560027925209495666714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188425) (lf 3342697) (lf 7231925408891845099558) (lf 188425)) (node (lf 128104984289445) (lf 9298275989428408090648) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276696404100) (lf 945844441561317384) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1621361843598065704) (lf 6567707499954620760076) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 13892968593) (lf 954852741401444376) (lf 1044950569519480914) (lf 13892968593)) (node (lf 12819226791) (lf 6715425577628246376478) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 141303216979990) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980582613) (lf 945837291111366676) (lf 16980582613) (lf 16980582613))) (node (node (lf 48929945346069) (lf 1144008874291871788) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680279) (lf 8855220876281263800364) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368581) (lf 1157552658992398378) (lf 14564368581) (lf 14564368581)) (node (lf 1056893) (lf 801730896981164054) (lf 1056893) (lf 1056893))) (node (node (lf 10551960982613844549658) (lf 9371648630159615164432) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091067) (lf 9150666034429723279432) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 909801896485765128) (lf 16980353243) (lf 16980353243)) (node (lf 3195179) (lf 765696606296424474) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261177481) (lf 3539315) (lf 945847188461338662) (lf 110512261177481)) (node (lf 129205167038635) (lf 9371702679952213475356) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 765700456734605324) (lf 13490495625) (lf 13490495625)) (node (lf 1925291) (lf 6125012663782550487052) (lf 1925291) (lf 1925291))) (node (node (lf 97316510998665) (lf 927831143905607708) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 1044923634571608090) (lf 5436465225) (lf 5436465225)) (node (lf 17114521783) (lf 7748371182666264117268) (lf 17114521783) (lf 17114521783))) (node (node (lf 50031738740763) (lf 900819991971561526) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 9150503889449974857772) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1157555958064201778) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 909820588183601174) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 9371720687753653223440) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9150666036628746534988) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 6272631650169745866760) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 8781559990880253329434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624500363) (lf 3506557) (lf 8560199070791429079082) (lf 13624500363)) (node (lf 90673421238059478307651596) (lf 9150422815860589019164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129206509478091) (lf 1157518572655034388) (lf 129206509478091) (lf 129206509478091)) (node (lf 1648386740367253550) (lf 7453232280287582666764) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1243039680132481045) (lf 963859941058854942) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 100617462112403) (lf 9372026940224896368670) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948553) (lf 945846092506480676) (lf 16174948553) (lf 16174948553)) (node (lf 17114833083) (lf 8560054943508725055508) (lf 17114833083) (lf 17114833083))) (node (node (lf 8043492070650799079562) (lf 1144026466477916236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064487979) (lf 9150485876150976970798) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 1157552661676752978) (lf 16711884953) (lf 16711884953)) (node (lf 3424537) (lf 945866977925742614) (lf 3424537) (lf 3424537))) (node (node (lf 8412526037914533249156) (lf 9371648634557661675544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788214909369626001440) (lf 9372026973210245202010) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 6567806576947399835656) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 7748398213060121411620) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 945846088949710884) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 7527091320773662916632) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 178125984563269) (lf 738678858701897736) (lf 178125984563269) (lf 178125984563269)) (node (lf 15638241445) (lf 909801898767892488) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 1080953530431176720) (lf 8781695112063214223410) (lf 112710479093893)) (node (lf 11142328850567662002218) (lf 6862963501421172195358) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 114912724082885) (lf 97867339808790) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991998988336) (lf 882782500026875916) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822230218758660702340) (lf 810742501865848876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170917) (lf 8855355982071061905448) (lf 12148170917) (lf 12148170917)) (node (lf 51132995625029) (lf 91270270517286) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072765) (lf 738675003700232214) (lf 2072765) (lf 2072765))) (node (node (lf 121506572181645) (lf 5829873768000938803216) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124077) (lf 8855355989767643299894) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 6272559592575707807752) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 6567788572444494970906) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3309933) (lf 801732000385220646) (lf 1677860873)) (node (lf 8560118009301034123428) (lf 6715326497336932417564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1753288) (lf 88519813726216) (lf 1753288) (lf 1753288)) (node (lf 136905372803241) (lf 693631310174011404) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113261375783050) (lf 1116982327987077144) (lf 113261375783050) (lf 113261375783050)) (node (lf 1450033) (lf 8855247890182446678046) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 765700457674129434) (lf 14027448523) (lf 14027448523)) (node (lf 16980418773) (lf 6051225691885624573972) (lf 16980418773) (lf 16980418773))) (node (node (lf 84628054252200188107210760) (lf 1080959579020197934) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639155) (lf 8855256905078282829868) (lf 12416639155) (lf 12416639155)) (node (lf 14832803989) (lf 1157555957527330858) (lf 14832803989) (lf 14832803989)) (node (lf 2105597) (lf 1044925280483049494) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 7600770206279531741200) (lf 270367) (lf 270367)) (node (lf 12684992669) (lf 9372062992111659581512) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1071931485487022088) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 7748434236359582302234) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294115631236) (lf 3424633) (lf 7231925411090868355114) (lf 900812294115631236)) (node (lf 8633913990596238000266) (lf 9297933718055750565916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564270217) (lf 909815644810723340) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 7748326142271943819276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 9150503881753393463326) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 141297579819034) (lf 7583965261) (lf 7583965261)) (node (lf 17047404726) (lf 6272640663966070390804) (lf 17047404726) (lf 17047404726))) (node (node (lf 102815008792731) (lf 918836589504331834) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 9371900847131911159852) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1157552660737228868) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 1071950177184858134) (lf 3326221) (lf 3326221))) (node (node (lf 160531650773029) (lf 8043699229632225706000) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 7748371176069194350600) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 1044919783193903130) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 945849387484594218) (lf 42334217707533)) (node (lf 95119232770189) (lf 9371846795140289593372) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982156300426) (lf 909815645347594260) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203907735759) (lf 6567806579146423091212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235091) (lf 1134996726899245086) (lf 117108257235091) (lf 117108257235091)) (node (lf 819754100241744018) (lf 7527046293573482151976) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728595) (lf 141298250907684) (lf 1728595) (lf 1728595)) (node (lf 17114685659) (lf 7453286327881157722132) (lf 17114685659) (lf 17114685659))) (node (node (lf 1286173) (lf 1080981569252753494) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051482) (lf 9371864819434403758126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905995) (lf 1157555960211685458) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 1044950569250865174) (lf 3162395) (lf 3162395))) (node (node (lf 3154452519) (lf 7526983234382605828120) (lf 3154452519) (lf 3154452519)) (node (lf 1564833) (lf 9372081028500401651824) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 8560054936911655288840) (lf 1810649) (lf 1810649)) (node (lf 3162443) (lf 7231925407792333471780) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 1071946878650515492) (lf 11074084997)) (node (lf 101716168335525) (lf 8855355973274968883224) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 1157518571849728008) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8781596009781667708936) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 756694357796782104) (lf 8560235113882099269700) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 9297933719155262193694) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 111061479538710) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731804368) (lf 1044912086612508684) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30238650343447) (lf 918828892922937388) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 9150666016837537234984) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429617172) (lf 801734202965245994) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720445434923302974) (lf 882790193923571734) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 9150566947541339553850) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 8559955857719852957704) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 8560036932408750424090) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 8560172046994641551398) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 7895918118056491204636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745221) (lf 666609719321985036) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621449384) (lf 801717702841516044) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10035389090458612408332) (lf 756694358065217564) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 7583703087) (lf 7379535385880762466334) (lf 7583703087) (lf 7583703087)) (node (lf 16040714443) (lf 801725404724740122) (lf 16040714443) (lf 16040714443)) (node (lf 138555109966036) (lf 7453178241490100633620) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 972865490711117960) (lf 900818892459933748) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12282388647) (lf 8855274919476792344620) (lf 12282388647) (lf 12282388647)) (node (lf 14564384979) (lf 1157536166854606898) (lf 14564384979) (lf 14564384979)) (node (lf 3219847) (lf 801731996492808214) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 9371657637358869921808) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 9298086866831360507980) (lf 1564735) (lf 1564735)) (node (lf 9298154428528259072156) (lf 6567734519353361776648) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457327) (lf 7453367395972985421850) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 801734199408476202) (lf 10403029131)) (node (lf 33538124898341) (lf 8043591149838238384156) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 1157552656979132428) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639371844329504812) (lf 7231862344203410636812) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14161436819) (lf 756694358199435294) (lf 14161436819) (lf 14161436819)) (node (lf 16174686353) (lf 8043735266125826129950) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 765702107411333156) (lf 7583965201) (lf 7583965201)) (node (lf 1693423836756377656) (lf 7748380189865518874644) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 102814874558603) (lf 963880282359513160) (lf 102814874558603) (lf 102814874558603)) (node (lf 16711622839) (lf 9298239971626505338924) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1157540566511796298) (lf 14564384969) (lf 14564384969)) (node (lf 3490065) (lf 1044932977064558614) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 9298275985030361579536) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 9372081009808703979598) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 6272640657369000624136) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1207006484530167821) (lf 734170311808974864) (lf 7748515314347014651954) (lf 1207006484530167821)) (node (lf 6936768500368374268044) (lf 8043735265026314502172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1157552657516003348) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374734) (lf 8560054939110678544396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 99516339658901) (lf 819747502097350696) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834789) (lf 9297933724652820332584) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107619411) (lf 801731996492808225) (lf 6107619411) (lf 6107619411)) (node (lf 139654890078426) (lf 8781451901190661357588) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 51129237069837) (lf 1144034163059310682) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107371) (lf 9298276001523035996206) (lf 12685107371) (lf 12685107371)) (node (lf 12765570287955625000986) (lf 5460866824533992112136) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3440925) (lf 1071984262045827094) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 7822176175558769311768) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 88521021857818) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 7453286321284087955464) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 801730900873592868) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13221601413) (lf 3514795) (lf 7748398214159633039398) (lf 13221601413)) (node (lf 128104984289447) (lf 9371927857734559154200) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840311429) (lf 1157522969896304648) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500509225) (lf 666609712141336588) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745239179) (lf 819744752580083736) (lf 8560235117180634153034) (lf 11745239179)) (node (lf 11745452199) (lf 7600842271570151194654) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 141302814277654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011328954544) (lf 765693303332192276) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3691241495) (lf 981879287706239020) (lf 3691241495) (lf 3691241495)) (node (lf 6936804533563976614036) (lf 9372062974519473537064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 1157536166317735978) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089151) (lf 84669643309078) (lf 2089151) (lf 2089151))) (node (node (lf 34636696870935) (lf 8043483056850111528976) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 9372080998813587701818) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 747672307484508168) (lf 6241755165) (lf 6241755165)) (node (lf 3408169) (lf 7231889373497756303386) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 8560199068592405823526) (lf 110511187370117)) (node (lf 163831125213227) (lf 9297870667660967264284) (lf 163831125213227) (lf 163831125213227)) (node (lf 99135754527527676485861384) (lf 1157509776025010188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1958123) (lf 1044912086343401484) (lf 1958123) (lf 1958123))) (node (node (lf 11879456909) (lf 819744752848519196) (lf 11879456909) (lf 11879456909)) (node (lf 3288670225) (lf 8043618172535514284062) (lf 3288670225) (lf 3288670225)) (node (lf 1827023) (lf 1157536165243994138) (lf 1827023) (lf 1827023)) (node (lf 138553767657652) (lf 6272631656766815633428) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 1269787) (lf 981883685752750132) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 7822338316140471222316) (lf 3825655861) (lf 3825655861)) (node (lf 1761491) (lf 1157552659529269298) (lf 1761491) (lf 1761491)) (node (lf 3449251) (lf 1044926379994693654) (lf 3449251) (lf 3449251))) (node (node (lf 1351843) (lf 7527046280379342618640) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 8855419052257054507084) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 8559982879317617229832) (lf 8523604059) (lf 8523604059)) (node (lf 3375413) (lf 8781532969282489057306) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1400971) (lf 3391869) (lf 8560172049193664806954) (lf 1400971)) (node (lf 59926403964941) (lf 7527109337371195686940) (lf 59926403964941) (lf 59926403964941)) (node (lf 181424653697099) (lf 88520618328084) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826572574767) (lf 8781388846397831544844) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 9298140884738121613342) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 882795697723179044) (lf 14027448465) (lf 14027448465)) (node (lf 2040025) (lf 6567806583544469602324) (lf 2040025) (lf 2040025))) (node (node (lf 120407194820755) (lf 981896879892283468) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416524441) (lf 9372080991117006307372) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 141300801044554) (lf 16711885013) (lf 16711885013)) (node (lf 3293461) (lf 945863679390810134) (lf 3293461) (lf 3293461))) (node (node (lf 99517413499013) (lf 6862891440528599253016) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 9150566962934502342742) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 7748380183268449107976) (lf 761945) (lf 761945)) (node (lf 3195205) (lf 8781397866791225835556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112710479093899) (lf 810737552788455440) (lf 7748542335944778924082) (lf 112710479093899)) (node (lf 846771849111306380) (lf 9298140883638609985564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59929625469003) (lf 1157555956050935828) (lf 59929625469003) (lf 59929625469003)) (node (lf 1144045712696787118) (lf 7453286323483111211020) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136316053) (lf 927833893154439208) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608667668) (lf 9150368779262130241576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 120410819158163) (lf 1157532867514368038) (lf 120410819158163) (lf 120410819158163)) (node (lf 139653681987770) (lf 882786898073387028) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 85837127663781805736280076) (lf 1135043456478969976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325083) (lf 8043618184630142189620) (lf 12819325083) (lf 12819325083)) (node (lf 14832853147) (lf 6567671468958578475016) (lf 14832853147) (lf 14832853147)) (node (lf 3359007) (lf 6567779565245240213530) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 8043555118842196099096) (lf 1384489) (lf 1384489)) (node (lf 2105529) (lf 725156514947497992) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 8781451894593591590920) (lf 1712289) (lf 1712289)) (node (lf 3408207) (lf 8560172045895129923620) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1335429) (lf 3391829) (lf 909817291930681380) (lf 1335429)) (node (lf 57727112241161) (lf 6862999526919656341528) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 88519813021704) (lf 1613893) (lf 1613893)) (node (lf 15705342114) (lf 8781532959386884407304) (lf 15705342114) (lf 15705342114))) (node (node (lf 112710479126669) (lf 927831143100301328) (lf 945853785531105330) (lf 112710479126669)) (node (lf 61027123585067) (lf 9372080982320913285148) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551661581) (lf 91270269943830) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 7453367388276404027404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6641530511650192507012) (lf 1116985077504344104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996995733) (lf 8855274917277769089064) (lf 103915996995733) (lf 103915996995733)) (node (lf 119861130453138) (lf 1044926379994693665) (lf 119861130453138) (lf 119861130453138)) (node (lf 14020102025498287898684) (lf 8560235087493820203028) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121506572230797) (lf 6862873421732043227152) (lf 121506572230797) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 9372026952319524274228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14698569883) (lf 5682263782215928414216) (lf 14698569883) (lf 14698569883)) (node (lf 3522847) (lf 738675008532152346) (lf 3522847) (lf 3522847)))) (node (node (node (lf 319497) (lf 3178861) (lf 7453286337776762372134) (lf 319497)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839556) (lf 1157540562082611208) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835899561) (lf 7231790286609372577804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892968587) (lf 963859940656201752) (lf 8781695129655400267858) (lf 13892968587)) (node (lf 16040452263) (lf 6862999530218191224862) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 738678859909857306) (lf 1695823) (lf 1695823)) (node (lf 16980582581) (lf 1044916484389912596) (lf 16980582581) (lf 16980582581))) (node (node (lf 48929945346057) (lf 810743601377476654) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 9297942734051098345516) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 93469293772842) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056889) (lf 882795691481792534) (lf 1056889) (lf 1056889))) (node (node (lf 10551960982613844549654) (lf 6346391609265000529936) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12685058221) (lf 9298239987019668127816) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 945830694041600008) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 8781415875692177211418) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 8781596026274342125606) (lf 110512261243017)) (node (lf 129205167055019) (lf 7527046286976412385308) (lf 129205167055019) (lf 129205167055019)) (node (lf 15638077641) (lf 1157518572118163468) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 6272586616372495335436) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 954852741669879836) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879702673) (lf 8043681222930297585694) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1044919784603189274) (lf 7583965263) (lf 7583965263)) (node (lf 17047683286) (lf 8560027921910960783380) (lf 17047683286) (lf 17047683286))) (node (node (lf 1270064576834273307) (lf 918834390481076278) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8120639541) (lf 9298077842039919706156) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 1157536168062566468) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 945849385739436054) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 6862999522521609830416) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9298239989218691383372) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 6567779555349635563528) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 8560235090792355086362) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3539325) (lf 909820590465564714) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 9297996768450533867548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 801729254290505748) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648379043718479918) (lf 7748380185467472363532) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1243039680132513813) (lf 981874339568369694) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 102816485367955) (lf 9298275992726942973982) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 1157540563961659428) (lf 14027399313) (lf 14027399313)) (node (lf 16980467931) (lf 765693307761541140) (lf 16980467931) (lf 16980467931))) (node (node (lf 8043618172539944263826) (lf 1144027565989544014) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 33539064422427) (lf 8855355985369596788782) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 115459526328402) (lf 1794139) (lf 1794139)) (node (lf 3473689) (lf 1044946171204288534) (lf 3473689) (lf 3473689))) (node (node (lf 8412526040113556504708) (lf 6420178589958019465240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564861) (lf 9372081016405773746266) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 7231889363602151653384) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 8560054952304818077732) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 89070240874628) (lf 3539291) (lf 8781596025174830497828) (lf 89070240874628)) (node (lf 89464347826477860678582280) (lf 8043618169236979400728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178126521434181) (lf 747672307484598280) (lf 178126521434181) (lf 178126521434181)) (node (lf 1876165) (lf 8781559980984648679432) (lf 1876165) (lf 1876165))) (node (node (lf 112711552966797) (lf 1116982327450206224) (lf 7748542345840383574084) (lf 112711552966797)) (node (lf 11142328850567662002214) (lf 7527046288075924013086) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912724082829) (lf 141299189956630) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991730552880) (lf 7748542315054057996300) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7822230220957683957892) (lf 819749701120606252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170901) (lf 9298077839840896450600) (lf 12148170901) (lf 12148170901)) (node (lf 46734814781461) (lf 141298385125414) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 747682203089190934) (lf 16980353213) (lf 16980353213))) (node (node (lf 121508719730837) (lf 6346382602065745772560) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124061) (lf 9371864826031473524794) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 6567707497755597504520) (lf 6241869909) (lf 6241869909)) (node (lf 3260709) (lf 7231871359099246788634) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 8781451911086266007590) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 6862900449926877265948) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1753294) (lf 141296371859464) (lf 1753294) (lf 1753294)) (node (lf 132506789159081) (lf 738667307118805004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113261375897744) (lf 1134996726496591896) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288719405) (lf 6863008537417445982238) (lf 3288719405) (lf 3288719405)) (node (lf 16040730831) (lf 1157518573057687578) (lf 16040730831) (lf 16040730831)) (node (lf 16980418741) (lf 6125012668180596998164) (lf 16980418741) (lf 16980418741))) (node (node (lf 84628054252200188107194376) (lf 1116988376039227438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639143) (lf 7379535393577343860780) (lf 12416639143) (lf 12416639143)) (node (lf 14295802005) (lf 882803394304573490) (lf 14295802005) (lf 14295802005)) (node (lf 2105593) (lf 90167201529878) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 270365) (lf 270365)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 6051225685288554807304) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 8560090975604278968346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900812294652502148) (lf 3449251) (lf 7453286339975785627690) (lf 900812294652502148)) (node (lf 8633913991695749628042) (lf 9371720694350722990108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15638012041) (lf 1157536164304470028) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 693631315676971020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 1116982328255512604) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 9371864810638310735902) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 1071945232335880218) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 6567788569145960087572) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 963872585778118714) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 8855419034664868462636) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 141300398391364) (lf 5973286937) (lf 5973286937)) (node (lf 3408145) (lf 882803388063301654) (lf 3408145) (lf 3408145))) (node (node (lf 160532187643941) (lf 9298077826646756917264) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 8560027915313891016712) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 8781596028473365381162) (lf 42334217805837)) (node (lf 103915460059277) (lf 8855355975473992138780) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053955576194228362) (lf 945844442366623764) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 140203907735727) (lf 7231889365801174908940) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626131) (lf 774711505823563816) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 7822194198753371848744) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033618231379) (lf 1157555957124677668) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114685627) (lf 7748434233061047418900) (lf 17114685627) (lf 17114685627))) (node (node (lf 15944730714125) (lf 1117010366271782998) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 9150666020136072118318) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905947) (lf 141302814310504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 115455969345558) (lf 3277083) (lf 3277083))) (node (node (lf 3691323431) (lf 8043492068447412797464) (lf 3691323431) (lf 3691323431)) (node (lf 2105535) (lf 9372081032898448162936) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 765686710691774472) (lf 1810641) (lf 1810641)) (node (lf 3195211) (lf 7453286336677250744356) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 13221568645) (lf 3440993) (lf 6567806593440074252326) (lf 13221568645)) (node (lf 92919941079177) (lf 9150503878454858579992) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 801715503818350600) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 1044909887589253128) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582794) (lf 774708756306296856) (lf 945863681135755332) (lf 7527046286980976582794)) (node (lf 131403519221927) (lf 9371720695450234617886) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 115459526115350) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011731804336) (lf 693635708220522516) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 47830836387863) (lf 927836092177694764) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058213) (lf 9298239969427482083368) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 1157522972178006058) (lf 14564368595) (lf 14564368595)) (node (lf 14093889002892771967038) (lf 909811792090447894) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 8117414157133615939732) (lf 7526974222785304559632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 9298140900131284402234) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 666607518889443336) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 747682207786909722) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454789) (lf 3309935) (lf 882796793678037030) (lf 92918464454789)) (node (lf 1400875) (lf 8043492070646436053020) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1157506477490077708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 882782497342144524) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10035389090458612408328) (lf 774708756574732316) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3288703017) (lf 7527109338470707314718) (lf 3288703017) (lf 3288703017)) (node (lf 1695947) (lf 1157522971104264218) (lf 1695947) (lf 1695947)) (node (lf 138555109966004) (lf 8559982885914686996500) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 972878685320454292) (lf 918833290969448500) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292327) (lf 7527172396562072010796) (lf 12819292327) (lf 12819292327)) (node (lf 1777879) (lf 945853789087875122) (lf 1777879) (lf 1777879)) (node (lf 3252619) (lf 882796790993436694) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 8855193839290336739344) (lf 1319069) (lf 1319069)) (node (lf 4228341815) (lf 8855392030659290234956) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 7748515301152875118618) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 8781451913285289263146) (lf 11476770955)) (node (lf 24741897609229) (lf 6863008536317934354460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 88520082161676) (lf 1663051) (lf 1663051)) (node (lf 1639378441399271468) (lf 7453223273088327909388) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 945853788618653843) (lf 774708756708950046) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1466419) (lf 8043744273325080887326) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1157518573728776228) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070709319761976) (lf 8560036929110215540756) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 120407060603019) (lf 1080973872671359048) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416622761) (lf 9372026947921477763116) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1044946175029739594) (lf 16711885015) (lf 16711885015)) (node (lf 3522833) (lf 97863783038998) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 9372080975723843518480) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9298239993616737894484) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 6567788562548890320904) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 7748380198661611896868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95117487743115) (lf 734172510832263184) (lf 8560172053591711318066) (lf 95117487743115)) (node (lf 846773498580123812) (lf 9371900838335818137628) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928820162635) (lf 88520619032596) (lf 59928820162635) (lf 59928820162635)) (node (lf 1144046262788374702) (lf 765688909715030028) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525703317) (lf 837761900606865448) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 9371720700947792756776) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 801732003941990438) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654890078394) (lf 7453367392674450538516) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 85835946946058649289785356) (lf 1117024659922944112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107355) (lf 9372080992216517935150) (lf 12685107355) (lf 12685107355)) (node (lf 12765570287955624935450) (lf 630578716099051528) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3473693) (lf 130849266565142) (lf 3473693) (lf 3473693))) (node (node (lf 95668787273890) (lf 8855193843688383250456) (lf 95668787273890) (lf 95668787273890)) (node (lf 2105533) (lf 141300800765985) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 7748434226463977652232) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 8781451909986754379812) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 11074183301) (lf 3539297) (lf 8560054953404329705510) (lf 11074183301)) (node (lf 101716168335497) (lf 9150666008041444212760) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026937276964864197) (lf 1157532865501102088) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1621361844068098120) (lf 6051198665889813790732) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 13892722827) (lf 837759151089598488) (lf 945866979670638666) (lf 13892722827)) (node (lf 131403384971431) (lf 8043564129339985739806) (lf 131403384971431) (lf 131403384971431)) (node (lf 936861435992506508) (lf 10805411862) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 801722100888027156) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 945849391041364010) (lf 14295916741) (lf 14295916741)) (node (lf 17114718399) (lf 1071941381091704854) (lf 17114718399) (lf 17114718399))) (node (node (lf 52228882915351) (lf 8855139796094808195088) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 8855355999663247949896) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 765686706262425608) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 7453250302382673575962) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 909818391442309158) (lf 110512261111941)) (node (lf 163831125229611) (lf 9371657643955939688476) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399365) (lf 738678858970333196) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 76973061881868) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940557) (lf 837759151358033948) (lf 14026940557) (lf 14026940557)) (node (lf 7583703081) (lf 8855274911780210950174) (lf 7583703081) (lf 7583703081)) (node (lf 1958095) (lf 945844442769276954) (lf 1958095) (lf 1958095)) (node (lf 17114800343) (lf 6567779561946705330196) (lf 17114800343) (lf 17114800343))) (node (node (lf 32437673631771) (lf 1080962877555081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655849) (lf 7896125292435443646508) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 97867340283954) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 91266713174038) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9150566957436944203852) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 693629116653715464) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 7748542322750639390746) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1663115) (lf 3416479) (lf 882798992701292586) (lf 1663115)) (node (lf 59926672416805) (lf 7822257242551085383708) (lf 59926672416805) (lf 59926672416805)) (node (lf 181425459003467) (lf 725164212334313492) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129856700463) (lf 6272640659568023879692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801155093) (lf 837759151492251678) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 9371927861033094037534) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1157532867380150308) (lf 14027432137) (lf 14027432137)) (node (lf 2039993) (lf 7231889370199221420052) (lf 2039993) (lf 2039993))) (node (node (lf 120409073901723) (lf 1080976071694614604) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 9150404811357684154414) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1071967772794011722) (lf 14564368537) (lf 14564368537)) (node (lf 3326229) (lf 1044942872669356054) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 7526974227183351070744) (lf 125906229502117) (lf 125906229502117)) (node (lf 516153) (lf 9150666042126304673878) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 8560036922513145774088) (lf 1056857) (lf 1056857)) (node (lf 3227973) (lf 6567806592340562624548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112711552835723) (lf 819744752043212816) (lf 8560199075189475590194) (lf 112711552835723)) (node (lf 846773498580074636) (lf 9371927859933582409756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 84664610144278) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 7748434228663000907788) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 954855490918711336) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 7527082322370501181480) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953375891) (lf 909818394999078950) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072701) (lf 8781532965983954173972) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 1144050655733727352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 8855355988668131672116) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070931) (lf 7748263089678137262088) (lf 14967070931) (lf 14967070931)) (node (lf 3408159) (lf 7231862351899992031258) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 8855211858086892765208) (lf 26940786663461) (lf 26940786663461)) (node (lf 1450145) (lf 630578723279699976) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 7453367386077380771848) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457359) (lf 882795694166409252) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1204363) (lf 3424597) (lf 8781559996377811468324) (lf 1204363)) (node (lf 57728185999397) (lf 7527082313574408159256) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 74775447912456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 7748542312855034740744) (lf 1908965) (lf 1908965))) (node (node (lf 112711552868493) (lf 963859940119330832) (lf 8781596032871411892274) (lf 112711552868493)) (node (lf 11142112670088899674150) (lf 8043537107742221467678) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 100344237589254090412032012) (lf 93469293232150) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111225898279995991999184976) (lf 7748515293456293724172) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7822122132367603810436) (lf 1134999476013858856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058227) (lf 9150422822457658785832) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 1044926383820439590) (lf 1744981) (lf 1744981)) (node (lf 14020102025498287898684) (lf 945837292856688660) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121508719730843) (lf 7526956208386795044880) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 9372080995515052818484) (lf 1548349) (lf 1548349)) (node (lf 14698504347) (lf 6051198663690790535176) (lf 14698504347) (lf 14698504347)) (node (lf 3178789) (lf 8781388854094412939290) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319511) (lf 3195245) (lf 7748434242956652068902) (lf 319511)) (node (lf 128104447385737) (lf 6346391615862070296604) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430101705) (lf 1044909887320236040) (lf 14430101705) (lf 14430101705)) (node (lf 128108474212521) (lf 7453151215494289850380) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95668115996810) (lf 981874339165716504) (lf 1071972167417954386) (lf 95668115996810)) (node (lf 16040583343) (lf 7896017198347805163550) (lf 16040583343) (lf 16040583343)) (node (lf 12322920488879407095882) (lf 747686059164614682) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16711983285) (lf 81371108392980) (lf 16711983285) (lf 16711983285))) (node (node (lf 48929945329673) (lf 918829992434565166) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437260579666835947542) (lf 9371729710346070769708) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14832804037) (lf 141298653560874) (lf 14832804037) (lf 14832804037)) (node (lf 1056881) (lf 909817289648668694) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609754) (lf 6862900443329807499280) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1044909887320145928) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7231925402294775332890) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756688309946753156) (lf 3375481) (lf 1044926380263669798) (lf 756688309946753156)) (node (lf 6862972516324592599178) (lf 8043555121041219354652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 882794047046451212) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 6567734521552385032204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 963859940924637212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 7822338308443889827870) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 1157552657918656538) (lf 5436465169) (lf 5436465169)) (node (lf 17047683254) (lf 738671709997269012) (lf 17047683254) (lf 17047683254))) (node (node (lf 1270064576834289691) (lf 963870386754863158) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 945863684692525124) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1044928579017981974) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 7527109330774125920272) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8523341855) (lf 9372026965513663807564) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 7231862342004387381256) (lf 14967070935) (lf 14967070935)) (node (lf 3391803) (lf 945840591391571994) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 8781559999676346351658) (lf 24740957921293)) (node (lf 97318390292645) (lf 9371783744745506291740) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 1157522970701611028) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584177088541343790) (lf 747674511205515276) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 86321931657363) (lf 1080953531370700830) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816619585683) (lf 9372080983420424912926) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948497) (lf 1157552658589745188) (lf 16174948497) (lf 16174948497)) (node (lf 16980467899) (lf 8781415872393642328084) (lf 16980467899) (lf 16980467899))) (node (node (lf 8043618172539944263818) (lf 1135023665269669972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 9150503890549486485550) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278219) (lf 141301337915474) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490073) (lf 111057922768918) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 9298276037806919712880) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 7453250292487068925960) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 765702103854563364) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 1044925280752042020) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 8855337958876459368472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 178126521466949) (lf 747686057956655112) (lf 178126521466949) (lf 178126521466949)) (node (lf 1876133) (lf 8560235080896750436360) (lf 1876133) (lf 1876133))) (node (node (lf 6346382602072256233604) (lf 1134996725959720976) (lf 8560199085085080240196) (lf 6346382602072256233604)) (node (lf 97318524510375) (lf 8043555122140730982430) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 107762944606230) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279994892218925104) (lf 8560235083095773691916) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7822230220957885309060) (lf 837764099630121004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 9371864816135868874792) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 1071947981584711718) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089087) (lf 765696601867108374) (lf 2089087) (lf 2089087))) (node (node (lf 121508719730829) (lf 6641530507245635469328) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107771) (lf 8043735281518988918842) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 7453151213295266594824) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 7453232287984164061210) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3162479) (lf 7453367402570055188518) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 7526983236581629083676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 1157555955245629448) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 747674506507763724) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113261375897738) (lf 1144003925751349272) (lf 113261375897738) (lf 113261375897738)) (node (lf 3288719401) (lf 7527091324072197799966) (lf 3288719401) (lf 3288719401)) (node (lf 1712335) (lf 801725399423000602) (lf 1712335) (lf 1712335)) (node (lf 16980287669) (lf 6272586620770541846548) (lf 16980287669) (lf 16980287669))) (node (node (lf 101715094446217) (lf 819754099167117364) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841255) (lf 7527109346167288709164) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 1157532868319674418) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105585) (lf 1071946878649925654) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 8855148803294062952464) (lf 270361) (lf 270361)) (node (lf 16980091037) (lf 8855365009061525962828) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 6125012661583527231496) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 801725403315453978) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 7748434245155675324458) (lf 900812294652559497)) (node (lf 1417261) (lf 8043564128240474112028) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 945844441829752844) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441600868428) (lf 6125057699778824273932) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 12013756563) (lf 12013756563)) (node (lf 11879653521) (lf 8043708244528061857822) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 1157555956453589018) (lf 7583965257) (lf 7583965257)) (node (lf 1693423836756508760) (lf 7231871355800711905300) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 102814874558611) (lf 981886984287633466) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639145) (lf 9298140892434703007788) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1157555959272161348) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 909824986230177814) (lf 3440913) (lf 3440913))) (node (node (lf 160532187676709) (lf 9371864802941729341456) (lf 160532187676709) (lf 160532187676709)) (node (lf 17114325179) (lf 9372026966613175435342) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 738665112927502344) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 6567788577942053109796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1207006483456327693) (lf 3506559) (lf 1044928579286925354) (lf 1207006483456327693)) (node (lf 97318390243469) (lf 9298077833243826683932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173263995018) (lf 1157540562887917588) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132507191861423) (lf 7453250294686092181516) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117108525670547) (lf 783718705078321192) (lf 117108525670547) (lf 117108525670547)) (node (lf 837769598262853778) (lf 8855211866882985787432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839167571) (lf 765703206922960934) (lf 5839167571) (lf 5839167571)) (node (lf 17114554555) (lf 8560090972305744085012) (lf 17114554555) (lf 17114554555))) (node (node (lf 33537051025429) (lf 1135024764781297750) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107379) (lf 9298239972726016966702) (lf 12685107379) (lf 12685107379)) (node (lf 52232909840411) (lf 1157555961688080488) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 1071972167417741334) (lf 3375389) (lf 3375389))) (node (node (lf 3691372583) (lf 8855148807692109463576) (lf 3691372583) (lf 3691372583)) (node (lf 1548473) (lf 141296371245064) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 8781415865796572561416) (lf 2105565) (lf 2105565)) (node (lf 3244363) (lf 7748434241857140441124) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 10000375941) (lf 3473761) (lf 7231889380094826070054) (lf 10000375941)) (node (lf 128104447402149) (lf 9371864807339775852568) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 801729253485199368) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 8781695088973470040072) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980775231620) (lf 783715955561054232) (lf 8781596042767016542276) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 6641611579735509680158) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 141301337702422) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731607728) (lf 738671705165316116) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3691192343) (lf 954857689941966892) (lf 3691192343) (lf 3691192343)) (node (lf 12685058197) (lf 9372026945722454507560) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785989) (lf 1157532867782803498) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089199) (lf 945840589646282774) (lf 2089199) (lf 2089199))) (node (node (lf 8117414157133615939724) (lf 7822122127965194256400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9371927876426256826426) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 693629111150755848) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 8781397861293667696666) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499205) (lf 3342703) (lf 8781532975879558823974) (lf 110510650499205)) (node (lf 32438747504683) (lf 8855148809891132719132) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532535098593321028) (lf 88520081457164) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117020815994978472) (lf 909804095509020684) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849055752) (lf 783715955829489692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288702993) (lf 7822257243650597011486) (lf 3288702993) (lf 3288702993)) (node (lf 16040714443) (lf 882794047985975322) (lf 16040714443) (lf 16040714443)) (node (lf 138555109834932) (lf 693635713723482132) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 972878685320454280) (lf 954862087988478004) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 855785096552530086) (lf 8043681230626878980140) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967038163) (lf 1157540564901183538) (lf 14967038163) (lf 14967038163)) (node (lf 3350935) (lf 909818389160312854) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 6641602564839673528336) (lf 1319065) (lf 1319065)) (node (lf 4228341807) (lf 9298113888429124780108) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 7453178234893030866952) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 8560172040397571784730) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 7453367404769078444074) (lf 13624254603)) (node (lf 59926403964965) (lf 8043600157037493141532) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 141296640294924) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 7748371178268217606156) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 783715955963707422) (lf 1220629) (lf 1220629)) (node (lf 32439284441139) (lf 8855419026968287068190) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 801730902282879012) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070709319761976) (lf 747678909252026388) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 120409073885339) (lf 1117002669690388552) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 9298276000423524368428) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1157552661139882058) (lf 14564384921) (lf 14564384921)) (node (lf 3178773) (lf 1071954575231434774) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 5829873772398985314328) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 7231871349203642138632) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112709673787531) (lf 756694357259911184) (lf 882803390747803698) (lf 112709673787531)) (node (lf 792728653582860428) (lf 8855419025868775440412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551710789) (lf 141297177165844) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080995317913600174) (lf 8781415867995595816972) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 99516071190661) (lf 900812295390167080) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 7379481348182792060968) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410953392339) (lf 801732001794506790) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654889947322) (lf 7748515297854340235284) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 85837127537679366701088780) (lf 1135039058432458864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325107) (lf 7896026217641687826484) (lf 12819325107) (lf 12819325107)) (node (lf 14832853203) (lf 6051162634893771505672) (lf 14832853203) (lf 14832853203)) (node (lf 3490077) (lf 6125057707475405668378) (lf 3490077) (lf 3490077))) (node (node (lf 100066833784994) (lf 6862963498122637312024) (lf 100066833784994) (lf 100066833784994)) (node (lf 1515697) (lf 141302814277665) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 8560090965708674318344) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 7453367401470543560740) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221666949) (lf 3211625) (lf 765703203366191142) (lf 13221666949)) (node (lf 128105521160359) (lf 9298239960631389061144) (lf 128105521160359) (lf 128105521160359)) (node (lf 954875284611965060) (lf 909815644542287880) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361844068098088) (lf 6124985642184786214924) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 11745353873) (lf 900809545872900120) (lf 8781596046065551425610) (lf 11745353873)) (node (lf 12819226795) (lf 8855220868584682405918) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989769868) (lf 17247862806) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 24830951474) (lf 882786895388655636) (lf 24830951474) (lf 24830951474))) (node (node (lf 1253401) (lf 1116987276527599660) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 7527055302971760164908) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 1157540564364312618) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105473) (lf 747687700647411734) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431771) (lf 9150287701274697891856) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 9298077857433082495048) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 801715503818260488) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 7748398207562563272730) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 8781559997477323096102) (lf 92919001391241)) (node (lf 102816082665643) (lf 6346436651858344083484) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270277) (lf 1157515273583230988) (lf 14564270277) (lf 14564270277)) (node (lf 16040943787) (lf 1071933684510277644) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456905) (lf 900809546141335580) (lf 11879456905) (lf 11879456905)) (node (lf 7583703057) (lf 9150422816960100646942) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1157540563290570778) (lf 1712209) (lf 1712209)) (node (lf 17114800311) (lf 7231862348601457147924) (lf 17114800311) (lf 17114800311))) (node (node (lf 50029859676187) (lf 1116991674574110772) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825655833) (lf 8043699245025388494892) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 141299190431794) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 801734195516096534) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 8043555114444149587984) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9298140910026889052236) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 8781343808202534502408) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 8560199061995336056858) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476885643) (lf 3441021) (lf 8781532978078582079530) (lf 11476885643)) (node (lf 59927477723173) (lf 8043618171436002656284) (lf 59927477723173) (lf 59927477723173)) (node (lf 181425459019851) (lf 738678859507204116) (lf 181425459019851) (lf 181425459019851)) (node (lf 69826438094895) (lf 6567788564747913576460) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 918823944785068062) (lf 46732801187861) (lf 46732801187861)) (node (lf 1378133375436881971) (lf 9150666011339979096094) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 909817295487451172) (lf 16174948557) (lf 16174948557)) (node (lf 17114833131) (lf 7453250299084138692628) (lf 17114833131) (lf 17114833131))) (node (node (lf 120409073868947) (lf 1117004868713644108) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 8043618181331607306286) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1157555959674814538) (lf 16711885001) (lf 16711885001)) (node (lf 3375385) (lf 107759387836438) (lf 3375385) (lf 3375385))) (node (node (lf 8412526040113757855906) (lf 8043483061248158040088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1056831) (lf 9298276023513268551766) (lf 1056831) (lf 1056831)) (node (lf 729121) (lf 747672312182259720) (lf 729121) (lf 729121)) (node (lf 3260741) (lf 7231889378995314442276) (lf 3260741) (lf 3260741)))) (node (node (node (lf 86321394720901) (lf 837759150552727568) (lf 909824988512075826) (lf 86321394720901)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 88521021014038) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 8560090967907697573900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 963862690173468712) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 9371756729744811786280) (lf 101716973740181) (lf 101716973740181)) (node (lf 119861130461395) (lf 1157536166049300518) (lf 119861130461395) (lf 119861130461395)) (node (lf 1711438235534458972) (lf 7748542319452104507412) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 86322065875085) (lf 1144052854756982908) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824107) (lf 9298077846437966217268) (lf 12550824107) (lf 12550824107)) (node (lf 14967070923) (lf 8559919828922833928200) (lf 14967070923) (lf 14967070923)) (node (lf 3440927) (lf 7453223280784909303834) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 9297933715856727310360) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105521) (lf 1157502079175065608) (lf 2105521) (lf 2105521)) (node (lf 1925349) (lf 7748515291257270468616) (lf 1925349) (lf 1925349)) (node (lf 3539279) (lf 8781532974780047196196) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p37114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4736396872b05e2472c30586b4a397183c1fa83ff0e521cbc5e3872b179a35b43248b4704f2314c4b1872d0bde10048728d3b0d6a076c18c819918e629c40b68cc700be1a746b191c981a200328e3c40b238b46440e551c38ee221743b0483d8e7a20f28e0c3ff07ea47040ed800f04f947061ff83f5001a46fc0e8804b00ea016c13c51bf87fe0fd413e805504e946f60b5824f0c92019c04c8c56a3771cbc396872b0e522fb45f48b590c8e021c5e547e58dae10ec427883f0fc946e60108015046546de1ff83fb045608c4009800ca36b17d420083fb026946ce396872b2363183435951af8c0e18ca8d6c60723571cb439586b2a353048464f51a7832e018400651a580fa00328d1c2bf09a602da8d0c2bf09a61a3a8cfc3950e0d46761cd859d0dae1c1c8cdc8492333217442d51978a221fe44245193a326103a8cac2f10d69464e3f18791039d46463c787e1901e1f828c7c7bf231b213442f47698e821da28c5c72d0e521b1a8c4c59d073605ea8c3c5ff0e5a1cac18c86b4a30b14b435951838b3a05f28c0d111109145fe20886b2a2fb349c62b825519d545ee2f7840107ea06640648196a2f3017c006516983820e048b451779a4e35c41418d0ca1cb183c8725175870205828b9c5f90bea006c0078452a2e303448b7c0590019174e39485d30bf9455616481d122a245528b6c3e30daa44d43e7516b82a6053c0065169819e0bba8b3c7210b1a45962f0871310ce20428b1c3a7036a03b40a88194a2c314042c4515f8c16078a0b3c2c104f105960b3800702c91a6e39784e30d3531266238c4908054576397869aa2b7167c2d08424a2b31f341f151578cfe19928aac1f90451451e389914707c5454e0e88232a2a306ec0de822885db0704176514f80a6023a8a6c7411039452e36a91358e76212a40cc5e10ee221744094175a26a05d2402c1b50b5e02340cb47f990ba20123d7c73f10321782244c5990c9a099424487af10361fe28a4c3e30e2a451e3e5886790d2219a8a2c85d0f79337639c88490da5336e66e8cdb0805450e3048422a283151c289432f86ee0cbc174513f86ee0cbc1774c3d987e30f4201513d836e04dc2fa8402a27705f417d8773227321343df51378c861812098c1b7026144d63bb83e30e7e1f4a899cd151a26100a678ccef19e2100a898c3c907090c3e0dd830f0426078a897c1c106160ba2896c55d026d44ae184810498c731846318402a253116c870823aa24f1834302512583820c2c1754137836e04da891c39b222544863228470a23f1484281511d8e2e1b2a88bc1c10c86445a88dc7170cf51f1643487c4a233034c0658ec2a22f0dfc12651158c761812243c457090d1c563908714a2271c8c2ce83e302fa1f34888c85d0ee11a36393868d221f0f8c41e883f0fa1443639187270ca143ee42e883884d70154135808ea1bf183c30250c18196003285fc1c105dd21563d0882590aa209285bd0e108b91cc611c87a10e62209432a4b758e6220943274b2786320792583c72f0e561ca45ba8b710c8e2daa582c3ff07ea008400d827c96031cbc3968b07160218545824b2585ca1ad23d4c23d0e6f1cdc3d447338e662c8631d87290e5e2c4625e86728fdf117c3ecd0e104791e9600e800c8f2b21143f747338e561ca485b86f3216e1cac39490c92222443c37a836121f60dfc3998d2b1ae2181c3078d6f19da430410182570e6b1e940e587350f151e4639b87908e6717bc2f385890c0e183c1fa83ff04ea0fec0f3822b07da0aa41b0872f0e661f6466e90df1a2e44346a547338e5a1ca469390bf1ada33ac14187a304061b1c399831d0f291f6639787290fb2339c691825705062c9c5928b230cb22c7c2308b208fb30fec1ff81e704560d84397872d0e561ca433f8b11215a0a0c11e8b2516da1e84363861b0e620b843ec86b70a0e1022588c72f0e561ca457c8b15162e2bbc32f864d16221184585510fa16e443c85b9112a22342dc306911122271cac39483f507da1bd430281c10709444685b860d221f06fc302510d84ae19fc577510b8036124421247878e621e1c0e7510984ae441e0e79105a1de1e82881c10301e200323abc8550ead44060b68144900720cc40150ff850608e287ec203039943ee0f390f98e5a1ca487bc3fb07da43d619b86c6a1e7007408650f18a3a1aca3dac7b521df21543c350ed86361ad23b5c76b0e8b21543a250eb8e5a1cac29086b28f6f20cc3db50e98172439e02880aaa1cb1cb4395830b0d692dbe3f9845e964b1cbc3958b6f1649438e86a840aa1c31e9c3f9c80f0fe5437e66e82031a95437623b845ca1b7126486cc01b21791e563ca81f0a1a31cbc396872916362c4c32d8afaa16f1cac3948641216e434437b50d788ba103c86ac7eb21a721543ec50d18bde179c867d0c90b11433627d86b2a197104424c50c98e5a1ca429d86c496df1cbc395864b0c9a2dba592cb250c8e2c8a85bc6430e5a1ca485b86c6a18f098423e90c582da01ca861c00f0c0642f2860d0af0476095c67650bf9a4e42bc6b850bd80a2003285dc477081d42e6396872b0d6942de2ff872b0e5a0fd41f6838505c21ad285ac8450f4942ce6678d5f0ae235aa5f0c64b0c9a2f82858c8570f2919d63978729053a19d2857c283047942b6691820319a942ae19986c6a1530ffc1fd81f30455) (ReplayFast.packedGroup 6 0x2c3c4e791bd0f5629c2587c1dd0e5e1ca45e3872b179a0fd41ff827d168e19248be807f0106258c2fc8401018e016c0068b0f01921ccc686822116d70a6c0fa4b0f8e5245ec538872f178e1cac5e683f507fe077413e8b470c92315c67583fb18ee05b466580cf21f634fa03fc08303ba1ca43958bcd0e5e2f1c39685ef08020ffc1fa807f161e09f45a3864918ae30b4008819914e2019c4e78035006e18e2587c07f0106184c396872917961cac5e6872f178e1c7c2fa840107f601940078017185a2fbc09c8649142e2d1c2a7834b01021b5c4e78853057e134c05b883b8e821d5203fc0830c261cb43948bcb0e562f343978bc70e3e17d420083fb00522fdc00b8139142e153c1a5883b139e020403f8b4714e219248ce483b8e5a1ca45e5840107f600a42fa8bf7002e04e450b834b0a9e06bc0418675161e184c3958bcd0e5e2f1c15f84d3005e2e84313883b168e0224538839b07ea0ffc0ee82750106184c39489630e5a2f2c38f86d70c0a212c12082430e762dac5c687cf076e0f8a41dc71f0c921a3c8a5883a97ef00a41fd83ff03ba1ca433a8b0f045200044b1872b179a1cbc5e385f90bde10041fa827d018e2d1c4e7864922fa315c0338a71032e0a6c123814b014d19d639681fb01061cbc8d7408383ba1cb43948bcb0e5e2f1c1ff83f50cea09f45fc8b0f0c2e020c8b9800f01022e846148031139d020e394808303ba19d48df89630019020e396872917961cbc5e38bf9161e185c5fb82bd06920fd41ff81dd0cea09f4032872b179a179c20083ed000644ec8c180d70192331c64d81a7159a066c8918a710106039c4e78047142e47460168c28a3071cb43948bcb0e5e2f1c5fc8b0f0c2e34ec0ee8ce707f60fd463990fb863643ea89dc0030e5a1ca45e5872f178e2fe4587861703ba19d48df83f507fe09f42f784010196033c8da8c73032a326c50b8091024202e46144bf983ba19d48df83f507fe09f439489630e5a2f2c3978bc707f608cc007800d17f22e8430a913b1a76032c8bcd1b5228944ee394867503ba0ffc1fd823317f20fd413e800f237e258c00682d522760c6c07491458172012289dc1dd07ea0ffc33a827d00ca0fec119872d0e522f2c3978bc717f22e8430a8bf719ce152c00791bf12c600343958bcd0e3e2e0435b8395068a0bd436b8c73109203bc39c8a710ee2460a87dc2f517012fe61fa83ff03ba09f4394806500521cb45e5872f178e1c7c0218045139e285c0d882bf09a602dc2a7834b0f9b45143a7467583ba1ca44b1872d17961cac5e6872f178e17bc20083ff07f60fd45a386491ada185430b8ba1161e08cc0148043007a273c8de8a710cea45f43d5d17b22f2065a33ac72f0e522f1c4e784d30e562f345a3864917f20e6415c871f00ca02dc3a6873910b61c020eec72912c61cb45e5872b179a1cbc5e3867500321eac587861703ba2d1c0f086490c1635b20eec7cd0f561cb439781dd0c661cb43948bcb0e5e2f1c3d58b0f0c2e439469d869d2192358a3e6c7290f5619d400c89630f7b183c0f147ab8cea01940e187290e5a2f2c3958bcd0e5e2f1c38f87bd1742133c30a87ab168e07440ea90b88f570ae4324839904ca1a3c87d87aa8f7b19d403281c30e521cac5e6872f178e1f340148043139e06c415f84d3016e1d3439c87ab0f7a2e040e88b470c920e6413247bd8e521f340228a1700861ef44e74bc180a2025a3e6c675003201940e1872d0e522f2c3958bcd0bea10041fd87cd139e01445e08a71012e16741cd81d117020d1489d80d701b2474a89dc1ad227546a642687729783100433a80190e52258c3958bcd0e5e2f1c2fa83fb01062d1c3248c2d0c1e079418c813918ee46a450b47cd8cea00642f7840107ea02c43e681d10132024c029831903291f3639481b10cea01940e1872d17961cac5e685f508020fec5c08395068a1ef450b813901ae0bec3df873b0ee61f348c18a708f9b1cb439580f50d6d1ef6396872917960d143958bcd072a1cbc5e382bf036219d400c871f0bde10041fa854f0f7a035c06c8a71032a014c3e6873910b62f048e5c3e30f9e451639d884b0da52f06394872b179a1c7c8a28acd029a2f042c88702a28b1ca44b183b922d62e323e6c72d0e522f2c1a2872b179a0e543978bc7057e06c44b1871f0f9a0f8c8b5800d171a05241dc8acc8f7b1cb43948bcb068a1cac5e683950e5e2f1c26982bf036219d403281c305f61ef439c874d016519d60e1872d0e522f2c3958bcd0e5e2f1c2fa85ef08020ffc1fd83f52396184c30a861717422c3c8e689cf0362474413c81d303a207545c0839523aa06645389145046204e450b867501b231ec33f8c76a28b0d140148045142e153c06c812d05f645143b051d58e5a1ca45e583450e562f341ca872f178e185c58786151742035c17d87bd0e721d848ea8029008a285c2a7812ca3ab184c2fc85f508a614b421246758c7e19d28e8c7290e5a2f2c3978bc7239618545d08617161e47344e789630e562f342f7840107ea2d1c3248c5700ce183c5388199063200740f251cd8bf210041ff8043018d472e8e58729239a2e04305872d0e5e17bc20083f50632066453891d10c65474e09c8a16a3a31ca48e68b8123961cac5e6872f178e17e420083ff03a2075c1138b47018e46f44e751cf8c161cbc39682170c65)) (q (ReplayFast.packedGroup 6 0x25e48f8918905de00328c4c5e708020fb406781a685df47d48f890e50e521cb43978be9237a28841a5854f12f21c7c2f3840107fe0fec1f68003001e479411986130dae212442587390e761dc43e791f705de069c394872f237a28840d780650e562fac09d814b23122a028fbd1e70e521cb43978be9237a28841a581af0e562fac38f82e103e62e645b8838f076e0f8c15882ad13a202045aa51e5801e46f4397872d23c947d68f890e500a246f4397872912f21cb439585f50bde0ffc1fd86b70d6a181c306852f01a600340079173046619d28f8c0510e521cbc4bc85e708020fec1fa83ed034e47bc8f8800d21b2006418d90c923e71cb439585f50bde14bc35b51f18e521cbc4bc805107da179c20081a723de04ec3968be9237a28841a5854f035e01943958beb0e3e47ac540859d073605ec8c086d2a3df005c064800ca3db1f3c1f151eb8bde10041fa81490329479e8f391e987f60fb487291e8a3cf1ca4397805112f2479c00691eb23da1cb439585f50bde1adc35a860d0a5e034c87c51ed87f60fd418d82e3231547ae1fd83ed019647a619b918aa3cf1cbc8de872d07fe0fec00c800f0452479633a91af22e5478e3048630a3c312f433c51df8b3217823e6c7cd016d477630986d4a3b706bc09680b723b31d8c426874ea3af06bc425873b0e9e02ca8eac5f90bde071c87591d38c1a12623e0c8690f8147462fa840107f6005c0078138a37b0ffc1fd83f507da44f4007872f0e5225e4028800d08020fec2fa81350e561cb407580e90d6d46ee2fc85ef234e015c24c51ad84661d3401480b6a35320640bd51a78bf217bc02e849aa33b17e42f7877117f20194251519186961b4c096918d90a21d9e40d8766a2a70acc347513b8506304a87dc05d001934ee30c90fa97f30e6c0be4b9b9a761a746b14b098e5e1ca4584861522752c26397872916122e9a58dc3ff07f6454a583c61723a12bd62f7840107ea469c083477b81de00323a8c73d0ea11d7e3a0880c8b3721a43bd4289a31a201a0e3c1c721922c6a0e3caf50e561cb435b831917f2071c008802901ae01fc39485e708020ffc1fa83ed0106093c8aa827d04ea46fc06480ef01d2019404881a7237646440d5875f0c8e0a245128a8517b215241a5812d0b361d8c8d481768ebf1cbc395872917d62f5c5408a210b32151c1cd834b025a470c0be4289835608d403f80830e561ca438f8647144a2a145ec8549069604b409e875f0ece2e6c3a1873f0e6608fc3d88851160e1b5c15983c30cfe0a228c8c72f0e561ca4573864715c52c6e57a872b0e5a1adc18686d095eb2bd45fc81c7002201fc1ff83f51636020c5389155237e09f4077918f817202428c1c2150f792c6e29086d095eb2bd457fc1bd061a032c19982ea95eb2fe40e3801101ae01fc396872b0e521c7c1ff83fb21f20b54872830d0196452c8aa8607010608ac6b68d0d19d6080c58d8b1d15fe2bd42cc8391068a1c1c8c782f894e31cb43958a70a2ab0ffc1fa91bf04ea06fc0064c9187f60fb419b4bab87fe0fd413e91bf01212b36396872b0c021ad2368cd670d3a34fa0e3cbab0c0e1cbc39686330c6210bc0e38c1d00463242041c72f0e561ca40418acd17d5071e1fd83ff22a207ec303807f0e5a1cac39485f908021ad43598bc705e20c64283810301e200348df8bc1018e1b446758c57038e01b403589a28da30ffc1fa827d01061b428a5c72d0e560c3435a41c7838e46442064bab80fe0ffc1fd83f507da44f45d5513b8c362c5a3dec1bb0f792eae396872b07fe0fec5d58a7104652eae2fc85f508a61cb439587290cea2eac3238bed175a28940eecb1d0c2a07725d5c5f90bea114c39687291ada3534616843517562c2630b8b08a2471cb439580f501e61ada87dc03118512f2e39587290e5a2fb43978beb0bf217d42298bad0c2a00bc6144bc78e5a1cac35a81010d652e062f086d7226a2052566c64b16b529c618c89cf8c1e1ad2368c72b0e521cbc5f585f908020ffc1fa80c704fa27545ad806b0c96315a041c72f0e52020a33ac72f0e5a18e43948be914422c5c5d3861b03bb00cc61440838c8e19345aa407f8e5e1cac3948bc7179a258c0ee807f0cea19245a391bf001a2e0406b89cf0f56019404186130e5a1ca45e5872b179a1c7c2f3840107da03240d38acd035603bc538859d073605f43b8873910921b42077c72d0e5603bc07686b697f314b48d94b818106181c397872d0c6601fc0ee87290e5e2f1c3958bcd0cea19245a391bf12c60034041860707ea0ffc13a872d0bea17bc1fd8b8101a61ad435982e30a5e10842288229053645525c0c0830c0e077450bc72b07ea1cb41fd90ec939f0774394872f178e1cac5e686750c922d1c8df807f12c61cb45e583fb07ea0d2c1a28a171702462c00680e905c60c6a33ac675010646b40ee8ceb01061cb43958507139e35345f782f10c0e1ad24e7c9cf1a7e07746758729171a2e0417a852d18ed2e361fd83f50a5a0c6a4e7c1dd19d601fc041872d0e56273c30386b50d660bc42838b8d03f62fbc6a68bf788a210825f7c40f174346440e64b8d8106181c587c72d0e5e18ca4e7cc2d0f5601fc394896307fe0fec1fa83ed193e44f450b8051024200340658c768f5701fc0ee872912c61cac5e6872f178e17bc20083ff07ea09f45a3864922fa) (q (ReplayFast.packedGroup 6 0x331c0b68c7288cb2bd42f783f50802065c510872d0e561ca42fc85e707fe1bd42ff86030c821acc2c4849f04f213dc27d84650856003401b80c695eb1cac39486f695c71cb439585f90bde12d423584710bfe10a43598a818822128a510c3ff07ea016c13c8a208e831d043c24a218bde0fd42008059032e016c02e85f90bde10041ff849f00fe119404180c7013a356c62b842908f2110c6a6446580fe020c23249d19996315c0b68c768e031cac3948a850e3e1c024bcd10f0d1d1eae221804a8ef7050409e8adc8e870ffc1fa827c89131cbc394867288cb1ca41ff83f518ae09e417789a300da270a177c06900d62932020c46505de1ca43978041150245ec1fa85ef080206644bc872b0e5a12243a1919d0d6d1d0e394872f00822a041fa82ef0bde10040cc8489224611948bd89790bf2040457a849e89131cb439580fd01fe1ada232c7290e5e100417785ef07ea010454081c70331010617787290e5e17e420083ff07f60fd41f6848908ca031c89e89d11442010403f806917fe04840e38c34899b020c62b40418bf20bbc02085ef093d119602082ef0bf217bc232849f0f5511960d6872b0e521cbc5f5859d073600a42328bd70e861dec0bd84cd14421cb45f4854f069619d406c8b8505de25e41ff83f500da2d5413c827d03a22dac8f4477b8ee21ce442487290e5e00a42328bd7099a28843968be90a9e0d2c3bd47bf997611f461d4675835a19d2266c74300821cac394872f17d60e6c2ce81ad05de1cb45f4871f0bf217d42f7840107fe0fec1fa813501f6035c5c281790ee61ddc39d873f0f7e218c2668707038609f45b8474380821cbc39485f50bde179c20083fb07da04ec0d38ae3027e2f8c2c48b171442475409a446580821cac394872f17d60e6c2ce872d17d21c7c2fa85ef0bce10041fd83ed0a8e1d0c09d81a715c604fc5f1858909d61c0c42f873b100e144406b80db08c91d0e394872d0e5e2fa42a3872b17d601041cd859d035a0bbc2fc85f50bde10041fd8743144204d406b81790ee61cec4038513080a126c0e347438a8e06b41a580db0ceb04b48e181788987004400640418e521cbc02084c30b0e2f8a261c72f0e52130c2dc84b5179d130e020813b08aa1cac394872f17d60e6c2ce871f0aea20243a188590e05119609a8a2080831cac39480410c821bca07cc76f0e8620242ba40418e561ca43978beb073616740d685f508020fec0208b17144204d406b81790eee1cfc431867480831ca439783ed0bce122420081a715c6067407c8bd708ca288406d804088cb1cbc39480f917ae0fb42f384890802069c571819d0bea0fec09a80d7008103e6394872f080217d41fd8b17144204d4394872f162e288407c84c308ca071a261c4c30e521cbc4bc800c962f1ca4397872b17d61cb45f4871f0a9e0d2c240c39b0b3a1202261c7290e5e0fb42f384890802069c571813d173206743958beb073616743968be90e3e46c42c080d501ae01045eb80f101d62e1451083450a9e12063818cdd10b5010639587290e5e2fac1cd859d035a0bbc3968be90e3e17e420083ff0a8e1c0c42d885f10c61ce439d873f0ec2204c40387770bc2144c5fc84810f5611845e784c7098627445d380c7239a01040148b1714420d2409651b185ce462a8d7c0d30019469e02d800c96e3127c041807e8913122439c885b0e561ca43978beb0ceb0e6c2ce871f0e0513361a282fa89131cac394872f17d60e6c0d682ef0e5a2fa438f85f90bea10041ff8761109219d45c28b711442153c1a5812b025200a406d80c717ae2744016802f162e2e9c8d381c303a22d54033848923ba114a244c2b7080a104403f84cd0911469e38f83ff07f647741194b718e521cbc33a8b8512f21cb439585f508020ffc1fd83f507da04d489e80e9002203ec0e3800d236246ea33ac7610e521cbc3968be90cea28845b8854717ae4624177872f0e5225e42fa840107f604d407c81c7233b14b48d3800ca31317d420083fb01d604d25b8c7290e5e1cb45f4834510921dee38f86d28ceb0d140d6854f01b204a2177c72b0e521cbc5f5872d17d20bbc5c29189237a28841a5854f00ca25e438f86d310921ce43b8877b150219d4029817f001a03448f9860d0d691dee0d7859d01b22fe233ac7290e5e46244bc85ef08020fd40ca877b00f6071a177d1e705de170e396872921550bbe397872d16e246bc397872916e219d48ce82ef15c61cb45f491bd14420d2c2a781af0e562fac38f860d0d8a1b4c3598427109610445e7873b00fe170c260881523bd47c641f879ea33b2dc433a9189237a17e42fa8453178f02e40234675a31246f4026867496e32dc406b87290e5e1cb45f491bd14420d2c2a781af0e562fac38f83ff07f60c640e391f10da6464442480290e7208cc3038bc7150216748ce51f18e5a1cac3068b8d0d652dc6394872f07f60fd418d81d116aa2dc48c550f18e5a1cac8784b718e561ca43978beb07320bbc57191e70e5a2fa48de8a210696153c0d7871f16e14796029800c96e307cc5b883c3055a472a3b1c84d0ec546261ff83fb07ea006400b800f23ca08cc30390b906361ca4396872f17d246f451080190696153c38f83ff001e0fec8f282330c261b5c425873b0f9e181c85c91f723150bbe397872912f201448f89189001a005c02887290e5e) (ReplayFast.packedGroup 6 0x2a140758461038e09945c3897f07f60fd458b80d100b246dc10a90ab063501d639587290e5a2fb4368834b0a9e1c7c36b884f107e1e7c0758461038e047c0148265170e01041fd83f5163a0af410781c30636034c041872b0e5225fc0078047001a01d403b846316b51b46395872901d610042fa83fb0d9f04d451241c78e561ca42fa85ef0a5e071c5ec44618e521cac075872d17da010438f840508c22eb426786150a961b44014843b0fce206c42886ce8da3010439587290e5a2fb430a8c73080217d41fd813918521b4451244618e521cac1328b8701d61cb45f68041080217d41fd844302722894041801b08c22f0458d8b1d0c2e1c066398c290da3048464d446183ba1cb4395917e85df133c30a854b0fc909960ee872d0e5646520eec72b0e521cb4307860704ca0bbc0ee84610da22d6c8aa84f90d891b46394872b08c21ac45c3860f0c0e0bbc0ee82650c1a03ac4bf84010bde0fd43688701032a1ce602991c88da31cac394872d17da17e42fa83ff07f608cc2298b1d16121b42380c2ef0c1e181c0ee824f0c1a17e42f784630932015c047872b0e522a1423086b1170e03ac3968bed00821c045d6861519ce31cc0e280d9163a00fc51244618c1e181c17781dd08c11c06307860705de077439587290e5a2fb4020804308c22c743588617170e1b460e28ce688c7093c5e042ef8c1a03ac3958729080217bc1fa8b71173206645ad8bcd05de01b454241dd8e561ca43968bed00820ffc1fd917323a2003c5d68a2504660772230c26507ea03ac1fd860f0e561cb435b831b01a61ca44bf800d00a2020a132c6070c1e1834075872b0e521cb45f680410bf217d42f783fb07ea14bc5ec86b70636071c30a8617175a2c742298045008600a451289d5007a0afc02084d30e561ca43968bed0696151c075897f080217bc1fa808300ca476c06d8a85032a014c067800c838f31cc6a5850d1ac503ae075826482ef14b400f842281d703ac0e385f90bde05dc29684a282ef03ac5b891aa81ef03a407b800c81d7071c06b872b0e521cb45f6897f00820ffc1fa8065002e01f404389d5057e134c0bb8491001a29c413a8645083203ac5ec86b70a8e03a4512834b179600a48ed40eb8082134c15f872b0e521cb45f6871f01e203ac5c38a25068a153c8eb86d28833181c30241778e521cac0e3808713aa0234542807d002e01944bf846123de10640bb44618e5a1cac2fc85ef0632126429686b688331cac394897f001a181c8a5872b0e5210042f785e707da03342c481a717ca2b9c09f8cbf0d3a32d20bbc04109a60afc0d880d70e561ca43968bed12fe10042f785e707fe0fec1f6800d019a16240d38be515ce164c09f8177198e1dc430b885d235a2c72132c1c70106005c032872b0e52118c20c805500ae01ec03b826516b61c0438386d108c2348c12b8ce68e0f183c5934701838e1cbc39685f90bde181c318844109311b466b684618e561ca43968bed038e01042fc85ef07fe0fec30b8615163a2eb4119844309310996020872d0e521c7c1ff83fb08c22a0c52689a305720e6432481b109a61c0442d88610e721cf43a688390f5a02dc8d082650052184c30b81c30466290a230c1c701ae010439687290e3e17e42f781ad0b3a0e6c0be84cd0ee6192439d849916b2201c202852d22822d2a20cc4630106106400b80d700ca1cac394871f001a03bc06680cb08c22d6c526839b035a16740be87770e7e218c381446180821cac39486d10c922a14538872b0e520fb42f38401034e01043248ae70e5a071c2f786c719221c1c34e8cbf19ca04fc12b8be508c2347a383c72b0e520fb42f38401034e01043248ae70bde32d466c813f04ae2f9468a84618b1211842ccc29b015d160e34e8d66899b16745fc86ff0e0d118e0de81c121f1106606b80410e561ca438f813b00a605fc8f7897f11a2248c0d686490e85020e396872b0106071c5cc860d230909060e0824085df133403f424386361ada120c3fb07ea06ec18d8acc810717bc2fc82410b06020c8c58a2104862e641778c91037a1664396860d0e561acc208842908c6127a177c60d0e5a1cac0e080cf0d661064006408388020fec2fa813507ea17bc0cc87290bf20ffc03f808318ee327c62b82ef14ea183457180c7185a04844c44ae3802a110c2104a758106359c63b87290bea17bc2978d4d0a1a29d40368b4a8b0709041218a21172e2e6403f808318ae353423c8d5b0b062b8a5ccc5f90bde128a5cbc60d21e109061fa83ff048209e25c2c69d192d2d56633869d18dd29ae28386b294cf06ec06487a493a306bc1a5854f0252463436b47438b3a0e6c38381790dff218c347c81b0eed09063a190e5048243e2232c1db217109063a181bf16e21cb439586b50c0a074412081f4848711942fc85ef07ea0fb41218a67070a07042cc8641093d16662fc85ef16aa1812121c3f507da071c2cc874321ca090c1c24599808201fc26585ef07ea10040cb872d0e561ca438f808313a2315c5418a85149a0bbc2cc86ff0572268c42d873910721a3c30b8615148647345354a67837e17e42f7849f094619148934243837e2dc412186048ef71dec53e8a67028628f23bdc77b158604fc5cb4b6b999e19fc663446596d611925b8c3ff07ea183c13e4b6b8e561ca432186f496ab18342514b1798a6)))) (q (q (ReplayFast.packedGroup 6 0x210617882ec8d1b06ac3464175835a05d241fc3bb22cd1dde268877689031c8c24044cd835a1332419c725232120a60d691128e8706b43a147858a921e12345c7270d15206e39289d088cb183c23247ab802a1eaa380c7230e01203e392919e8fcf1c9c8a947d780a647ba36ac7250da905ee0d6817a82f306b40bc417d835a05f2389c7210e251c4639087108da71c9436940b7836202da059c1b101651a2639386888d0f1c9c343412d835e04b2094c1af025104ae0d7812a8e071c8c38147058e461c123bcc7d70ef11f2640d87e68f07206c3c1475d8f921d723a5c7c90e951d6e407875a8e93203c3a447fd907e1ff23d9c83f0f651eb641f87ac902f213440b4807909a201a3e1c84d0f85202e42e880a8f8f21743e3480990d220223b6c8330ed91d664198758903f21144144747908a1d1a40ec857103d1a7e421869e902f210434f45e1903a178240ac8170bc1204e40a85e09023204c2f047d3902217821f1c7d307c51f463e883e2834306ac0d041a38356068a05ac1b1016906960d581a4959b190c56640ff8c82290a044c08901fd03ae00d80ea88c306dc23044878376121a0b3c39f02cd1c1e00e870680eb06c403a46cf8b261b3a5b8c01323050cbe0e0832e96c706f489f426b803209aa187c01d061d031e0dc80c6832b06d40ca4193836a064a0c8c1b50321065e0da8196834f06cc0d34247837e091a34cc72f0d311a5e39786968d2b1cbc34a46938e5e1a4a09cc1b7027104ce0db8132826b06dc09a41f5837a07d20fbc1bd03ed07e60de81f883c306ec0f041e38376078a0efc1bb03bd07960dd81e485d7070417542e983820ba2125c1bf049509360df824c849306fc12446d7836e1b5a5adc5a522c520161d5880496b3018c89047cf841a0f8c3e7879d909a1e723eac3e30bc245343ea4b4b8b5e12623e5c3e306d61f143e54b278f960f8a58ec3e30fae1f5258bc4bd08592c3e02880b901252c260df91a68f6321a43d84af7837e1062200c4010bce0fb457b4afb803e003257bc37d034d166602d8598944b190c5124ae7837e0a6c0fc4acd8e662a161c18a838e561ca437a4a7580b602ba521c72b0e52290a538d0e50455216e396885a9487161c379485b90b6262457d861515ed2896395872906fe1bd2510c64700fd216e397872d10b5212e397872d0e56212a4eac52f0d65262630b861916c5216e5b68af90c362d82418c8571061213e252845e90972f9c58a861b17491fde0488149014d1fa612d8b408fcb11f412d87cda16e08ea32fc65f0cba01023cfcbbf1776192459f4785835a036c1a3812c8eef00bc15b806723b51dc6355860481ff03fc1d581988ebf199422d87558fe620d23a9c4dd0b4217f239fc5ff02ed1a2e159868a833306d40cc4167847e059a39ec2cb04f11cee06985048e030e6c382410f802a18245fb4109821e000c08446d786a21182368c5530b9a135c2fe46cf835a0e340a081788d1b06842b9875f0f09121e00e915e88c7033488f44618aae04d221dc2810d190bbe397872d0882478a132d1c50819083e00b8055001907761a4820e81d7124402b80908107153c26982bf0362185401780b708761d543eb87e880ef206c3a94075857e134c059403b80ea184c0ee80eb0e561ca43968bed0e5e1c7c20085ef07ea020c01d807705de06645428461144a0d2c2a786d7109621343a78265239a18ca132c1ad00520104395872907fe0fd44ea8047057e134c113826488c303ac8da42ef81d61cac39484010bea0fec3678065010600a403a86130e561ca43968bed00821c7c0d7834b0a9e1b5c425884d0e9e0bbc8d189d485df1cb4041807500ee077439780430c6500ee041802900ea184c0ee80eb0e561ca43968bed12fe0104397871f080217bc1fa8003001e42e40cc8a85035a00ec5d68639099e152c01c8035144a27541a582bf0dae212c426874f016e019c8e08b5a80771cac39483f501d617bc200800f03322a140d68013005201d4309872d17da010438f83ff007600dc51289d50696153c15f84d30dae212c426874f04cb02dc033827d16b5020e13283fb01d601d40ee83ff07ea020c587801921720c6c2e1822884cb01dc39587290e5a2fb420083fb01d617d409c8a25069601d4309871f0a9e1b5c425884d102a06bc0ee897f008217bc1fa80830882071c2138bd3098a1acc29784f709f22f9400685b900a617840ca85931509071e39687290d8901de396807503ba1cbc318407581d61cac394872d17da010420085f507f6071c09c8a2500ee1cac394872d17da10041fd80eb0bea071c09c8a250a9e0d2c1fa85ef00ea0664032819500a607744bf80410e3e17e42299173080a00340a88be50da61acc36288490822109c42e8bcd17a61fdc265858f090d071e1fa80eb0bde100403a8199032a014c0ee872b0e521cb45f6897f00821c7c2fa83fb0052003c00680d1026a28941a586b30a5e10141778443175901d6394872b01d61cb45f68041080217e42fa83fb08c201d409c8453144a01de5d686150e0101d6394872b150a06b43968bed00821c7c01486d10696153c03a86150c2e2eb458e80430106275403282bf09a61f3203ac72b0e521b442308a8501d625fc20085e707da31cc0e380db17b201d40078051001a034427d81a7198e2f9409f8ae680eb01d439587290e5a) (ReplayFast.packedGroup 6 0x1c7c2fc85ef093e33545a98b2313fa2d042c883c5035e13248b249c187ea0ffc13a80410b76152c397872b0e3e17bc0078011006a066466a89c116a62c8c4fe8a49036213441588591078a0d2c1cd87d481f710bc30986150c36497421591c107ea0ffc13a8039008209042dd854b0e5e1cac38f85f90bde03ec007849f19aa2d4c57789fd168216440f981af09921ebc595886f07821c4a07dc039085e10a40518048807310bc30986150c36497421591c101f607dc0fc803f00720a6c2e183f507fe09d412085650c26185430d925d0a9617e42f7926302762bd48b5914f093e46a466ad17d24ca335412d8c3ea4cb095c1308c44a35301042dd872f0e561c7c5a989c114922d042c881b109a20e6c03491a8a4c70fd4395872907da0e1437b40fb885e10ac396872b01f61ad236bd137184903ee36b872d0e5603ec35951c1a4c2085400981e103c607dc8e080e90dad498600982150099496e009925aa4bf1f5c2974c258e561ca42f785e707ea309257cc69d1a65090630a86130c364974217872d0e561ca43028241226e18ec36390c91a36354c34e8d330d6a170c57c4241848243241ff83fb07ea0fb489b8d1f19121a7489985c3004e33c292ec72f07fe0fec0dd81bd0456240a120c72d0e561acc11a824101e31ca439690c90d8e1cac2f785e707f60fd41f686b52296040c0788337037a003402c8c258b1244c437b42418e521cb436285310d8e186c30a842f0e561ad412086050c7617d42f790c90a5e141c2fc8af90b862e342149237094a127c22f87ab0fe2200c27a8c971603008c6124af9846a184c39783ff07f60fd41f6833705524394170827504562c04577823715f144de0df9136883b17e42f78423083a006c24f51b983a209d264dc3ff07f646e23ecc7d908b530a661480231935304e68b84351825212e217872d0e56212c30c86151631496e10a81e0a2071cb439585f50bde1ad4359910309f214ba92cc40b24af434c3d04a85a19217bc2f38a850b11495637a86f3070216228c1d18308b52bce397872b15e6185c5a94a838e5e1ca41ff83ed055212dc33940ff87ea0fb454180ff0709494e12781ca9a6f34dc2e18d029a5f1a7469752518e561ca42f785e7219e1bca0afc15f23c9493e21386c4a49b1cd411d524b806e031a5b7cb6f0f4d492602f83830499491e02c81a6a48b08540fa524388ba49062b286f2a27719645b24d11840607ec0fa8d1090b7216c102913aa47f0ffc1fd8233001e02e40248091001a029c07391eaa47b05240d3523b8326065c1d3810aa473032c18482eca46f00842105235875609e2919c2c70d2d48c601280271b4148be2c280d10a0548b605780a924570b1406352298cba08e2913c27f0cc94896217842a9933326c64c8402a4471d2c3fa522181963b4a90fc703243b46648ac521b8c16089c22691ef03c210a416691a6a4330f341c252178c2a102290ac50709fd484e2c280d10a09437e12790de97772eec11d5211859209e2907c39d070948360d380ae98a30e941608402989f31446278402997f32fc65e8402a4171abc37c520989be4572903c47d08ee39e2902c47d08ee3982901c303215548061668696a3ff136421451fd842e07d265dc435197547ee3ca845ca3f319dc16980aaa3eb12f48fa51f7803242f28fac4290d3619da8f9c25b00e147be3058227089a18d28f4c42f0a6210aa8f3c4730849460e8c187f4a3c7034c85f514388822f8a88cd1191fdd02662289142812b02640008094a3bf140c2808533237947762569166a3af034c17651d58f1642d411d51d181220b041d58274a39b1bf438786f2a393111422491bd0a0a140c29b85190bf91a362de868c8a37033428d8502970f10bc5c351c3840635fa8dec5770afa17f205dc0bb21cd46ee3068420a36b14742808003084946c605d808ea35b096c72851a789b21a5a8d1c63b224d468633f8620a33f086c0fa519d82c606d40c285fca32b1d2c3f15191885a10ac252842f2317438c22d518581520b1415451838e6e08e28bdc0150886108a8b3c43d0851458e2208428a2bf08040e55143802a450a32ec45b0cba194a8a9c1c10c0945362b2845e90d744d443548158ffa20528a0c441085544fe8828238a24718243025121a1aa116a88fc2751245444e85a8238a21f0d8417450f184ae073a86fc1fb03c12dc65b88215062a07d40fb83d108051eae01082150f56021c0f050b78dfa1952855c36f05d90dee1ba837a86230c4410987bc90bb184442e437b86f6100a68ac5b1075e0662672c185012133761b0823a9093212466cd1990e05332e14a8cc7842207d224bc497084932ee23b840a996b095c6374c91861a27425c3cb87085131de23b850d081d31be10481ca98cf14c4616c4a508592fe611d81cf10830d844204bf78aca1be25f6c7490f4d2fae15281f497d310a4217840a97cb07e40fb827f03f62f625f1c4a508512f6639a823897af1c2437c4bd38f1e1e9c5e64bcf8fba207c32a4bcd839608e45e5c1fb04fe07d25dfc053003600325ddc24f03c91a1631d885684a31a141288652975b184421247b386162742146c28d0f661f425d3c611004210925d2c25b08fa19525ccc42d170f129422d49d1870221a606782ec90bb00840f248578376437a427c4430091213623e845a908b19ec421c565109d)) (q (ReplayFast.packedGroup 6 0x34ac12b91c5217518e6306860f1096141c23b85f90b3217bc24c86390f91212e1fd80f107fe08cc30085f50bde0fd413e815f001e1ce492f47c981e20ffc1fd822b04661cbc20d8b4119aa1ea60078b0e8c7317e42cc85ef0c1a126423b807f0cb2448485d44398e5a1cac5e48649168510de3eb801522f1106e2ff829b0827016c124415f8b3217fc92840f1964603c40af885b0cfe1ea423b86070c1a352a0afc84b02be1cb439587290836104c9278bb2882716642fc85ef0826126220dc84b0076216c078865b02be1664397872d0e5617e42f78639086e2f445e48b1916e62ea424c841b0146012c69d89d2886f212c2cc872b0bf217bc21b91d3173d10de42d8b2301e219fc425803b0cb61a040af85990a9610dc3e488510c1a166439585f90bde126458683490da910de39585f90bde10dc21c840509322ecc5b48b0d014600c44e6484b90b62c8c078867f0c0e057c3d486490c8e17e42cc85ef0c1a126403f865b2306348c2ff872b0e522d4a078c6070f5217e42cc85ef0c1a12640af8b230c1e17fc397872d0e561ca41ff83f50de61b148648b1b150a03c423b827517362f0c5858baf1682186c213884a9443186c20547a98bfe166486487a88a8f11f45a0415f8c1a057a241cc3f04122ffa0afc85b0b321cbc39585f90bde12640af807f090619645e2415f8c0e17e42cc85ef0932057c2528b230c1e18042fa85e707fe0fec1fa83ed08ee11f4624842900a245cc229800d0172024c054923d1755120e42d8b230bf216642f784991442183c303815f0cbe12942ff872f0e561ca41ff83fb07ea0fb45858b65085210bc241854719b6102c3ee87952485151e2fc85990bde1264397872d17860ffc1fa82030a8e102c67d829b04ea345c12b8b408a8f0d243ee881f0ca60e640e28b7d0d622ed42ca85470e06466c36944838b3217fc395872919ce352c20587dd103e194c12b8b531a4511fe89a881282bf216c2528b230c1e1664397872b17ea33840af803b0cb2170458a8429085e2d746a2872f0e5617e42cc85ef09322f1423f84830e5a2f9c1a48b9d0a0e1ac42068b830fba071440f8650973b1cac396872f17ce1c7c5ea854716db1ebc42886d296bb166430484431aae0824610415f8c1a2c8c42d85990bf217bc24c815f144319645104b2ba192354a0afc5990c1e33842fc85ef09321294591872f0c0e355c595864d04c22c2c62682091842003c0af4b2b8b32183c2ff872b0e520ffc1fa8b2b04ea2d4e54286f2965716643038d450bf217bc24c8b230e5e2d042428c4d085245cc0afc5990c0217fc39587290bde179c37986f52192057c2c44b238b3217fc8648d670d3a03c469f4b1b8bfe16648648d4901e234ba589c72f0e5a1cac5e28b0d0c2e2f2242dc5990bfe216c864869d01e2350a57cc84b16692bd6239809695e314c40e34aef802e4302541c81f0ca5290e02086470075166639687290d8e17fc2f383ed1486069c2cc8a250b862a0c25a805d015d16662f383ed034e0fec07f8337096a1662521c5ff148529c6031824a9383018c12649b580ae12442364989805e476a496c411082646aa42dd0c91ad5212e397872b173a19245cf47a981e2270207dc64d047103c639587290bde179c92a4039964244dc86480f11ad603ec01c86d79a56184c39683ff07f60fd41f6869d1a86170c87282a904ea33b411582571a222bc2078c0fb219200e421791370dae1ea42e1872d0e5617d41fd83f50d661ad40788c97026a0c6c9308b008f5310bc01c80fb219244dc36b872d0e5617d41fd83f50d3a170c35980f10d6a04d418d8c8d0046498460d46d78cfe184c397872d07fe0fec1fa83ed05522db43d482831a3e1a7436b913314e22c4a3d4c72f0e5a0ffc1fd83f507da33c4681869d19f2439413a8cd104ae2d4236bc1fb04fe184c2fa83fb0e660a0c856885b00b2299c00981350099160e0de860481f703ec2e18d3f2192160a120d0c9184903ee01c842f226e343439986130e5a0ffc1fd83ed16420aa46b8917701f6262449690d100b246dc0678d3f193e0cdc1928b5c81f71cbc39683ff07da0aa48bb8b6c807300e412085650e5a1cac39483fb07da1bdc07d90c90d8e0cdc1c08733195215c468140fb99fe1ccc1c090f88073185402082410b76152c30d842f0c261cbc38f83ff07f60fd42148039226e03ec1198275109607d457785910732028c4da81b109a2132666c881081f710bc21484bd01f609fc89b84a50482159430a872b0e521bdc1b084c91a36357c33287a9106d132639582410aca1ca437b836101f610bc21484bd007209fc89b84a50c2a13246958c13246e11cc3af44c9847a1e8c3d388310fe6199422d8d7108e611dc91b8d4e81f707d407d81d7217103ee0fc831d007210bc21484a50482159430986150c36497439587290bf20ffc37b83612192170c36b805922d600340ac80a7018e03ec0f28bc105e211cc26489c195f2354a264c45b0fe21edc16f8c8d0803008c60d40fb8c2607d401c872d0e562c6c35a4039885e10ac30986150c3649741ff83f5238200e407d829b03ea016c264800f002200d413e80a7048e100450b44c98bf2016c21585ef00922c2405c849f15c6440a07dc039085e184c30a861b24ba10ac8e082410a9603ec0fa89c1009202e41fa83ff04ea01042dd872f0e56) (q (ReplayFast.packedGroup 6 0x27fc13a8a25142d119604685e707da069c02c8b1110b61cac2fc85f50bde0fec4678465093229bc23b824302b61f5c006813518d2003c4f081211839119604685e707da069c02c815b0e5e1cac53f88cf162200344f18b0514de192c525408d8bce0fb40d3805916221cbc04683990736270c07a8a07000a278c2328b05148a191c524446590b603c4396872b0bea17bc1fd83f50d6a1acc081852f16320c6c00c846504862912046c5e707da069c02c80f10e5a1cac2fa85ef07f602344e180f5140e44dc35a86b3020604d451f90c90a5d28fe39785f907fe0bbc582801b002a326c01080c719aa28fc4c68a49160e276250dc3ff07ea005c533827c940f179c1f681a70e561ca4500c14b029a1bda4f1c5f90bde436c24f49c38bce0fb43abc15b034d03d6396872907f60fb400681c1037a43d2046c5e707da069c09d85f507f6167404680f5026902362ce85e707da069c09d80591622216c39785f90bde0ffc1fa808d093e1d5c38188630d1e05e40bd80db01be11f45098a070c9227e450d827c8eaf2c344f185e707da069c02c808d138617e42f7849f14021d5c50dc1db02b6020a500c59d027628023abcb1110b603c4397872d0bf217d423e8a1b0042075c00987570c6631cc229803915f1286e0dd85e707da069c02c815b00191d5e42d8b1108fa0bc4078872f0e5a17e42fa802103ae004c31984530852129422d87eb0eae434c0718121081e30720adc72b0e52056a4f1c5e707da069c04689c30bf217bc24f859d027600ec588885b07fe0fec1fa827d0e06216443187c50d1e05ec23e8b0d06360b541c08a2519aa2cbc1dd836a9387167409d80f581ae03b64e18178811b16742f383ed034e04ec0328a00810700340dd91548077179c1f6803b01ea020c0d3808d0736286a046c5f90bde2c4403f849f00a2278c24c801b008200ec324872b0e52293404680ed02b7056c0ac86f6949b1ca44918a4d23d6436250dc5f90bde2c4403f849f0276019450d803a93c717e42f78b1100fe127c020803b0c921ca41ff83f50fae299c0df911e81eb17e42f78b1100fe126424f801b00ca010401d864901e21ca42fa83ff07f60fd41f6913d026a110c06b841d231203d407689a3873616743b9c9c302f903b646891a51499020e2fc85ef162201fc24f806500761ca407680830ee629f44f14773810603b43b9477582f601d43a887748ee7153c1a585f90bde2c4403f849f00ca010458d80870ee601d458f874e8ee7153c1a585f90bde2c4403f849f00ca00ec39489a3073616740bd8773163f44d43694b1b8bf217bc588807f093e0194020803b0c921ca45268a7d8736286e2ce8a0182f6270e34788630e05020e2fc85ef162201fc24c8405093e0194020803b0c9203c4396872b0e5202340428a011386020c8bf8b3881db17e42f78b1100fe126424f801b00ca010401d86490e521c7c1fa813b1436065403d8805010a248c54a8a01138600340d5819b06960afc03a80ed00ee2ca41ca83e2943704ec2f7803b10b61ca42f390c90b122c6c2b88a7d14360d2c2a78480963717e42f78b1100fe126417780411ac62c8433f8d6a96331cac394858507021bda588d0c91ace327c34e8d3f0b86009c686407f948601fa21bc72f0e5610dc59f8b4f0c8e2d32587c2f1161910de127872f0e562f8421b4b0d81e242e2585c50723652b366b6885b08ee11f46a590d918a5122631d8488950b095c0e5485b950a170c42d4a859a661a74595485b90b60ffc1f68b21055224ae078913690b733fc42d892b1abe0a0c5668d1a93a7190c924492b90b6357c6ad89d319fe1cbc2148a851aae19fc495873300b202ac585815f00192c2e2fc83ff22e6492a542c9d3085203c4397872d0e520ffc1fd8633089a08a487290f693a7216c6af80f10e5e1cb439489d31aae493c31849d39ab603c4397872d0e5200e433f924f16c1216e397872923c1212e5ca813d14f5083e0df85ef07ea065c107819481e317fc3978729162203c23e4c43917851e7e68b83fb07ea0ffc1f68c631a4e1cbc39585f50bde347c297850d167616665db8649176910de397872b0f3d106e41287ea84870ffc1fd83f507da090c23e8c4908ee090a078c60f01e1090e6a6847918ad057e396872907f60fb406790f481e30fd41ff841b01e20fec3138233007a1804396872b0bea17bc221815f22e2016400680c9019e14bc121441b81e216642fc85ef0836075421b84990c0e212a21bc0f1083607541fa83ff04fa18041fd8609046610dc0af441b8c1e16642fc85ef23a6166420d8d5b1abe03c41ff83fb0c0e355c119867f0f521f2462685991ab612143068d448837181c20d46398fe61e3a20dc59901e21cbc2fc85ef07fe0fec306860f093208cc115884b083618e46938d7119d635343d48cd518ae2f9423c90a900fe2c7c32d8b408c73183c306885b19da18e46a7485b93a619fc42d49d38c1e183467386391a95216e07883ff07f6183c2fc85990bde183424c884b04660fd41f687c908ee11f43d48c48909703c41fa83ff04fa46fc13a83fb0456180414d923e8c73183c2fc85990bde183424c84770e5a1cac31c86b705e2216c03f80f103f617fc39481cd0f1e1e2c3f9881f10961964920845890971f2412786528c7303c41ff83fb0c1e08ac30681fb0a0e212c20d863919da) (ReplayFast.packedGroup 6 0x55439c87d7019e04d4077815702462d520afc03b02061cb4395892b07fe0fd458880410e5e2f9c3258b5702b7014413c41258e561cb401d810312560ffc1fa8b1100821cbc5f3864b16ae09e413a80190bce0fb40d3805102b603d2081caf110b62c44020847708e600ec078872f0e5a0ffc1fa86470c9a25d45ee8b51125609e413a86050032040c8f78ae31a9600e45d180510172430c213809102aa052405441038e5a00ec578872f00822c443238bdd12560ffc1fa864d16a209e413a801912ea216c23b84730bea0fec09b80ef020630745d690d902aa13e43eb80cf0801040e0d7872d00761cbc0208b110c8e216c23d847514861c7c09081250206055c56f41038e5a00ec39780411622191c49583ff07ea19345a8827912ea216c23b85e707da069c08187d718d1055e2e283c722c903be397872d0e5628743238a22811b0f1c38a40418bf217bc0778499172e010401d8b11011a2c846b5892b0dad023602085f90bde03bc24c82ef164235ba020c5f90bde03bc24c82ef093e02340dd803b10b62c4439685e70cae4364020867f02ae057c5b58b970b12358c20e857117b5107658885f90bde03bc24c82ef0082195c0af8b6b0bea0fec04681bb093e436433f81570856110c09b81030076216c39685e70b12358c2b88a19022a2b620afc5f90bde03bc24c82ef1622010433f808d0376127c86c80190e72033c5cd41578bf217bc24c82ef093e0064078815502be1eac61440418bf217bc0778499011a06ec24f90d90206006401d872f0e5a2b7c020815500761cbc39685f507f610ac5ee8443022a04dc50e41558e5a1cac39485ef0bce0fd41f6892b0cbe001c27e815680830104396808d037617e42f780ef093e1264081872f00762b7c1e385c502761c4c43787830345040e2f383ed034e056c86c40ef80762c44397872d00fe2f0c0818bb10cb2040c244842d0e5a00ec2fa83fb01e203bc5718137142a0234588872f178610e41ff83f5125609e400c8425037630bc0908c7b0fae147c0aa90b31779040e396803b0bea0fec07880ef15c604dc50a808d246e2c443978bc308720ffc1fa892b04f206ec2f383ed21b2109c5dc81150eae2b2a077c08d162200ec397872d178610e41ff83f5125609e400c872b1792192403f885b0e522c840818241083a44a41b080510dee03bc04880b9004630ba20ecb1100fe10741e2885b00761cbc3968bc30e562f24324808d12562c8408182410b82131438a886d0ffa12a220ec85b162200ec397872d17861cac5e48649011a24ac07881bb08720ffc1fa827900322c840819183094a0144216910301e9090632c865b2305040e397872d178601fc1ff83ed1a5619fc32d8d2316ce473c154408d807602342fc85ef0206126400d87bf125603c4396872b0e521ccc215841d21b21b1c12080cf171a1ad2120c72b0e52055412082e70ded1efe004800b01e91cce2fc85ef020624b424c410380762c44397872d07fe0fd45e18439125609d2046cb110e5e1cb42fc85ef07fe0fd424f827d0f9100ee2fc85f50bde0ffc1fd803b011a040c177801f160a006c00a8021010604d424f80c70e661efc5128cd48f7f1cbc4fc89bb16822c1c57547338076040c00a801b10b62c4423e802317fd040e01d90c90205023601d90c9011a040e078872d0e5617d42f786b30d6a040c297408d81e21cb439583fb07ea007c01090ec81070bbc64d403b810603c4396872b011a00ec49580f50e66170c86681568e6700ec078872d0e561ca400586050e661b1435986b522062e348c384018e5a03c439586b30d6a2e3439483fb07da1b1c19b85f5026a1efc200869d16011efe22192608e6703c4396872b0e5217bc2f380cf0b122c9437b465f8b121bdc1c282e70d8d055e395872907ea0fb437b8157235e0e122e1c0d10b0a058a01dc03b00a210de02c85ef0e561ca42f38437219e1bda232cb2f148a04f4546443792562c8439983ff07ea002407883ed070a181437884370b860aa221bc3ff07ea09e458885f90bde127c21b83ed070a0b541b0885b08ca15c48648d3688cb17e42f7849f1622216c6568ccf0f7e30ec12d84652251083e5138a8f02822a2a0aac5ef0bce054e27b8588811b03c42f785e707ea02340a98155032a43ac2c44153800e03c439587290bde0fd41f686f702a60654107914b07091196397865f22750236395872901de1bdc0ab808d0019055e395872902a3180c379408d8bde0fd40a7808c81df17bc2f383f501de00340a88195019a1622077c72b0e520fd41f681bf0382180c37a815707090236077819481071cac39485e707da069c500808d0bce0fb40d3805901060bbc0ad8465001a43645828c9b004227344f1872b168a2bcc56644658e561ca40edc6030de6057437a408388ca02342f383ed034e01642fc85ef0932076c0ad808283b717e42f78499011a179c1f681a700b2216c39581db002e299c50d8243168a273666a89c38c860e0c12540838e56003404181bf0376248404b8cd483b717e42f78499011a179c1f681a701e21cbc396872b07fe270c4f080190026031c4e68b0f16fe076c0eb8b450c662c4c0338c5293c303c485c80f10e5a1cac2fa85ef07f60fd418d8b1913a9270e2fa83fb026a2c4442d80f10e5e1cac1ff83f508ee090c6348019001e30740908a1f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0453c834b0a9e1c42527cb1d10a6211e2a78a668e231c8c0da81b9133606cc0d485fb1746184c36a884710a6219c58e82b705620afc5238a4f14ee480433686570e221dea5d1c723036a06e44cd81a90bf60ff48ae8ba914ed2c9e06990bf0d861cea3e0c6fd0f821bda52bc63b0df11f061c787230dfa06cc0da8a35077206e44cd89df035217ec1fe86bf14ae044c19f87170df21a5c3218a77190e0afc1b48b270f820c9a55fc1a916d9298e0dc81b3134e0afc55e49e9836606d455f813f14c5020e0d981b50105276e0d981b5036e276c09f89e890770e6c1a5854f057e2e8c41d8769163a066c5d5c07502da04a25d4c2bf23952e8e42986d2974304f42ce8ada93bf06cc0da81b713da04f44ef4b818e4a0d2c2a78b80951f17ec1fe862b22b919ce3a887d08107020c5604055837206d41f983fd04ea09f402a862580360242230ccb9187211f46644295866606f431d8717223a1b1c5478ba1065e0bac00180cb03f207dc302829506ba189407784610372215c3968a250092109c3394ba1866618ec38b86c7037a1a9c3024a8f86de2a3c1d482e88b0308840fb804d0c6e0d441fd44c5800e19042c084c509fe169c52480f0973f0b0413e4b9d8b422f5a5cdc36d05da001c1254b9784aa072a50bcb73142d2e565ca8c27040630325cac201041234125c6c29b03e919de31f8676970b17440d344a18c8a12825c1c2cb018d148e291852701e12dfe31f82a104992dce21584d708592dc6883823a96d711bc26a8470883f005420f4b698b42127a5b3c435041231bc3108b65903a1e225b0c443085503860df8277122501be03780e096bb004c5844b57853e0a4407744978036125a5aac24f06c2092a368c3c903ca1b443de4b53887e108a5a8c7590f192d3e00790bc825f04bc0234b4d86560c041744b398882182431a4b2b8d3a344a594c0cf22e92c960dc81b507e617ec2f883fd0932025459082749647000c0484b21837206d400c8090963f0ccc0fc4b1b8e2e19ca58cc30b0f792c560dc81b301512c4e0dc81b3162312d40544b0f8a7610b2586c6d90d692c2e18586ba960f0fe41f983fd07d6313c2868c46960b1d8c8f64b018b8a0f1c0d14af987361c0a579c59d0e052bc636a874fa26a1d3a576c1b30372029a56fc60715bd2ba625280a895cb06e40d98aca95bf1b6431b4acd8dda1b1a565c27f014d2a3e1b786f495170d541a681f694ff0c2424341538b3e171c0a9427b889a10a213bc27707e209ea538c34b0a9e04ac8ec80b494df0d3c16181f30461299e1a586d2949b07e40fb82eb217e0f2c161835514970c1c0774a498ab21544215427184de09c40774a4380a20a8c05383d303f128fe02e84b508d919e621686c30cf1289634d91ff22b9288e214842d0aa6114a2efc2c70bbe1e942144a1f89b21a4a50ec1f707a20d3401c4a1b8c22078a50cc35103ed285e229842a942b3ebc7d8867f1f59281e33f907c83af075c0fa4a01853203ba4ffc60b226d278e418882693c319cc33d82c722b9275632284a116b22736214842d01ff171c07f492d8cfe194a495c27f049121b623c885ba242103a3e4c5af03311efe3ae80e48f57004c11281e28f4b138c34c479f854a07e23abc5a701e11d4e0f083a503c51cce10b81f68943018c236449d894217b424e472f8742023a396c35d0c4a08ca317c62f04651cae126839f04911ca611081f481ff154c07f437386e6092a36bc1f50dae093238fc48f087e03c236bc24907921b461a785fc8cd31914538465f894a02c405545fd85920e7c07745f9837206dc0098215008d17d60dc81b30bcd17be00e81b5036e032c89545e78536029a2efc4d90cde0b1c34c459989c61a4a27cc5cd01e113162c0846e895311dc22d448980a202e400787a901220eac0ca4413818e0b14209448380ba11ee320846e88eb176c2ee85df0776487a21cc3b50676456221bd1990e0910762ce806d0c9a05ec37f8704882f02b405585d107a6491a201c1bb0f4901be015806e88030b4c06343ff860e0ba21fdc56302690fd6334869687db457434b837b8c761062177c5a10b4e140a10fc21f04870cb40fb4039807231420e3c0392391057e01c8b7082ab00e48ce41258072477a091c0392379040e01c837a81ff00e43a940f580721b42078c0390bf903be2018039925603bc01c864101fd03be01c864101e2454a041c13f14c901fe5d0840c8083188486f8652807708540fb4039808200ec8648038807717e42f7849f0036126201cc04101e21cb439585f50bde00e400d801713a900e607883ff07ea00e489b82788073010401c8b1101e2020c01d825b226e3354010801d0f3d00ee078913716221cbc5a0807f0076216c5908ca304823222041c04100722c4403f885b0e5e24ac622808301de2c8462c408387da0ffc1fd83f5189e1cbc39585f50bde3354010801d189230d4297850d0b3100e6588885b01e21cbc395847d04860bbc5718b050042020c5858c53090600e407a864d0c962c5207acae9082e2bb2077c2411681010602087bf13c6010407a8051162201fc020843701e9010601d80ef008232340688b8481df033c020c155038d00ee588885b0e5e1cb4395871f0bea0ffc1fd83f500760104521847508f62bc40818bdf17ce25ec495864b16ae09e413a8019024a2b940d5815f01ea) (ReplayFast.packedGroup 6 0x27a42a7834b03ba06cc0da8173145a164c0d48b6d02de020c4f481b3036a05cc516859313b616dc2b7856d1572153c0d988dd036a28b41ee86410df2181435686ab154a299c55b80d9232d0f7629d8d50833b17ec1fe866b0d2d020e0ee81b302e605bc0da847f010606742db85bb15721af43bd41dd836605cc46e81b50bf60ff439387210e462af43bd83dd1581020e0d98173036a28b40b789db0a92150c2a68ab715722acc35e877b03ba298c24086a90d821a8c5528aad01060e5406c8343078220a2240c1b30372269c0da8a2d0bf617c4032806915022ad20eec5fb07fa077223fc1b30372269c2fd83fd09a6134455e8ab303bb18a48ae419d82de06cc0da8173145a164c0d487af0bc2218c3b4816f036606d40b98a2d0b26276c0d981b9134e06d45168af915821a8c3528ab7154a0d0c539417382de276c0dc81b3035206d40db813f0b7a264c0b9877b0e42077453084d309021bec320819d13d21a8c3528a5d14a204242c6854901ba204463587f90ae214420cec5f102e61bec32085ff037206d40b7813f1326077453084d303661dec39085bd13b617ec1a5854f0bb611fc30a8a590bb206d40b7813f03ba0674530447f8352355436a856908fd176e36681b9036a264c53084d3035217ec2f886130c621b5442887af0bb3163c2c68a5b21962972240c1730ded0bee31d86fa83bb06d40b7813f117a067e2fd83fd07d9066e1a5854f0da905ce0da816f027e22f42fd83fd02e60fb453041738e2e05bc09f81b5033627a40ce859114ca1b7c0b9419d82de276c2a7834b037206d409f899309a61c9c2de8abe83370fac0da813f13b60fe41f983fd0d7e29540898c9d194219fc36c8c9882e706d445e85910b1a29943b88a5c82df07744a785fb07fa05bc1f68b90811b1714046417190921b520b7c1b703ba283417d8b930a9e0d2c24081b514be06e44e481b3157606a41f983fd057e134c41d884b033605cc1c9839702de05c45bd8b3123b61ab40168b0303a244dc13a419b929e06dc50681b9139206cc55d81b5078e066c1e183bf0ef629c45af8b890f8200a40168a6f160505ce0ce84d3057e1f541f1817300ee01d20cec2bf033e06741f180770ece2eaa17dc48103ba06dc50681b5037227240d98abb0bb20bec1a3833f06862c0c5c48b7b151e1afc5c8877b09a617140db8a0d036a297c0d98abb03521aa43528b8f1096165c2a484c8890307744a781b3157606d42fd83fd0e4e1c843918b910ef6212c1eec6df0832457217dc1dd0bb6176417d81b7141a06d452f81b9139206cc55d81a907c645643b3919909022c0c016878507ba2e3a240c1dd0bb6176417d81b913922a3c24084d31721176e0d98abb036a0f1c1df877b0d7e2e222ecc1b503ba297c0d98abb07260e6c5bd86a5109512060db8a0d036a297c0d98abb03520f8c8ac876723320f745c785970a92036c3ea819d02510f763518af310950bee0dc89c905760afc5818a8f172107760dc81b30352277c17d813d071a26b40ee85dd0bb615242a6854f15a62b1456c83dd0902176458e82bb057e2a1c5208ad68bb306cc1a186a9155112060d988650d46294a1eec1b3036a0ed41dd8ab10d7e1dea0eec1b305f604f40dc89ad071a277c0d481b507ba2a1c01682bb068e12043bd85d915ae1c9c269862f076a2ac435f8ad90c2e077457880b683bb0d1c15d802d036606d41f983fd00ca019c0b6820f025a09f43b281c323e20772317c347057600b41f18a7900ee266a2ecc1b9036617ec1fe86970cd616fe3b180ac8903277c1a381b9036604f44d682bb005a0e340d485fb07fa1c841dd8a79163a0f8c0b6887100ee02dc2ec84d30e2a2b5c32b869687bb06cc17d813d037226b44ef81a9036a1c4424083dd067e0d2c1a18ab115b22aa45478ad709a61afc3bd86c115aa16fc389886f0f5e1a945d0448185f604f40d988e5036a18bc1db83b507762a74558877b14ee2b6c0d986bf09022b6253bc1f307f20ff436f87c1175129a632186f88ec717ec1fe866d0d2d18be17d813d037206cc4d685fb07fa18bc15882bf153a2b5c1fa86970cda1bea317c2fb027a06cc3178aa913be06e44d681a90e220e348f68763163a219453486af14e62b4a317c1a905f604f4388838d23da1d8c4ef80d90c5e04b2539c0db005604b2534c2fb071a04f40d98ba114a71c0c56d4a418bf60ff4316915c933705b405b471183661c9c3928ad7151e2b62317c2fb036604f44ef81b9005626b21c5c6410c090bee4ef83f9037206cc0d481b507fa06dc51a899b07721c4453d838b0d4a1a8c529810914e60e241a180dd0a922fc453c8a41151e29dc15f91ed0ec644e409682fb005200bc0e1862f14d129e601682bb160a04b21c5c1b50e2229ec0d98a35077223244ef85fb07fa29e41a5854f0716457453b8ba30dbe2eb41c48a530d5a18125d6c1b50372266c15f854f06961c940d48b1d10a6299a5d4c85704552e8e0da81b913360ff42fd871114f6277c53c834b0a9e0e2c8ae8a77057e1c940d98a35077206a437d877b0c8618ec2e28a4706ca451a523cd291a4219fc692438b836a29e439283f3036628d41dc81b9133623240d485fb07fa184c1bd86070daa1a5c4298a77057e2c741c58389148e294c3e086fb0c8646e431947c18dbe1062388c1b3036a28d41dc89df071e)) (q (ReplayFast.packedGroup 6 0x6dc58a8049096e194c2288ccd0cfe330a0d4c1b90366015c588412780ee16f41dc8455036606d40b280751992015465581a30efa202c093873102e7017457241278b2215d207dc075036606d40b28055195601dc66483f307fa06dc0b98279148a27e459f8b2f0b2616f41dc838d01f6120c65c40fb97e606a40d1877d0f02166c888875102f20ac426380fb0fa608e409387a1016a209415f86528563116c8c187eb05622094329802b09a602d20b9c1b9036a0fcc1fe809504ea020e0288b2080ab01540d981b502ca01d40b981b91992093c04a8c3904c20d1c6524055836606d40b280751992020c65c805514d21bf432a882b0fe6116c25281b90366016c05443478c86215a135c34714f1083e30386d90c61067e30386d90c6505ce04185fb0be212640a1c60d226d020e0d981b502ca01d45ac80630c8a11bc0418cc9199a11cc334824f0c8a270413f84a5037e18143038cc30cfe455c4f18652810712cc5ac407780ea06cc0da816500ee050c04187170dbe0fcc66481b307fa333433f8cc30c0e1f0442b9137194a09d4655825711a9015665c8cc9037206d4239846108ee02541358055196d020e041819f071a01dc0d981b502ca01d466481b90df219043218cb91956083c0b98647077605be0288b15094a05ba1ddc1b307e617ec2f883fd093e09e45464173837206cc1f983fd15b626c4549859302e609e2107c38d037206cc324825b15b626c42c9877483bb0d2c2a7916c833f050c38b808303662aec2c988dd0372269c0a18077036a059403a8cc90bf617c4666867f1986106432086df15820e6c3238ab5093e05ce0328774828701dc0418075036606d40b282fb0df61bdc66686410c86050c561865b033e2a620a1c1b3036a059403a807705f60fcc37d86430c8217fc37b808303720ff41c681730b26050c4d9877500ca019c13c8a948287164c6648ccd0cfe1a0c3408bf3036606a40db83bb0b76196c0cf89e502862a5c3528b811541067e6668659195632e40dc81b303ba26ac58a8051187211840cf41dd87fa0fac1548cc9199a19fc6618cab07e617fc33e81b3014a07742208b390c621cfc0f982170d4a31741748ca504ea32c417a8257151107766558cb9199206e40d985fb0be232dc24c8b2508ee26a461c819f80ce09020b9ccc9199a19fc6618cab19721a0c37e867d17e606cc0d481b713da2b741dd865b0cb22a74567845f02861fac55480a5104a1a945d286311872110459240fb84fe06e40d984a5015901de04181b3036a059403a8cc902e60774387807704fe1d8c5688671199a0f7437e86670df220d441b86410c861fcc39b8cb9195603ec22d407783ba05cc0d980771536067454f407783ba05cc0418075036606d40b281b7041e18ec03b83e313de239c0cf8ae087c706cc2fd83fd22ba19ac470837a841f07740b9808300ea06cc0da816503720fcc2fd83fd0d2e2af41ee86fd0df2190c1078caa87bb332466681b3037217ec1fe8697135e1c3c0da8661105e2094327865108e601a41278095187107760b98075036606d40b281b907e617ec1fe82fb0df61bdc34b86410c861bf455e8ad11956077454f820f814e08dc02882791521077665c8cc9037206d405281dd08e611dc2308625196d077622d8b750fd505ce0418075036606d40b285fb0be20ff425281dd041e0bec37d86970c8205cc56b420f894a06e40d985bf094a06e40d98ae10dbe02b40d98ae1037226bc4738ad7036e27bc3878cc9036a09fc1078ccd033f067c3b88aab0212036462e420f894a06e40da8663105e2094327865108e601a422b824f08d2025472441dd894a01d40d981b502ca17ec2f883fd0dfa01dc34b8ad70df219040b9ccb908ae2b2424f80511629020e0d981b50bf60ff4458808307da28da041c1b3036a059403a8cc90bf617c40418a3b0c8e19245178a270df219043218cb9093e32ac03e8173094a2c520b9c1b9036605be5659182810706cc0da816500ea33240418ccd0cfe330c0dc898b09a60afc0db89d7146a28b44588bf303521f0451e83bb0b76050c51486a50d5e28e4518854f107d050e1c4834305b61f2a041c1b5036601d40b28077147618ec0da81b3036e275c458819f0ee228a4518810901ba317203bc6fd14ad01d603a82fb0e2e01d60ee81b502de020c0a181b9036605044c58173146e134c15f8727036e275c0d48075147616441c7870310c61ebc2a485430a9e28c45198a390d521af4514877b068611d203ac1dd036a05bc0418143037206cc0a0898b02e628dc26982bf0e4e06dc4eb88b1035201d435286af0d5a28e45188605226e0d2c2a7858d0dbe204c3d7877b226a0eec36a83e30c260d9452340758be20fcc0ee81b502de020c0a181b9036605044c58173146e0afc39381b713ae06a42fd83fd14520e241a183dd0ef61bec1dd86410c860f8c03b807500ca127c13c8a2f00d6083a1eec1b5036628a40dc898b09a606dc4eb88b103521b7c30287710d4228c40848a390b1a037463a8b810cfe31e20eec16f0106050c0da81b3028206dc4eb88b10b6e16ec2b7856d14661dec36183dd1456190430286f90d561ab45188a2902120ba406e82d718c9067e356911482e7020c0d9816f028605040da88b1033d020e0dc81b30bf60ff40b989a711ba020c26983ed1579020e0b789db0106) (q (ReplayFast.packedGroup 6 0x3d340118df093570bd477249a786d2268612b8b70933f095c5e94979800e25e24cec6072131266e0678f1293330bd487849979d2e032c7914995869a1b224c9c2cf116100ee199803a93231a747d6498f86d208ea4c6c32d03f126163038f5292f3118446e494f98f23b6446ec5ff117b0a6c2a148b183ea07e41a7823290e313ac06a4869886a08248e34851808e10bc0fd91c68e771cec329484b96a2038a424c0b90006128c0b2c165009520fe05c8003000e47443d441318262011a41dca830fb920ce067800706660cc40d39185015d1f0633f87c0905f19fc12b8b668f5f001c3d748298ca618640e5480d8cfe095c32948098c0e1fe62ff871713c11f561bf824a8fa71da43e8c36f07fd1f062ff846f08e6103c3ed87dd1062207c3e047cb8b1a0dfc88b8b4d16ad1f0633091cd0c9d1ebe05c90e901521e161eb81a68ef715c463b847723f61f723bcd117066617fc1bf829905d2092c5a680388eef0ccc5f2456183f64682098c131026a158402547758aa214ba3b4c08f012616bc0ca449380ae124c07884ab08d91d9e25884928ecb000c226804c8ec70e9413a4761836a06e4047474386661d0612b8be48e7f073c32a873b903e1e2a398c3d1007113f62b284fd185a117a38fc5ff0d861bec37983a322610f661ec86c68e23092c38886d10932025a388c24b0da2025c270808e8e0f0f240774493891a124a380c3c90d051b5e1c291310d051b461d081948d4314cc524850089f311c45b584f88d070f2c0fc467181de0cb433846818e2e1bca338c21d03ed19a65bb8aa3022a280a333cb79154a0454502411d823a2a9c0898a08823b047408c89e68cc714cc224842a8c53034c31446338e2e1b1a317c57108b918a619982ea8c4b12cc2fac471139a11b22f7c4470851179e06982ea8bc3167c2d3846e8bbb005c08545db86fe475a2ecc59f01e116fe226842a86fb0df4434458d84da049a249c49301e115ce07f84708adf0414896810c8a930e3c66c42fb8c1e0bea041c549010501de0d8807683bb06bc0ee426b836209aa0abc1ab02ad0556029815481d70ed4075456d8c1e1b4221cc389087115a621e871e8a871b5c0fc45138a9a1dda266c39b0999131e0d7883281f7135407d40e183760382209cb83082510761cc841c896f0a3c66344a3801e4512241c60d23691206391874288ff167457c447b8c1e2c2a117c60d02ed08b611783f7045911d631d8b1a88d30d4409a43f585820fd2230c05b0be9114612d8238882b016c2f344018b3a1c02096c64502590fee1e98b8487db016c5bf43e380ba2c4a1eec4e708010eee02f89c2871b034c280437386be0fea044c5ab01110d8e0dd870685f70c2c89782eb06c2000c5dd42b1886a10320d4c1f703f2084c1088a00833b003402480c902cb0d6c09a412d80c611ba093c64306e503ee26b91ba81f30fa41fb833681d70e2419d87d08107036c09685130ff21d8203bc2bf09a625e203ac73b066d015629d8504805706d409381b90056093c0d9816500ea332402a8cab04ae03ec652402b824e01541f983fd056209d40158473010500ae01581b5037201dc4e389cb05f6265203bc2b100aa0fcc1fe827500ee01f6320885680ef01dc158812700fa01540d981b502ca01d46558cb908ba1fd439b8ae5047101de158812700aa0fcc1fe827500ca00ac0d981b502ca01d4655807701d606e40da8993199208ec3d0882501f20e6c32a40f9837206d44c98593036e26142de817b0ede20242b9869d196217bc62e80d906162712075c0770b7a049c032802b00ea06d40dc81b7077203ac0d4898081d701dc2de82b1024e01f402a83f307fa09d4032802b00ea06cc0da816503720d8c65c864101d61bec2388cb7033a0eec2c9838d01f205ea1ddc3b90b7a06ec0dc81b5133a0eec2ba880d0e82068408a811313321b0c4c843bb999206e40da85910b1a268432a899710561a8c3e087e1133e485c661436380aa0fcc1fe82b104ea00ac03a81b3036a059465583f9037217ec2f883eb08aa126417d8363077616342b389970a3a32fa1b1c1b9036a0d8c1c48cb10616263a1ddc077077216f403a83bb0ae620343a081a2877701dc1dc807507761df43e3869d06d50eee03a81a300ed0bee03b83b90b7a049c032807503510ac60938065005601d40da8077037226e44df898d077216f40d4c593071a05ec3b781738b36068a0b7c71705f5049e0158075036606d40b28055195633240dc83f30bf617c41fe8c3904f2096c093849f08c226ea093c1b3036a059403a802b00aa0ff41f98279199232ac61c825b037226e44df898d071a164c03b85bd036e260c22a86410aea20343bc817901b2036c4db920b137900ae03a81b3036a0594015812719720174239847a824f11cc66481b9036a115423b8461196e006c0288090805706cc0da816500ea332402a8cab037200ac127825704b6329461c80fb80320144047402b80ea06cc0da816500aa32ac0dc85fb0be203ec0158cb902de127a015c05507fa0fcc015827901f601f4589402b81f606cc0da816500ea332402a8cab0bf617c40d484a302e6049c158823b0f4220940db802b13ed0ac60db89f7002a1054604802f165905ce65581b713f605cc11c87a1104a0ac400a8415181200bc59b42b1836e27ec015c2b100563022158c05d0372) (ReplayFast.packedGroup 6 0x1c7c21649e78d3a15243cd89e108ee17fc76d825710521e843f58027047611742548ecd06c215942528be50df61b0c2164829a1a6102c41290ef105127863cd84770a9217fc00389e10c5e1fac87790d3104a102c4f387d5049e20a24f3c79b08ee278431787eb21a6102c2178429094a2094877854913ce1fb44188023004e04ec11a869d0bfe277c5d28979205a37548ab827f0499278611a89e10196033c50149e1846a1a744f080c9004e278a4f0c2350d3a009c4f04b5f976a21223cdc69d0bfe001c3cd80cb16be2ecc7f64bc9804e3f3a5afc79b0196152434e8b5f1512275c5e1c69d209a008c6f9825717ca2ee4840867f178607ec0fa827f04721e84412865308e6121441f8e7a9787420433f82570bfe072c3c4878b103a42d440f91a10476194421783610dfa10ac36186f496bf1e6c065869d17622d464bc89d7804e40923cdc5ff000e1e6c5d98ec08927009c75c447188e215fc2bc84928f372a243cd80271da11e6e3cd869d13ae2a2476f825709d604ec548c77701a92a262ff80071765275e59b8a89019e31744eb4a8998ca275e2ff80070ae51e6e01384eb0f3603540038bb118d61de4768479b8d3a04ec5d88b368a931a74548847713ae032c0648a8917862d442b8862f16be1fac3fa80270046095c87790d3104a1cdc3e681cb039e103c32a8239055e0d04285820d8a921e6c1064bc3846a009c4ed49d793ae2f0c34e8b570c0e3b8c12b80270eee3b525e2c0cf1d552f0e3038027138d2a4654880cb0d3a2f062ff80070c0e41f469c8572952317fc0038607152231c42b94a698faa0dfc5344bbd87060eec534ca691777093c85b4993a44e07d220bcb17097a0a943cf8beb1772264c20b4bb9962e12f4152879f17d6105c0218428976f181c771476787da0a8425e815914e911c6238876708dd2ed629a844b08552ece1f18572976312d44eac3e313a92ebe0038b17054a1e7c25e83fb015d2eb62ff800719a615ca5d5c5d7034d2e9600384bd07da2c5c15080af17470f345c24ba184ae263a387c61d0cc21b3438786c48893112451fc535085515ce51f84b5085215cc2164b939e9a034c7ad4b919e9a032c74f4b8f8bd617cc24c848894f72e3c0698a7a971f41cc0668ee897132e2406980cb1dfd2e2683d80cd1dd52e062b890dc96d73ca40698f2294bb29740698b6a96ff032c7534b7796ee3a725bdc47d218e2de6911845c96ef0324788424d8172001c87480a7049a17545bac3cd034d266e4cd8f4c947b28f406880d31e212db63038ea496d729740668e9c96bf181c8284b578c0e3bba5aaca5901a22d463038fac93b7181c4ed4b37966e032c0678eb2966f3ea40648eea965b2cb45904b318c0e40ea597d071019e3eca596c0d101a63ea2590d07b019e3ef234dcf2901a23c2a348c4750ff21a4434d4b1b81a23d6a589cf45019a3a6a588cf5b019a3a7a585cf39019a3a62582cf6b019a3a924cec60d13392c0e84f80d11f852be657c80cd01923e4257cced301a23ab2579c9791da12bc634e908c95cb009c8184ae18c1e3c9a56ec69d0c1e2b22538ca710c1e3c2a538c0d114e12b6e34e8a3a95b3426c0688fbe95af183c3038f8294c740040688f7e94c3298406880cd0c1e3aaa530ca630192298256acf6b01a23c62556cf6301a23c52095c19b231a04aa54aca9501a22a6a51dcaad019a28ea569cea1019a3d8a568cad1019a03247de4ad19dfe03447594acf9522033454d472f8e5e1da2564ce97019a3ca2562cea7019a3db2561cf03019a4272560c0d101923b0a55fcabf01a2033475b4abf9e0e03247e34abd8c1e3f9a55dc60f1e592ae67b680d11e352ade83580d11f452a063078a80956b181c7b84ab38c0e411a558c60720dd2ab674a813b01a228ea403c8070a212aae30390a29553181c8504aa78c0e3f92552c13b05aa0352551cec1019a4002550c9791e6d280e0138a02953f17fc003878f0f72073c5aa82de953b181c75a4a9b8c0e426a54ccf9d152f25e47c74a958c0e3efa549c60720c52a463038f00951f183c3068f7c9513181c7f84a8784b601ca540c607201d29ee0658ef694f3096c11d4a779fc625e47ea4a738c1e402a538c60f1e5129be307860d1ff1299630786072011298e3078f8094c3183c7614a5f8c1e395a52ecf5101963a8a52dd19500e52966303908294af48848134a558c0e4222529c60d212929463d382db85b608ea520c6071e3128f678b80cf1ea128ee75180c91e2d28e63039068946f181c7b54a359c72034c7194a3392f2410a518c1fb138128b62ea81a69457181c7e54a0994123b82514c6071f8928363038f04941325e47694a05819a03247cf89791f21280e75789791d592806242826100e527de34e89f693f718343078f2493ef183c3068fea93df25e47e749ed92f240aa4f4c203172d279e130882893cb05b4242807293c73e2c4bc8f9893b7276c82849e19db625e476649df9cbe25e473549db92f240a24ebc6071d8906460c883a10756092a4e6c9791d71272e4bc8fd89393183c72c49c792f23b524e2d01f04c239724e1c6071f41270619981f6937f093c04747b585ea073c3da82de937b0bd44db81cf041237bc12b8e18937319fc8d086530412095c6f4480da10e4214406904e936f0bd40e649b38db61b124d8c6fd0e7d26be2c38470935b)))) (q (q (ReplayFast.packedGroup 6 0x39c3bc4bf181ce2a2454a4a2195122b422b9c0071a6a15cc5964779819203445448efe8d57174405444ef9f32032476d419d884e1eba05ec4a50179053e0c280f0828f067402540e78c1e28840a3814f0ef21aac27780e701962f6c2b890d708e611e401180271bbe399c5f3c003000e20fc3d484890172178c04880a70756069c5efc3e904e92f6e0138f949443051c0738a2119d2008c5348dce944313bc07386ab028e053c396857121ae11e40a7814709de1aac073872d0ae2435c2398779004628845a1cc5514d23602510c4051792288400180070c0e0ccc3bb81f9049e024c52ac0a3017b02f45114a21804637b2396ccc9004629a46de44ef81ce032c0a3850d17ba039c06581470c0e143463a8507066607dc0fc82c314d208cc3968301169a1b1c37186b681cf1aac3bc81470d3a053c7d7857101ce008c86b8df908e611e45e88bc91d01039e34e814717a213bc0a7869d028e1aac7d785710ef2414c52a8ff308aa10140738277093a3a0423c825508ba2f9459e87eb0d8243bc8698b4314422e5a073c147029e1a747f987790d563ebc27580d501ce11cc5e48bd5804637e25e4c007017220fc5218b4b814e28b487440e78ae2000c003845d00461fac6fc90ef21a602e4205842f0946012c07381fb24a6023a355c1470d3a033c5e881470d3a033c0a7877920a62d2c28680231bf234f47f98455080a2f5413b849d1d0211e412a840f16762f943ee86ab0f2a11742ff856509e62f2459e4bd5976a03240018007017221242178447081a1f743ca8159094a12ec22d80f108e633920acc0b9176a17fc003842d21d202a429e883f02b228ae5ce80f08ef3051c0a78bdf17b61de42b890d708f2009c00389791a161f2c7334779828e2f545ed80cb17be17fc00180071f0a332451580230c0e1f541bf91170ef236f412782c1169a3e545da822b026a080c0268be1885e09925eac1470d3a033c5ea4bdf828e001c2868bdb019631d43bc8bdd804e3b5a5edc69d17ab25e45e8c02720552d2e06480cf1de11fde41f80b90fed28c60b580e493c314f425c842c8ce3161c237428f851e19c23e9cff301963b1a0a7ca89028e053c0118d591c1629a43a1c027207904be001821d025d053e34e907e828f183c3a18477028e31dc3ee87950c5e207c85a814f0fa6033c4f084a9004e008c2528f771b5e10a412b84470472202432e8f9693c31f4c067814f0e8611dc0a38c770fba1e5431789e1004e3e224f3cb4b011d1f4e0a781470e8631dc3ee881f0f2a42d423b869d0fa612a40138023094a3f3c6ea842904ae111c11c88090cba40b23e9c14f13c21a740139014829f1d0c23b814718ee1f743ca862f0fc61e4485a87db103a053c06787d30952008c5e184a51b5a10a45d7827b085e3e1c7c18a3123411f4e0a780cf0e8611dc0a38c770fba1e5431787df1006207c4f08a890a1a035c2ff8003000e1f4c22c8baf0aca3e943038fa1004619fc6d886530c9e093c13086fd1c8a1be405c836f0ed1053e3a18477028e31dc3ee87950fbe200c3f18791103e42d43ed881d0a1a1a742ff89e70c2611642b2814f095212942168429085e105c5e18ff50cfe468432781fb0dfa07dc5e4c6c30de5053e3a181470a1a11dc63b87dd0f2a1f7c401869d13c211642b289e70c2613ac06b80d5103e17fc00180071fba008c20b8de320aa19fc329864f049e098437e8e6b0df202e40a7808e9787095c5e649e78e8611dc0a38c770fba1e5440f90b50d3a079c30389db1fe2095c20b82390cba422a3a1c60f15121d0c4f380271fa5279e0a3850d151227844f380cf0e86035c0118bc304ae2f243cd8027000637647318bb501722124217840d04ca1f740fd90b5008e08ec09a836116992f260138f8e9787009c80c47439512279c3a187d199be0ccc01181f903ee1f446e44743951227844f380230e862d4668c8de714d30ccc0fc81f70fa30a8c149821d0fa203ba52dc265085e21224f3c60f0d3a2a244f0860720fa275c544869d17863fb24f0c9e108ee051c63b87dd0f2a1f7c401881f0a1a035c275800713ce035422c8565140717fc53449e7977a159422cc45918ce13d24f0c69d028e143454480d709d6278406a802712f217fc0038cfd152e1f2c3ea87c11cc527860678b50939b09843cd47d39fc2124c7bc4671853219c23e0c24f0f3712140b68a5b081d1ab635686f48a93161c3e045099076103a249c4770ae218bc3f587f121a6200c0abc40923d213d20a3c60f0a921e6c23b89e1028e032c0678eab0c5e1fac86988251976361c0ab8ebb0926033c06586130006001c20b8ec90cfe194c127825b1c3a0ccc05c87d282af032c01389cc828f1a744f0879b0a923af45e4869d13ce3f740648f7b08ee18bc3f8876d0fd6209486987ed106215c434e8cd70c2642ec20585090a1610bc218841708523fd4252867f22ae19843298157046e051a4f3c69d13cd27be37a87090b11279e01389ee93c31e6c23b854913c2279c0658a030c5e1fac01190d31052102c12b8261085e362c5af8e209407279c06780cb13c23abc12b80270eee3ab24f3c79b08ee1a742a489e10006001c4f380c9140618bc3f580270046434c414840b049e095c130842f1bc6277c25180b901ce023a501c4770d3a3e6412b88290fd6009c22e84a91f161c7e2b284a517ca) (ReplayFast.packedGroup 6 0x1294130842d13be14dc3d74323824e2a244bc9024847f08d44ed8127804e1adc093823f0e3e15cc35b812706460bd409d80070bfe2ecc06681c3004620fc29d84fd129e06dc1f981b307f2349436b831b06d2199a4a7c53b13c513f62158a490896157c27f8ded0d9213f41b4831d0fe21edc16f419d833a212241fcd59140a382a38fc6b7024e033463a853b152e2dcc5418bb50913008c6ca4323824e1adc4bc823f8046342c5028dde824f15cc35b80cd027610140018007024e0c8c11f82f5134e2a2480c8477004628346e9878f136e073c0fd824f04c239745c780b90ed2011c1f78134847f039c7658a89091208fc4a7432382760c8c17a89a71512271c5d7871e8f732d948d0471f80460bd45498477141a1e3c3dc8835136e073c0fd826103ee07d418e827f05be0d8438f81c30bfe26f46948e770a762a5c5da883f16e628aa549cd19140a379a541c0f10246146427f4a5988ee28a629d9190938f0c8c17a89a71512070c2028a9308ee2834011878f0f7226dc0e781fb04c207dc0fa831d05be0d8430385ff1bd639cc29d883f16e62e7424c4323819a039c1918a89091203344a78477144228a4773494f8276070c76f80231442363c239848517ce389a244cacf08ee28343d38a58864704ec5d7423f88ee2882093c5730d6e04ec4a78a8912f2271c19182f5004603340938a830fc208fc126c477141908fe0e180cd0bfe000c0038dd9049a2a7423984851cc602e43d48489012208fc54fc5a517ad2a0e2ff80070f1e20d40e7824f049209fc38fc71f22ad049e0018007207e378423b8a0d0f1e073c12782611cd2049c05c876886472cc423b8023141a181c6828d0905ea1e3c54f89b7039e0c8c18f825d04be1f3a4e3c13b1749253e066813b000e181c4e38a8915e62e944a7871f16a9131629d84c494b32e845db471f894a2c3a13ec16d14d90936001800704921cac126827d07ee0b241658130851f0a3c2a146b78ae604ec07380d501ae1adc52c871f101b009c52b471f81ce421409d8a8920f611dc4bc8baf10191ade013857302760354073871f15561adc5418a08979712ec25780f0973329445b84a978a7a12ec2164a83846a1adc09d81c301ce410c541847308f23a445e48a9580463842541c3690276039c0118e11176a2a0c21684290a7a10bc3d7840b1d221f7412a90b5131d2a0e6b28003000e129425d84af225203c412782551d2202e40c5808e8d6f04ec073847700462884541847708aa184c0e184051a3a37a480d8baf20da19fc35b842d085214f42cc87af152d1ade5da867f08ee129425d84af0ebe2a54078827f085e14ac38481f903ea263421586c1066a086407783170d6d2a0e23b8007160619fc4bc8ddb16aa129421684290a7a10bc3d7840b1cca1f741308a8296ab19fc23b85ff0ebe116c13f87eb0492093c4144b0392f22e948224aab81ce2fcc09d81c301ce2a2481c897920c22e8412b80230f42381c4148a9988e612145e48e8c94432e8412b88290f411c7e2b980e715562a2454d84770c0e04ec820897920d20da412b87cd0e3e44a22b9c0270ae51ed62ab88488ae7039c2b98af90f6a3e446538f950a7610ac216842f094a13147c7847723151316262842c8f6b039c06890270c0e0bd48209043151240e423b87b520361de612b8779142b0b745b847b581a21d9c1dd8a21208915ce07387b50ae63f1c0118cc91b7a281629d8bb513c72dcc21689c3824612ec27f851901e115ce3da857301ce11dc50289c316aa278c3038257175e20a450a87f78f421fda4e1c0cd08ee270c12b8a9913321e3c3f08a9d8a7648942054a9988ee2a74414853b0fd62e624e1c9c312f22ebc7d28a298a7610ac216842f094a2a524e1c979138528162b984770f6a039c51480d5140a095c5d788291f921e8433f87f78e762f0a3dac57301ce034406487b51e0e4214504823505ea032406881c301ce000c0038a9908e611e474880230fee384254cc45501ce10140118e11176a279c519c1cf141f1e3c506c7e10fe62e1c20549e78006001c12782551d22212405c87a9088e279a504ca3320d51ed606885730386039c23b87b516aa181c4bc8417101b413c406882d13731e4439b8bc28f6b11dc06480d108aa039c4dc825717ca0c743bc8a0d0c2628223bcc2570bfe0bd44cc87b50e7e1e3c1b086fd0fe61de2504c25708ee070c7828829082e1e843f58f09178608e43c5881f0cb926e606480d10386039c504860712f241a468e841720da19fc5078429085e102c3ed87dd103a207c4dc8653088e09840ac8e70941f034407390690386105c836867f080a12942578693152a10bc2158a0f152f39c413b849d04c22d0254ac40b0fb6207441891a11796455a507c0c901a2109c29a8849026637a421a8121141d2886127867f0e76073a3bccbf708b915ce07385ff000e15cc5108fc11f8e33243bc4a218ae628845448fa8944315cc0e180e71442035c06a8a89152a2a5c54c853b175e095c4cc842b1f861e3c217867f0fc2102c5b38473090a36dc5e48e488ef317d429d84c596e612c426245738c0e1de406880e70bfe2fc42b98b0317e72a2484e4b03819203440e185ff000e25e45f9825713321e243c5881d103e2a2420b8b030cfe2d9c3298e0708e612145da8e8d109220fc217856103e92fce5d990608ef3)) (q (ReplayFast.packedGroup 6 0x4ec06b80e70bfe001c33f87c11e86095c3bb8b670f363cdc6d18e3704062e3c52d47c199261f2c3ea87c11c6d0db6544879901a604ec0738a37098a039c093828f049a1e3c069836d0ae62ebc5d28f391e8a080c542436d8c2613140738127051e0934415847701a6101433f8653049e098412b8e3906da3d123ccc12701ce3d5409d80d701aa2a24275812701ce296414744c5824e039c262860f132d131626280e71575131609380e7098a183c31047799eae033c78e471d9e2a033c7a746219e16033c79145f59ea6034c7b5458d894a17d2262c0e7098a1dec5448ae0898b049c07384c48ae73d5c0698f6e898b183c5b5428f9e9e034c7b1412781ce049c56d869d024e039c262828f157113163038ad4851f049c0738a89155a11dc14782f50ae6131406887791e8915ce09380e715122ab423b828f05ea17fc2b983bb0706093c0e7873f0f161bf440f86f50ca61c5c33f818e8ae7049c0738a89155a11dc262ca291e2d0a3e34e812701ce29c20c7cf1d01a23dba093c28f031e049c07380070d3a2b143108477049a28843c78799162613144bc8b0a898b17fc10181cd03960b64127892b03e10a3e0c780e715b9063e09d82d501ae03541478573024e0bd41b48b7104aa093c07389a7156a070c11a8455080a38f429d842b085a10bc252871d0406082479e818f1b510a3e262857301ce3d2455a813b05aa035c06a80e7193a049c2ff80070a7610ac2169191085e129423c8e3d0b1a1c7410182091e7a0a3c6d4471d85ea26dc03f878f0a0e1fcc8a684fe8ae7039c55d84c5824e11dc8c880d702760b540acc53b01a9049e34e8159024e039c5624159824e056406b80e702760b5406a8c9d098905660738f66824f2a24073857302b2049c0738f2705ea269c7a1470f9b4a03346c146218c0e2c12093ca89024e039c2b9c69d15a5049e544812701ce2a820acc1c301ce2b82093c13b05aa035c06a80e70c1e04ec3038a891eca3c9c1018ba50a7626dc7b4842b0f1219fc217881d0c41039e073812702b22af401381590c1e049c4e541598ae6039c0138a5902b115ce07380270ae5112e2528bcb2252062c4df40e7804e1c3c307844b01ce28a4239847901ce034409380cd046a27245f380231b9d1c3e2258a5901cd112e073860f0bfe001c5d9812719be14ec54b842b16e62a0c22580231b91064e41188370e1d05663078159024e2a247e941598c1e049c4bc8bad1fc1039e09380e70ae61c740ac819290a3421c0658f0882b3183c09380e708aa08d42028a7314ca11dc3098417201a19fc0118dcb129e214406b89c702b23fbc06787671792178c2f2849882b3338c16a815901a9271e539823514be09dc4dec49d0fd1214609380e710a244624a7c0030d2a16641698219009505665da8477046a21242178447081605643ee84a50f2a12a242ac4a517d12146073812714e6008c6e58a650c26105c806867f08ee298456087f704b6395c41fca970ecd1fde4c787cf90aa194a3b3c0b90f5e290c252832304fe1d7a38ec12701ce183c54490008e231d9c5d246b78c1617fc66582a523e9199e23c8e908ae7049c073860f14ed064e3078fd4824f009c2b980e7024e115406984050326410c50480230cce08fc7484667819e032c0698e11171e1c7c4f38be48327039c09380d30ae6199c35b8455019e032c16a81c3080a17fc23b824d0f1e1e9c41580230e220194130849d04ee194c38e8a57203605b411d8a4506c22a7c0c9471d975e2f0c836867f14711c462ff87111bb6406c732860704ae08e411d90410ca6195413f83610cfe1bf419190450e3a1bd2388c1c3080a2ebc5e1906d1bd239c4303818f20d2093c49646d7849a267a35bc57301ce049c013823508aa033c0698405141211dc1268607160620ac4bc90410cfe194c127826106da3992333c0e7024e15cc06780d31f8e199c7cf824d004e1e3c3d38bc31f21199e073812701a6033c65e800711ba009c7c84573804e15ca1b6c0cf019617fc001800704960924388836d0bd617b43b480b90146114c214457381ce049c0698bf3019e032c2b98a8920c22a6c81c825717ca2ebc011909f1c0e19fc38f8667090a3a322b9c0d3000e2a246a888dd20710bde12b8238851b12a486a90ba847f095436b414f817221240488447029d049e2b986b7024e08fc1468023004e2a2483f9053019a04ec17b471f800602e4521832303e6012c023844b08d10c8e05c800716950bde5448405205637e417b8be506463a0436bc479141a2f4a191c1c3080a000c5e480b9171e11cc424846910a10bde0e1824f04aa3a040c7c003000e063a146c02706462a2411f81270d6e03342b9813b080a1b5c23b8a0d00461e3c3d3882b0e3e095c5e182510396073c11d82390ca644346798ecd040e0bdc1db867f05191c7e0e18003000e40546f18baf20aa19fc329824f04c2277c0c7cbc901722e3c3b4808f1092063c22384988daf0c8c544823f024e15cc09d81c3204a41345d78257004642046f9867f09fa199e41487f689fb11cc2428bc91cf50c8e09386b7019a276c5ab832304ae11dc50680230f1e1e9c41581cb039e08ec11c8bc3221a0d0417b83b7055e33cc3e74323824e2f0211fc027024e27b42b9813b024e08d435b823f174a001c1918477141a008c41589791baa40b433f8b550ca6) (q (ReplayFast.packedGroup 6 0x34405e892a8f3f032c770467983ea0a743a942a5897a0a9433c879e8ea7078c0f0875303ee07d454582c104f20f4459282708d9b3e7c067904e8ca340e4254c4a908ee2152251c7b5094511c632084708c4b18f43124623a22a44dc7d2461f8c864062204c4772321039e23b80e6831f009c51e4149804e3d1201dc03b024f02f4005838a8077049c0a48b89031e446401d87c110a100ee23b80bd0006143c52e80231dda364401d880c84df109c424418f824e05245c480cd01a63af406980cd017a002c302818f0c763bca0c7c67f04dd052609380bd080a05240c7840908ee02f400580030c3e194431180c9222a3f22311d1370ca24454836831906c60da40f1824f047607ec89487a30f42129440e88250852195421786fd0c461b3435a4651a22a3c2230fc4090ca2187a369cee101923e7a30fc0bd08ee0b5430f80c918da28ec05e80030046009c6c8815f15f1187e001861e8ca302f423b82d5000604ec30fc0d50a1f19fc18c836303c6093c0fd8653104e20ac40e87f3170e4682204c26f0cfe002c05e8605019a11dc29d842b085a2dcc21784a50a1e13fc28391210811143e29d911518f2048e2c6812284df14ec23b842b085e25e20c7c477017a002c5648ac1031e3e0488a9137201a3f8c33f87f704b6395c01180272322372c7ea853d0ecd063e00580cd18be208a0a4c2d500062b445518ad30276052406a868506320d8c84f81e3049e44dc33f81fb20c2263c3d187a1103a209430f86510d9a1bf435a41498c26002c00180cd18d614ec302842b16e61634229802702be3b42093c149031e049c13744c988ee02f4001830b163207940fd824f0ca6209c415881d0fc2187c85d86cd0a0e1ae218fc2590991049e093831f0a1e1b4c3e0c00b017a4452369c5730046009c709803b2089143e7a890870046009c6fa8bb9204d0c7e23b867f12f210bc21484a508b61fac86988252176194c327850f07321c0c40b885e824f034c068812684df05245b5818f08ee184c202826f1fde464401180271b963f5420b894f201a19fc067853d06661d9c573898484df11dc06880d301ce3dea0c7c149031e09bc83d8f6300062c6401180271c0e085481c426f965a034c7a780d30276035c0ac826f162e4202137c0d301ae04ec0ac842b085e34c400580bd0c0a184c00184050cfe25e42428e7b004e09bc812418f9fda034c800414982921f0423b84c514520b5423b80e7017a002c88a8477063e063c7a2867f12f210bc21a84291b4a12943af827f0506491479c431f817a000c4df8023004e0c7c8228d691c26057e188815e863f11dc05e80030cfe25e421784330852129422d828d0ebe1fb43f587f10a1e207441287b70c9e194c1cc824f046e1c0c0f281e110be0bc40fd913505be187c18f86d2937f11dc836867f12f210bc21a84291bd212943af802704fe491480d4979817a000c4bc40e781ae04ec07347c18f8202f44df8d51155a000c01390390622057c4e1c0231c0d057e92d92450582057a4dfc00b0c0a034429d8cb90f311f0605e813b098a0b5406b800302b210ac2178aa50f8205b4242840b0fb61f7440e8747103e01cc020825b0cfe1a1483349bd827603523e0c4c501ae0b5409d8159085a2dcc00580bd0c0a1f04625858d13851f062028007164a035c16a813b02b2002c05e87c084df0c442c68a1724b609bc0af497988161f6c3ee881d103e01020a4c2d501ae184c05e800b0006001c202897914c61a6c23b9115226e28a406a8fe3201a19fc01191911b96009c29a8fd5129e261405c8849085e109c20590e901521f7413f8149216a26fc11c49859fc609dc4de8e5692f30b5405e813b125724ac093c477024d24ae005900119be208e29d87c18c0a1e665b98777952e2a0c2c6c5150db613fc37286b2898b02f489b412781ae039e51480d4817b039c09380bd098a15265bb80cb019e3a52262c0e7017a15240658b6d0a92032c05e80e7098a2a2475044c58a92032c05e80e71d4e1524065812701ce02f452e84c50bfe001c23b862f0fd620a412782570faa3a6a2a4c12701ce3d5409380e7130a049c073854915123d3a2a4c12701ce04ec05e8a5d098a001c2b8847708ba1fac86988290816095c2178f3f085212945aa8ba51ead02f607380bd0a92033c78d8549019e039c05e8a41017a039c093858d15121c722c6c549019e049c07380bd147a1434262800708ee31dc3ee87e30fbe42d43ca881f0f22200c22c856514063c3c12b8bc30396080c78645498a92049c0738f548a93049c0738985017a049c07387771e9e28f428685ff000e3c4464586251eae16342a44777824e039c05e8a3d08ee31dc3ef88030a1a1f743ca84590aca1f8c3c8881f08ee131409380e71e222ef479f82570dae072c1018f3286db0a0c5ec40bd81ce0db455a8a890eee14341b680d70f32184c09d84c501ce000c00384051ece15c486b87c108e611e40148209086a0ac471e82650fba093c3ca8093017a117a3e0c1c301ce36a486b847308f22f9c71e47998eee14341b687991512039c0038c9d1ece15c486b84790f9638f23bbc36d0f32034c0738f6c86db1ddc1b6877b1512039c3038f648eef2a241b6877b0a1a04ec07387c10eee3da23e0c0e7098a1c445d784bd1e863cdc214825704062f823bbc405098a0db43bd850d0f32) (ReplayFast.packedGroup 6 0x1a740118df282bf17e40af44319da2032c146c69d2049010605e800b0006001c202850d00820a342498431098a1d4c10a8433019e44544134433817a002c88a869d004637ea218c0bd00160c7c06791151f2d0c7e05e800b05f7445434e902c851b010405e800b0006001c2028605041644dc3a9821500464454706420b8c7640fa020c20b08ee143463b87dd0f2a1f7c40184590ad6159c40f90b50fb62074249865701ae13ac05e8003000e101434e804106e213143a981fb042a0bec067828d004636ea17dc47705f6008c6fb42fb8cfe008c8d086530c9e305460c8de3086210cc18f428d8cfe1322020c4770cae02f40018405226e01040678f89129e0a34524852f05f612942f18832808311dc32b80bd00060a34252802308523754217921b205219fc020437180062152105c50d09d602f40018007080a1a741058997046a0a743a98215004636dc0678df2853b3e3c0679024841702f406b8003000e101409d80d5226e082c3a9830b065e0ccc12cc21303f20c2c89781e502ce2c942fe420b8cae02f406b813b01aa000c2028b19061607ec0f2824f05921e6c731820b085e10343ed881d2342203490d903a841710a421591a70a6a083c42489cb06ba08c2073c20b007602f4073869d0f81039e105803b017a1434073849300161a7488a8f87019e3fd2073c0bd0016039a128c29d0c7e150a105c03b04161d94105803b0a1a0944249862084a33c9c105c03b0c4a1c3c31284870416033c6528f77004629a46d6420b80761a741b884770a1a31dc3ee87950fbe200c22c8567103e1f6c40e80d7098a121c05e80031fba3f3c1468023094a37142148581085e3fc433f82512342194c327861d04b21c0c1a4885f0f3a082a1b8c03b0c4a3dfc06783708c4b13143e8813b090e00ec05e869d0c4a11dc5c080230fd6209450280cb18be3ae45348d86940b195c0018fdd1f9e371433c8ff10cfe20fc8d686528fa304ec243803b09d6035c28680d509261f447e94487817a002c1c5848693db1b6435c4487890e00ec01389ed140a28de34e8548940b287463b87dd0a1a42d43ed881d017a002c34e8605226e18ec51587790cae02f40018283051a009411c84a5049e10a40f281e1085e0c2c0fd8d9f23422812515cf0f019e3cfa50ec69d0e3927b60138487007627b405e800b00061a743028a0308ee15c45c080250fd61fc486988251006055c283894f0c7628267ab8477017a000c74e8d9f0a1e281690d8f5294073d3c0658ea09047002c41149ed801602f4302850d092618ec7b480bd0a1a124c89b8f4309d60a0c06b813b017a000c06a830b03ca093c11c879b0f4e38dc3f0840d004a10bc5af8da289df13bc06580cf1d5d188e0059115226e188c067905493b7112436c8de31396048417880e2937f41f40678fbe937b42040678fc2829f2a5c0018007176a053a4cbc985019e44dc7ce4985a26e41324a7c30b08f62eec0f2492b8a561aea3e0c9e31d92032c7fa4487890e00ec01387658d3a265a387c69d0e1e032c5e2470f9ef6032475e46259d82032c7f646218d3a1882243c48700761a740138620890f049c013803b0a1a124c79343718d3a3fb2073d115200d00ee243862501ce00ec05e80030e1e0dc43b28b0b192a1e8a3b2c0bd0006008c074898486e302f4001837116091c3e243862501ce00ec05e8003159240247ea80231b9609ec22682210cf207d433786348cf3113411081f50c6a012c273923281d3089c22680e912561d92243c62501ce00ec38786570cf2009c3e08b0481d3089c24380e90ec91c3e312803b000619e40138b052436009438746798c4a009c564462581ce00ec05e8003000e253c4ed89bf140619e464a86248cf302f401d80e7129e26fc4f6800313b6280c20289bd0006001c56a869b0cf23ce24dec0d701ce26f2501d0a5140640324dfc9bf13b6253c073803b0f823daa4f6c2d516d63dac1718f3893b7276c32b894f01ce00ec05e8003137e3dac42a8f3893b7253c073803b137e3dac32b8003243600946d249bf929e039c794494f81ce00ec4a789bf13b627b401380bd0006001c50183e30c49280e42a904493db001c8528d610c49276e01389db017a000c003840513da411401188171bb527b633c885493b7000c05e802706e11f063e089da93c7002c88a49df804a37d24edc0032436009470942e38006085c0fb82e303c526fe01d80e7137e253a1b8c02306e1272e35c89c98d6a1c2429749c78db218dc0cf84450d2d26fe32b80bd0006009c01183712436261661187a31bb50dc66b0904102be383a136c37104da091a4bcc6430831128e2df844d0945253e073803b2012035c05e8003004e3f542c080231b951606226858092570dcc31b4855842e1e8c0f085fb2402067a073c00b017a0e2c073458d80463632073ca5901ce00ec2c68aa290a31b643624827804636fa411c6050c763da240bc4bd04f519e610b86788f4747f410b81e3143a0782073c12701ce1e8a3dac0231b651e8e01d8a5901a22b6465c87b481cf00ec07387a280732a2c01c480d8046009c6ec47f7a05234e40af8df68f330f5419b40e781a6039c2c6c00b017a18140018007080a190c3fb87990ea6085c10a853b0b1a285a3fbcc930f6a3d923ccc02719fa14ec3cc47b5889214ec36c8b730d8a1c6454147a381a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e473890690cfe1d9a106cf511e721c3c7a24157849a20ac25487370f2211dc12b86d70ca6072c88681cf047608e4159834106ce0d940f5869f1a022c72073c0bd00820a74073820d02ae009c89b8f42841b055c013803b02ae095c020829d01ce02f450180d70a1a1e6c10687531045083601d87a121de00940e582031eca38dc2518da282af02f489b815684172d341ff80ee82af010414e80e7001602f4302820b0c3e261401d815700462d42105c0410076095c05e829d01ce055c00586050276083406b850d0f362a44731820b2076128c406420b84ae14343cd8e6301ae08d409d81c30046082c6ec847317cd082e12b840f0a121f8c33f89b904150836020803b04ae08d414e813b038602f4001854313722f944168023066637cc5d784fd0cf24204503865282af04ec79b8a0301ae1b4c89b87411e85039e01d80bd001612a424987370a1a055c0139137222a11643a980e682af00ec12688351056124c285850d17021fac25487370f2215c423b80bd063e008c10691370076434c205842f0852129405e800b222a055c12e825f01963b2c6c58c6114d1097e219905084bb19fc41491570c9e198412f825d0e060f1442c87b1050d083623b82570f9a073c11c882903961954157834104190c7e01d80bd05c644dc36b8458853b1a74020813b0076070c05e800b00060a7489b911520c2269c5d082f50f4e2b4c3f087f30046009c3288e070cf2426c54c8a20853b1a74020803b017a12a439b8ba1053a009c3b2429d817a44dc05e8041027600ec254873717420a74011824d105611dc34e800b0006406c6f4879f222a19e4834867f0ca620fc1308e70853b1a743b2404180820a740c78041053a009c01d80bd0016152438e9115226e31dc3bc8a2b0fba095c1419112853b0104013869d155a1a7451d803b017a13bc3b24041807602f4005877b0992158414e858d008211dc63b87dd222a44dc85a8795103e0c7c0678f970ad63e2218fcc770fba207c3ca90b508ee00ec18f90150ad7095c91445618ef6132401d80bd0d3a40e457c9137203613be3da8998899313bc264803b16421b5c26286cc89df02f489b84ef0ac2033c65c8a69004636da2b0c4c909de00ec05e899704ae2cdc28680d70ad6195c202800301aa1f044df85810db211242b08df3139607ec09082f11096072a3e0cd310a1a035c33f80231be614242398485029e39ea277c03b0dae13bc0678cab14d2008c6d844ef899200ec36b84ef18ee1f8c3ae87dd103e143406b80bd08ee15ac20280031f321f04828858113b51f0668980d700761014001867f0046194c6f1824f04c22ed47358849029e02e4311c447093206148a7456b817a160c01d86230dae18ec4de44c9817a44dc3cf86570d3a0b5401d81c3017a101400184c915a23ef483080d705ea095c4cc878f0f161d6c40f856b2136160436c821f0892381c4e581210636038c1d48a6a8ad7354401d867f0ca62d9c23984851c0e053c74644c98d3a0b5401d81c3017a101423b86d70992035c17a856b20d21b6410f844913960c6c1f883a9138e1acc0fd850717dd15ae34e803b0dae15ac3dac24d0f1d15ae17a80d7136e073c0fd820904c207dc6f48e71065a2ed409a856a8f3f1a7405e8583007644dc31d909f0f3b1b5c836477b8ef63ce421880cf1e191dee01d80bd0ef61c7436b913714551dee01d80bd0d3a2ab436b8765a26e3d123a9c28305ed1c3e0038ae7171a0a6c17381fb24a6091a369c33301a912a63f187f50951189690a840c8c43034405e800b0a7610ac5b98605085e1034205850708ee13fc65c81228c3b1b644e489ec8b1b3e4406790268ad7000c5e3456183ea0a4c4e34543a04a032c768450f8f3e413a22ccf3f01963a6a020c04108b1132636980cd01a23aba243c6d90d8a1b7c35a443585e226c2219c6d9041e18dc16891a685c73ccc0658e9882af41540658ee681cf3aa40658f568083032c0678eac8077049c243803b017a002c0018007080a039c02081570992057c219850f05aa033c17185491e32365c63b84350fb6207489b91150ea6158478e450f946e000c05e815f000e101463b87db103a13143a981fb042e02f4005869d0c0a3d4c6cf863b086a46847ab443381ce00ec2438157086600ec24380e702ae000c05e84c90082001c20284c50ea6085c5c087eb21a631dc05e800b0d3a18147a9863b19762822264c03b090e039c0ab80410992032c0678e990ef63c32264c03b090e039c02084318d3a3cca0abc041017a000c003840502ae057c262875303f6085c1088a2508620b545018da31eca143421a82b10fb620748d084c8886310c450e44c9854a3da2218c4310d3a280a218c13b09d60bee06b80d482af3cdc020c0bd0006001c2028041086213140ab815f0ea6085c17d80cb019e10cc0118d8485f7000c05e815702be0bec26480c90d3a1632264c003017a057c34e87b485f7000c05e815f08ee13ac09d802301aa0bec34e86851bf50bee34e850f0fed055e23b80bd00060bec06580cf02ae3ab217dc2fb0d3a116676680c91f150bee05e800b0006008c34e82fb1baa445490d84eb0276035423b80bd00061a742879028886711dc05e800302af15c45c087eb0fe2434c412880302ae141c4a74431808202f4001843102be10cc06580231b1d10ce00180bd02be) (ReplayFast.packedGroup 6 0xbd40b5811f039e06f40dd8fcd000a00241278097138914e60b58679001606f40048361028214e233cc661037a070480a811f12b60024301846f20321a7480d851d0cf2405a366c18b0b651a7e76585210ca119e623b901e823f06f40e090150016047c28286508ce318dc31882d122a10d4e1a683530d6914e60b48f88823f06f40e090150016047c1778650823f11cc0de81c1202a14e432881bd038240540dd8fcd00160014300850308c6141c28e8ecb202e0bd42078bef0fc607ec3ae80e3023e01346e982090066407449986a90c6d14e60de8cef0382405426e855301e21a7429c901a8cc306f40e090150016140c328c69d2035193e2e786fa81ff109407f85028c4b172407846218c020d541ac86368c3f108c21085510ead111622291ff0c61165e0de81c10d3a4052248c491084116360de800c81fb0c643de408b811603f43e4458180b61f2a264c6070991020e2cb808280ef1c9c03b456b96363c4a266c723099915863038b0c830b181c0c2426d80a609b22adc6430fa9152600a884e86cb01841b2432380c20c8a243c607090d150e1528beb0a1f0b445124035806a22c2285c2c9075a09e2230c46100b622f227ec737131d131e23084c689df182c3d144c984f61134219424b80b6092a263c05b11b9112e13d844d0442004422544c5896a10b2244c05d17650f1612b875304061cd21b2c6410ce10c8e32089ae853b0cd415181f884b3083c31b82d10d2d061636c86b2829f13ac262814f024e00ec8298185019e032c00580bd0c0a00ec3208f4920ca3b947d1850d0645061601d905300763d24692802314d237b20a7c14f053a061400580bd0c0a190406780cb0076096428683650e860c8e06780cb007602f400185710046435c013847308f2377c7338d0b06450d9601d8bda84b300ec5ee4185829e0a7400580bd0c0a190401d81851ab2008c5348e0a830b053c14e80cb019e1b4c0fb800b017a1814320818506ca14341e2803b080a001c011857121ae11cc23c8b43164a032c06786d303ee07e4161803b017a1014001800714d20a8c6e78a91049e096404943c5819e00ec3964365819600ec63a8a6909110a7600580bd0c0a053c067812700760d9478d850d0c823d9c2b890d708e611e471e829d1e7a02f464e80cf0196000c0128da906472f9c112c30b16320794112827106ee0cc4897429d819e00ec00580bd0c0a190464e80cb080a000c00386d303ee07e416181851e5a2a441278093012e0a7412cc2590892087c525861c853b033c06583e50e020cbc38d819516b61c2437b425994d229520c2c0bd080a000c003830b065e09620a7c1270076131c0a783c50276035401d8bd1007602f400586051a7a128c1e2857102762a5c0c2852b1492008c5e580f10bde37e20c2c455001602f4302803b080a06143e983231d0209dc24e847904aa0a7459f82f10dca1aea191ca97007634f405e8003000e008c6fc8bb501721ebc5218bcb06461c240c582930d761d8c0474185817a000c0af8bd4829f131c01d812717a2049c01d80bd0016181469e80d701aa128c00180231bf2057c5da8ff3030a053c740418581ae101423c8255053a46445f282f10d82272a0a7ca97176a000c05e815f029e02e4424847309ba46440788427030a1c242d390e9229e1aec1498762898f049c22944a38c8241fa22cc57108bd0d9601d836488a700ec7aa444b83ea0ffe051804a878b3ebc0648ef086cf1394229436596fe3d52091c6bb0d6a1784091431f88f2399a159c5890055083610b81e0824f049c01d869d041a427214ec25508f228ca106c29d00761a7416a80d701aa04ec05e820d226e2ada106c20d053a035c16a80d50d3a00ec159900b004638441b28bb505ea0c7a1b2c03b1aca28342398479029e3a4218fc03b01ae10143c789e7039d0ace34e82b300760834013904285671a74106803b000602f40af8a94853b002c05e838b053a1a7401d80bd226e41aa14ec29d06d2083416a813b01aa1a7401d8d6515860acc805802720860d9c7488365063e38421b2cbb5152e0d921b3c47904aa28345cc4365846a000c0038bc90f5e02e4239844a863f008c10642b3817a000c01180271c22057c821429d8d3a00ec55f42878a9e131a12fc47904aa1f3212ec5ab0a5d09160f7823c841b00ec34e8f6c82af11e471e41238ab614ba020c2cb0ec500ee093803b02ae0104069812304173d3c0f389d68077055c02080d30246409402080d302ae02f429d842b085e261402080d302ae3d3c068803b038608d44dc80230fc637cc27e840a8247082c00580bd0c0a055c02080cd007614ec2158b73085e048c89b853b16e634643bb412384ae269c17a8a5118d61f8409186248417055c02080cd01a200ec05e8eb30c4244dc3f18f9d0f2226620abc47714520102073c73b0395010607381571ec6010401390388083039c0ab8d51053a41ec00580bd0c0a0104830833303f207dc1618299048a082a020c15701ce0a7483d8f6301962e24020813b0076095c4cf8be50e92008c703871f13ca3a320f5c257033b072c0f5823882af00ec02084a90e961024073829d027614d429e8157004e009452e8da501ae431c0ce8a3482af00ec020829d01ce055c204853d09521e443a58477017a0834011813b0016000c88a913720da143c80d8de9218e)) (q (ReplayFast.packedGroup 6 0x150c34c881d08f2045c20587dd216a1e5422d84a5015a09fc0f9823d148e2e2a40ec1b9036a029404a83f907e60ff41f581d118aa1b5c61e41d1837206d40e88c429007017458a46ed8dda260a3f6c1b9036606d45468a2700d226923edc231036606dc4fc811115191d8612a91d5172d1bb60da81b713b201a44fc46b1829e313a08bc231036606dc08b411b955e04445054117822e046c4f545db80463022118c3e3023a324c1188473037206d40528095186e11f464e449f8c1a0e2a204c255047108c611883e3192508c60dc81b50bf617c422a811d014a08c404a84990483006c0288760846304746438455014a06e40d981b50462102424f8a8d148a0904056827f04721e9c3f9845d0aca04fc015838118fd090625e8240893f17ec2f8849e848311542fd85f1093e32841188455023a029464385db0bf60ff434b8b4104821bb45a345db88aa04740528231194210240e083f907e617ec1fe83eb0832326434c8c9d093719fc5a044098462322c08e8c87037206cc204802b0aca11743e687f506d21cdc63f823900b22b2a204c1b903660fcc1f58361070a44a402c8ae8846330dc08e8c8704b632720eac36116e101fe217807e823b016c08e415b8382033c8b7411d823a44dc0d9837104622c540dc841507f20ff40db854907c6056c0ea8003002608ac02784270a021ac42ed8d2d1a62102469e415b87c606dc11881b90a9244dc1b881b3082a06fc1fc83f30bf617c41fe83eb05aa056c6428c931932323c05e8b5d09862d3c115831b1906316c24d8c3704060bd423c8afc82b706e40d9841507c608c41b880a7054209fc58a84a50c8606fc0ad8b4f004e1f6a0adc3f903720ff40db80031752011a08ec371037208c40db815b0a921fb408e81270d3a351a08ec1b9036610540db83f907d60b5419b8b15037e0fcc1fe8b5d098608ac18d804f084e047434e8c6d05ea338a3f6c69d1929056e11881b9036610540db854907c644dc0ea815b06fe322c0138cf483ab0dc411881b9036610541fc83fd036e011c584822b017a07542ad8d2c846306e40d98231082a1fb40118c848fdb009411847db9a1e341c6208cfd1a1619fc23e875e8e730dfc85f43718c862bda118cc05037206cc20a8802841b182c10641d1814a02520b0d13707160aca0adc003000217a40d981b50be200ac0b0858882ab158411840a58fb606ec12781b903660fcc1fe83eb03a220a40528361070a09e441180190e722efc0aa881108e602a42529129104d029601580a50d0a1f6a052c15b06e214ec216842b0fb61fb48fe80a510391fb61b8853b085a12942b2882908be1fd439b87ed10621f6c12781b9036620cc00380a704fe08e46948d2522ae34821b8c565105207440ad87db0376093c0dc81b507e60ff41598279104600640298bbf0c22024488a847306e211743f58825107e1a7469e8d41125a34e241fcd611aca24b46b4482999261f6c0ad85f903a7008c60f41d182b61f6c2fc824f037206d41f983fd066607e40fb827f03a6074410b82eb05d2001c1b0829504f22c5404884a508e620a441f8d191aba35546ac884b8cfe1c7a41fd129106b008c608483383760fcc1fe91f704f120a66499183190d209e5958d1c82b71f6c342815b1a1e009c650482387e60ff413c805316490ace2f483f30be20fac159415b87e60ff40ad83fd07d6195c1548aec82ab001c2f485f100a60552376c6ed0dd600aa40ec3f307fa11045928278902306e40da8007164505562c48154901f2dbc11c480b836606d41c1816085670e141594803804e303a3fbcc230d3a305a3efc02318451f6e1f983fd04e905562fb85e903660fcc2fd83eb005605541c247d5850644fc8af47d38a4a125c5a980f08a4b149429480f08fa30d743e7c2c904611f2e37386b48f93084c0fb47c18c1218da3dec52d0c1a1ae23dac47921ad1eb619987a383ee0b0c0fc472184320a4c0fa45e786ae179a32cc2cf018d17062a885a901e10afe2e08721057e19648a442f986760b5c17c479f88ae163c4088575901615d23bcc05700191dde3bb877900191dee0e081bd066d1de644a8237112d1dde44e800c8ecf18440f04765901e466c36a408589c202142d7849e8eb3001c176475783ea0cda3a1c4c7226d1cee2d886ba8adb0c2c2b64735859248d2345c443045d0ae628c850284c70ae43d6883d04c60a0c3454707869a1c1a398c293198d1cb61a6855b0e62445a17fc32b05fe0baa38fc7cf04711c4602d8711001919a61998a4c823b0474334471d8042286a387d03d205e1214731469f81a6140a28ac5e10a2919be26c866f24651a06185860f03bd19860538a2d015519462d881968adb15b4176459787a20b1c07743f5842e182c0ef83f523f915f628e85008a2b154427c411f8c761a02072c1bd01ca070480a866116e5039608f80e50afa03942cb859f037a33bc0e0901501e2145432846798b3e15442e380f08b2f165c0de81c1202a198634e853b203503fe07f84228b2f06f40e0901500161404328411f837a047a29cc47908b9047e2cb901a81cb06f40e090150cc21a7c07287590fbe06f40e090150cc2141c0048603023e11bc80c869d2036147480b90bb203d03960de81bb1f9a070480a82f50cc2141c07180e50a7219e43c687b705be045c7984679837a06ec7e681c1202a) (q (ReplayFast.packedGroup 6 0x6ec0df806504ed13b62db84ed0a82201c40940e3837606fc0b8854900ca09dc07145498ada16ac2d381bb037e15242f8c04104ed17a62dc84c10f3d15b62d585a7081a01060028009037606fc0488041012d10362cf857d00160ae20b8c5ed0bc606da071c1710b5622d42d3891300d221e42a4859f1236002400580e308f2115c48a80a111aa058c09f8fb881c706ec30180090bc2169c2a48171122615b428382f12122073c3c7875b0fc2103430185a9001217842a485ab02e222d4490839b0a0e0bc42c5852b0d521c14781891f10be038c2a5913514cd15262d58171116a16a449085a71226180c0028009012e167c2f082f10bda002c0dd81bf0c8e247429585970d52152428c86970bd2121423e8ef51fee415c0b689a11f660d840b445e98bd22484323891d1236180c22b89150cd61bca2f4c1c11d1a1a7473d45db84b609842eccfe30d3a3f722e9c69d1cd5170e0dd81bf0ada09542e0d06508f241722b6cffd08f240120b8c6030b3e17042e186a90a5616a42d5858b038206ec18d835702e2233c466889107321c1442f9135108d05c60e081bb0a560c6c1aa85c30b2e146435485a90b4e001400485ab012e17b42c583970ada15f4036895f02e223e4309861722ba25722b6c1c112c201b42b645c38a56165c35485a90b4e16ac2f6858b038206ec0df8581072e170c4b0897b00da192c4bb915d0c26174c1ce831b07ce0ce41ab8385115a04ec2a7817b23021b522e9c59f0c062f5a2e1c5a70b5216ac2c083970a56165c35486030b3e17b42c5864d0c92257c4ae915d0c2605c42e0c39d17ad05c60e081bb06360ce41ab88a10a9e05c22cbc1c103760fc41fb831a8b03233c32688c08afb07042b6ce910ad31a7474045498bda178c0028601036e10942d686b28a8707040df86cf02f2243c09d8349879a483a10ec3490c2e1b5210cc219043a03ba292c5b1075e0652227c4d5089e108207fc51d01fd148e226804a8a2b032c85f44fb8c82122207fc0ff0a0113e600380aa89df135c2718474893342fc1758701073a03ba015c02b0ad903fe01580fe807300ac01c44718056187a233c02b0a49119601585c087fb00ac2cb43f980561f4a1f9c02b0a290fae01584f887c700ac39642b3805619e2138c02b0e0d09460158668844b00ac1124241805613ba118c02b04a1074e0158a8283a300ac5e541c7805611c20dcc02b0b0106de0158522835300ac0d441b5805609c20d9c02b0bf905860158568824b00ac0e3411d80560492081c02b020503d601580f4823700ac2e940f1805603c2077c02b01dd045e015842d0b922dcc28086a10bb1044600791e4814b00ac2cf852f0a762dcc312842c808f18342c1402b805606cc0da80591652170c0238231037206dc01185490fed025600a90fa805702940158047022217fc069857d0a3a140c37886e5012a478a088c0a50382449c023402b805608c402381b9036e15242ed402b8462011c0dc81b7005615243ef402b808e02940e0849f014a07042f485f10b1200ac8d180468057011c11881b9036e00ac2a481d2805700ac1bf8361008e08c40dc81b70ae204442528549022e1fbc13f802700462c7c6074117906a08c2088c02b06fe011c1fc81b903660ff41f581b7162a02b400382a9066607dc175854922c60c2c11940a5808e18341f180a5226e0aca052c3f907d6029419b80470bd20fcc2f89137070a00ac088853b0d964584375800b224d044628e8046814b44dc0de860507e60fac1c2802b014a119c40140a5808e02941208047037a05841f983eb070a00ac2fd8b69022214ec2be4111800613ec21240958d821aca027c0c922dd011e1f185fb0be212641f18047046206e40da81b7023a029404a804f188e044408b811b00d201b44c1411b837206d40db811713b201ac4c0404f808e06e40da8095009e311a023c3e3037206d4023811b03a230e404a811d0149074608d83f9036606d41f983fd07d6074402f84650b86204435841d183a2046c2fb81b9036a17c40528095189630c42a1852f160e315411881b3036e11dc5088111158d150e0da81b300b2170a0e8c11b037206d40648465014a074404a8c4b037206d404a83f907e60ff41f58363187a315423b82570fb5119602f880a8237046c23c84851ab1046e118811d014a045c088804f809e1fb208bc1b5036e27740dc81b713f2019c4c3404f837206cc0da804f145e019c4d4404f837206cc0da806d00d6262a023c231037206d40138023023a029404a804f008e045c6208bfb0bf2207208bc361023a08c4011802707f206cc0da83f307fa0fac23c8465022e33c460885f919a60984692411786c206cc0da847908ca08c4011825504b6046c08b8c2a823708c40138d0a822f17e4674404f837206d405280950462008c01381b71a32312c60f8cfd0bf2337c12a87ed02221bb2023c1b9036a047405280950462009c0238c4119de11e43ed825b1a15011e0dc81b5023a029404a81b3008e029c05484a5009e11e423b8c54809f09fc1188023037206cc0db81170fb2304422d87eb21a6102c217804f03e6046a023c1b9036a047405280950462008c02385f917f6304423c87db04b630aa023c1b9036a047405280950462008c0238bfb1822302c23c82550fb5011e000811d037206cc2fd83fd036e011c0248221085e) (ReplayFast.packedGroup 6 0xe1409d813c80d30e640be859f0b4e027c2c581c1037e09cc0fe81ff040607142008921116a244c48d8723072a06b40a883cf083a0fc41c2813b0e0a218c432868f163a05ec140806912120b1443c441d872a1c8c2f6858b079e107432b843b123a19b43358909122a0a042dc84c108ae2c743ff84a68877195c1ca8689086f10dc41c441d837a06fc34b82a9123a24242658283087510060028009037606fc1cf856d01220ece165827484e7180c0e081bf120e22cc1ca8273076610041cf86f30e0a0f3c43183850d1e04ec0bd4401800a00240e080971d010ece03282550ada23b21ccc17d0b3e1502139c2f504e50dce2608457094d0d660de81bf05820aa2139c1c1037606fc48388b30902133409d836900ca095447a88ed073e0e141f4827285df0954733413d808224d44a0839b0b161074200890b10c615b4347806502f5027e04f81bd038204f417782f520550bbe020858b128222e41cd870510c61a3c0bd806504aa15b44854181873e1be20bec04101c504f604f80410c0204ec09e82f506d222e4498816d0d7607040df8005037a002430185a70b3e1bcc1e78385073e025c733413d81ae010430081bd0012180c0e086bb0d6a14642f0859f204e40942b888c9127603641b988a681c7180435d409f808218040de81c1013e3b3435d851901871a74769409f8082002c002852b021901061cc813d0186095c0be81810016027c2d08603173a07041ce87090de60f3c07186010d660d6407782ef00820ecc2b480410302027c3018b9d073a1c2407186010d660d642d086f3079e03bc002800923611206483848111650ece002800923623a42061c39902fa027c3018b9d073a1c2407186010d660d642d086f3079e03bc09e800b05de06040208005001206fc07284ed1ce2023c83582d3059e030c1d982011bd113b60e081bf0b8606fc0be81c10ba606fc072839901c6060400281c10e1218043598359013e180c5ce839d0b421bcc1e780ef027a0104004808f05a60b3c06183b304021a746f143b3920e1924481439982fa027c3018b9d073a1c2407186010d660d642d086f3079e03bc00582ef03020104002800903760e648d88e5687331a740be809f0c062e741ce870901c6180435983590b421bcc1e780ef030201040028009038206ec8d88e5082fb002c04f813d05de05f412d8255038206ec7f982b58d3a402a0bec1c1037606fc0be85d8855b1a747f1417d837e070413085c4827b01043848921030222d41cd809f0b42246c07186010d660d642c5800b0012180c0e081bb037e2e74379847f073a0f3c431831b070a1a3c06b854302c5027e0c087090082038c0028601084a16cc156809f1226243c09e81c1037e15e42bd817d051617041b48fb908f23f02145d07708f241fa0bec1c1037e121423e905720e20da47d9413d80821c2404f8921030222d41cd80e3122e1804359858b08fe218c347817d01ae036c1b98894813f0ab430080410e1200140048181012e038c2d98425013e233c4b0895100da04f42bc8237837606fc11b82571cda11dc73742379ca611dc72a413d8b0215ec276409f855a15f44a581811182162c0718709000a002402080970c0216cc1d983990d6617b42f585770af611fc42c88630f621a3c04f864912ba16dc0be80d70316165c234915d0d2e251431586570cda0ed447c8927056a08dc145409f838206fc276813d11be16040438883013e249c11b85c5a0d6170e34e90528b0307040df8e8106d239d22bec60100821c2400280090302025c07185b3084a19342bb85790b8615f21d9c6030de90ab61ce80410e12038c0c085b30bda07040df86ef0af60e141f483cd07960ab449088b512462354484847f10b2219c04686570cb61a5c48e42ad837e07041ce870901c606042d9857b070a0f2c1f483b3226215e42bb8005001606ec30086b306b20c6c08380410012025c21285ed0b0216dc2e188c112c2251449381ad072e10040438723055a21944418b1d018e0cf401f88f88b6f07040dd81bf0bb516060df81c1073a1c2407181810b6615ec1c283cd07d20ecc37785770376180435983590636035c02080050012025c2f6858b0afa16041cb817d0ede1a3c43388630b6e11fc4b045b78c9619344bb897f11d61a5c2e286570e29060638480e30c021acc1ac8603038206ec0df83a70b4a0c6c0c08541070a0f3c37945418c061be2276c1bb037e3e14213c42704c209547d144279c9a095c72243a588ee38920c5c95901b62282043c06700d2244a020c1bb037e01042d685b10be101061d280e30c0207040dd86b306b20c6c0208565010e1b342b64087837606fc3b1808701c607040dd83a50c021acc1ac831b000a002c2d7810701ae15042f582cb0592109c0c5804b026d109e4d1888e8317038c2a081c103760e9430086b306b20c6c06b80410316021c16582c10ada06b44d180e30b16259c4bb872709a613b44b7842721cd021e2d7818b1196233c39180e3118a07040dd83a50c021acc1ac831b0082159406b858b037e09dc04388750362134c27688c70c06152635e86f2831706ec0df82cd0ec501062a480410b5e16844644041838206ec1d280e30c021acc1ac831b0ada062c0204549838206ec1d280e30c021acc1ac831b01ae05ac2a489710b4201042b6c1bb037e09da2a4c9a30a83)))) (q (q (ReplayFast.packedGroup 6 0x12b65cf89d304ed0de61cf80ef06f209e2213c4271c823de412d8f84894f17fc359435f86be158c09b44818b4e1374078443b801e01443d483ab012110de0fc87a3151642fc20ec39d079603ba206c68303651006130847d01cf19fc07343dd8cfe4684329881f10410ece01081f503ee1c743b383d1007108c602f8230874b08243dc8cb48733136c32c43458d3a372a169c55f09ae03c20f4c1e9124900c6091803110e50ad6005800500121dda156c53d08590a2e437878316010a0682482091fb509ce26d84d710ee098e01788f683fb23e44818877000a002404988ed00d6192c6c041ad85ea37320c0c1bd0376369c6cc82031b3505f61048f3a82f713dc35d40318062227a0b8ceb9040a3b1209ec2031b91043e0e081bb021d04e61018d88821f043c6e24123805a00cc44041198b9e1bca087c1bd038237541018df681e703cc4a3811311c503ce08a811911b5037606e80d9118903b60e081bb01e60c6a071c4ad01e1038606f80dd1121025e48189050c2a23da034c601037606fc3b18275075a1ad201fc09700d200fc0e081bb037e149c0718fdd01c23fca071c0690376146401f81bf055a01a40dd80970a4e146401f82b501c303840718603001201a42f085a7007e06ec12d8913090a11f47fb409780d2169c07080e3000a00242d58097007e07040dd8e510a321a7472b40e380d216ac2d3840081c3180c03485a902790106763825b1c3900fe07180e1007e010400286010012180c0dd81bf0b5a168c2d481ad126a11bc21282771216098411b40e381c2010430080e302f624d2071c04104c60386020860102721aec295813901c6043c070812305ea0bcc01f80410b1618040df86bb0a4e146428385ab1dba3b8423b849312c203b446041518dfe05e209cc10f01c2048c17a803f0082002c00281bf0b5a16a42d881ad021a07fc710410f81c2048c17a8041001600140048603037e043c2d685a30b5216c4237810d1dbd043e070812305ea010430080090c06043c2f086ba821f010430081bf12563b7a071c0410c0205ea070c0410c02054407081ad000a002430181bb037e060407081ad02f9038601f825702460bd40208601037606fc13b80e102e22484323891d01c61aec07080090c06178408784050271043e0df81bb04ee16ac45a86030012178407085ed03fa021c43c82d307ba457408781398a5604e20fece850a5a389a071c1bf037600fc13b825701c2048c17a817112420bcc020858b03fe038c2d58773116905c601f80410016001430080090c06168c2d485b108de1094086813903fe0e9209cce27090a3bd2091c03f0082002c00280090c0607040dd81bf03fa05c409185ad0b4616a42d881ad08de043413b904d1dd6095c09c417182e207f401f80410012180c0e081bb037e09cc2d181ad08de09dc8268257121509ce020893504c700fc30081bb037e2504323864d127a242c1668275073e15042cf86ba83fb00fc0028601038206fc0b881fd03fe39ac12b80e1240e149c21241ff84c211f407041fd82e200140048603037606fc0d6817d0303167c2d5809701220b2c0c08274835b001400481bb037e16c404b8091075a0eca0b8c0410c0205462d6817a8273245c06f88b482470104300817b0082001430080090c0606ec0df81230272024404b82cb04ea0e7c35d813d8b3e1be209cc0410c0216ac35d41238272035c01f80410bda178c30080090c0607040df86bb036e1464091904d20e239ec12b848501c104e602086010d76180c00485e1038204e42958eea827305c42cf8507007e14ac30181c1037e3b6c77482570df20d8411d9257217500fe09e852b007e054409c413d807e04e409e8151838206fc4d59052827b010400580050c021cec0864139808204f40208005001206fc2d385a90b56167c49a88b90a8204e4485809700da39d201fc0410c0200fc2d5873a807f010401f813d8c021c2435d403f82a21c24020803f000a00242d3859f0a8204e4485809704aa103209cc603038206fc1cf86f3079e04f2034c70902f900fe002800b008200fc082870900d217b42f180090c0606ec0df80e30bc2169c2cf81b70272025c1648275073e2f5a09cc1ad05ea07f201fc70900d201042f685e30c02002430181390d7614ac0db85e10b4e00fc0fecefb1e0638a412a847901c100fe1ad80050012025c04882c9007e45420d6c1c1035904e6034835b0bd6035c17a8139007e1c2402085ed0bc6001430080090c06070435d81b70bc2169c04881ad9d02095414580e082a301a4020858b1172054438488cf03fa184c315862d119a22fc2a581ac83fb01a40a8870900820b4430081bd037608ac0e2c35d0d6906b61a2876482f7169c35d4151808222e438488cf072a232c034858b037a06ec07185a71182054426583e507e20fbc1158613086e06f40df86870fce195c15488b682a3232c46084cb008222e438488cf072a01a42c580050c0206f400486030d761ad4382859f06ba218437c86f3079e06cc0778097116a0b0c12a88b704c6399a034c70900d1027e1d681bb037e0b3413a40698082027c0be85a70b3e0e640348941117223c41cd81ad03fa07fc101815100822504391858b037a180c0df86f30e0a0f3c4308865107a2c7414089250552195c33686891279054602088b9038206fc1f483f1027b) (ReplayFast.packedGroup 6 0xa1643a806b11810106020825504ae38a2140c87d05ae21fa138c1b10bd1094e71e80271ccd08ae34e8e0e8343180c0a681a0843b01b44414087837a06ec7338e5904023602036c08700da21e20eec879005e225208ac39b0229069615480aa8343052c37c418190ea29f4447417d90fa21ec43f838902f905ce4a2895d129605cc49a417d876a0be416b87bb0f8a0daa0b9c72702a30ed421c413f864219ca094c3730b1e205208ac47f0b3a0542089c2c3055101365b9804c81e71b740de81bb0c5608aa076c4e1084103162f9803f000a0024301852f01f6122c23640c1837a00240df9184809b0b4c01f86330d920304169803f037a06fc1ea80c507ee0ce436e834f069a0d4438c871701e20aa4300804d01e618da026c53f000a180434c80ed022603cc0264113837a06ec0898281022a0604100817c822b06f45ca865b038206fc09482af027e03941428173022a23a446c88e70c2e40a417981dc82e7196c0de81c1113222ac4548617043a40a442982f3163904fe14186148253235c08a8896822706f40dd81bf022604fc08a88e911ae04a4473413f837a06ec0df88ab1152225c094c6171fca40441418fd6822706f40dd81811e3e081479540ed837a06ec0df88d3112623bc08a80ed1e423cbc1418f1e81db224c47889050c020704076809701e7156435c40ed9ea60bd409440c585a60f543bd40c191c60b4c01f80f30e321c6c38b877b128e1b240768113114a158c1af80f1037a00240df80c50552030405340c58012031405380c5000a002416184b9009503b607982d30e361dec4a3871711c603b44a683b9037a07040dd81bf027e3cfc7918f331eae0a0c49482a906b20b0c16282c7123223fc443896b04ae094c19e820300ed04fe076894d01e60b4c38d877b05ba251a079c6dd01e6265449c40f381e6229436e896d0e4a0fdc1f388e301da25341dc82d3037a06fc1c4813f069e1c5c47f82a912520abc0ee86130c2e186c4b587a512a504fe36e86c881e71b741a886c881db068447182d3079e1bbc4b4813f0b7a1b8c4b7859102e625b436e877b128e03cc1df88a504e2002c00481c1037e0e74076816382c60e120b9c1a111c60b4c1e786ef12d204fc2de86e312de16440d2894701e60efc452832702e60e1c1ca839b127203b4463432786ae09c649c839502e71c0c0b98858834b1b8c4b78723079e06ac0de81c1037e03e419b834f0e2e09c4154833906a223fc49c8929114a0e541e182af149d068647182d3079e1bbc4b4813f0dc625bc2cd8947034a068209fc1c1037e04ec09f83850742231a0d0c3bf0b7a16440d0877d0efe46643e1870307c20c9a2cdc6e30c0206f40e080f90d7e09c435a41a58dde25a41e786e3077e16f44b78591038206fc0d28939073a0e1409d869d0d1906964b783950e0621642cd81a48793180435942d38d4e1b1401f86030d9606f436e81c1066e0f2437d85c905a610aa353c6cb00121a9c1e880ae8d4f1b1436e877b0d95196e393872512e905c66bf816d1b7504e609c865b02e1165634e8fa68af316842e380f085131654144419b8b9215e425580f08253066c2a7918d025118a606987f50e6e1fac877825717f117e631483330bf10c1e19a832d01dd0c06180830701dd1a5e2c2922f13a20e043578b270ded1a3e36f91228d130c0419582ea8d0f0c64879468380a202e4330467985860f440f982a8859b03bc166819e8ceb1e64364466b86fe1d6488b444f8882113a334c0a90f0a02aa07fc60d01fd02260df805f0112003232dc20104123b52326c393068619d2325c69d1bfd191e34e90928c671b6c38c80f0824706f40dd81230271189606c80db126d08ae168822a8273364c09c8d868c3f15142a689f28c2b08041018dea850318541408de08c2b08041018e1681ef001400080f706ae0c6a045c3a701150b6616c8a148bfb137c0784543891603c2248c1c10a864452208c641136a124488584d7082111be23792388bf718346f280bd0a21083e36c85ff041e18dc16882288bf310748f145f78956459a2f8c31906c603f43e886b8883b1e8c0fc8a8b08390c1618290aa8a2f14dc28b80f0882f1adc20b446f861211bc175417b8dd205ea2f5c33322d1178e21e80f08973135c27280a8889f18242158429089e12e22edc441089a379225cc60908e1038e25c80e28bb3007c294810a8ba7063407745c5853a1e8c07745c38d3a35ea2e0c3290f9116ee00185118a76045a21cc38905ae10e43e3836a85131c0c1448510838f015c0e34271873a09c22d3c5c909aa03c2238c5cd08e1026630480150b7e0264571827b0aa2169c2e6844f01e116de36c89ed0b521ad2237c3c903ca078c1a781b2882319040db84110afe11ba2d9c49701e116c6400879517c6117a2d1d14122c611042e685a28b5b183435d81c1003e032c176810d074645ac32840fd803a03f22d5c4792315168e00f8421084613542334399814e0e64057457d890a098439f415788ee055a044c05f245e16141dd8383011205a22b6c521245d141691d8106822f045c282411b885a2dcc08d45698bfe0b84356454385d61a9c319437d80be45a41f1837c8a830f6c5d5452b869e03ba28cc71723c10f062dd83c10e2621ac36a44ed86ee1bec1ea90be899b0f240d944cb89a21534017834301b2476a015c02b2249)) (q (ReplayFast.packedGroup 6 0x1240d7800b020a22640b98031112601dc8a883ef0dba0bcc455889d0e4a02cc3a880ea80ef07040df83f105860bcc15a889d05ae39aa017c02d000a012407c800b037a06ec09d80e50dba02dc082802f113621cc448889906760e4c07a824f056e019c0b98031112603cc114822d058622a430988970e4e0ef40ba807701ba1a8c1ab40f5805e06ec0df80e184ee2252017c005001600b407280b7020a013402480f9005e03840ed86a301ba06f40dd81bf0db209dc116812311d902de02686a50d7a076a017c5d1007e155407884bf0dba001402481af005e24cc49788b910f606c419f806700672ff405b402f8dba04ec0028049006600bc45f8067110100be2e8803f0aaa03c4127806d09aa137c1c88343000a002c08284bf035e0b642a680f5005e019c0f682711186232c19086bd057e234207ac391027621d4445888501b21c9c192828102ba22242c985b9103205e2019c391068600140058105009206f40dd813f05b205cc019802f10ee21d411480d9055603d20b9c1bb03da35dc17a8d72827f0e441a181bd128622fc44080d9056e03d661983251c3e0c840ba40e5805a001402480f9001606f40dd81bf02e603d409f839b045a0b441f783550c2609e408281a501ca255c44f8943117e2204499806701b20c940be8e1e81cb03e4016817301ea04fc002804907360d540de81bb045a184c0df82d107de09e40d280e5115622344668181127e0adc26540e581f200b40028049027605cc07a813f07360ce41aa81bd037608b430981bf05a20fbc13c81a505b2002c08281af0e4a152c14380e510e60d6444c82b702a222740ae88a7078222bc163833681cb06f40dd81bf005e21d443d80d9064a05f40728e1f04aa3ae2192c1c1037606fc7118ebd04aa3b6a16cc89b10fa22ec49780d90a250a1e13881ed0a961c940d7812b10e6224426880b684e306f40dd81bf01ca370412a8d7883db07040dd81bf1b8a378c12a8d7a82570c9409541a5800a002c0828049037a0704486891f12220b1444a81dd1b1236340bec325103504fe0028049035e06ec0df890511e623dc449887711661c941a5802f09a202dc13b88ec816f06f40e08397056e019c05b8d79027e35ea07ac02d000a012430081bb037e07ec018863701ea05f40c0861b117e22040338277122106060dd81bf111a23340338277123d05f60168005009218040fd8637006203d407c81bb037e37ac6e6825502fa09dc486417d805a0014024860103f618dc01881bd03da37720b9c02d01f2044e0de8005009206ec3008631045a06fc13b811311ee224c4768877012e22cc01780671afd044e0df81bb04ee18043188005009200c408780f504e637ac70a825b121a373412d82d881eb06f40dd832681c31af402640878d7a1bd2035c6af020d00b602685d1007e154c07884dd09c612fc07a80f9001207040dd81a507d20aac1f883f7034e04ec1c480ab0596044c043831b01ae10f4223813701c2196c363802d029a1b840368181066e0dac059874f108d00b60d780050012024c301846d04e205cc016806b111a21cc44488850a9e17a2016c91f112a00b443c417392be2284441802d805a0a1a070c00b000a1aa435281a1020d021e0028009009a174401f855301e213740d280f507d20b2c0498601071202ac08981a707ee002c0438173026e1af40ff81db00da15bc351922f084a18740be80dd81ba038445c417d837a06ec09c82f911d905ce01f804d0aa6111c0784087809a174401f855301e2111c02685d1007e154c07884e30cb6001400484dd034a03d41f482cb0126180c1c480ab0226069c09d83f707e20aac23680f9001604dc0d783a102e60f0c0a6819904e2035c085817d0a5a01ac485890f02a22432035c06b046e021a1e1c04d0aa600fc07880050012002c30081690ade161421e89ca8743180407c86c70dc61ad2138c27111f50cde4568a7d1121069602685d1007e154c07880f5001213bc05581bd037e0f5c15440f9809a174401f81bd001207040df83d301f20cdc07a855301e213bc27281a4866f01340e081bd07a60cdc1a685d1007e1b041d083b981e20ed62578428874318042a886b8873b002c00281c1037e0e141d0839d020906b60dd81ad021d0e6e30081bd0376454411682d10c6106c60148033005e23c443d82cf22a101365b9803f009a03c436d81b086b3224444a806710e506c61ac81bd038219d436241af836206bc43942cb80120b2c16080aa87130024301829723f10dae4bd8a7d1199038606e8625113101361ac804d037a07042eb80e1079a0cdc3654263806221dc131889286b31b744ca842d0c021b7435c8b73009a00fc2ea8a4901e10d5e45488950c9222b2070c6030b96175c37d40dd81c2037445143279af2470c6bb421d837606fc1f28bde80db0874036891285f306ec0df80411c410bce0e081bf243107fe301814d02961bea09ec00509ae01240048093037a06ec11681fd006204f46e68d7f03fe38520fec4d7000a136c02581fd1125044e0de81bf07ae044a139c27312ea18644ab42738c2e186c4aa413d837a06ec704813d1bb107f626a827303f909c64828877112623e4480854f04e10b4e26e822f09390b1e00580090dc21b8c0b442c5916a242c06c8894850b3934043858111e901b610e806d1169087614280670439) (q (ReplayFast.packedGroup 6 0x41481941099f6e03443234105804e3d7207dc0bd1eba03ec080c027206503ee05e84c720b602f40809093019a3be4069907501f6267430789a11ff5040605e8f5d0d3a267483a860f019e032c7fd8fb71df20404544908e820315c40808e890372416c12b924d004e07ec4e090328203431c3b5910081f70bd43078ffa81f30c1c0d440f5800e10b4355866881e7042c08480c9100903b614983070b89021e00e860b01960c2491c8a7f05d6021c0f240eb802a2d8422180e981ca11c421440e581f6459a070c6070c39015e02b841081b3036432640dd802e0fe2034c60f00d103163038432818314b42d640b78c1e2a9a059c6070b6d028630485a2813f032c17f4097861a1ef2049c01302bd024630580e8811b181c4f64087869e1332042c4bd085101de065830480db16842d3406b8ab21202034c0190449019e36c86070d660ea44f6404d86d20b7a020c5df03e900fe23b825721ae42ec2b387dd0fc642d440f8791047608e432a81cb039e0edc157838f0e060d0490e40338006113a017c003000e00ba018c69d209500be05780a9005e03b4915402f800e12e4916402d8d3a408a004c69d1ef500160268535000a00fc0e84005800a0024016802f006202bc1e580c0805f001401f80f1001212e41da402d800a013401f80090c0600b423a84df01e215e42e7803100660fac042802e805b11d40048005015e0a9c01f802f0712195c02681c1037e139c33680f10b6a171c018802d070a03bc09d86dd00cd00ce02686030b9a00b4020803280cf019c46f896305160232033c06900ce068c3c087830ffa21bc38a896506e625ca034c8e111ca163c1b984570aea1fea033c1ab07be0f1c1df896512fa25cc4a484c102520d442a788ae80670014026800b001207040df85c7006501061e5867a805b00b41d180308067058c018c04d0c06171c327402f81c602a2016c04d0c06171c08c4005809a00b400280a10aa610a2016c005009a174401f80f109ca0ed2002c04d0ba200fc01680050aae0ee2002c04d0c0600bc0188033000a02dc3528067010d00ce1d3803f0202065435781a0800b03e436386010016001428186e10d650016016804d000a174401f83b8800b0014300802d084606f402481bb00620104116826305e207040df86b30dfa00cc6fc8df1021e378c6e2825711ee23f4203873e808318043108670806714fc2f9802f00620e9c178802d000a012407c81c1037600cc18d806900821c5c349404184e60102034c1bb037e37ac6e68e011c2a15f44d38d7f02fe36ea020c1bd037608b444988f3120a025c1a58040806706f40028049037608b429f85f307ee0ce48ae8033112623cc4828097008304ac6ee403384e608aa018c02f009a180401981ff00621af435c4031809a0024301802f006605341f985d1008211940a583af005a03e401f81bb037e1a8c018819904ee0b4c8ff8005009218040de81bb0c6213a411681fd04e604f2018c13b075e0014004817f0062024c26a84288063001402481af0c0206f40dd81bf013e09d4160865b0c620aac1648069006204e413981ad1bba07a4497406991e623c40a888f4806700bc02083af009a174400580050012180c29280330ca21774232806907b61bec0a9848d043a024a034cb8500990106017804d0c02180c0d086b5010e00ce01f83cd073a1b42017c005009a17440058601001200bc0488033020a010435d804d007e1804301855101e212543ba86b509ee1522020c03300120014017808f0122019401680f9009a17440dd81bf013e0eb413a82ab0592010423284d5059501063008635000a002c0828049037a06ec06e8139112623cc48188f710ee187c19f84cf131100ce0048005005e023c048800b00661a94034806b0b2d00ce02685d1007e010405b83c90aa200cc0784041809a174401f86010c06019c37c803301e20acc2aa86b2806706ec0df84d505961d8a017c02f0082019c0168005009202cc019824f01f2002c30080090c0601dc35286af022618dc21181070b2e48248ae806d09b20be4142846d046e062c4604077809a00bc0208067005a03e430080090c061bd437c80770d7a1acc159815309b2137c23640778d7a044a033c1c1037e0d22020c033001600140dd81bf020a019c06e82f900823b941308eba80cf01342e8803f0aa203c4033800500160414017802d01f2180430181130d461af437a86f302f603140a94067805e01342e8803f0c02002430180670aa203c426c84df08da054c03b86b50e160bcc2a086fa80ef013430180090ba200fc2a880f109be136423681530d461522033c00500160414019824f009a174401f860101ba1ae417c85550bfa01b2019c1bb037e09dc019802f005a001402480f9009a174401f800b121a244443c88b503ba0cfc2a684d100ce02cc47682bb00ee035c28291db0aa201b407884df0d52044a03bc8ed05e22444300807701b6245c3548637123e186c0b84077838206ec0df8d851b1a361c6c589a71b29019e45a800b000a06f40e081bb037e0414162890b1b1236346c38d8b18020e4c19082d704d64932019c02f005a03e40dd81bf1136038444f887309a222440028049035e019c03b80b3112600c419e8032816700fc0058005037a06ec1aa839b0452165c354850480ef21cc4488067056e093c44f84d1000a) (ReplayFast.packedGroup 6 0x16c427a4199801618042ff805b0152003425c80370825065612b81c88327095c926418b80220432056c29701590576008815c8303002c009858c82ff10bc042417d801614420bdc00b02f61444748412f860204ba0bdc69d1d02052c1294179a17611dc5e74175a17e1b0c37b40c1861a0302045c00300020e044e883650b0e022c0b441738b0a01520b8c00522290576300804e82b305640ae8023156905660b88ab3098e2ac40af8aa9150226740058601169e08fc0ac4171804e2ad20b6c479141e2e5a0b1c00f0ef1057e2ff848882bb181c70a41598c0e3a4a0a9c43705d501be3ae816d00dd054612d871e82970ccc09fc7a30016126454582ea827b11f40b68a86825f42ac175832901dd046e85f86f905da0ea41a680ee822703ec0058003000e10a4156816101e2456c235410b8d3a3faa084c43f0a6610aa082c41b1259002e306800a82030b3c33040fb887e28fa076c35b143102f625e87f88087166450f842880731d548ab400b8072002c06880bd14de002c09e80398c1e00e400580bd1e4a008c6e34039808600e406580cd001602f44fb8a6e8087035c021813f01a9010e06980430e421b4c051c29d03ee0c0410c836f05d1010e00580ed017a183c7e8400b81da041422a80bd0226010c06780d301463cd400590170c0e40d407d82570046375c080878f0f4e20ac0e7823b05ee0bc41b0827f05d2042c19890370d0648144964101814602f407681130086034c8189035020a033c7c68a970c0e032c01c87490fe6431c22c81531cc1002e05180bd01da044c02181050006002c3889037019e3e34065803908aa17fc0038607206a03ec33f911703720a447308191093a481434a827c8147044c02180cb01a6033c0e18105017a000c00384c7175e0404309810920be417454b86d3053a1eb40fc81f7060207ec174840106de39b413a80a30ed1042608980430196040430980d3019e02f454b86d3053a1eb40fc874117ca0c04127825505d23a2c08480a38146046a087ca97010a13bc0b7857b01e103b607680bd021e044c097414789de2022076c12f020a02f40a381010c26052c0a880ed019600e40138a9702b21fac3fa874521de1cdc86381eb1c6a06e47a04159820a02f422c862f094a11f408d8e3482a7129408d4151817a1a740a6c0271335052e067869d0085051e05e80271ebd04f605e80cf13ed04be01380bd13f5046e214842d01ea1ebc2a98366820b02f45448f59025e2a2405e811b0086034c065813d098e415c30786d321221d04082411b8226046a09ec0bd151204ec0688af1165d04be013902e8237183c082411385aa03b602180bd0d3a046c09e80ed02260334544908c8237010c34e80bd0ad604bc01c82f5004e008c08d80d1027e36d208dc5ff1f6a294c8188dff098e2ed439090590e82268418383610e16046a097c0c9019a3ed2076c0430d3a02f409e81131622033457280bd0d3a0334529813b0202184c2638417053a416484b82571742008c3d08dff104a24b4239847d1d0e02e4341812f087603b209ec13b05f6010c17a80d7027602f42ff813d1ebe269c09f8f411b4211840128f34827b010c06b813b017a009c011813d027f2c3c54b8159176a12bc0e9413d85ea380c6eb89a7098e17ea082c0bd020904e604284bd0d21010e05e80430257408c0138f4c821f009c5c94043817a2a2483884c720960404309841720f2010c7d380d120e6043c83b8e790cfe481c12d871f04fe27dc0fa81fb0801043e05e80431f4e034483989f7053a02f40218fa713362a24263904b0bfe41dc12b802317ca37c4196810f0e422ed408180ef075a046e37a86f90d8615ec08d40438256035c05e813900862e4a09cc13b10e104ae05e8a8920e2131c825803914f62e440648fa7175e183c2b88feb004637c454b829d0e4204ac34187af04fe1294407825720ed04ae05e860f1fd641e4838904b1cf2112c12a80fb02531a54091d077023309dc24e867f240e2d02021c0bd098e412c54490710c1e3fac53d9073008609fc08c8e7908121e9c3a490c720ed046606b80bd004637c4544813b017203d425d84af171e09bc0e94043817a008c6f8813b008639e434180b91485010e0fa81fb017a04ec5d790790202183c54490711fd6100483b4039817a00e45448ef4807302f40898ee901a6033c00380431dba156c1bf911702323b3c369829900720ba208cc0bd0226009c5c84043817a044c77480d3019e001c09184a5085210b4156853502321b4c0fb86270cd2010c1b34119817a044c08c8b90824702f40898ee9019e3ac453d8b9108b21fac3fa90ef0e6e048c08c80bd02263ba40fc81f704fe08f488781fb017a0bc40ec81cd1d7d048e05e81131dd22e441998119804e3b3a085c5ff0215044e05e811302323bf208fc57b023d04664f0869d1dee14ec38b8b731366074a089c0bd0bfe044c76781010d3a3bdc0688b0f0a76183c75884a508563bec75f842f0cfe064c39b8ba108c23b72089c0bd0d3a009c58841098006001c397410595123fda080c60701f5029e00380b90d060f3405340fb817a03ec082905b020241d41b48108821f002c00180070f5202e45da8623028d040605e80d3019e043c7ae80cb0da60402087c0bd1eba040407d836105d207e43d182a30601042e4f0871713de05ba082c0bd098e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc0e941918a7606445b98f1b004636f45da8a9703a500d620a829b00b62e34167803500190a66007800c850b15dc28d40db9f5e1b5c7cc40bd817a0a1417d8047017a0a147bb80db1f2a0b647cb860d01d636bc10483a5080210bc72180e905590a1614c80bd1eee0a1406d427584ea1ce2142c2f91f123e340a7828105090be60238f8d1f2a11dc12b824d0f4e20ac17b892d0ca609fc7cb867d0a310a6605e8f9105f20a6217dc1431f110be60368f90853302f414c8f8c85e705f489b4299808e29647ca42878d3a3e4206dc0bd1f263ddc06d822b1f19036e7c980470c0e44dc7c482a31f2902f605e80db0497183407540db849602f406d82870c1a44dc16c8299004a36c41e28dbe85b719fc4fa4287804e3c62125c0bd045702640cac4410495061612b87910e6e0b6c0e740bd830a065405e913700160a042ca40bd817a3e6c1158fb904ae3edc13e81391f7509f6101836c827304e40b8422b817a3e6c7dc8257057213247dd87d51b6906560ca8185029e02f4023822b05021a740138f10845708ac4c882030d3a32cc6578faf1f3211dc01f825709e2072c31c845c8457053c115820305e61434143871702e212442b482ed06c209f43b0819302f60b9c75b42878406053c01280271e363c74200828685e7009c78d8f0f18fa320401f422b829e33046628fa11f9600fc23b82570a1a13c475a822b0f990b9e00b82ca832b06140ca80bc800b001424f42e5800a2bea16cc0052345013e002804e822300140884095800a025216bc0050e210b4e00291f68597001485e42c7800a130a162c00521f50b06002838a857f001489142bb800a2d3a15cc00506f50ade0028bbe856b001489342b3800a1dc2157c0050fad0ab600290d8801b001400642ab800a1812151c25702f10656002804712f200141bd84c9053205e412b8db100463c3a05ec0471efa0a8c7c1814f000a02f47c28477222a06547c38f790cfe0a0c38f8025084e2d3c6d642a3800a0dec26482a2854f0c340d286e70ac106160c282a685030a0439c42a7804e3c5a0c2c047054e29640c241918a7606420c2c0271e3505e623b81850a0e05e48c986fd05e21582153c0271e2501d600286070c0a1b6429d88510d921bac38d86df06a601d2151c0251b590a660128dbc852b441487f428b88f22832113c005044d0a1e0028e2b169e365a142c69d1f150a0602d827484fb009c787427384ae11dc139427586fe0f8c17642738c5206a422e826f8a0e159434f416582ca10aa115c3610349089e6d98b4f1c8d075617590bf05e207520cac0bd226d04261788194808f0424113826f0456011c199829d04671eb410fc30105d2086e1b78acd0dba1712079c333029607dc3d680eb22a608cc545835d159a0ba2033c6d90c1245041388445043e14f410d80f3036e019a138d16303ea19bc59c412f96c604ba137cfb30212053c1158251044d08be0a5915281e70c1c07783d903f1011618c8363045e0114079426b8c220c64296808d0be108ae1158f8e81d3000c074842a8497001436c8419041e1f041a783550d8e1a3c2b040f3804214b40798ba68457009c78a42278d3a3ea20f4c013044e09ec04e85228383004c01541998c1e024a084cfbd03323ecc036c53b0456120c084806d085906667de853b1f82064601d811682cb0704214415f8dd61b1207bc0050076003205ec0bd02be3dfa06dc1651b5902f606d8f870c0e05946d689e1176a037c2f680bc81c715dc15c40df81e2038c2f740db800a3e14547847715ae002c33f819901b6116c0b287eb1b5a20943298b4f084d036e00286070cae2b5c0b28dad008606647c2867f151e11dc22a860d001617fc02d8b09169e130c720849d1d5606444368a6d0ebe143406f80db04fe3e045be8a130e561a840f480f6833300147c28ad70cfe2a3c00585ff094a10a42168165085e36b45a78e4103b2093c213824b174606620b1c00502c505960118f0a8093059402442638aba1564024407b8b5e01ec0cb41c59b02380c23c8e0a838314cc0e841bd84ae0954740414188fa096c0e5878f249a1d243f980730282117209fc14f0076049c84240f5852a381419981f903ee04fc2fc827f03f637fc0de82e905e244dc7018de501ea065470082171b8d06f619981c1083a0baa07ac6130d3a37c40de84a50852288c27285eb01ea09420dec69d1be219fc0de85eb0666052c6da81f9071609fc6fe86650eaa11620e0c2e705ca0704197836f001607dc3d1860501de1b9c0e242598ab2154c1c64253946205a211bc67f05060542115c51d09fd08a61128e9104aa402a112c25b03b6395a0e4c2570391087621e841f09aa459a108c4410c1209620ffc0030016108a02bc60d0036015a0fec7a70e924312063c669018e48ac1f4920c83db0a0c42541eb800a10620cdc48f0a8504b6250819b025907a623485e702690776316850e837312140dc41d9890a07620edc26104ae39c20ecc83b08150726104924c837f12cc002863d08520dec348860483771a7483b41b9a4b211420cac257227e06520d8c211042603ba0d7c2550f221cdc5e641ad817210ea060c1c115dd025e0e080c10a5a025c065830d169e0d7c2ee4185811a10d40c241ab88ee19520d4c40f23261f7417890b519ba475a0d2c30d05d9068e38586b48207040c0d341a18ae2) (ReplayFast.packedGroup 6 0x946d1417f8406095413e826502fe3da2073c4fb1e86039c01280e0833b11e412a819c841f05ec0b840e78a1a01d427d8479081e435c3f185710f2200244e882f121fa3d1a03bc07700ea3a7c7a082e71eba02b671a825504fa04e47b0407780ee02b474e8f3f00ea0b9c7a9820302da38ca056c077015a039c012809f09f60b9c6ba8011009e00242b881a502ae38f41b082570f99039e012807501c23d1c23c80bf84063d1c7a4813901ce3d2a056ce9b004a027c6c182bb1c35027e23c8165041e1f841924077804a01d427d8ea1013e002403b82e71c6d027e02c82c71b4501de7a7813b00ee027c19f80ef04c6368c54b80bf1ed2069c25e80ac84c73d0c1938f6483430a246f9407f84c6212203ac07500fe0ae40d0869d0016278c0938025099237fa15cc2b900fe009c19d803317250cee22980d300763db215cc07f001644dc03f835f004e00cc15c814f13363d047b08571050600947af8257101e129413d8da080ff0dc403f412586de421a03fc125034201fa108c025004e369203fc4fb042201fc012864b06761a741a48de886771a74703407f867608441a5802500fe32446f8434b86760844012834b00fe0d5464882a31bf10d566488de2869701fc27d8c911be50cee108833b04de13ec0128de91c0e0d261518e1086770844918821106be0cec1a4850d004a009c6d48c07180600fa1a4c025004e360a19dc211004a009c6ce432589e2103a15fc2bb1cf90a9e15d8e6a833b103c0ce87e285330aec7464289857639ea105c0271eb507f61308f48835709540fe840880ff01fc0d0c1e7045505963d3878f064901fe03f812581c604940b2407f86e206ac0d0807f041609be0128dfe841701fc15c80251c220d2419d41ab834201fc0d5881704f6113415d84a504160dc482c90971d0e0954141918308fa42520d5c371034211340d5820b81c605920d5c27b094a0aec27d800900fe06ac114819d0fea12a4333845a835739c423c85ab20d6283425481db0f1e20ac436874b039e06ac2a290c7051106763c88737033906a60d4826f041d06860d084fb0531068603f84fb004e16fc29d8f6280ff1a7403f4099882602aa03fc2a709f6002403f809901420ae427d800900fe0a9c04c820b09920b9c1b98571004a37c41b58d7a8133068415f834b01320d540128d7b0036113a1aac37304aa15c41419143101d0afe04c836483430afc15c81a106aa0dee0128df086e700946fd4355804a363428684931bf106862b881a120f209ec15d8283094a0d5473c41a18ae20aec0d0847906d6435c1b7c50d1de506860d08e2286d7095429c90e121fd0afe7759071057e0d960128df2857f143430982bb1cf627340ac84a305550a9e153807f06d613ec004857106ca08441b7863b057e48c21b7d23122c6129422f8025004e1fd46d48dab0e6e1d4a1b5c36509f60a6401380991eb10d9603f84fb00120d7c1b2836b0a1a124c013836d804a36a21b5c02705463a9a1b2c4fb00120d7c2b8820f06ca0686286844d0b7e14c40d043658576009c70d435f89f6084414cc025004e368a108c27b097a1322107c5390fd61fd48778737064903866ce82bb1c6101fe03f82a7041d01fe03f80e1041f0dc4100c0271e7d038627d800901c20a043038171040200942ed4201818a10a2070c2810ae2181c1b2850d0926435c23c8025050207ac73a90c31bd901fe27d835f00fe0dc4826407f89f60024140807f20ae18240b89163095e1b64108407f8a1a101414084eb09f6079c83289cd1cde014414c8de7040207ac224868901c2083c178807e86cb05c401284c91b150d7e77582811dbd0d6e0138f4286b30bc48c94357858e383a0b7c63b0e2e21140b7435584aa203a14ad0b1050607c2029c37d20d22744178829500a60a640128e0e85ef442417b4353801644da1a8c17120f10d3e13f84a5101d047617590bf05e20d840e69105047901d60f3807481ff16ec00640a58a3e047202ac055002a03fa02ac0550a762ed40528500822f1a8408b853701bd0a9e15381ea869b1a74838434b8c760afa1a4c73709510a261ca8288868711e428690d68647009c5b541ff804e3ca2045c0251b89018603080cf011505861b283230962058426a81b703fd0cde06482c68117022c006412d866e04b21a0c0251b85066e0138f24825b066c09642638172098a19fc33106ee145219ec0271c710cee6f48e130ea638420e3cbb5038d0ce632081ea866f12c42bf8b5881cf0984073432f890a24b2194c26112590a567478255052a073a193c25504f90c0618082e8864b09545fc4309861236e20d4c25508f206a2190c2090801087628e917a823b087408e43098576392a05ec0150019002605e869d0612002218dc78f13310c260368f170046092c6dc40bd801202f40798f110046092c6d940f381e600cc12841918b3e1bda0a5d1dd0a2e0472004c3090012064405e86430b06052c2ca4309832200242ca80091f3602f419980091efa1d047dc4305829e094206dc1af0fea14e2004c009032202f40238743029e094434e80da8013064405e814f04a2002217fc293233d0a9628682b084430884394844d04f6181c337863483bb021415281dd17d5064605e81911f6a1d0c05e80471f3e3e0436b8fc685f71c04907419183223c4c0118db505f314ec5da8a9703a7)) (q (ReplayFast.packedGroup 6 0x3cba068c613009a00940138d991e5e12f40428171088e1fe205fc63b2235020616b84bd010a016c150867701560924271803701022e0a056c04d03fd02962579166813f06dc2d94075816213e202ac05500ea1a74005804d013d01fe001807e813f049c0758ff880eb0154005804d00ea053c01380eb1e4901d6026832280ab00940268053804e3662026c075017e0134029802700aa0bcc7a3405380ea13ec02680ad013e014c0648059009a02fc03a856d004a0d5a029c09f009a014c05f807509f600241b48025004e035c5828da71ed6029415d84631eba38ec2b2825e813f0134029807509f6027c0138ea505ea038c068800881c7269c7b840d181a205ca04fc04d017e01d402ac0271ed5013604f8511009a027c013820300a602fc27d8ea3004a369417382c71c72016c02c8f45001209541b4924c809b027c013804d01c6015427d80ff06b5038e013804d017e13ec7b1405580a6080c4db878d0f6e1e2c85a82f5017e13ec7b1853b2426038a026c09f004e039c026802501ae03fc02a8d9c809b039c0298203136e1e343db878b216a1e3c3ad82f5013e13ec026810f001207bc02c8585245e0b7c283836104a5039e0298203136e1e3c04f8027017e13ec073800900b200946d282bb017a38e41458f5a821f1e2c85a8789216207c416e823c81cf080c4db878f0e9200946d282bb1c72431c7b6409f804e02fc04f80e706a62c4a073c09f004e02fc27d80e7001203441a98f4481cf027c01380e7004a0d4c6ce800b043a3d0401d8f4881cf035c5528052813f009c1018053017e027c51d8369249a095c56240e3809a002204fc053040626dc3c687b70f1642d417a8027017e13ec012804d0012034400581271b4a03ac7ad404d86d209140264053804e014a044ce79057637c2029c0bf00ea014c00585f50112034c1a9809f02e215ca04fcf3f14ba035c51e813b0006001c0f3865704fa009412782551b3e28d405c876907ca0fc4154868281133d442fa8203001605c42b980891e8a0f147b64089800e0dfc88b855b04fe0a7c148824f03961e2485881f1063a0c02029c0e300ea014c087809f1ea63d5c1018085162e12f42a9853702963d340448f3f02da039a044c08905420fb45ba8a74813f01d434b8117023a05040a3809f02b2021458b84bd04b214dc0a58e3506ce014433441599ec20ab471f409f857638fc04f8e34828f050403a8697022e1014139814700a20aec0ac8085162e12f412c83670a6e19a20acc0251b55051e1078e3e8283080c03a8697022e13ec00489e904aa05040b2878b249a1fcc85a8361081209fc0b78f74823b3dcc0428b1702e209640a58f5d04e6056208bc2811e963d1c0428b17097a080c21782590a6e052c7a081171c62014415d83670cd1045e23c81fd238d043e02980bf1ede038604284bd028e05c2029c4fb01c200240b984fb01c2002405f8075021e014c841827d04aa06a2029c28313a245a4178831d00a6080c0f8879321de0732087c0bf022e3d42070c10f0406038413e8255023a039a070c19d01c23cfc07fc05b01fd038608780e3050200940708281040610047a4419d821e080c05f819d04fa095408e81a9857e277a08ec283023a0c740f887930f2e43bc85a81cd108242ba0cec10f0406038c05f8117004a37d415f84012109045e05f82811e89043e0718075021e3d1c08b8f53050601d40ce8ea5004a369c15d8e3b035611f47b8419d85ce38ec0d480251eba02946d3411780ea02fc7b5410f85023d4a071c0bf09f60a3c087819d1e9e0a047a1802504c613ec7b48da301c6045a131c203017e13ec84f8e07010a0aec21784431d1a423412a91c7090a42720cec10f017e13ec147819d05023d3a0cec28f1e860094101828304fa09540d0811d063a07c43c9879721de42d40e688410479043e27d80751ec902fe013807706a601dc03a80bf021e002c0ce802502e2098c6d583c51b51098e00580ea833b002c01280eb1b39043e05f814f1e82043c7b083c51ebd043e00589e2817f053c0058f5d004a03ac6d340ad804e3d9203bc69d004e01da04cce7f057637da03bc07700b60a0405680bd055a02640128d7a813301dc1408643015a016c05e82ad013202fc0878203004a06746fd409980b60a8425e91dd013106762008df8821f01dc140805b015a02f403a80251bed02fe27d8364815b01dc14080e700b60a0403a84fb1e9e3d347a98479040600946cf82c71d3a143486b840f0ae21f8c004879124a60eea03bc07509f601dc05680bf1e9e0ab40de80fb1ea638cc7aa820304fa05049268f5700120d8408740bf80ea13ec05f82ad0272067471d8e3d078a38fa0cec075027209540ce827d004a092c6d5419d84aa01d427d8f731ee20a0c87f847d05ee1e9c17887f313a205fe3178008817f3d9c09c8f6504ae09f47b440ad80ee01d427d8f43055a3d247a38e3108fa02fa04fc443010901de03b8f4100ea3d740128da1057602b203bc07709f6143404f8f3f1e9e0674073ce33004a0aec6cf409f8a1a01d427d80e702fe027c1318203004a099415d8289001227441788bef08ee36a2144c50d09260db2132c025040613ec6ba8bb504ca00244e8916907020bc418e810f21fa38fc14a878884cb14342498e3c84c738ec15d80251b4d05fe286807509f63d940bf8e370576) (q (ReplayFast.packedGroup 6 0x11f40ed849d04ee1c345a28b4115d626ec26982bd016a33643a640d99772131c303800b00b2003400982bb00da10a425281d10b16061c06c8ff91cae3f8c806900908f2116c3f58a73104a047449640d988521294014806d00ee031423e81db109a127413b8b3513f229143f5854d01b21e1a062c06d14a608fc835409b801600a403680091f6a3e447e3830916ba49140258f9f04fe05b2025c04b085101de0368e871ce21b5c0bd404b8026491410a83fe806b092c025812b006a409403b804d068e3fb203bc12b009600d48128029018a41c40a781a100ee3fb4048907d209a41fc2428685046e420203bd071029e070c03b4035809604ac8388137006a026c7f64035826e0314025812b20e2053c09d81c3044200d209bc12b009604dc0cc8fec826f04ac025904d018a41c40a78029177208840d0908120fa09540d7882d065e41fa05fc4bd017d04ae34e80c5818a03ac30680c5818a05c4036804b02922ee4062c06d0096423484f812b018a10bc2268137207201b40138f62826f012c036907b00da024c800909b024e160c321909d20c219fc0a840c58256012c036907b00da427c8468127226e10a48308f63018a42740218027213619fc81c8093057605047468277093a12145a0412b809601b483d908d00da427c095842f089a426c0a4806d024e183c800909d0cfe04dc0a8c06d04ae076414c412b80da04ac0a4d039009a183c800412b88521294036909f0c0e426c0958137898e4182095c06d06d2183c800909d0326061433f81fb106e264a092c7f31099026630880ea8097092c0a4804b010a2ee42178099024a1a140a782bb0ae204dc728804d1cbd049632b902301b6070c10740db809a3faa04cc04b1772052403690270d0a02b2025c14900da04ac06d80130136012c2b8814f0576026474187b50c1e141c092831902dd026604d85710332053c15d801302a2026429c87b50fea141c2868737031a0a0c01384511ea9063676683190c1e05ba04cc09b033202440a8814f057600a404c8e5f05063a0423b8b810cfe1fac38f90d3049e31dc1b18e2282a3080480a409b80da04fc5ae404b80da04ac09f806d0292421c06d8091210604ac827804b204e0a0c15f8479210a19fc0a8404b802601b40499245042a002c0c0827f01360afc842804b02db10bc0dc40db825605240f480db0992053c02d82c7057604ec01a857102da39441a18ebc82db15c402681199cbe0d0c766403596122e345738035007a0fec21540db8992052406d81191fea01348164119829204ac0f480db02da053c15d85710052046404c8ff106d640a208cc06d023201547e74119808606f413e8119205505b67ee804d2029036e0a4812b03d2053c15d85710e421a540c6816d1fea036c741416d8292053c15d8571034a09dc24e816d1fe6394423b867f0fd105b636b81bd1d0211e40b681370c322d020c6c721029e15c415387b5026e141c286842f176a0a7476d842903a207bc0088317031a04320f4c4c900da05240f4904f210e04ac7f79083044a409c1019085027e07fa112c06d171a421409f81fb03ff100415f41e9829201b47f781e90442013481341e9829201b48438fef0256420c0f49027078a42120f4c06d0dae4212095c14903d201b483981ff025500e601c8458843301442d085a5231d07a60a48feb03d21d0c10c41e982923fac0f48219809a408a0f4c2210e4205248258feb20f201b48398571027641d434a8a97053a069c83b82570cfe074c02880b90d060d3c05441d3a40e09dc24e8b4082931a740e9819900da07a409382bb16ba08641228149044a01b419e414980da0522122c06d1cca406c112c25b09fa12a210cc06d2086009c7b641e983a60664036820b2061074e036821903d202040e9824909521cdc056822483d308640368245024e0aec264806d049207a4804804d208107a603680ad08ee01b47ea90451cca09340f44249815a410a122c06d03a508967ea8ba1203508760368244843304ec0368bb90442010c54b829d034e086409382bb006a127410e8225045205044c787a70e6e12a4122c28b1d2108a613b8fe320d611dc33f81db16810896036900921461b5c834421d80da40343ce90a684331c8414e81ef044201b45dc8ff92126425484b867f0e8641645d082570f422094329847308fa06b4743420f93ee0d420ffc1c313ee024a0fec093204507c60568fd483a740c40268ff882fb016c826415fa40a0c7a036c53b152e01b433181d280db0be40be82ab0a7610ac0368a171492157c0af84fe83df0c1c10c81f683d320ac19441cb84b609847e641ab804637520d4c0cd0805069684486d71fe104de23c90e30a7103b60768136833b018c163417383c61f3c0f2416fa1e605660f1873503c9052e0118f22828f006401540918122004c0f4800c81d3002c0744141846a08a208ec2350449046e276811a805f002c017411780ce08aa087c26b008b011407e40ff81960692026c1c30099039e30785f0810318fc0404055809a0154068c0271e450156056805509f60344073800913a20bc41c080590506013401280271b320aec05e82c71c5a3c9474b847901fe14342b2840f02d21f8c0b587be81cf034414180ad00aa013401380250ae2366415d8e2d01ce03fe29c87f50e6e114479640e79e4a27ec07540e3804e) (ReplayFast.packedGroup 6 0x125c54b85e2817f3ae42868fd0817337340118f2a816b00940118f1e81330aec7274089885e03a2041c69d006f01b404c8083004a01b422a82d5006e079c06c4083810608d422a82d50111020e03680830133115416a80370189020e22a82d5006e020c04c802508aa0b5401b8083013201b4035409980da0362041c0b50192020c04c806d0172050405c806d01ba037c17a81cf00461e3c3c587f3216a207c11c827f1c723db405f847d0cba3dba06fc0231d45037600f804e8173006c15b809f81ca002c54b80fb013d026603680b90dae026205cc06d01710346092899e8107032422a82d5006e01b470886d704ae267c6ff87490c1a0b6403380fb1c26010c70780ed0cfe029454b81b701e2125c6be827708fa10044fe8b4900e6081c04140c980da115416a8037007902d622a82d5006e01b405a80c91b9600947ea40c9816a115400482d5006e01b4064836901b2009482180d10546045c81840d9809a376a068d04303924102064c04d203502d622a800905aa01b405a840501923f8c537836905b2045c07d900b201a010c804867f014a2a5c0db80f10e12125c35d827702820bec59940c9816a115416a803700be0324019800b08aa00241b482d5006e01b406880d502ee10f406c924d0412008c7b540d980da050454b80dc81a300cc005800305aa01b47088e0f1742095c16c87a11c260354412852d23ce24b2064c45500120da403680c901a249340fd8209004609c40368f6a81a30ab40a040c988aa0b5401b806d1c222e8412b82d9022e1e847098e0f104a24b423e82ad1af902d622a82d5006e01b405a80c59b96008c79440b588aa0b540f38089016a1b5c036845505aa00dc70880b980463db205ac45505aa00dc036809b9bfe02660118f5a811300d4036805f0e8601de6ed806b80463ce202fc06d007b37a40118f44806b01b401e802920f601ac0148035008e026c01e80291fda0134036803d005241ec02f806b8016053c075907080bf00f4014805f209a00d402381111cf63fb4036907b204a41fc035824b20e101ae12a81af133e12143f1882d0e921954039840f0a1a045202fc03d00523fb43a1804d204900a6014809900bd00a601f803d006a00a40a6814f031d00a602f8013007a00d4006806b00ee0164048803f007a00d40148fad044e11e43428fb1046e3eba03bc013001a01647d3406b80be004c0068059007a00d41a38f9880bf00f401f804d01a1012e0268fdc807f092c01e804b007e017c005814f03f9017e01f8013007a00d4006805903323e2a01fc04b007a00d4004803f029e408c5dc814f007a017c73c8feb06a6412c12a907904421c84094907480bf053c064805f20962ee40a78feb000641e405c82210e42290c83a8bb503de21241f781ad085e04c483b847303f6095c1ee405f8e420a6c573826d060d00fe01a8009009600f402f8059066e01ac5dc803e80d700d40048059066e017c088804b007a01ac01fd02319ee33cc7e78ecd0a1a00fc815406b846a00f411087210d2a01dc035823f1fea3fc47f9867f04b6074a03bc2210e421a5401e82350052022483a8feb20f20954091406b9ca21b5c740405f806a0024088804b007a017c02c833702221d0c81181190aca190c1c183bb0df20eb4256405f9fba412c80a8e6b04422ee423c905120aa2834415832920a5012e01e803500da3eac813907300d6024c922800b030209fc088908500be39f4025816d209d01ae01e803500da3eac0358e7d027e0442035c06d007a3fbc035823f209d01ae23c806d007a3fbc01a8fab0462421c506882b0442420c1949084807b00f404c803700da01ac01a8037008e026c01e406b824e2bc201ec24b006e00f434e806d009a400201ec69d006a00dc023806d207201b484690010e86418401e909f176a278406f8709023d00f6036812702223a3412a81af105a088484d832f213900de125869d00d600f401b803500ee02d403681270026003404880c501b201647e240d988f201b40938013001a016403686851f8e08dc7e440c580da049c009800d00b2392a05ac06d024e00a40328111061101de01b806d015901ae01e806b00ee01b4093809b8026023e02c800c80ef00f403580350d3a01b40938b5d1f3d01ae01b806d0d3a02b201ec03700da1a741054037807a01ac01b80770d3a01b409381111cca11e48218059066e003476980131faa283418d4077807a00d40368286806f00f401b869d00da44dc80d406b807a01b434e9030807b1a7401a803701260024036803d024e0444110806b1cae402423c913702e23f8c806900b0086050424e8277093501ae01a8093001200f40368127022201ac36b823f00da3a42035c06d007a049c1108035012600240888bb90e421a5489b906900da41b424e8228807b00d4049800900da2ed42c1863b0c86088484b9093212a010c33f8a970e420a7402c81ef0e1600f415782bb001e060c0d680b9011e212403587630d7500f67fc9059212a095c743849d04ee151a01bc69d001600d403682bb013601640ae800d002600dc8188e651da63f5423c82f5141a1e3c0e78261208500de0058059001a004c0ae8a9705762ed40368607098e2ee4390829d0d2a07bc1f7813501b210bc223803d006e03c40fa827f00ee3fe472b8fe3037229ca03bc58b070e00a40368077018a)))) (q (q (ReplayFast.packedGroup 6 0x183c058817100ae053c015912505da480c3448001003203bc0768679020103b634081670e7a198202bc60f061601e4036840501da015a057c07900da02bc91880ed861602c4307801300d203b458c81e50a1606cc23d89cf225e03a636d86bf032214ba057c1e7061602c4307817110ba1c7416482a9004200ac00387b300da03a403480ed06f24844285912f034611ec35f85270dee16242e585c9015d03a6185871d0042183c0f38173169a0cac1ae8acd10ad02c61bb833105d1015e0b881e700ae05cc0f1832b06ba0ba456682aa80af01b400c80251bd238447038e0f1afa03a4709402f80ae02c401740f3819e0442076c2fd0f5503a612d847d03d9039e53c8bed0279028e25a80a305890366000845108fa213413f865f23e5033613381e10586091a03cc60f00f102862b887e480f30284142856d06c603341d5819700f206a2050c2c1226e034406c80e90142034407e831906c600740f380e681d302a401a837a81b344dc34e80d906c60c6407e80d1003a079c074803501bd03a604c82ca81cf00d416580df859209e428583ef02a9036606880a9006a09ba066c0cd0a421a1a068c01d019611ba064c163006903160da81e08153013406284fb0152025c345808a81531a7405440c583ce043a022c52d008a039a05eca9701f6029407840b18ba2131202bc5f700ad006e00d80c4815710140af40498c1e0122054c06d0191028e2fb81128107070c041403f88aa00fa007c00f04310286036813e813b007c7ea402988aa00a204cc06d024d02561bf80fe811301b4794407ba26e002c13a4075849e21a2033c16b0219017623c84771cb101666fa814f1be1013e00a8ec88083067401a403180ba05f200fc74303ba13ec00f829d006201040278251045e1eb41998007000603d40fc81f705d209fc0fd82f115161d8c0e680ef0f1e0e9c02c909d212a087457a8a0c80b300ec17b9058809f00c427d804f213a00dc842404f89f6007c018804f03ba01043a180ab0dae3d8c01a86d71385013e846803720e501060518aff017100c614e801f006201040058583009e053c0dd404189f600c412880350d3a0162018c29d0082002c2c18031009f1eb4199821e8063007c3a18041029e00c427d801f009e0104005858300ce0ccc07a81f903ee0ba413f81fb0211019e0a780350d3a26b2020c06709f61d0c0278251006a010436b808300e73cfc0118de2808313ec12880350d3a0102033c067003e13ec1288035010626b2038c0231e99019e00f84fb04a20d32027c01f03ba013c0a780b50196042a027c4fb04a200d434e80de803f13ec00f804f006e03cc01a8098809f007c27d80f3006a381c0118f62803f02940ee8743003e013c0038003001600cc07580f3152e03ec0788067010601c4828905520a6378c1048401025239aa038c04f01e6019c041800b01d601640338743003e013c01980f303ba020c00580eb0006001c038807300f637ec6bd867f00e901ee0118209013901ce6fb80231ea501c605280d880cf03cc027800b01d600cc3a1801f03ba13ec34e904d20fe42046f9907d01120e92027c743003e02940ee84fb055a1a740798a9701f600d407880670082013c82890551cd6414c1908de2809f13ec01a8041037a03a4027805997aa3d52027c4fb006a013c6bd80231c65013e4cf8749065a13ec01a829d152e02f423e80d1001201c403984a500b215ec058816b012a02a40b48293020501066f980231e9d007e34e801f001603ac07980de803f1a7405281dd09f60ab413b80a1008203cc54b829d01f63f7401a8ff51fda3fcc7288ff101e203b400a867f04b611f4083852905ca007c0278b4107e201ea050c1dd01420bfc00a812f1fe9041e00f84670bb2041c54585d280f701ec08341198016046207ac333043501d64cf874904ae11f4068871f23e6129413f8074817b11f405e899e81d306f45f240bd8fe618ba05cc015201902d600a8ffe8157413c01b9060814703247f7409d9eae3d547a984011c6502666fa80231ea1025614e898d03f21d5c45882cf0155012618a86ba802b01b4074801500870d4c1404015808607c402180151ff203a4199809502a5010e021804900ab009c7904049808613ec00a804900a603a416a80550132053c15d80271d2e3cac716850d04f611e4252885a8133195c2648ffa80a7009c793404389f60054024804301d2014c7e880bf029e0aec04c84790f6a216c2b28571094a00242168059070205a468a817480a703a439083330145010e02180e88093014c00a80e9009202d46e0404984a2053c07a80231e49010e7e983051fed005607d804301d6110c00a800b0852012404e80bc8087195c07d811d0266065402180b9045a3aec7e68fe51b863c8408f8fe68173195c07484fb023a03ec09981950086048c54b80a501e20b5405c81248253149c06240b980aa02e2092ceb91fb237047eb8f1f024219fc30681b7092e09dc72781cb13f9048e1168fd31d823c9c6e49003200a047e090820505b5047607980e8812b00ec8054057896a017404a8057018d00be25a809500ae00ba08cc333053a08cc2c140e980da03a408ac4fb0069010602082d10d29014e012805281d3037406fc14b1b89037627d869d0191036654b81b701890256075800b0129032601b9000818b0034005842316a6) (ReplayFast.packedGroup 6 0xfe0138007001e00fc0d54069800e00bc27580270386007c046800f001603ac0d5402f80da00bc054802700fe01a404e810f013240c203fc0070152009c813402f8152001c034802f204e015c7f7402f815201a4064809900fe003c005802f206101a60548007009a409c04c806880ff015c03f40c9800e03540548ed300ae2b0203fc07f1ff101ee00f8003001612dc03d81e5062a12dc07c40a9803e003c00580930172008c05440b9818e007a054c0071bea02646ff407f80ae01fc03680d705b202e203fc06d00d3070c00f80272062070c00f800f001600be01180eb1bb5009e013800f80d20264017800e80d300bc00384531e9900be0368007005e02a406a813b06a6079c03f8057009a1a7434d402f805e01a4064869d018e3ce2064c00706a601fc063c3b3053a02f40d887090a4e0122051c315034501fe799801b1e7d01ee13480f880d3007c78f402f800e070c00f84311e71003e0038f4d0d3a01b47ad4007801e001c03d400f823200bc06480d3029e003c73080cb1d9e033c7c6901700160b0481a809f008d00be005802f01d601a2017c00f01a6032406782d500fe3cc471782e31e7a00bc04fc571027a11f45bc407f819201fc00580eb01c100be017804680ff002c075800f01a6032406580cf0006001c0518a9701ca011c06384a5004611646c48ddf1af21fac3a2813c801f032c005809f001e110c03f917a801f034c0a780c9001e40d204fc0d3029e032404f80b381da3cd2034c0c9019e037c786400f81a6053c0648003001e3cd407280b2801f002c07780eb01de034c0a780c9202e003c0348fd081df034c0a780c9013e03b60118dd681c3008c6e9409f8006027a06fc0c9019e008c6d740d38192034c08c8f390016000c00380231bb603ac81880f7208502ee00f830b0175032602682d50036015c065800b01870054056c1711fd1029e007806d2061003e0538dd701c213ec2648047001e40ca053c0231e6900de0368037204d020e22a8035010600e60d58f32801f070c22a8f350046375c01a8bb5015a002c06580cf02e23b3c00490370ae22dec7308a970f5e12940e880390e12003c13f80a701921a0a056c1c31e6a008c6eb8bb508aa00d412b8235015a030c1b087e505763982061c455006a0bb417881cf0f1e0aec3f9920508b902b627584550aca13c42798571001203cc1c08c9104ee12749028b3b167a14bc2d4817481431a7402b80ac811b409c0a7902280773a640468e1f0076008c6c4403b80760aea046c06d1da61a747668eb9007602bc046409180da015c2028091002636240118e988123015c7678ed3029e02440158ecc8123015c061408d85023b2a043c04700ca028476580871f9a183c1b180d1063203f401480de810f024480e8479080a0194275869d202a324480f808d010e3e2481081050c5d0286023847909d6143486b85710d3a3e2480a901f0f6627440e5835900e902462758065012201d419c80470456028480b40918122038e6e980231e61028680f808702f1023680f808d202e406c23b80e31f122e042b887eb0fe2434c3b68c771d9603fc1868f3106c2008c0a28dd3081e05ac05040e393a21c5c8b4856902e1032638d86f6818b0324062901e819301b4821869d008640aa062c06d20861a748158f3d018a008c6ef40c580da410c1259035029e02bc15d8e66815f0a2c0b24087938a095c1774047808e01b481c4047808e021c8174047808e3f4c0a7869d204a07040624047808e0312043c24b0189019e04380ae808f053c2028035207a0aec1408e630e1e40640b287e1008e1d242078ed11402141c008830d00cd011e0369039051a01b481c850d029e101406282bb1cc61c3c12d879b081e011c3f0815b002605947e940c5901a3cda060c02d2061012e00d804a816b015c05a8dda8177170419982eb03ee0ba4001800b081a079205ac01300190286283818a811b406c0a79016811700547ed4075803e3f32031c69d003501760e3803480a71d0c029805d0286408a02ec05300ba37545d8902500c6397c815847904c221a40bc902880c7014c5d8805d1baa40ac812806d204e053c1738ecd0a1a11dc036902709263e2c32181eb077601d4814405da05a00d4031805d2045018e01a864500c62ed44ea84ab096203c42f0806d204e053c06480411cbe3b34286902b04c2121428491930cfe0bc4046902880bb2ed4096405383862ec434e805180da00dc81c404f852e02ea00dc04d09f6015c00d80350115006e27d80c501c2006c0a78057009e0b9c15d8015004a3742027c05700a6006c02b804f01fe0d840288283047a1e9c3f98c9100ba05fa028c0ff06c2015c72d8c9120260284004404f80ae0054071401b80ae2a5c0278051018202d4052801a809f015c02780a90335013e02b823504ee079c00a804f016a396c809811701f6092c12d9011045a37440998f2f040a04844f840cd81520052062c0570113009c044405780fa015a059c051152e006a02bc0b300ae00d4036869d0421006e0db801a8167015c01a802500ae009c6cf40b180160b4a02bc07d00ae190c1bf80b10c1e0c2c176912f0cd6001c00183d1019a14ac58c40b1860609a45cd40798032031202bc05700da01e4057c30b0ac2023405980b10e160acc3738487169a1dd407782230e39015e05787b30616)) (q (ReplayFast.packedGroup 6 0x4a006c06d0012015c00080070c2203ac03b400b8002002430882c08013001403680090142006a004c001000e002416c808a801301b4002809d0002001c34e809700d5001e03680b88003003c004800b002e0044000808d0b8a07e413f873300da00540cc80450e1601f436d80490a0e14bc2cf8005142e1af437b8361047a1e9c3f0840f000e071400684850b85001e158802302ae3d92000c001062a1cc418340018032066400883d3000e183c0ef81f303ca000400e81b1002a0dd403681a30e161b6c024825d076100760d386610bca196200cc0070022066430781df03ca07cc0008398800f0054003839f075a01b430789cf01d21aea003c00700221cc413c40178426090a00ac015000e007430780fd06320c4410a80a8802b012c058807f061e0a7403c400f8012002c00780a7002a01b4014809a802b002c05380150d3a01c200ac00900160664053869d1be1003e053806d001e01f4578400f8c1e0b04838400b801600240368057206200b402b800f0165004e02b8e5f0023006403d400b8012002c03e803e80170024005801100ae1a7401480388017002c00e802a801700443d980570616002c02c83610076001405590d7081e15c43ee8f951c8642d453c401180ae01f4023801100da001402b860f0616002c3d980d1208601647328f911da60d84073401180ae011c0368057005201da004c00500da002400f8013002201ac00a8c9101150056002806d0012007c00a80471fa23f6423b8011002601ac0178085097a10bc20587dd0e8e42d43ca80d908ba393c2b2804f070218ec047401580da0014009801f00220184035401380da007c0048f7700da0014004809d003e00440358fd11fb213ec02385711702124c3f887f50a0e02fc3b6873701fe0c341b08a79028a393c0b5801700d1004603680dc801302240318004800f08d4002c00500860024002800701020044026800700ae3fd46e280410029004608a806d000a001c02b800900a60d12006c06d1c2211dc7034009804a00160028011007a01bc03d800d00121a7405380351db6183c188831901510026008807b00de001402b803d0012021c72e400d802200340378005007a004c01f869d0061004e01e80090a1a004403d802f002639142498e74802700f4004850d002200bc23c80130d3a435c2b88f9880270024008806f000a015c05380b4800b01b4002805500e9004600980110066015c028803d0d3a025480a405180da00cc0338010806700443098005016e030a009c0110c2600f4002801d0d3a02dc7ee82ab0db203fc18687ca802301b40028013003a00441a08074802700140098057002a04e47f4401380da001403a8013003200cc01e80a70d3a01ca019c06d000a01d401e800901223b2c6e98e5d0a1a0a943f1869d202a1ecc80f8f89090a00ca01ec06d000a3f8c02b901b0c1e024c02f400980da002401e806d000a00247f190590c22015c049901a801300240028fdf00ae405c34e80a720950026306800500a200240564051818e0142018c0a70061014601080570d3a00ac80a400980da00140668074800b01b40e1801f009a000e27d8047018a0014004800300b500160048005008e01443068257056a02bc04c87f3014a2a5c05e81b70e121aec25382e10d821afc21688430ded01460028083008d00260038003202e183407580e28007000c00380091cba001c798804b01c100260e1825700a2017405184fb008e00245c087f3015d028e02e8c9100ba014412b89d100c20bc402384770076464a02ec05104ae000c34e8e5f00ba13ec02384770546028a028c06d0006070c73280bb204e017402881bf1bb641144178339208102ee03680031cca02ec02381c700ed02ee12b824d015f1e3c3d381cf015e08ea001c4fb008e02d40018082816b01b4003808720350246003901c80771434048803a812b01b400f8217033e07dc56f81eb09c60cb419a83f5062a0b341fe809480ff00741f78313031201fa057c2f106c20162054c15900fd029e03680ba812b075c1064079836201e2035c01b1f9d016e053903480a701340034025804a001e89b860f000e00de036801e804f0084015400780a62ec4023803700b601ac00482350286001c013803b0a1a124c0624053804e02540294027804e00da035c03700d6009a051cdd510d240a2035c37d00a70204029403b80763b5a01bcbb1008e016c021803680b701b40e1802700b601ac0514003800602ba051c0030169010600180408133000c0ea408f8006046a046c003224900ae001802a80ff000c2b7407b80060b2a037c003058901a6001810c801b000c006405980060bb2025c0030575011630780a2807f015c02340338e9601ba017c003011d009e1a380030d3a0a047e7400f80060702005c003028d001e80b804300da0302001c0030d3a00ba001c007001e000c02b804a8007002c0038027205201fc00140278066000e007800b005e053c27580070006412c83a801b011a090400f400f805e053c2758007001e009c01f80db011900fe01980070016003c8148027009a3fc2013c00b001e001c02b89ff2051003e01784eb00f5002e0078007005e13ac01f800b00d2053c7f58027011a024c0118058807f01a40138613000e00fc03f8fcf008e0114003802f09d6058406a403f807e01fe01784eb0171) (q (ReplayFast.packedGroup 1 0x2002c037038600060028001000e003434e800900ae009c0878ecd001e397c005803f004240ac04f802f1f15003e00680090002001c032869d004e) (ReplayFast.packedGroup 0 0x3009a0002001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37114 : (runProg 6 (evenMask 217) (s37114,get4 s37114 0) p37114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 12] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 12] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h71 h75 h99 h115 h118 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u71 Z300 71)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37114 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z7539,(R u65 Z20 65)⟩,⟨Z992,Z4965,Z992,Z992⟩,⟨(R u96 Z1657 96),Z5963,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2510 113),Z6842,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z4010,Z7708,Z285⟩,⟨Z1159,Z5189,Z1159,Z1159⟩,⟨Z1937,(R Z6235 u75 75),Z1937,Z1937⟩,⟨Z2843,(R Z6987 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z504,Z4294,Z504,Z504⟩,⟨(R u122 Z1337 122),Z5363,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6421,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3180 u58 58) u61 61),Z7266,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z704,Z4733,Z704,Z704⟩,⟨(R u125 Z1511 125),Z5624,(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u125 Z2338 125),(R Z6726 u118 118),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3464,Z7404,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,Z7574,(R u65 Z71 65)⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨(R Z1761 u97 97),Z6000,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6905,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z335 71),Z4086,(R Z7803 u118 118),(R u71 Z335 71)⟩,⟨(R u71 Z1190 71),Z5232,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R Z1975 u118 118),(R Z6278 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u122 Z2983 122),(R Z7180 u75 75),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z567,Z4362,Z567,Z567⟩,⟨Z1371,Z5423,Z1371,Z1371⟩,⟨(R u122 Z2172 122),Z6470,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7308 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z747,Z4766,Z747,Z747⟩,⟨(R u96 Z1548 96),Z5760,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R Z6769 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3517,Z7428,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z185,Z3837,Z7612,Z185⟩,⟨Z1072,Z5083,Z1072,Z1072⟩,⟨(R u99 Z1847 99),Z6050,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6932,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R u71 Z386 71),Z4154,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u96 Z1229 96),Z5266,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6325,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3035 123),Z7207,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z628,Z4462,Z628,Z628⟩,⟨(R u32 Z1424 32),Z5477,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z6518,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R Z7333 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4809,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1579 32),Z5810,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z6793,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3572,(R Z7463 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3877,Z7660,(R u65 Z238 65)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨Z1899,Z6186,Z1899,Z1899⟩,⟨(R (R Z2808 u51 51) u53 53),Z6961,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4222,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1281,Z5308,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6372,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u125 Z3134 125),Z7231,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z665,Z4614,Z665,Z665⟩,⟨Z1466,Z5547,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6630,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3433,(R Z7358 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z932,Z4919,Z932,Z932⟩,⟨(R u32 Z1632 32),Z5864,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z6814,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3639,Z7504,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,Z7546,(R u65 Z29 65)⟩,⟨Z1005,Z4985,Z1005,Z1005⟩,⟨(R (R Z1733 u33 33) u50 50),Z5970,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z4030,(R Z7718 u118 118),Z290⟩,⟨Z1170,Z5209,Z1170,Z1170⟩,⟨Z1950,(R Z6248 u75 75),Z1950,Z1950⟩,⟨Z2862,Z6995,Z2862,Z2862⟩⟩,⟨⟨Z508,Z4314,Z508,Z508⟩,⟨Z1341,Z5381,Z1341,Z1341⟩,⟨Z2138,Z6427,Z2138,Z2138⟩,⟨(R u125 (R u122 Z3190 122) 125),Z7274,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z714,Z4750,Z714,Z714⟩,⟨(R u32 Z1520 32),Z5658,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,Z6751,Z2343,Z2343⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7582,Z141⟩,⟨Z1036,Z5060,Z1036,Z1036⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6008,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2671,(R Z6912 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z4106,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1196,Z5242,Z1196,Z1196⟩,⟨(R (R Z2002 u7 7) u35 35),Z6300,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R u122 Z2988 122),(R Z7184 u75 75),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z588,Z4398,Z588,Z588⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨Z2180,Z6478,Z2180,Z2180⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7313 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4775,Z777,Z777⟩,⟨(R u96 Z1558 96),Z5786,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R (R Z6774 u75 75) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3525,Z7436,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3859,Z7619,(R Z189 u67 67)⟩,⟨Z1091,Z5098,Z1091,Z1091⟩,⟨(R u99 Z1852 99),Z6064,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2749,Z6938,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1238 96),Z5281,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R Z6330 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7211,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z645,Z4510,Z645,Z645⟩,⟨(R u32 Z1431 32),Z5490,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z6544,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R (R Z7338 u75 75) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4854,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1599 96),Z5814,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z6798,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z262,Z3881,Z7667,Z262⟩,⟨Z1126,Z5152,Z1126,Z1126⟩,⟨(R Z1918 u97 97),Z6196,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2817,Z6967,Z2817,Z2817⟩⟩,⟨⟨Z488,Z4242,Z488,Z488⟩,⟨(R Z1302 u121 121),Z5317,(R Z1302 u121 121),(R Z1302 u121 121)⟩,⟨Z2079,(R Z6382 u118 118),Z2079,Z2079⟩,⟨(R u125 Z3141 125),Z7238,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z669,Z4674,Z669,Z669⟩,⟨Z1483,Z5557,Z1483,Z1483⟩,⟨Z2304,Z6638,Z2304,Z2304⟩,⟨Z3439,(R Z7373 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z941,Z4926,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5870,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z6822,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,Z7508,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3758,Z7553,(R u65 Z63 65)⟩,⟨Z1016,Z5022,Z1016,Z1016⟩,⟨Z1749,Z5982,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6864 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z4050,(R Z7743 u118 118),Z295⟩,⟨(R u71 Z1177 71),Z5218,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1957,(R Z6256 u75 75),Z1957,Z1957⟩,⟨Z2876,(R Z7017 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u3 Z517 3),Z4330,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u122 Z1348 122),Z5393,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2159 u58 58),Z6436,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7296 u75 75),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z718,Z4756,Z718,Z718⟩,⟨(R u32 Z1530 32),Z5743,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z6757,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3496,Z7416,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3820,Z7590,Z160⟩,⟨Z1040,Z5066,Z1040,Z1040⟩,⟨Z1830,Z6034,Z1830,Z1830⟩,⟨(R Z2675 u115 115),(R Z6920 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,⟨(R u32 Z1209 32),Z5253,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2014 99),Z6306,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u122 Z2992 122),Z7192,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z612 u75 75),Z4426,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u123 Z1399 123),Z5459,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨Z3318,(R Z7320 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4782,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1570,Z5793,Z1570,Z1570⟩,⟨(R u112 Z2390 112),Z6781,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3536,Z7440,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7637,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1099,Z5116,Z1099,Z1099⟩,⟨Z1860,Z6076,Z1860,Z1860⟩,⟨(R (R Z2756 u50 50) u53 53),Z6948,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1245 96),Z5288,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6352,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7219,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z651,Z4546,Z651,Z651⟩,⟨(R u96 Z1445 96),Z5503,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z6602,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3395,(R Z7346 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z920,Z4900,Z920,Z920⟩,⟨(R u96 Z1603 96),Z5835,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),Z6802,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,Z7491,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3886,Z7689,(R (R Z270 u2 2) u5 5)⟩,⟨Z1138,Z5164,Z1138,Z1138⟩,⟨(R Z1923 u97 97),Z6210,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2833,Z6975,Z2833,Z2833⟩⟩,⟨⟨Z495,Z4262,Z495,Z495⟩,⟨Z1307,Z5324,Z1307,Z1307⟩,⟨(R u57 Z2089 57),Z6404,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u125 Z3151 125),(R Z7243 u118 118),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨Z1500,Z5583,Z1500,Z1500⟩,⟨Z2313,(R Z6676 u118 118),Z2313,Z2313⟩,⟨Z3452,(R (R Z7383 u75 75) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4937,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5887,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),Z6829,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3666,Z7516,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3762,Z7570,(R u65 Z67 65)⟩,⟨Z1021,Z5048,Z1021,Z1021⟩,⟨Z1756,Z5987,Z1756,Z1756⟩,⟨Z2647,(R Z6874 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z299,Z4070,(R Z7754 u118 118),Z299⟩,⟨Z1185,Z5224,Z1185,Z1185⟩,⟨(R Z1971 u118 118),(R Z6270 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2891,(R Z7175 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z522,Z4346,Z522,Z522⟩,⟨(R u122 Z1353 122),Z5415,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2168 122),Z6462,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z7301 u75 75),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨Z723,Z4762,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5749,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z6765 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z181,Z3827,Z7605,Z181⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5070,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u35 35),Z6042,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2679 u115 115),(R Z6925 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u71 Z380 71),Z4138,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u32 Z1216 32),Z5262,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2020 99),Z6318,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7202,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z617,Z4446,Z617,Z617⟩,⟨Z1413,Z5472,Z1413,Z1413⟩,⟨(R u123 Z2227 123),Z6510,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3331,(R Z7325 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4802,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1575 32),Z5804,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z6786,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R Z7448 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,Z7645,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,Z5138,Z1104,Z1104⟩,⟨(R (R Z1892 u33 33) u53 53),Z6088,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2795,(R Z6954 u118 118),Z2795,Z2795⟩⟩,⟨⟨Z471,Z4202,Z471,Z471⟩,⟨(R u57 Z1258 57),Z5304,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2064 112),Z6360,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7223,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z656,Z4594,Z656,Z656⟩,⟨(R u96 Z1452 96),Z5507,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6610 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3417,(R Z7354 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z924,Z4906,Z924,Z924⟩,⟨(R u96 Z1607 96),Z5852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),Z6810,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3632,(R Z7496 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z281,Z3990,Z7693,Z281⟩,⟨(R Z1145 u118 118),Z5184,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1931,Z6218,Z1931,Z1931⟩,⟨(R Z2838 u115 115),Z6982,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z500,Z4278,Z500,Z500⟩,⟨(R Z1330 u58 58),Z5336,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2113,Z6408,Z2113,Z2113⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7251,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z694,Z4718,Z694,Z694⟩,⟨(R u125 Z1507 125),Z5602,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u125 Z2329 125),Z6718,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3458,Z7399,Z3458,Z3458⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4957,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u96 Z1653 96),(R Z5934 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z6834 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3677,Z7524,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7540,(R u65 Z21 65)⟩,⟨Z993,Z4979,Z993,Z993⟩,⟨(R u96 Z1658 96),(R Z5965 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2517 113),(R Z6843 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z4014,Z7712,Z287⟩,⟨Z1161,Z5191,Z1161,Z1161⟩,⟨Z1941,(R Z6238 u75 75),Z1941,Z1941⟩,⟨Z2844,Z6988,Z2844,Z2844⟩⟩,⟨⟨Z505,Z4298,Z505,Z505⟩,⟨Z1338,Z5368,Z1338,Z1338⟩,⟨(R (R Z2134 u97 97) u121 121),Z6424,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7267 u118 118),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z705,Z4736,Z705,Z705⟩,⟨(R u125 Z1512 125),Z5648,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2339,(R Z6748 u75 75),Z2339,Z2339⟩,⟨Z3465,Z7405,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3800,Z7578,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1028,Z5054,Z1028,Z1028⟩,⟨(R Z1762 u97 97),Z6002,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6906,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z336 71),Z4094,(R Z7818 u118 118),(R u71 Z336 71)⟩,⟨(R u71 Z1191 71),Z5235,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R Z1976 u118 118),(R Z6280 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u122 Z2984 122),(R Z7181 u75 75),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z569,Z4366,Z569,Z569⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨(R u122 Z2176 122),Z6472,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7309 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z748 u7 7),Z4767,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1549 96),Z5783,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R Z6771 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3519,(R Z7429 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z186,Z3841,(R Z7613 u118 118),Z186⟩,⟨Z1077,Z5087,Z1077,Z1077⟩,⟨(R u99 Z1848 99),Z6054,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u125 (R u113 Z2725 113) 125),Z6933,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z391,Z4158,Z391,Z391⟩,⟨(R u96 Z1232 96),Z5267,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6326,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3044 123),Z7208,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z634,Z4474,Z634,Z634⟩,⟨(R u32 Z1425 32),Z5478,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z6520,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,(R Z7335 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z883,Z4812,Z883,Z883⟩,⟨(R u32 Z1580 32),Z5811,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z6794,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3575,Z7464,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3878,Z7661,(R u65 Z239 65)⟩,⟨Z1119,Z5145,Z1119,Z1119⟩,⟨Z1900,Z6188,Z1900,Z1900⟩,⟨(R (R Z2809 u51 51) u53 53),Z6963,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4230,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1283,Z5309,Z1283,Z1283⟩,⟨(R u112 Z2073 112),Z6374,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 Z3135 125),Z7232,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z666,Z4618,Z666,Z666⟩,⟨Z1471,Z5548,Z1471,Z1471⟩,⟨(R u112 Z2287 112),Z6632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3434,(R Z7370 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z933,Z4920,Z933,Z933⟩,⟨(R u32 Z1642 32),Z5865,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),Z6818,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3641,Z7505,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7547 u118 118),(R u65 Z31 65)⟩,⟨Z1010,Z4993,Z1010,Z1010⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5974,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2552 113),(R Z6858 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z4034,Z7719,Z291⟩,⟨(R Z1172 u7 7),Z5211,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1951,(R Z6250 u75 75),Z1951,Z1951⟩,⟨Z2864,(R Z6996 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z509,Z4318,Z509,Z509⟩,⟨(R u122 Z1342 122),Z5386,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2141,(R Z6430 u118 118),Z2141,Z2141⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7293 u75 75),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z715,Z4751,Z715,Z715⟩,⟨(R u32 Z1521 32),Z5676,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,Z6752,Z2348,Z2348⟩,⟨Z3491,Z7412,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3816,(R Z7583 u118 118),(R u3 Z146 3)⟩,⟨Z1037,Z5061,Z1037,Z1037⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6010 u118 118),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2672,(R Z6917 u75 75),Z2672,Z2672⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z4110,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨Z1201,Z5243,Z1201,Z1201⟩,⟨(R u99 Z2004 99),Z6302,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u122 Z2989 122),Z7188,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z590,Z4406,Z590,Z590⟩,⟨(R u123 Z1390 123),Z5450,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u122 Z2181 122),Z6480,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7314 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4776,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1559 96),Z5787,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z6775 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3528,Z7437,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3860,Z7633,(R Z190 u67 67)⟩,⟨Z1093,Z5100,Z1093,Z1093⟩,⟨(R u99 Z1853 99),Z6070,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2750,Z6939,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1241 96),Z5282,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R Z6332 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7215,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z647,Z4518,Z647,Z647⟩,⟨(R u32 Z1432 32),Z5493,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z6548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,(R Z7339 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4871,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5815,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),Z6799,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3614,(R Z7474 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z3883,(R Z7668 u118 118),Z263⟩,⟨Z1127,Z5156,Z1127,Z1127⟩,⟨(R Z1919 u97 97),Z6202,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2821,Z6971,Z2821,Z2821⟩⟩,⟨⟨Z489,Z4246,Z489,Z489⟩,⟨(R Z1304 u121 121),Z5318,(R Z1304 u121 121),(R Z1304 u121 121)⟩,⟨Z2083,(R Z6384 u118 118),Z2083,Z2083⟩,⟨(R u125 Z3145 125),Z7240,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z671,Z4678,Z671,Z671⟩,⟨(R Z1489 u61 61),Z5558,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2306,Z6640,Z2306,Z2306⟩,⟨Z3441,(R Z7377 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u3 Z942 3),Z4928,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1646 96),Z5871,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z6823,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3661,Z7512,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7557 u118 118),(R u65 Z64 65)⟩,⟨Z1017,Z5025,Z1017,Z1017⟩,⟨Z1750,Z5984,Z1750,Z1750⟩,⟨Z2628,Z6865,Z2628,Z2628⟩⟩,⟨⟨Z296,Z4058,Z7748,Z296⟩,⟨(R u71 Z1180 71),Z5220,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1959,(R Z6262 u75 75),Z1959,Z1959⟩,⟨(R Z2887 u118 118),(R Z7022 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨Z1350,Z5412,Z1350,Z1350⟩,⟨(R Z2162 u58 58),Z6450,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7297 u75 75),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z719,Z4757,Z719,Z719⟩,⟨(R u32 Z1531 32),Z5744,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6758,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3823,Z7591,Z161⟩,⟨Z1041,Z5067,Z1041,Z1041⟩,⟨Z1832,Z6035,Z1832,Z1832⟩,⟨(R Z2676 u115 115),(R Z6921 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z377 u7 7),Z4126,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u32 Z1210 32),Z5258,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2015 99),Z6307,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7194,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R Z613 u75 75),Z4430,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u123 Z1401 123),Z5460,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u99 Z2217 99),Z6504,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3320,(R Z7321 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4783,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1572,Z5794,Z1572,Z1572⟩,⟨Z2399,Z6782,Z2399,Z2399⟩,⟨Z3540,Z7445,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R Z7638 u118 118),(R u65 Z225 65)⟩,⟨Z1100,Z5122,Z1100,Z1100⟩,⟨Z1870,Z6080,Z1870,Z1870⟩,⟨(R (R Z2757 u50 50) u53 53),Z6949,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z452 65),Z4190,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1247 96),Z5293,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6354,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7220,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z652,Z4566,Z652,Z652⟩,⟨(R u96 Z1446 96),Z5504,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6604,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3397,(R Z7347 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z921,Z4901,Z921,Z921⟩,⟨(R u96 Z1604 96),Z5837,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),Z6806,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,Z7493,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3974,Z7690,(R (R Z272 u2 2) u5 5)⟩,⟨Z1142,Z5173,Z1142,Z1142⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨(R Z2834 u115 115),Z6976,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z497,Z4266,Z497,Z497⟩,⟨Z1312,Z5325,Z1312,Z1312⟩,⟨(R u57 Z2095 57),Z6405,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7244,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z680,Z4706,Z680,Z680⟩,⟨(R u125 Z1501 125),Z5584,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R Z2318 u61 61),Z6714,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3454,(R Z7384 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z967,Z4945,Z967,Z967⟩,⟨(R u96 Z1650 96),Z5895,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z6831,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R Z7517 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3763,Z7571,(R u65 Z68 65)⟩,⟨Z1022,Z5050,Z1022,Z1022⟩,⟨Z1757,Z5988,Z1757,Z1757⟩,⟨Z2648,(R Z6901 u75 75),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z329 71),Z4074,Z7797,(R u71 Z329 71)⟩,⟨(R u71 Z1186 71),Z5227,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1972,(R Z6272 u75 75),Z1972,Z1972⟩,⟨(R Z2892 u118 118),(R Z7176 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u3 Z529 3),Z4350,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1354,Z5416,Z1354,Z1354⟩,⟨Z2169,Z6464,Z2169,Z2169⟩,⟨(R u125 (R u123 Z3250 123) 125),(R (R Z7302 u75 75) u118 118),(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z736,Z4763,Z736,Z736⟩,⟨(R u32 Z1535 32),Z5752,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R Z6766 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3509,Z7424,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z182,Z3828,Z7606,Z182⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5071,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1844,Z6044,Z1844,Z1844⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6926 u75 75),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R u71 Z382 71),Z4142,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1218 32),Z5263,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6320,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7203,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u32 Z1414 32),Z5474,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 (R u99 Z2229 99) 123),Z6512,(R u123 (R u99 Z2229 99) 123),(R u123 (R u99 Z2229 99) 123)⟩,⟨Z3333,(R Z7326 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4804,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1576 32),Z5807,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z6787,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3563,Z7449,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7646,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5139,Z1105,Z1105⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6170 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2796,Z6955,Z2796,Z2796⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨(R u57 Z1261 57),Z5305,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2065 112),Z6362,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7227,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z657,Z4602,Z657,Z657⟩,⟨(R u96 Z1456 96),Z5508,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z6612 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3418,(R Z7355 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z926,Z4910,Z926,Z926⟩,⟨(R u96 Z1608 96),Z5854,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),Z6811,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3633,Z7497,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z282,Z3998,Z7705,Z282⟩,⟨(R Z1146 u118 118),Z5185,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1932,Z6220,Z1932,Z1932⟩,⟨(R Z2839 u115 115),Z6984,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z501,Z4282,Z501,Z501⟩,⟨(R Z1333 u58 58),Z5337,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2116,Z6412,Z2116,Z2116⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7252 u118 118),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨(R u125 Z1508 125),Z5603,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u125 Z2331 125),Z6720,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3460,Z7400,Z3460,Z3460⟩⟩,⟨⟨Z989,Z4961,Z989,Z989⟩,⟨(R u96 Z1654 96),Z5954,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),Z6835,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3682,Z7525,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7541 u118 118),(R u65 Z22 65)⟩,⟨Z999,Z4980,Z999,Z999⟩,⟨Z1712,(R Z5966 u75 75),Z1712,Z1712⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z6844,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z288,Z4018,(R Z7713 u118 118),Z288⟩,⟨Z1163,Z5192,Z1163,Z1163⟩,⟨Z1943,(R Z6242 u75 75),Z1943,Z1943⟩,⟨Z2853,Z6993,Z2853,Z2853⟩⟩,⟨⟨Z506,Z4302,Z506,Z506⟩,⟨Z1339,Z5369,Z1339,Z1339⟩,⟨(R (R Z2135 u97 97) u121 121),Z6425,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3182 u61 61),Z7272,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z706,Z4740,Z706,Z706⟩,⟨Z1513,Z5649,Z1513,Z1513⟩,⟨(R u125 Z2340 125),Z6749,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3467,(R Z7406 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3810,Z7580,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨(R Z1763 u97 97),Z6004,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2669,Z6907,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z342 71),Z4098,Z7819,(R u71 Z342 71)⟩,⟨(R u71 Z1193 71),Z5236,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨(R u122 Z2985 122),(R Z7182 u75 75),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z574,Z4370,Z574,Z574⟩,⟨Z1374,Z5429,Z1374,Z1374⟩,⟨Z2177,(R Z6474 u118 118),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7310 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z749 u7 7),Z4769,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1556 96),Z5784,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z6772 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3521,Z7430,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z7614,Z187⟩,⟨Z1083,Z5093,Z1083,Z1083⟩,⟨(R u99 Z1850 99),Z6056,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2726 113),Z6934,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z4162,Z398,Z398⟩,⟨(R u96 Z1235 96),Z5272,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6327,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7209,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4478,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1426 32),Z5479,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),Z6540,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R Z7336 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z894,Z4827,Z894,Z894⟩,⟨(R u32 Z1581 32),Z5812,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z6795,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3589,Z7468,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3879,(R Z7662 u118 118),Z247⟩,⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z1906,Z6190,Z1906,Z1906⟩,⟨(R (R Z2810 u51 51) u53 53),Z6964,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4234,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1286,Z5310,Z1286,Z1286⟩,⟨(R u112 Z2074 112),Z6376,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3139 125),(R Z7233 u118 118),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z667,Z4646,Z667,Z667⟩,⟨Z1474,Z5555,Z1474,Z1474⟩,⟨Z2295,(R Z6634 u118 118),Z2295,Z2295⟩,⟨Z3436,(R Z7371 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z934,Z4923,Z934,Z934⟩,⟨(R u96 Z1643 96),Z5868,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z6819,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3656,Z7506,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3741,Z7548,(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1014,Z5007,Z1014,Z1014⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5977,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6859,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z293,Z4038,Z7741,Z293⟩,⟨(R Z1173 u7 7),Z5213,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1954,(R Z6252 u75 75),Z1954,Z1954⟩,⟨Z2865,Z7009,Z2865,Z2865⟩⟩,⟨⟨Z510,Z4322,Z510,Z510⟩,⟨(R u122 Z1343 122),Z5388,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨Z2145,(R Z6432 u118 118),Z2145,Z2145⟩,⟨(R u122 Z3203 122),(R Z7294 u75 75),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z716,Z4753,Z716,Z716⟩,⟨(R u32 Z1522 32),Z5724,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z6753,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3493,Z7413,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3817,Z7584,Z158⟩,⟨Z1038,Z5062,Z1038,Z1038⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6012 u118 118),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2673,(R Z6918 u75 75),Z2673,Z2673⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z4114,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u32 Z1203 32),Z5247,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2009 99),Z6304,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u122 Z2990 122),Z7189,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z591,Z4410,Z591,Z591⟩,⟨(R u123 Z1395 123),Z5454,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 Z2182 122),Z6494,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7315 u75 75) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z6779,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3531,Z7438,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3861,Z7635,(R Z191 u67 67)⟩,⟨Z1094,Z5101,Z1094,Z1094⟩,⟨(R u99 Z1854 99),Z6072,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2754,(R Z6941 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1242 96),Z5284,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z6334,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,Z7216,Z3052,Z3052⟩⟩,⟨⟨Z648,Z4530,Z648,Z648⟩,⟨(R u96 Z1440 96),Z5499,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6552 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3393,(R Z7343 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4874,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1601 96),Z5816,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),Z6800,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,Z7489,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z3884,Z7669,Z267⟩,⟨Z1129,Z5161,Z1129,Z1129⟩,⟨(R Z1920 u97 97),Z6206,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2822,Z6972,Z2822,Z2822⟩⟩,⟨⟨Z491,Z4254,Z491,Z491⟩,⟨(R Z1305 u121 121),Z5320,(R Z1305 u121 121),(R Z1305 u121 121)⟩,⟨Z2084,Z6388,Z2084,Z2084⟩,⟨(R u125 Z3146 125),Z7241,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z676,Z4682,Z676,Z676⟩,⟨Z1497,Z5581,Z1497,Z1497⟩,⟨Z2308,(R Z6656 u118 118),Z2308,Z2308⟩,⟨Z3446,(R (R Z7378 u75 75) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u3 Z944 3),Z4932,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1647 96),Z5872,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z6824 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3663,Z7514,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3760,Z7567,(R u65 Z65 65)⟩,⟨Z1018,Z5026,Z1018,Z1018⟩,⟨Z1751,Z5985,Z1751,Z1751⟩,⟨Z2645,(R Z6869 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z297,Z4062,(R Z7749 u118 118),Z297⟩,⟨Z1181,Z5221,Z1181,Z1181⟩,⟨Z1963,(R Z6266 u75 75),Z1963,Z1963⟩,⟨(R Z2888 u118 118),(R Z7173 u75 75),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z519,Z4338,Z519,Z519⟩,⟨(R u122 Z1351 122),Z5413,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2165 122),Z6452,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3236 u59 59),(R Z7299 u75 75),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z720,Z4759,Z720,Z720⟩,⟨(R u32 Z1532 32),Z5745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R Z6759 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3500,(R Z7418 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z179,Z3824,(R Z7592 u118 118),Z179⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨(R Z2677 u115 115),(R Z6922 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R Z378 u7 7),Z4130,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u32 Z1212 32),Z5259,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6308,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7196,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R Z614 u75 75),Z4434,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u123 Z1404 123),Z5464,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 (R u99 Z2223 99) 123),Z6506,(R u123 (R u99 Z2223 99) 123),(R u123 (R u99 Z2223 99) 123)⟩,⟨Z3322,(R Z7322 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4795,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1573 32),Z5798,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨Z3553,Z7446,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,Z7639,(R u65 Z226 65)⟩,⟨Z1101,Z5127,Z1101,Z1101⟩,⟨Z1871,(R Z6082 u118 118),Z1871,Z1871⟩,⟨(R (R Z2759 u50 50) u53 53),Z6951,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z455 u75 75),Z4194,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨(R u112 Z2058 112),Z6356,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u59 59),Z7221,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z653,Z4574,Z653,Z653⟩,⟨(R u96 Z1450 96),Z5505,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6606,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3399,(R (R Z7348 u75 75) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z922,Z4903,Z922,Z922⟩,⟨(R u96 Z1605 96),Z5848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),Z6807,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z276,Z3978,Z7691,Z276⟩,⟨(R Z1143 u118 118),Z5177,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1927,(R Z6214 u118 118),Z1927,Z1927⟩,⟨(R Z2835 u115 115),(R Z6977 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z498,Z4270,Z498,Z498⟩,⟨Z1315,Z5326,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),Z6406,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7249,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R u125 Z1502 125),Z5586,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2319 u61 61),(R Z6715 u75 75),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3455,(R (R Z7388 u75 75) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4948,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u96 Z1651 96),Z5922,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z6832,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,Z7518,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3764,Z7572,(R u65 Z69 65)⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨(R Z1759 u97 97),Z5992,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6903,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z330 71),Z4078,(R Z7798 u118 118),(R u71 Z330 71)⟩,⟨Z1187,Z5230,Z1187,Z1187⟩,⟨(R Z1973 u118 118),(R (R Z6274 u75 75) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7177 u75 75),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨(R u122 Z2170 122),Z6466,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u125 Z3252 125),(R Z7303 u75 75),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z737,Z4764,Z737,Z737⟩,⟨(R u96 Z1546 96),Z5757,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z6767 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,Z7426,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z183,Z3829,(R Z7607 u118 118),Z183⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5072,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u99 Z1845 99),Z6046,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2719 113),(R (R Z6927 u75 75) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u71 Z383 71),Z4146,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1219 32),Z5264,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6322,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u123 Z3031 123),Z7204,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z621,Z4454,Z621,Z621⟩,⟨(R u32 Z1418 32),Z5475,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 (R u99 Z2232 99) 123),(R Z6514 u118 118),(R u123 (R u99 Z2232 99) 123),(R u123 (R u99 Z2232 99) 123)⟩,⟨Z3335,(R (R Z7327 u75 75) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4806,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1577 32),Z5808,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z6788 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,Z7461,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R Z7647 u118 118),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5141,Z1108,Z1108⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6174,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2797,Z6959,Z2797,Z2797⟩⟩,⟨⟨Z475,Z4210,Z475,Z475⟩,⟨(R u57 Z1267 57),Z5306,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2067 112),Z6364,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7228,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z660,Z4606,Z660,Z660⟩,⟨(R u96 Z1457 96),Z5529,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6614,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3420,(R Z7356 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z927,Z4912,Z927,Z927⟩,⟨(R u32 Z1628 32),Z5857,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),Z6812,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3635,Z7501,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z283,Z4002,Z7706,Z283⟩,⟨(R Z1147 u118 118),Z5186,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1934,(R Z6233 u75 75),Z1934,Z1934⟩,⟨Z2840,Z6985,Z2840,Z2840⟩⟩,⟨⟨Z502,Z4286,Z502,Z502⟩,⟨Z1335,Z5343,Z1335,Z1335⟩,⟨Z2122,Z6418,Z2122,Z2122⟩,⟨Z3158,Z7253,Z3158,Z3158⟩⟩,⟨⟨Z697,Z4726,Z697,Z697⟩,⟨Z1509,Z5621,Z1509,Z1509⟩,⟨(R u125 Z2333 125),Z6724,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3462,Z7401,Z3462,Z3462⟩⟩,⟨⟨Z990,Z4962,Z990,Z990⟩,⟨(R u96 Z1655 96),Z5955,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z6840,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3684,(R Z7526 u118 118),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7542,(R u65 Z28 65)⟩,⟨Z1004,Z4982,Z1004,Z1004⟩,⟨Z1723,(R Z5967 u75 75),Z1723,Z1723⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6856,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z289,Z4026,Z7714,Z289⟩,⟨(R Z1169 u7 7),Z5203,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1946,(R Z6246 u75 75),Z1946,Z1946⟩,⟨Z2861,Z6994,Z2861,Z2861⟩⟩,⟨⟨Z507,Z4306,Z507,Z507⟩,⟨(R u122 Z1340 122),Z5370,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨(R Z3184 u58 58),(R Z7273 u118 118),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z707,Z4742,Z707,Z707⟩,⟨Z1519,Z5652,Z1519,Z1519⟩,⟨(R u125 Z2341 125),Z6750,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3488,Z7407,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3811,Z7581,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1031,Z5058,Z1031,Z1031⟩,⟨(R u99 Z1796 99),Z6005,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2670,Z6909,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z4102,(R Z7823 u118 118),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u71 Z1194 71),Z5241,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2001 u7 7),Z6298,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u122 Z2987 122),(R (R Z7183 u75 75) u118 118),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z580,Z4386,Z580,Z580⟩,⟨(R Z1383 u59 59),Z5430,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u122 Z2179 122),(R Z6476 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7312 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z4773,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R Z6773 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3524,Z7434,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3858,(R Z7618 u118 118),(R Z188 u67 67)⟩,⟨Z1089,Z5097,Z1089,Z1089⟩,⟨(R u99 Z1851 99),Z6062,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2748,Z6935,Z2748,Z2748⟩⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,⟨(R u96 Z1236 96),Z5278,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z6328,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7210 u118 118),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4490,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1430 32),Z5480,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z6542,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7337 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4850,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1582 32),Z5813,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z6796,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3591,(R Z7469 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z261,Z3880,Z7663,Z261⟩,⟨Z1122,Z5147,Z1122,Z1122⟩,⟨Z1911,Z6192,Z1911,Z1911⟩,⟨(R Z2811 u53 53),(R Z6966 u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z486,Z4238,Z486,Z486⟩,⟨Z1292,Z5312,Z1292,Z1292⟩,⟨(R u112 Z2076 112),Z6380,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3140 125),Z7234,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z668,Z4666,Z668,Z668⟩,⟨Z1480,Z5556,Z1480,Z1480⟩,⟨Z2300,(R Z6636 u118 118),Z2300,Z2300⟩,⟨Z3437,(R (R Z7372 u75 75) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z936,Z4924,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5869,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z6821,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R Z7507 u118 118),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7552 u118 118),(R u65 Z62 65)⟩,⟨Z1015,Z5017,Z1015,Z1015⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5978,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6863,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z294,Z4042,Z7742,Z294⟩,⟨Z1175,Z5217,Z1175,Z1175⟩,⟨Z1955,(R Z6254 u75 75),Z1955,Z1955⟩,⟨Z2866,Z7016,Z2866,Z2866⟩⟩,⟨⟨Z511,Z4326,Z511,Z511⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨Z2154,Z6434,Z2154,Z2154⟩,⟨Z3211,(R Z7295 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z717,Z4755,Z717,Z717⟩,⟨(R u32 Z1523 32),Z5733,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z6756,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3495,Z7415,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3818,Z7589,Z159⟩,⟨Z1039,Z5064,Z1039,Z1039⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨Z2674,(R Z6919 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z4118,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u32 Z1206 32),Z5249,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6305,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u122 Z2991 122),Z7190,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z605,Z4422,Z605,Z605⟩,⟨Z1397,Z5455,Z1397,Z1397⟩,⟨Z2184,Z6496,Z2184,Z2184⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7316 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4780,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1561 96),Z5792,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z6780,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3533,(R Z7439 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3862,Z7636,(R Z192 u67 67)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨Z1856,Z6074,Z1856,Z1856⟩,⟨(R (R Z2755 u50 50) u53 53),Z6946,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z449 65),Z4182,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1244 96),Z5287,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6336,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7217,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z650,Z4534,Z650,Z650⟩,⟨(R u96 Z1444 96),Z5501,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6556,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3394,(R Z7345 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4875,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z5834,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R Z6801 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3885,(R Z7673 u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨Z1133,Z5163,Z1133,Z1133⟩,⟨(R Z1922 u97 97),Z6208,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2823,Z6974,Z2823,Z2823⟩⟩,⟨⟨Z492,Z4258,Z492,Z492⟩,⟨(R Z1306 u121 121),Z5323,(R Z1306 u121 121),(R Z1306 u121 121)⟩,⟨(R u57 Z2086 57),Z6402,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u125 Z3147 125),Z7242,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z677,Z4686,Z677,Z677⟩,⟨(R u125 Z1499 125),Z5582,(R u125 Z1499 125),(R u125 Z1499 125)⟩,⟨Z2310,Z6660,Z2310,Z2310⟩,⟨Z3451,(R Z7379 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u3 Z953 3),Z4933,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1648 96),Z5874,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),Z6825,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3665,Z7515,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3761,Z7568,(R u65 Z66 65)⟩,⟨Z1019,Z5028,Z1019,Z1019⟩,⟨Z1753,Z5986,Z1753,Z1753⟩,⟨Z2646,Z6870,Z2646,Z2646⟩⟩,⟨⟨Z298,Z4066,Z7750,Z298⟩,⟨(R u71 Z1184 71),Z5222,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1968,(R Z6268 u75 75),Z1968,Z1968⟩,⟨(R Z2890 u118 118),(R Z7174 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u3 Z520 3),Z4342,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u122 Z1352 122),Z5414,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2167,Z6456,Z2167,Z2167⟩,⟨(R u125 (R u123 Z3248 123) 125),(R Z7300 u75 75),(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨Z721,Z4761,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z6764 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3501,Z7419,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z180,Z3825,Z7593,Z180⟩,⟨Z1044,Z5069,Z1044,Z1044⟩,⟨(R Z1839 u35 35),(R Z6038 u75 75),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2678 u115 115),(R Z6924 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z379,Z4134,Z379,Z379⟩,⟨(R u32 Z1215 32),Z5261,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u71 Z2019 71),Z6310,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7197 u118 118),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z616 u75 75),Z4442,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1407 u75 75),Z5468,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u99 Z2226 99),Z6508,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3328,(R Z7324 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4800,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1574 32),Z5800,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),Z6785,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,Z7447,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,Z7644,(R u65 Z227 65)⟩,⟨Z1102,Z5133,Z1102,Z1102⟩,⟨Z1873,(R Z6084 u118 118),Z1873,Z1873⟩,⟨Z2787,Z6952,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨Z1255,Z5303,Z1255,Z1255⟩,⟨(R u112 Z2061 112),Z6359,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u58 58),(R Z7222 u118 118),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z654,Z4578,Z654,Z654⟩,⟨(R u96 Z1451 96),Z5506,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z6608,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3412,(R Z7349 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z923,Z4904,Z923,Z923⟩,⟨(R u96 Z1606 96),Z5849,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),Z6808,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z277,Z3986,(R Z7692 u118 118),Z277⟩,⟨(R Z1144 u118 118),Z5183,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1930,(R Z6216 u118 118),Z1930,Z1930⟩,⟨(R Z2836 u115 115),Z6978,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z499,Z4274,Z499,Z499⟩,⟨Z1324,Z5330,Z1324,Z1324⟩,⟨Z2110,Z6407,Z2110,Z2110⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7250,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z693,Z4714,Z693,Z693⟩,⟨(R u125 Z1505 125),Z5592,(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨(R u125 Z2327 125),Z6717,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4955,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u96 Z1652 96),Z5930,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),Z6833,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,Z7523,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3794,(R Z7573 u118 118),(R u65 Z70 65)⟩,⟨Z1024,Z5052,Z1024,Z1024⟩,⟨(R Z1760 u97 97),Z5998,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6904,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z334 71),Z4082,Z7799,(R u71 Z334 71)⟩,⟨(R u71 Z1188 71),Z5231,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R Z1974 u118 118),(R (R Z6276 u75 75) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),(R Z7178 u75 75),(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z565,Z4358,Z565,Z565⟩,⟨Z1363,Z5422,Z1363,Z1363⟩,⟨Z2171,Z6468,Z2171,Z2171⟩,⟨Z3264,(R Z7307 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z740,Z4765,Z740,Z740⟩,⟨(R u96 Z1547 96),Z5759,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R Z6768 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3512,Z7427,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z184,Z3830,Z7608,Z184⟩,⟨Z1070,Z5073,Z1070,Z1070⟩,⟨(R u99 Z1846 99),Z6048,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2720 113),(R Z6928 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u71 Z385 71),Z4150,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u32 Z1221 32),Z5265,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6324,Z2030,Z2030⟩,⟨(R u123 Z3032 123),Z7205,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z622,Z4458,Z622,Z622⟩,⟨(R u32 Z1419 32),Z5476,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R Z6516 u118 118),Z2242,Z2242⟩,⟨Z3337,(R Z7332 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4808,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1578 32),Z5809,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z6789,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3566,Z7462,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3876,Z7648,(R u65 Z237 65)⟩,⟨Z1113,Z5143,Z1113,Z1113⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6178,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2807,Z6960,Z2807,Z2807⟩⟩,⟨⟨Z478,Z4218,Z478,Z478⟩,⟨(R (R Z1275 u9 9) u17 17),Z5307,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u125 Z3133 125),Z7230,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z663,Z4610,Z663,Z663⟩,⟨(R u96 Z1458 96),Z5537,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6616,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3432,(R (R Z7357 u75 75) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z931,Z4916,Z931,Z931⟩,⟨(R u32 Z1631 32),Z5860,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2467 48),(R Z6813 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3637,Z7502,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z284,Z4006,(R Z7707 u118 118),Z284⟩,⟨Z1148,Z5188,Z1148,Z1148⟩,⟨Z1936,(R Z6234 u75 75),Z1936,Z1936⟩,⟨Z2841,Z6986,Z2841,Z2841⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨Z1336,Z5351,Z1336,Z1336⟩,⟨(R (R Z2130 u97 97) u121 121),Z6420,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7265,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z702,Z4730,Z702,Z702⟩,⟨(R u125 Z1510 125),Z5623,(R u125 Z1510 125),(R u125 Z1510 125)⟩,⟨(R u125 Z2335 125),Z6725,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3463,Z7403,Z3463,Z3463⟩⟩,⟨⟨Z991,Z4964,Z991,Z991⟩,⟨(R u96 Z1656 96),Z5956,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2507 113),Z6841,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3688,Z7527,Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37114 ok37114)
