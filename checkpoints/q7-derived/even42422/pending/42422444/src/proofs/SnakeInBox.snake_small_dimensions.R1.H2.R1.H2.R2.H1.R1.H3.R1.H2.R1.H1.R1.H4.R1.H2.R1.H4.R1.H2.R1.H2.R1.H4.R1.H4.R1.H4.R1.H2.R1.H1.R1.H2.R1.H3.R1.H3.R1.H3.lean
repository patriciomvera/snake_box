import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s28828 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3473791) (lf 8560235103986494619698) (lf 106505)) (node (lf 101716973740197) (lf 9150368779262130241576) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679573217428) (lf 1157522970701611028) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298276040563618513076) (lf 8707601870102859120652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087519273109) (lf 6420241640352802766872) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 32439015923739) (lf 8043600166933097791534) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 141303619682342) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 1108019656671526926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 8855392018564662329398) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 1126029660020228204) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 738675003834531866) (lf 3490073) (lf 3490073))) (node (node (lf 95119232770189) (lf 7527028273677414498334) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629963) (lf 9150666044325327929434) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441399271468) (lf 115454224154632) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408207) (lf 1062942977795899430) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1155085) (lf 9371765723749927010320) (lf 1044946171204288580) (lf 1155085)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650899) (lf 141299189956630) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672183) (lf 9076599801972504543244) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454292) (lf 6863008534118911098904) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 138001260109995) (lf 9150485876150976970798) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 1157560355573907498) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 1125981278890672148) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270353) (lf 7600815248872875294748) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 8043708259921224646714) (lf 2105535) (lf 2105535)) (node (lf 16443580645) (lf 801717702841434120) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 945840589646626842) (lf 3457321) (lf 3457321))) (node (node (lf 34637770743823) (lf 6862999530218191224862) (lf 34637770743823) (lf 34637770743823)) (node (lf 122059751022794) (lf 10805084168) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298240007368016167084) (lf 909824986230177800) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391835) (lf 1126010965704917030) (lf 3391835) (lf 3391835)))) (node (node (node (lf 25840603766799) (lf 7600761203478323494936) (lf 135247849963588) (lf 25840603766799)) (node (lf 1107989974287311026) (lf 7822347321140702724136) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368585) (lf 141297579245594) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 1107962482066833420) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102265185861787) (lf 7600959361861928157208) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107765) (lf 8855419035764380090414) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 141301337702468) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 1044925280483049494) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 7527091322972686172188) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14430101705) (lf 9371873840927309676616) (lf 14430101705) (lf 14430101705)) (node (lf 66528037642313) (lf 7382089736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 801730896981180452) (lf 3162419) (lf 3162419))) (node (node (lf 11879702701) (lf 8855274911780210950174) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 76974471544844) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 1126010965704917000) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3441009) (lf 1062942977796112426) (lf 3441009) (lf 3441009)))) (node (node (node (lf 114361021759633) (lf 9297870665461944008728) (lf 1126015363751723090) (lf 114361021759633)) (node (lf 12416639129) (lf 7896107278036934131756) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1157554857613033508) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140459) (lf 111055641018382) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736230924) (lf 9371873814539030609944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 9371864822732938641460) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 1157560357721391178) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 115454224400406) (lf 3211535) (lf 3211535))) (node (node (lf 163831125229611) (lf 9371846795140289593372) (lf 163831125229611) (lf 163831125229611)) (node (lf 129206509478091) (lf 9298276018015710412876) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 84669777526792) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 1098968476817063972) (lf 3522881) (lf 3522881))) (node (node (lf 133602945179827) (lf 8043744273325080887326) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 17247289358) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1126034055449444360) (lf 66528305913909) (lf 66528305913909)) (node (lf 3195259) (lf 9076897056040585953322) (lf 3195259) (lf 3195259))))) (node (node (node (node (lf 172045) (lf 6715317483540607893520) (lf 9076743938051301589042) (lf 172045)) (node (lf 134702322573477) (lf 7600869298665473605672) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716052) (lf 1157540562887917588) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298276040562678857908) (lf 909804095509151756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447049751) (lf 6715398552731947221016) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665770) (lf 9371765740242601426990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 801734202965245994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 6272631656766815633428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431767) (lf 7895918118056491204636) (lf 52231030431767) (lf 52231030431767)) (node (lf 516145) (lf 9298140897932261146678) (lf 516145) (lf 516145)) (node (lf 1810593) (lf 141304022384750) (lf 1810593) (lf 1810593)) (node (lf 3244315) (lf 909811792090546202) (lf 3244315) (lf 3244315))) (node (node (lf 97318390243469) (lf 8043537107742221467678) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 10805583880) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 134148203528200) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195219) (lf 1125993373518610470) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42333143965709) (lf 8043708236831480463376) (lf 1044950569250865220) (lf 42333143965709)) (node (lf 34638307680295) (lf 7822257249148155150376) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 141302814277654) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 1044912086343778316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 7896026202248525037592) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 7822347324439237607470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 141299190104114) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711701987074490430) (lf 909808493555908628) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 9297915703657241051164) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 8043744288718243676218) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 1044912086343319560) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 1125984577425801242) (lf 3195179) (lf 3195179))) (node (node (lf 104465417232554) (lf 7379517371482252951582) (lf 104465417232554) (lf 104465417232554)) (node (lf 7583965261) (lf 17247879176) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 1107983372787269640) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 1098993765584617510) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1216014782356914191) (lf 6420178589958019465240) (lf 8560235117180634153034) (lf 1216014782356914191)) (node (lf 135252682399922) (lf 8855392010868080934952) (lf 135252682399922) (lf 135252682399922)) (node (lf 14564270233) (lf 88521021702170) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 90164517175310) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250970779) (lf 8855337958876459368472) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107381) (lf 9150666020136072118318) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 17247879236) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 97859890626582) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678565896) (lf 7527109337371195686940) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14362984648) (lf 9372026963314640552008) (lf 14362984648) (lf 14362984648)) (node (lf 136904835899593) (lf 81368424022024) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309875) (lf 1062939679260983332) (lf 3309875) (lf 3309875))) (node (node (lf 11879686313) (lf 7527172388865490616350) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 1044912088021794828) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 1062977062656868360) (lf 16846332147) (lf 16846332147)) (node (lf 3539313) (lf 8560199070791429079082) (lf 3539313) (lf 3539313)))) (node (node (node (lf 29139004497941) (lf 6641584554839210524696) (lf 9076897090125446414440) (lf 29139004497941)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 93469293232166) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578791611) (lf 135247849619470) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 103914386186381) (lf 9150548914451132366872) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341879) (lf 7822320307239519846454) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 1157559258746617938) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 135247849619478) (lf 3408145) (lf 3408145))) (node (node (lf 128654538801323) (lf 8043735265026314502172) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491853515) (lf 9150548944137946316878) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846250155) (lf 90162503909384) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9224317882944665042980) (lf 3162443) (lf 3162443))) (node (node (lf 133053122248883) (lf 9371927861033094037534) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327135158293) (lf 141302814277646) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955171892) (lf 6567707499954620760076) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309947) (lf 1044932977064706098) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 565269) (lf 8043492064049366286352) (lf 1062947375977168946) (lf 565269)) (node (lf 103915996881045) (lf 9150395800859894513704) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 88520619048980) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 1107962482066243596) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13745439023113) (lf 7895990173451506008088) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 8855274920576303972398) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1157540564364312618) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 765693303332323348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122056529404058) (lf 9297870667660967264284) (lf 122056529404058) (lf 122056529404058)) (node (lf 466993) (lf 9372062982216054931510) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 1157562559697469558) (lf 2105553) (lf 2105553)) (node (lf 3391773) (lf 765696603612069914) (lf 3391773) (lf 3391773))) (node (node (lf 6936768500368374268044) (lf 8043555122140730982430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298815628) (lf 134151224172660) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104396091597) (lf 93463052107784) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342675) (lf 111055641018406) (lf 3342675) (lf 3342675)))) (node (node (node (lf 95118293082253) (lf 9371927853336512643088) (lf 1062977062656868420) (lf 95118293082253)) (node (lf 65424633258007) (lf 7600959370658021179432) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 17247879190) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371592886) (lf 1107962482066489356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270046982769180699) (lf 9297978751853001097240) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227823600260169882) (lf 9371873826633658515502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 1062947377252237362) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118423230) (lf 1107966880113000468) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125906229469349) (lf 9297933718055750565916) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 9371927876426256826426) (lf 1450145) (lf 1450145)) (node (lf 860199) (lf 1125976880843948040) (lf 860199) (lf 860199)) (node (lf 3326251) (lf 9076743924857162055706) (lf 3326251) (lf 3326251))) (node (node (lf 12752126127) (lf 8855256897381701435422) (lf 12752126127) (lf 12752126127)) (node (lf 7583965201) (lf 137449758998536) (lf 7583965201) (lf 7583965201)) (node (lf 8523735119) (lf 7382532104) (lf 8523735119) (lf 8523735119)) (node (lf 3539297) (lf 1099008059235991590) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9346855575561) (lf 7379409281792660979736) (lf 9224416983027188301898) (lf 9346855575561)) (node (lf 8120639543) (lf 9372062974519473537064) (lf 8120639543) (lf 8120639543)) (node (lf 51133398212635) (lf 1157562553523453978) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727731871803) (lf 127550328455182) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069845) (lf 7600977376260437671960) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058221) (lf 7379517383576880857140) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 137449758998596) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 135247849373718) (lf 3350935) (lf 3350935))) (node (node (lf 1044936280432255140) (lf 8043618171436002656284) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15638143177) (lf 9371873843126332932172) (lf 15638143177) (lf 15638143177)) (node (lf 132506789159081) (lf 2550317064) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031))) (node (node (lf 16174686377) (lf 8043681222930297585694) (lf 16174686377) (lf 16174686377)) (node (lf 133605092925651) (lf 1098955283550339084) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 1126027458379579400) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 945849387618811946) (lf 3375481) (lf 3375481)))) (node (node (node (lf 99516339658901) (lf 7600815246673852039192) (lf 9224480052113669275756) (lf 99516339658901)) (node (lf 1531963) (lf 9298239971626505338924) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 17247535142) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372081034555501134042) (lf 1098989367538040846) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8117414157133615939732) (lf 9372062965723380514840) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 9150485880549023481910) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 141302814326888) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 1062964968028782614) (lf 3522833) (lf 3522833))) (node (node (lf 59926403964965) (lf 9298140883638609985564) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458688581) (lf 9372026966613175435342) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 90167335747592) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293515) (lf 1107975676206366756) (lf 3293515) (lf 3293515))) (node (node (lf 29140480991253) (lf 7379472340983537303592) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 141303619682318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028069) (lf 76970377527308) (lf 139104933028069) (lf 139104933028069)) (node (lf 3416479) (lf 1107983372787417138) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4899086345) (lf 8855220860888101011472) (lf 1107983372787761202) (lf 4899086345)) (node (lf 9002857885867424759972) (lf 7822239234749645635624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384979) (lf 10804838422) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672243) (lf 9002776796880513089548) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 84628054252200188107194376) (lf 6715425574329711493144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001528610995) (lf 7822320302841473335342) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869853) (lf 1157554858015686698) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 945837291111497748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 8043681238323460374586) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 693631310173929480) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 801725403449671706) (lf 3490079) (lf 3490079))) (node (node (lf 1433647) (lf 7600842271570151194654) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095882) (lf 88520618311688) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104127590573) (lf 1098971775351734280) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 7382532134) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112160656195725) (lf 6198808653873847435288) (lf 1126027458379579460) (lf 112160656195725)) (node (lf 65424633159703) (lf 9150485872852442087464) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 141303753916438) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950812216) (lf 8707908114877520871436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 7600896311467144855576) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 9298113871936450363438) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1157560356110778418) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 84664945688598) (lf 1056893) (lf 1056893))) (node (node (lf 125356406538405) (lf 6862999529118679597084) (lf 125356406538405) (lf 125356406538405)) (node (lf 46734412161093) (lf 9298077857433082495048) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353545167503398) (lf 2550251528) (lf 1612353545167503398) (lf 1612353545167503398)) (node (lf 3457325) (lf 1098962979259269146) (lf 3457325) (lf 3457325))) (node (node (lf 7583703085) (lf 7600896314765679738910) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 1157515273583230988) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184944) (lf 1044946171204288520) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3309933) (lf 801734196724121642) (lf 3309933) (lf 3309933)))) (node (node (node (lf 82209907429036952849072140) (lf 7895918115857467949080) (lf 9076861049233799479378) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9150422824656682041388) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 909817295487451172) (lf 67626341195803) (lf 67626341195803)) (node (lf 13946306041455445753914) (lf 135247849373710) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85835946946058649289785356) (lf 8043708241229526974488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 7822320306140008218676) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1157552661139882058) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 1125993373518610454) (lf 3514795) (lf 3514795))) (node (node (lf 32438747504683) (lf 9371783744745506291740) (lf 32438747504683) (lf 32438747504683)) (node (lf 181424653697099) (lf 9371927886321861476428) (lf 181424653697099) (lf 181424653697099)) (node (lf 1080992018976014504) (lf 84664945688584) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408193) (lf 7453286336677250744356) (lf 3408193) (lf 3408193))) (node (node (lf 168228903354419) (lf 9371864810638310735902) (lf 168228903354419) (lf 168228903354419)) (node (lf 119861130461395) (lf 1125988426924900364) (lf 119861130461395) (lf 119861130461395)) (node (lf 16309182643) (lf 1126029657402867720) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 9076861027243566923818) (lf 3506553) (lf 3506553)))) (node (node (node (lf 98966516727957) (lf 8855193843688383250456) (lf 98966516727957) (lf 98966516727957)) (node (lf 34638576115739) (lf 7379517380278345973806) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 141302814277670) (lf 122610245001371) (lf 122610245001371)) (node (lf 9298289549712696230074) (lf 127550731649038) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 7896134305132256542774) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 1157562558757945448) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 127550731649046) (lf 3277079) (lf 3277079))) (node (node (lf 90673421238059478307602444) (lf 6641584558137745408030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 9298239993616737894484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868428) (lf 93461307244552) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3457357) (lf 93463052107814) (lf 3457357) (lf 3457357))) (node (node (lf 93091568025198314593337380) (lf 7379481348182792060968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 1157515274120101908) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 9224065668171392303116) (lf 139104664461525) (lf 139104664461525)) (node (lf 3539325) (lf 8707773027779420438578) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 172041) (lf 3506559) (lf 8707809056576439468082) (lf 172041)) (node (lf 101716973740181) (lf 9297942731852075089960) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 88520618704916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618382004) (lf 9002749775282748817420) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949035) (lf 8855256906177794457646) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 141303753916454) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 81368424038420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 9371900852629469298742) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 141303619682414) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 738675005847797786) (lf 3522841) (lf 3522841))) (node (node (lf 130303739125925) (lf 7600815249972386922526) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 9298239996915272777818) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 127550328455176) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457359) (lf 93465870680102) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1946296333) (lf 8043618164838932889616) (lf 111058056986692) (lf 1946296333)) (node (lf 31339772796951) (lf 9371765736944066543656) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568621101266) (lf 111061479538710) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775308983) (lf 9224173754562449391628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118759605141657) (lf 7379517368183718068248) (lf 118759605141657) (lf 118759605141657)) (node (lf 138001260109979) (lf 9298059828740921819182) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241755165) (lf 1125993376136511530) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 765693305077186580) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 7895963154052764991516) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 8855364999165921312826) (lf 1548473) (lf 1548473)) (node (lf 15638241445) (lf 76970377445384) (lf 15638241445) (lf 15638241445)) (node (lf 3506473) (lf 1044919782925172762) (lf 3506473) (lf 3506473))) (node (node (lf 61026049810447) (lf 7379508364282998194206) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 141302814277640) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368015970476) (lf 1062947375842476040) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3318163) (lf 1044950569250865190) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43432789811215) (lf 8043483061248158040088) (lf 137447141654596) (lf 43432789811215)) (node (lf 1107989974287311026) (lf 8855364989270316662824) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885013) (lf 1157518573057687578) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 9076897039547911536652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119857371906203) (lf 7822320290746845429784) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094009373) (lf 9150566940944269787182) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 141302814277700) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 90167335747606) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 8043600157037493141532) (lf 1384489) (lf 1384489)) (node (lf 1695945) (lf 8855392028460266979400) (lf 1695945) (lf 1695945)) (node (lf 66528037642281) (lf 135247849177096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 90164517191716) (lf 3195187) (lf 3195187))) (node (node (lf 11879702697) (lf 9150422816960100646942) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 141296639967244) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 1062964968028782600) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3457393) (lf 93465870893098) (lf 3457393) (lf 3457393)))) (node (node (node (lf 936845490254913676) (lf 9371657641756916432920) (lf 9076861061328427384936) (lf 936845490254913676)) (node (lf 16711622839) (lf 9150485875051465343020) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 141298250924068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067229371) (lf 115454224400398) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86322065875085) (lf 7896161310237346398232) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341883) (lf 7379535399074901999670) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 1157562556744679498) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 127550328700950) (lf 3244303) (lf 3244303))) (node (node (lf 102816082665643) (lf 8043699236229295472668) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 9372062994310682837068) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 1098962979258581000) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1107975676206022692) (lf 3547567) (lf 3547567))) (node (node (lf 133603213615283) (lf 8855419026968287068190) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 141298653020174) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 1126035154961088520) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 9224480015829785559082) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 303117) (lf 6862891436130552741904) (lf 8707908135768241799218) (lf 303117)) (node (lf 134702322573461) (lf 7822230227550390878248) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1157552657516003348) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1062926485121449996) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 6862972505321892069400) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1157522972178006058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 6567779561946705330196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 9371927874227233570870) (lf 499769) (lf 499769)) (node (lf 1777873) (lf 1157560360539963508) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 1044919782924927002) (lf 3277083) (lf 3277083))) (node (node (lf 130304007577741) (lf 9150341752166807830558) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472298815690) (lf 88520082333708) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307900154029) (lf 135247849373704) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227987) (lf 97861098684454) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42334217707533) (lf 9371873810140984098832) (lf 115456103563332) (lf 42334217707533)) (node (lf 34638307680279) (lf 7896044225443127574568) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401625) (lf 129753177489430) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371822294) (lf 1062926485121695756) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859676187) (lf 8043600154838469885976) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 8043708253324154880046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 1157536166854606898) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889919) (lf 1062930883168206868) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351717) (lf 6862963500321660567580) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 8855419042361449857082) (lf 1515697) (lf 1515697)) (node (lf 1099008067021611172) (lf 76973196017672) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244331) (lf 909811794506760218) (lf 3244331) (lf 3244331))) (node (node (lf 104465417232554) (lf 7527091324072197799966) (lf 104465417232554) (lf 104465417232554)) (node (lf 5436448785) (lf 134151224066056) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 1125997771565187080) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 1108000964973576230) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1216014783430656015) (lf 6641539518842936737816) (lf 945866979804856394) (lf 1216014783430656015)) (node (lf 1515577) (lf 8043744278822639026216) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 141297579835418) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 90167335747598) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 9298239972726016966702) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 134151224066116) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 4563714070) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289445) (lf 7600896313666168111132) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593320968) (lf 9372062992111659581512) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108474212521) (lf 81371242594312) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326259) (lf 90167335764004) (lf 3326259) (lf 3326259))) (node (node (lf 11879686289) (lf 7600959365160463040542) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 1157552656979132428) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 127550731649032) (lf 16443662547) (lf 16443662547)) (node (lf 3178869) (lf 9076707904856236048426) (lf 3178869) (lf 3178869)))) (node (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 9224471042715391262824) (lf 46731190542357)) (node (lf 12416524441) (lf 8855392013067104190508) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439131) (lf 141298653020198) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578660539) (lf 137447141310478) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121506572230797) (lf 9371909843336049639448) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 7896107283534492270646) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 1157560358258262098) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 137447141310486) (lf 3440913) (lf 3440913))) (node (node (lf 128655344107691) (lf 8043744272225569259548) (lf 128655344107691) (lf 128655344107691)) (node (lf 128657491869899) (lf 9371909873022863589454) (lf 128657491869899) (lf 128657491869899)) (node (lf 15772246187) (lf 801730896981164040) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 1062939679395774500) (lf 3195211) (lf 3195211))) (node (node (lf 133053390684339) (lf 9298239963929923944478) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327135043605) (lf 141303082745870) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 666609715228344332) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342715) (lf 1062947375842623538) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 565285) (lf 9297870661063897497616) (lf 9076861031641613434930) (lf 565285)) (node (lf 134702859460773) (lf 9371756729744811786280) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907479) (lf 1157559254585868308) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 1125976880844161036) (lf 8121147447) (lf 8121147447))) (node (node (lf 84626873552489231146975240) (lf 8043564126041450856472) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 9371783754641110941742) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 1044928582843695146) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 801722100888158228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581619609754) (lf 9371657643955939688476) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056825) (lf 9372080996614564446262) (lf 1056825) (lf 1056825)) (node (lf 1712289) (lf 76966753566728) (lf 1712289) (lf 1712289)) (node (lf 3440925) (lf 765696606430642202) (lf 3440925) (lf 3440925))) (node (node (lf 8707709976289488486564) (lf 6715398556030482104350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 137449759055994) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 909820588183601160) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391829) (lf 115454224400422) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552868493) (lf 9372026932528314974224) (lf 127550731649092) (lf 112711552868493)) (node (lf 34638307581975) (lf 7822320299542938452008) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 134151224066070) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 1125976880844406796) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10404369013426501156891) (lf 9371765728147973521432) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 8043735274921919152174) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 97867340300338) (lf 14832803997) (lf 14832803997)) (node (lf 1153061708849987774) (lf 1125981278890917908) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125906229502117) (lf 6862972507520915324956) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105521) (lf 9298239979323086733370) (lf 2105521) (lf 2105521)) (node (lf 974959) (lf 1476509704) (lf 974959) (lf 974959)) (node (lf 3375405) (lf 1044919783328120858) (lf 3375405) (lf 3375405))) (node (node (lf 12752117930) (lf 9371765731446508404766) (lf 12752117930) (lf 12752117930)) (node (lf 14027448525) (lf 725160913262510092) (lf 14027448525) (lf 14027448525)) (node (lf 8523735087) (lf 134148203773960) (lf 8523735087) (lf 8523735087)) (node (lf 3424615) (lf 134148204118054) (lf 3424615) (lf 3424615)))) (node (node (node (lf 26939175854089) (lf 7526983234382605828120) (lf 8707908153360427843666) (lf 26939175854089)) (node (lf 3825639449) (lf 9371765739143089799212) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978075) (lf 801730902282879012) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 129749620146190) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 9371864807339775852568) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 945866983227408458) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 93463052107798) (lf 3416479) (lf 3416479))) (node (node (lf 127555698294953) (lf 8855274910680699322396) (lf 127555698294953) (lf 127555698294953)) (node (lf 127557846040777) (lf 8855392030659290234956) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835670185) (lf 97859890495496) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359035) (lf 765702103988781092) (lf 3359035) (lf 3359035))) (node (node (lf 16174686353) (lf 9150485867354883948574) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 1157559254048997388) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 129749754937352) (lf 16577880243) (lf 16577880243)) (node (lf 3408249) (lf 9076743933653255077930) (lf 3408249) (lf 3408249)))) (node (node (node (lf 117108525703317) (lf 7822176175558769311768) (lf 1126034055449444462) (lf 117108525703317)) (node (lf 33539064487963) (lf 7379508373079091216430) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356819) (lf 111061479538726) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134010) (lf 1062964968028782606) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8117414157133615939724) (lf 9372080980121890029592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 9371846809433940754486) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 1157559260223012968) (lf 729121) (lf 729121)) (node (lf 3162391) (lf 115456103563286) (lf 3162391) (lf 3162391))) (node (node (lf 59926403964941) (lf 9371927859933582409756) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 9372062995410194464846) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 1098968476816801800) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342667) (lf 1125990074984284196) (lf 3342667) (lf 3342667))) (node (node (lf 64324987412501) (lf 7600833269868454576168) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 141303753916430) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028053) (lf 6272586616372495335436) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441021) (lf 1125997771565334578) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 22541666230281) (lf 9371729694952907980816) (lf 1125997771565678642) (lf 22541666230281)) (node (lf 9002857885867424759956) (lf 7896026211044618059816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 17247289366) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 9224137725765430362124) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119309428007061) (lf 7379508360984463310872) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911211163) (lf 7896107279136445759534) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 93469293789226) (lf 6241820749) (lf 6241820749)) (node (lf 9445872510601273245884) (lf 81371242741780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270367) (lf 6715371533333206204444) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9150485882748046737466) (lf 1564857) (lf 1564857)) (node (lf 1990891) (lf 738667307118723080) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 9076599809669085937690) (lf 3211559) (lf 3211559))) (node (node (lf 26941189349415) (lf 8043564129339985739806) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423588720623630) (lf 90170758299656) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 130307497500845) (lf 1107978974740693000) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539287) (lf 134148203773990) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112161729937549) (lf 6420169582758764707864) (lf 1099008059235991620) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 9371846801737359360040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 137449758998550) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445145505848) (lf 1044912086746726412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 7896044216647034552344) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9371900848231422787630) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 1125997774183022642) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 84666958954518) (lf 1056889) (lf 1056889))) (node (node (lf 125356406571173) (lf 8043591149838238384156) (lf 125356406571173) (lf 125356406571173)) (node (lf 5167980613) (lf 9371864833728054919240) (lf 5167980613) (lf 5167980613)) (node (lf 1908841) (lf 97859890429960) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 1107970178648227866) (lf 3506477) (lf 3506477))) (node (node (lf 3288670225) (lf 7822257243650597011486) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 765700456734605324) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 111058056986632) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3285391) (lf 801734199542693930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 82209907429036952849072136) (lf 8043492068447412797464) (lf 9224435001823744327762) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9371783753541599313964) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1157540563961659428) (lf 67626072694859) (lf 67626072694859)) (node (lf 1702428837122097210) (lf 93463052107790) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127537679366701088780) (lf 8855364980474223640600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 7896107282434980642868) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 141300801060938) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 97861098684438) (lf 3547567) (lf 3547567))) (node (node (lf 1342104577880981547) (lf 7896107269240841109532) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 9150666036628746534988) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117020815994978472) (lf 801725399422943240) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440961) (lf 1044925280483311652) (lf 3440961) (lf 3440961))) (node (node (lf 168229171789875) (lf 8043708244528061857822) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055269994707) (lf 1125976881314611212) (lf 133055269994707) (lf 133055269994707)) (node (lf 2007157) (lf 134148204118024) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 1098971775352291370) (lf 3539321) (lf 3539321)))) (node (node (node (lf 116558702772373) (lf 9150341748868272947224) (lf 116558702772373) (lf 116558702772373)) (node (lf 67624193450035) (lf 7600878309163263246382) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003676356763) (lf 141303082745894) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372076526007534436538) (lf 1108013059601661966) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 8855364996966898057270) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 141303082762348) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 1099005860212703254) (lf 3408153) (lf 3408153))) (node (node (lf 97318390292645) (lf 6715371534432717832222) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 9298276022413756923988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 97859890626568) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3490125) (lf 909820588183601190) (lf 3490125) (lf 3490125))) (node (node (lf 93091568025198314593337364) (lf 7600842277067709333544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 765700457271476244) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 738667307253137420) (lf 139104664461493) (lf 139104664461493)) (node (lf 3359103) (lf 909824988646293554) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 303113) (lf 3539327) (lf 945853785665323058) (lf 303113)) (node (lf 103915996995749) (lf 6715425583125804515368) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070630109332) (lf 141297176838164) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9150688575524852891828) (lf 801717702841647116) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836387863) (lf 7600833261072361553944) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 9150404811357684154414) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675210) (lf 137449758998566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 693635711039127572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696838159) (lf 7600770212876601507868) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 8855401025763917086774) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 141303753916526) (lf 1810641) (lf 1810641)) (node (lf 3162395) (lf 738675008666370074) (lf 3162395) (lf 3162395))) (node (node (lf 103915460059277) (lf 7822176178857304195102) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 9372063002007264231514) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 129749620146184) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539279) (lf 1098971775351734310) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5167521805) (lf 8043681215233716191248) (lf 1107996566926999620) (lf 5167521805)) (node (lf 31339772698647) (lf 7379535391378320605224) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 141301337702422) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 909804095509397516) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454292) (lf 7600878297068635340824) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 138001260044443) (lf 9371846805035894243374) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 1157562554597195818) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 801722102096216084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 9371873833230728282170) (lf 1548465) (lf 1548465)) (node (lf 16443613413) (lf 909804095508938760) (lf 16443613413) (lf 16443613413)) (node (lf 3522857) (lf 84669777870874) (lf 3522857) (lf 3522857))) (node (node (lf 61026049777679) (lf 8043591150937750011934) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 141303082745864) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007367613317292) (lf 97863917256712) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375457) (lf 1062964968028782630) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43433863553039) (lf 6198817661073102192664) (lf 1108019656671526980) (lf 43433863553039)) (node (lf 135252279746738) (lf 9150512894450206359592) (lf 135252279746738) (lf 135252279746738)) (node (lf 14564368537) (lf 1157522971104264218) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 81368424022030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983952629915) (lf 7896107267041817853976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 9298140893534214635566) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 129753177489476) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 1098968476816801814) (lf 2105585) (lf 2105585))) (node (node (lf 22542605918217) (lf 9371765730346996776988) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761481) (lf 9150539933640156676168) (lf 1761481) (lf 1761481)) (node (lf 62129453998121) (lf 738671705165299720) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227955) (lf 909817289648685092) (lf 3227955) (lf 3227955))) (node (node (lf 11879702673) (lf 9297996769550045495326) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 909815644810723340) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 115456103563272) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3482023) (lf 1107978974740906026) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220629) (lf 6346436649659320827928) (lf 9224435013918372233320) (lf 1220629)) (node (lf 12416622761) (lf 8855355984270085161004) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 1157559255659610148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067032763) (lf 127550328700942) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103914386186389) (lf 9298113859841822457880) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 8043618185729653817398) (lf 4228309039) (lf 4228309039)) (node (lf 778321) (lf 1157552661676752978) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 7382532118) (lf 3293455) (lf 3293455))) (node (node (lf 129205167038635) (lf 9371864809538799108124) (lf 129205167038635) (lf 129205167038635)) (node (lf 119860593524939) (lf 9372081008709192351820) (lf 119860593524939) (lf 119860593524939)) (node (lf 15906726059) (lf 1107970178647539720) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1125990074983940132) (lf 3178821) (lf 3178821))) (node (node (lf 102266796671155) (lf 9150566932148176764958) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158341) (lf 141299189956622) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768820) (lf 76970377461772) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3244411) (lf 909824986230325298) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 565261) (lf 8043483056850111528976) (lf 1044932977467654194) (lf 565261)) (node (lf 101716973625493) (lf 7896017203845363302440) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1062938032678469652) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 76973196230668) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047977422454807) (lf 7379481339386699038744) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 103916399648939) (lf 7896044228741662457902) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224362949183415074970) (lf 93467145961514) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672121417788) (lf 738671707312914452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592731) (lf 8855148809891132719132) (lf 122608365592731) (lf 122608365592731)) (node (lf 499761) (lf 9150666024534118629430) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 1157562559563251828) (lf 2105561) (lf 2105561)) (node (lf 3293467) (lf 84669777625114) (lf 3293467) (lf 3293467))) (node (node (lf 103915460010125) (lf 6862963501421172195358) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 88520619204628) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091621) (lf 137447141064712) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 1044932977064558630) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5167620109) (lf 9150566924451595370512) (lf 1108000964973576260) (lf 5167620109)) (node (lf 30239992635415) (lf 8043618178033072422952) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 141303082745878) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 76973196476428) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50031738724379) (lf 8855256894083166552088) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1157540564901183538) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118619870) (lf 81371242987540) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 99517413531813) (lf 7379472334386467536924) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 909417) (lf 1098955282677071880) (lf 909417) (lf 909417)) (node (lf 3260715) (lf 8560235090792355086362) (lf 3260715) (lf 3260715))) (node (node (lf 11812593834) (lf 7896026205547059920926) (lf 11812593834) (lf 11812593834)) (node (lf 7583965257) (lf 141303619682312) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 111055641018376) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 127550731649062) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1216014783430770703) (lf 6715326495137909162008) (lf 9076743951245441122378) (lf 1216014783430770703)) (node (lf 3825655861) (lf 9150548923247225389096) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1157559254988521498) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 4563714062) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 9298059816646293913624) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 9372062977818008420398) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 141303619682372) (lf 14967070935) (lf 14967070935)) (node (lf 3285391) (lf 127550328455190) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160357) (lf 7822257242551085383708) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 9372081006510169096264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 1125981278890524680) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 1098968476816818212) (lf 3391797) (lf 3391797))) (node (node (lf 16174686381) (lf 7822320294045380313118) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 1157554856002420748) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662515) (lf 1099005860212703240) (lf 16443662515) (lf 16443662515)) (node (lf 3309941) (lf 8560235099588448108586) (lf 3309941) (lf 3309941)))) (node (node (node (lf 3556974613) (lf 6862945483724127797272) (lf 9224480049914646020200) (lf 3556974613)) (node (lf 16711622825) (lf 9150539918246993887276) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 141299189956646) (lf 138003542139083) (lf 138003542139083)) (node (lf 138005018534075) (lf 945866977925742606) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 103914386137229) (lf 9298140881439586730008) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 8043681236124437119030) (lf 8523341871) (lf 8523341871)) (node (lf 1056861) (lf 1126015366369067090) (lf 1056861) (lf 1056861)) (node (lf 3457297) (lf 945866977925742614) (lf 3457297) (lf 3457297))) (node (node (lf 128655344124075) (lf 8855419025868775440412) (lf 128655344124075) (lf 128655344124075)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 1126029664986939562) (lf 90164517175304) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3244363) (lf 9224434976534976888868) (lf 3244363) (lf 3244363))) (node (node (lf 133053390700723) (lf 9372026940224896368670) (lf 133053390700723) (lf 133053390700723)) (node (lf 102762089264516544363790356) (lf 10805428238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 9002677717688710758412) (lf 139104664576213) (lf 139104664576213)) (node (lf 3375485) (lf 97863917404210) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1677860873) (lf 6715398548333900709904) (lf 9224434984231558283314) (lf 1677860873)) (node (lf 134702322458773) (lf 7379517376979811090472) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822162) (lf 1157560354097512468) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440148023) (lf 6567806579146423091212) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210772) (lf 9150368770466037219352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015911276715) (lf 7527172397661583638574) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 1157552658992398378) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131196) (lf 81368424169492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581619609754) (lf 6346436651858344083484) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056817) (lf 7822320309438543102010) (lf 1056817) (lf 1056817)) (node (lf 9445732885817342951584) (lf 666609712007053320) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473693) (lf 801725400631099418) (lf 3473693) (lf 3473693))) (node (node (lf 8707709976289488486540) (lf 6862972508620426952734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 88520081375240) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 1062942977795899400) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424597) (lf 127550328700966) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552966797) (lf 9372080975723843518480) (lf 1099005860212703300) (lf 112711552966797)) (node (lf 65425170161703) (lf 7896107275837910876200) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901657) (lf 141303619682326) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393833) (lf 8560199054298754662412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064576834273307) (lf 7379535382582227583000) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124085) (lf 8855392014166615818286) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 141299190448178) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 9224317874148572020756) (lf 2105473) (lf 2105473))) (node (node (lf 98967590600869) (lf 7379481341585722294300) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105505) (lf 9298276008120105762874) (lf 2105505) (lf 2105505)) (node (lf 909351) (lf 84664140283912) (lf 909351) (lf 909351)) (node (lf 3391789) (lf 9076843004048964386842) (lf 3391789) (lf 3391789))) (node (node (lf 7583703087) (lf 7379535385880762466334) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1157506477490077708) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 135247849619464) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178861) (lf 135247849963558) (lf 3178861) (lf 3178861)))) (node (node (node (lf 44531361898505) (lf 7600770210677578252312) (lf 1044950569653698642) (lf 44531361898505)) (node (lf 8120639541) (lf 7379535393577343860780) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905947) (lf 90170758561828) (lf 52232909905947) (lf 52232909905947)) (node (lf 1702429936701104218) (lf 7382286350) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51129237069837) (lf 7822347312344609701912) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 7822257255745224917044) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 1157540566511796298) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 93465870680086) (lf 3449251) (lf 3449251))) (node (node (lf 1044936280432255140) (lf 9150422815860589019164) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 4563582984) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3350935) (lf 9002776810074652622884) (lf 3350935) (lf 3350935))) (node (node (lf 1466419) (lf 9298059819944828796958) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1107962482805096460) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1099008059235991560) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 1044928579421143082) (lf 3424633) (lf 3424633)))) (node (node (node (lf 117110136316053) (lf 7895963151853741735960) (lf 9224480056511715786868) (lf 117110136316053)) (node (lf 33539064422427) (lf 8043591159733843034158) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066907) (lf 115459526115366) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501002938) (lf 115456103563278) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 8117414157133615890572) (lf 6198817663272125448220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 9298077847537477845046) (lf 12819325087) (lf 12819325087)) (node (lf 1056849) (lf 1157560359734657128) (lf 1056849) (lf 1056849)) (node (lf 3211543) (lf 1098993765584617494) (lf 3211543) (lf 3211543))) (node (node (lf 90671650296583557193433100) (lf 6346436652957855711262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 9372081009808703979598) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1107975676205760520) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 9224480012531250675748) (lf 3375437) (lf 3375437))) (node (node (lf 64324987297813) (lf 6641611585233067819048) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 141304022384654) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 6567734521552385032204) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473789) (lf 7748542335944778924082) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 40133852274697) (lf 7527091316375616405520) (lf 9224480020227832070194) (lf 40133852274697)) (node (lf 9002857885867424645268) (lf 8043600163634562908200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 93469293232150) (lf 16577667287) (lf 16577667287)) (node (lf 136905775538359) (lf 801717704049704972) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 101165808427156) (lf 7600869289869380583448) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001528610971) (lf 8043681231726390607918) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 141298653577258) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 1098959680723795988) (lf 2089087) (lf 2089087))) (node (node (lf 270365) (lf 6862945485923151052828) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 16242262244) (lf 76968364179464) (lf 16242262244) (lf 16242262244)) (node (lf 3260711) (lf 9224173762259030786074) (lf 3260711) (lf 3260711))) (node (node (lf 25841409253391) (lf 8855220868584682405918) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448523) (lf 10804838408) (lf 14027448523) (lf 14027448523)) (node (lf 139104127393965) (lf 1125993373518610440) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178841) (lf 135247849619494) (lf 3178841) (lf 3178841)))) (node (node (node (lf 112161730035853) (lf 6862891440528599253016) (lf 1108015258624950340) (lf 112161730035853)) (node (lf 135802102669491) (lf 8855355982071061905448) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 141304022384662) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 9003056020057410568204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 9150548926545760272430) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 1157562555134066738) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 84669777526806) (lf 1056881) (lf 1056881))) (node (node (lf 3691323431) (lf 6863008536317934354460) (lf 3691323431) (lf 3691323431)) (node (lf 5704884293) (lf 8855365006862502707272) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 4563517448) (lf 8121098345) (lf 8121098345)) (node (lf 3522861) (lf 1125984577426145306) (lf 3522861) (lf 3522861))) (node (node (lf 7583703081) (lf 7896044219945569435678) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 801717708143345676) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 1098989367538040840) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375473) (lf 909820588183814186) (lf 3375473) (lf 3375473)))) (node (node (node (lf 82209907429036952849055752) (lf 8855148807692109463576) (lf 1098993765584846930) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7527172396562072010796) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1157552658589745188) (lf 50033349713947) (lf 50033349713947)) (node (lf 1702429936633724986) (lf 97861098684430) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280084) (lf 9150512885654113337368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341815) (lf 8043681235024925491252) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 1157559258209747018) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 97863917256726) (lf 3383707) (lf 3383707))) (node (node (lf 163830319906859) (lf 8043681221830785957916) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 9298239989218691383372) (lf 181425459019851) (lf 181425459019851)) (node (lf 1117024664621220008) (lf 84666958954504) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473729) (lf 1062939679261229092) (lf 3473729) (lf 3473729))) (node (node (lf 168229171806259) (lf 9371873817837565493278) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055538430163) (lf 17247158286) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727597867093) (lf 135247849963528) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162491) (lf 1107978974741250090) (lf 3162491) (lf 3162491)))) (node (node (node (lf 116560313385109) (lf 9297915701458217795608) (lf 116560313385109) (lf 116560313385109)) (node (lf 34638576050203) (lf 7822239238048180518958) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407855819) (lf 10805428262) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 134148204118030) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 6715326497336932417564) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 9150512902146787754038) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 1157559260491448428) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 134148204118038) (lf 3424537) (lf 3424537))) (node (node (lf 97318390292621) (lf 6862945487022662680606) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 9298140915524447191126) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 4563714056) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3539277) (lf 945849385739436070) (lf 3539277) (lf 3539277))) (node (node (lf 93091568025196665124454420) (lf 7895990182247599030312) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206549) (lf 1157518572655034388) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 738667309266403340) (lf 139104664330421) (lf 139104664330421)) (node (lf 3383707) (lf 9002920932959310135346) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 565257) (lf 5829873768000938803216) (lf 9002956961756329164850) (lf 565257)) (node (lf 99517816152213) (lf 7379508369780556333096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 909815645347594260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 76970377658380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 6641611576436974796824) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924883483) (lf 9297978763947629002798) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191345281055680184474) (lf 141304022384678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 738671705299648532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882882575) (lf 7822131141761518780444) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 9371909859828724056118) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 137449758998638) (lf 2105565) (lf 2105565)) (node (lf 3195163) (lf 84666959052826) (lf 3195163) (lf 3195163))) (node (node (lf 130303739125901) (lf 7895963155152276619294) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 9372063014101892137072) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 7382286344) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162451) (lf 1107978974740693030) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740957921293) (lf 9371864802941729341456) (lf 1126010965704917060) (lf 24740957921293)) (node (lf 65424767508519) (lf 7600896320263237877800) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 127554154201110) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 945832893065232396) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 9371864819434403758126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 97867339956274) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186097745982) (lf 9076599806370551054356) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 9150341751067296202780) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 8043735281518988918842) (lf 1548449) (lf 1548449)) (node (lf 15906676901) (lf 945832893064773640) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 1107970178647883802) (lf 3162411) (lf 3162411))) (node (node (lf 91277957943850287122169870) (lf 6863008537417445982238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465169) (lf 10805428232) (lf 5436465169) (lf 5436465169)) (node (lf 8523751535) (lf 1098976173398310920) (lf 8523751535) (lf 8523751535)) (node (lf 3408225) (lf 115456103563302) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863667727) (lf 6346391613663047041048) (lf 1126035154961088580) (lf 43433863667727)) (node (lf 135252682408119) (lf 7896161319033439420456) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885001) (lf 88521021358106) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 90162503909390) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119859250954395) (lf 8043681219631762702360) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107741) (lf 9371927869829187059758) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 141303082745924) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 93461307244566) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678582280) (lf 7379535384781250838556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1761487) (lf 9150548940839411433544) (lf 1761487) (lf 1761487)) (node (lf 66527500509225) (lf 81366410756104) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277107) (lf 1044925280483065892) (lf 3277107) (lf 3277107))) (node (node (lf 16174686383) (lf 9371783745845017919518) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 945832896219463692) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1126015363751493640) (lf 16577896691) (lf 16577896691)) (node (lf 3506545) (lf 1125993373518823466) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1946361877) (lf 6420223625954293252120) (lf 1108013059601711208) (lf 1946361877)) (node (lf 12416622745) (lf 9150503889449974857772) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 1157560355171254308) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578791643) (lf 7382532110) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 121506572230805) (lf 8043744270026546003992) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228309023) (lf 9371783759039157452854) (lf 4228309023) (lf 4228309023)) (node (lf 1056863) (lf 141301337931858) (lf 1056863) (lf 1056863)) (node (lf 3375377) (lf 134148203773974) (lf 3375377) (lf 3375377))) (node (node (lf 102266259734699) (lf 8043708243428550230044) (lf 102266259734699) (lf 102266259734699)) (node (lf 128656686547147) (lf 8855392031758801862734) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250187) (lf 1125984577425457160) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 909817292064899108) (lf 3490121) (lf 3490121))) (node (node (lf 1089973376620331187) (lf 9298140884738121613342) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 46734814781461) (lf 10805084174) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675405039931916340) (lf 6051198665889813790732) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277179) (lf 945853783786160178) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 303125) (lf 6862900443329807499280) (lf 9224416969833048768562) (lf 303125)) (node (lf 134702591025317) (lf 8043591156435308150824) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 1157554856539291668) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511255) (lf 1098955282677284876) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047979033116695) (lf 7600842268271616311320) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001394393267) (lf 8043618181331607306286) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1157536166317735978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 9076536755975767752724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 104464343359642) (lf 9150296715071022415900) (lf 104464343359642) (lf 104464343359642)) (node (lf 1056829) (lf 9372026953419035902006) (lf 1056829) (lf 1056829)) (node (lf 1777825) (lf 1126035157578367094) (lf 1777825) (lf 1777825)) (node (lf 3375389) (lf 1107970178647638042) (lf 3375389) (lf 3375389))) (node (node (lf 130303739076749) (lf 7379472335485979164702) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 17247879201) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 801734195516096520) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293523) (lf 97863917256742) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5167751181) (lf 9298140877041540218896) (lf 1126015363751493700) (lf 5167751181)) (node (lf 65424633258023) (lf 7527172394363048755240) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 10805428246) (lf 5973385241) (lf 5973385241)) (node (lf 1117028513516011702) (lf 1098955282677530636) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738740763) (lf 9150404799263056248856) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 9298086850338686091310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 1157552659529269298) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 1098959680724041748) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692598437) (lf 8043555121041219354652) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 974953) (lf 1107962482066030600) (lf 974953) (lf 974953)) (node (lf 3309867) (lf 945840591525789722) (lf 3309867) (lf 3309867))) (node (node (lf 104465417232554) (lf 8043600158137004769310) (lf 104465417232554) (lf 104465417232554)) (node (lf 5436416017) (lf 135250735710216) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 127550328700936) (lf 62129856700463) (lf 62129856700463)) (node (lf 3514795) (lf 1108013059601661990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1044946171607187530) (lf 1187857)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 1157560354500165658) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827377979451) (lf 115454224154638) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 9371846792941266337816) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 9372080992216517935150) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 141303753916484) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 7382286358) (lf 3318163) (lf 3318163))) (node (node (lf 101166882300068) (lf 7896044218846057807900) (lf 101166882300068) (lf 101166882300068)) (node (lf 15638077641) (lf 8855365009061525962828) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 90162369576968) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 1125990074983694372) (lf 3424565) (lf 3424565))) (node (node (lf 11879653521) (lf 7896107270340352737310) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 141296640311308) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 1108013059601661960) (lf 16846348531) (lf 16846348531)) (node (lf 3252619) (lf 8707809052178392956970) (lf 3252619) (lf 3252619)))) (node (node (node (lf 46732801155093) (lf 7379454317788934766616) (lf 9076897092324469669996) (lf 46732801155093)) (node (lf 16711622809) (lf 9298140892434703007788) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 10805084198) (lf 121510733373595) (lf 121510733373595)) (node (lf 138004481663163) (lf 1062960569982205966) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 121506572181645) (lf 9372026936926361485336) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 8855337975369133785142) (lf 8523341855) (lf 8523341855)) (node (lf 729169) (lf 1157554862176436328) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 111058056986646) (lf 3490065) (lf 3490065))) (node (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9298239990318203011150) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1062939679260966920) (lf 1941613) (lf 1941613)) (node (lf 3260747) (lf 1098968476817408036) (lf 3260747) (lf 3260747))) (node (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 17247879182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 9076464693983683182604) (lf 134706483601589) (lf 134706483601589)) (node (lf 3391869) (lf 1098976173398458418) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 2751602697) (lf 8043564121643404345360) (lf 1098976173398802482) (lf 2751602697)) (node (lf 6936804533563976614036) (lf 7600878305864728363048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 1125988427461771284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975031351) (lf 765688907030675468) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210760) (lf 9371729699350954491928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015911276699) (lf 7600959373956556062766) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369947) (lf 1062942981353209898) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 909808493555662868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122058542678175) (lf 6420223628153316507676) (lf 122058542678175) (lf 122058542678175)) (node (lf 96718788214909369626001440) (lf 7896107285733515526202) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925349) (lf 76967290437640) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 8560090975604278968346) (lf 3490077) (lf 3490077))) (node (node (lf 8707709976289488437388) (lf 7379481342685233922078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330831) (lf 17247092744) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127590605) (lf 93465870680072) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539285) (lf 129749620391974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 94568470151309) (lf 5829873772398985314328) (lf 1108013059601662020) (lf 94568470151309)) (node (lf 65425170161687) (lf 8043681228427855724584) (lf 65425170161687) (lf 65425170161687)) (node (lf 103972048106303450790821912) (lf 135250735710230) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643749955258445950943320) (lf 8560235083095773691916) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1270064576834289691) (lf 7527109335172172431384) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 9150539919346505515054) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 1157559256599134258) (lf 16980353181) (lf 16980353181)) (node (lf 1056895) (lf 9224480003735157653524) (lf 1056895) (lf 1056895))) (node (node (lf 125355869667493) (lf 8043564128240474112028) (lf 125355869667493) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 8855355999663247949896) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 974887) (lf 90162369511432) (lf 974887) (lf 974887)) (node (lf 3440941) (lf 9224416956638909235226) (lf 3440941) (lf 3440941))) (node (node (lf 3288702993) (lf 7527109338470707314718) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 738678858970333196) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 137447141310472) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 1126034055449444390) (lf 3244397) (lf 3244397)))) (node (node (node (lf 44531361882121) (lf 7822131139562495524888) (lf 9224416987425234813010) (lf 44531361882121)) (node (lf 3825541145) (lf 8043618180232095678508) (lf 3825541145) (lf 3825541145)) (node (lf 52232909840411) (lf 141298250580004) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702429936701104186) (lf 134148203528206) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 51131384569883) (lf 7896134288639582126104) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1044946175029739594) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1107978974740693014) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 9297996768450533867548) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 8855419052257054507084) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449384) (lf 7382155272) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375425) (lf 801730898189238308) (lf 3375425) (lf 3375425))) (node (node (lf 32439284441139) (lf 8043699237328807100446) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 1157560353560641548) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315699) (lf 1108015258624950280) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 9076843012845057409066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 117110136348821) (lf 8043537104443686584344) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624059232283) (lf 6863008546213539004462) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356811) (lf 141301337702438) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034554964132026) (lf 1098993765584617486) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1126027460996972648) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227927) (lf 1062977062656868374) (lf 3227927) (lf 3227927))) (node (node (lf 90673421238059478307651596) (lf 6420223629252828135454) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 9150666041026793046100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1125990074983677960) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 801734195516096550) (lf 3391821) (lf 3391821))) (node (node (lf 93089501971846011145191444) (lf 6715398561528040243240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330785941) (lf 738678859507204116) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641074869) (lf 693631312992616460) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506557) (lf 8560199075189475590194) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 40134926082057) (lf 7896026197850478526480) (lf 945866977925742660) (lf 40134926082057)) (node (lf 1499191) (lf 8855256902879259574312) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 97867339808790) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672215) (lf 801717706868277260) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118757994471572) (lf 7896017195049270280216) (lf 118757994471572) (lf 118757994471572)) (node (lf 102816351084699) (lf 8855337970971087274030) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 1157559256062263338) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 1107966880112754708) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270361) (lf 7379454319987958022172) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9371864826031473524794) (lf 1564833) (lf 1564833)) (node (lf 15906709733) (lf 765688905285599240) (lf 15906709733) (lf 15906709733)) (node (lf 3424553) (lf 909811792090791962) (lf 3424553) (lf 3424553))) (node (node (lf 61026049810471) (lf 9371729702649489375262) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966972619) (lf 17247289352) (lf 14966972619) (lf 14966972619)) (node (lf 9298240007368016167116) (lf 97861098684424) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359067) (lf 137447141310502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918828892453732493) (lf 7379400274593406222360) (lf 134148204118084) (lf 918828892453732493)) (node (lf 104465954169010) (lf 9371864816135868874792) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384921) (lf 88521021112346) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554793) (lf 9224416948942327840780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120409073901723) (lf 7527172385566955733016) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 115459526115396) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 90164517175318) (lf 2105599) (lf 2105599))) (node (node (lf 3691372583) (lf 7379517370382741323804) (lf 3691372583) (lf 3691372583)) (node (lf 1459212463857270853) (lf 9150512912042392404040) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8121032777) (lf 115454223958024) (lf 8121032777) (lf 8121032777)) (node (lf 3359023) (lf 9224480007033692536858) (lf 3359023) (lf 3359023))) (node (node (lf 7583703057) (lf 8043618172535514284062) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 88520081833996) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 1107996566926999560) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408241) (lf 1044928579018194986) (lf 3408241) (lf 3408241)))) (node (node (node (lf 936845490254913676) (lf 9150296712871999160344) (lf 1108000964973805650) (lf 936845490254913676)) (node (lf 12416639145) (lf 7822320301741961707564) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1062939680670842916) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140467) (lf 97863917256718) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 85837127663781805736280076) (lf 9298086838244058185752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 8855355988668131672116) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 1107996569813041226) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 111055641018390) (lf 3162383) (lf 3162383))) (node (node (lf 163831125213227) (lf 9150485866255372320796) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052578913616040) (lf 945840589646282760) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 90167336009764) (lf 3506497) (lf 3506497))) (node (node (lf 102816619602099) (lf 8043735266125826129950) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 10804838414) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 137447141654536) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 1125993373519167530) (lf 3187075) (lf 3187075)))) (node (node (node (lf 116560313417877) (lf 9371702677753190219800) (lf 116560313417877) (lf 116560313417877)) (node (lf 67624193450011) (lf 7896026214343152943150) (lf 67624193450011) (lf 67624193450011)) (node (lf 120410684874907) (lf 17247879206) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 135247849963534) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9371873831031705026614) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 1157560360003092588) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 135247849963542) (lf 3473689) (lf 3473689))) (node (node (lf 103915460059301) (lf 7379454321087469649950) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314162220) (lf 111055640772616) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3359055) (lf 1044928579017981990) (lf 3359055) (lf 3359055))) (node (node (lf 93091568025198314593222676) (lf 8855220874082240544808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 801729254290505748) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513108) (lf 8560027917512914272268) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408255) (lf 9076707909254282559538) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p28828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390c2bd4f6b8df208cc0ea82890a6a1be41198225047214c4721857b0f6a1b1c37987dd011a19542618f598d6e1aa22f2c70f0eae17927a8c6b9094a0c5c07087591d571fc43884e438d7a16f4393c3170f861f143ae471d858605d439a87390da61b5c3ac87150bcb1c740ad44ed81ae032c07c801500a60154090804f0006001c000800509da1c9c0d280450bca08b404586f30dea1b1c36487b50e861dac29881dd04e602b41ae8bdb97b600dc01c8e030302061c7b54e039f82063c1c28f5097b72f6c6f6c6b90d7a15ea2f2c0cb000a001c02785e4996317441ef4c53816e1c2c366876f06b91e263c4835897b72f5425280e10e221c5436986d70f7e1de42de83770af92f562c0857b09460ddc2de87770fe21efa5e4c78b0fcb1f3c3f2472781f2035c065804f002e005437c822d0e4d1e3e2c0878986da00e2393c007000a179601b8fb903023d5a2bcc181006d13b6065804f02de00da0adc22504660c5a06bc0cb01f2005400b805300aa04840018007000200140ce86f9043e08b411c857909da0c3c13a82bf058e035c0ad87270e521cb436386c90d9a1ed43e586e10dea1c2c026808d016e130c29a85310f1217943c78e1d041607a42e685d31c85082e5e48de70416380a5e4c209040e37b25dec5290a391e3e0278003000e00143c7803700722ef47ae859b0b163d8c5e0c5d30a392ef60c78eab207a40ec10587cd8ba607a22f2c5e50bd210a41e384f7082a1e943fe87988f1f013c00380050f1e00da3c4c7890af60d5c2de83990f7a1ff43bf478f9fd6063c7ab44ed8af2005c00a80f9033a1be411c821f000600145e08271050e02b42768bc717791b3e1e5878f0bd21b3c3e64bbd802e00540ce86f904660894116805300aa04840018001177a0c5c3ab87590dba1b4c3bf871101c213842518bc889db005c00a819d0df208e410f8003000a13b45e3c1e503da174c2eb8f75040e3ada276c017002a067437c8233044a08b402981210006000400284ed178e038438886d30eb20c5c35c86bd18a6063c658815d0af61c9c5e8c7df0f6913b600b8015033a1be411982250196014c02a8121009e000c000803f06da13b4070870f0e221b74369877f0eb20c5c2738bc889db0db40ce86f90466089427084ed062e1d5c36e877f179306740ae87290e5e1b2436786e10ee201341ad853507312f1e065804f000e001425184a50f122f245e3815d211e0d6a5e4c039070a3faa5e3cff9031e3d625e0c579002e005407c819d0df208cc112823900a6015409080030002056c394872d0d921eec37086f50e16013404680b7098614d424c80e10e1e1c4436e86d30efe1e643ac8399062e117427884148f13057439386c70f6a16022bcc017002a03e40ce86f90466089406580530242000c003800102de0b0c2bc80e10e221b4c3ac83171782013c01b4785842a04ea2bcc0f9002a005c0ce86f9043e08b411c822504661e1404682c3000a0004090805300aa138427484ed0932127c25184a5062e1d5c3ac875d0dba1b4c36b87990e6a1f0c0bc85350a6216f420a857907961ed43ef87868f0b0b0c00280030002048402990b303ee05bc0ce80cb00aa013c00386f30dea1bdc36386c90d961ed43e587290ed61e24371804d0a6a14c40b08287015a1e1407087110e261c5436986d50dae1d643ca8739062e05e427886b90d761af42f2857907e20db41e5803f177a2f545e48bdb178e2f442eb863f084218ba3c2c4e109da128c18b835b0ec20e6436d8784a1671d343a786d30daa1d6438983170e3b13b407046f98282022c38e87bb0df12f8e0cf81a517c542b628883350666428e019805ea13b0d7484781608e6306740b046d18da21cc2843c0f9016e0134383907f8fc61b82586c6c50d8615142a38b0c94eb1f8c3c4476d8f9e1db2395c6c10d7e29d439590a30ce11cae53a86c10d7e1134843907f215a14643398271213a0a8429a8ce7193a33248588cfb0e564226681907b8a5242ba395c3e507961e2c365872b20f6148c84450b19992149c857c01318c542b653a90a30a39429636286c121492bee2da85ad15f542ae2ef85dd2153076c84fd09f0795429e3d1878e8f1b1eec3c650a58306168283fd07f2147173c840507fa10e113453a86c30d821afc33982712146087c83f50a3a1021b0c35f862b0816428429a8ce6a1430f340ee909f8f1e1e8c3a450878baa421a84ec5351969426e0378c12a13308b461c50978f761d1a84ac6171599424e30a8b72a1231b0c36082090c01423e397908d8f461dc2845c37306b542262988cf094eb1b0435f850709fe146c2b38a750cea121c843d08321011d963ef8764a1071b0c35f84210c5529d62b485670ac2146c36186bf0cde29d483fc62d210141f636286bf15822b1c2d5835ca0f741fc0af817118c529d61948321054e09c428d851703be29d429a8c4a94eb1afc361832f0642091c315840b0d82180419981ab20fa108483d8161193e323c648845d14e941ee39586cb0f1614d483d9083079941f6843819f19b633ec36186bf0c56102c210908320fa0f343c586cb0eda0d6c1b98cc8a10f14d464e50858f9e1caa841cc4b19b6117467350818a6e14d46824a758d861b045618ac50bbe29d238dc7e30e3541fe0cf8160a0fb339c0cf8c76a0f7339c83cc53518ed41de199832f02a1) (q (ReplayFast.packedGroup 6 0x1584644c51f0a3931a60538c8906320c740c98c8d00f208642928c68991b1954222844b00fe086429285ff0b121472644cbfb18be01e442282d1039205540c9851f18d314742b08f6498bf049c32a850d088a112403f897f0fbb0b440e483368df32fec3ee82cb0df10d5e065804f06ae00da600c52707152ff6093809c91270c7c08882ff09f6134c26e86551126011446c4bfb8246043a5edc31f02220bd417f84fb09ba195453ac8b9008a222a3eec2a714ea043c37cc84f0d5226d21abc65701ae03e40538015002e000c0c686f906ae0c6c19682a7021e2f543c7c97d04d6213a1abc6f90312063407c80a7002a005c1ab812d0fba1f8404e884502220bd4269886d015a21da1abc0030f1e1be432b80d701f20d5c5eace9305023a42370c6e305022ffc600833686af0634053801500a60484001800117aa0b6c18f809d0dc20d5c427885310960bc417b84a3057e213443180e1049a1adc45bc717062e1b643af4357863e044417a84d309ba22dc45e835711711b860b7836d00063a4437083951d352f561538a75021e02744274a758246049c42747e18fba043c19b88450a1a19523eec123024e21123dacc8b19120cda3d0cc6918d60cda3c7c16f0cae03e400180070f1e1be47518ea5050202dc38e815e8df3032c00b80150032029c07c8657031a1be406b80070f333e2c1408f788df31e6437c831b065a0834087807904d625f23ccc2a70bca0c6c37b812d12fe1aa4422478f8cae035c065804f00721e3c226818f031a03e40538019002a005c00180071d661e643d083830ace301433c8bbd0d351e860018e968f33063415385e506360c7c179809d0d9a2114022812f10aa3aa41b0c3610a391e3e06b80071f3e013c0658039015a11340c7818d0cae029c00c8015002e1e3c1c1837f0ace0dac3cc86f90cf219ec196832f041a1a6c26d807f07f614523ccc2a706360c8417b86f70ce2085434d478f81ae1e060038f908df31bdc096886d0d52289237bc0790dee01fa366c9970d52212232bc0d70196013c32b803703021be232bc6cd019603e400a8003000a195c28c85d30bae17643cc87811eea1e3c7b447999d6e3ad43c7c411011a1e261e68a750de91e06103807900fe04e43bfc26b0ded1c7638587058f761cb232bc65701ae1be600380051e85195e36680d7019603e40538019002a005c0278003000e00dc32b821f01161bd43648707016e09c40f582071d291bde22286548de7081c03c46e397f62ff419b46e186b21b7e847815e8d9b035c00386cd0bae3e7a366c0d7000e00147a180cb009e00dc0b780ad01ae03e40538019002a005c00180070cae087c04586f50d921ca40af8f788caf07b40f485e5040e04b4100897f108a300c32b46cb8bae1472363c439095e1022354c1270caf11240514655824e028a2f2c12305ea043a2bfc6e10fc61daa2bdc3cb09db0d6c273c76d0f15130e3d187e8897b022c37a86c90e860772231c5690a3910562b5851c881f0b1c7a840d781ae103629a800704670004716415b8ad60daa06bc0d7009e056c0d282328733103c20684f686ef17441bb42258ad208921bbc42107bd0c3e3fe87528467032c0038005006e3f0c0c08f5e844b0a840b6415b82b60b1c18780050002000c090805301ae005c00a80f90df21c740658055009e001c112804d0dbe1b8436386c90f6a1dac29a85310f12032c5ea8654844b130c07c84ed01ae032c0278007000a089432a839508c2005c00a86f90472087c0278003000e00141bb42258986056c163830f093202b400b801501f21be41198239043e13b406b80cb00aa04840278003000e001411287b50d8e1bcc3ee808d0a6a0e642308376873312f41cc877f0f021e0c36e86d30dae1e943d0880109ee1aa4206865708c508960ad82c7061e130c00280010006048402980d7002e005407c86f90e3a08941ab858086ef00dc7e18181178e0a847b94225800a0004001812100a6005c00a86f90e3a015400385350a622f520adc4c30932001400080030242014c06b8017002a03e437c871d046608940658f510bca038436e87110e2a1dfc3cc86d30dae1d643bc815b0d7a13c42738017002a03e437c8239009e001c0028377009a1b7c37186c70d961ed437b808d0af6105422e865486ef1af427884e7002e005407c8055009e001c000800506ee1b3436387b50afe00dc6468181030e317a366c6f904721bcc0468535082a11741cc437786ae0dda261c0050002000c090805301ae005c00a80f90df21c740658055009e001c261804d0dbe1b8436386c90f6a1c1c3b580b706ba0ae429a853117b5195601b86550071130e00280010006048402980d7002e005407c86f90e3a032c027800709860ae416380b70e0a1c2c36386cd0f6a1dbc3c7803700720db41ad86559c0606040c38f5c8987001400080030242014c06b8017002a03e437c871d046608942768055000e3d442f286dd0ea61dfc3fd8f6b0caa02dc383870b0d921b3437a876f011a130c29a839906b6128c1bd80e10ef21f1438a46558002000c0908053002e005437c85e50dba1fec3bf8753044a08cc7a881d50196015402782890a6a1be411982391f8219543f087e70d921b3437a876f011a130c1cc803906da0d6a7e0c6b7098e1aa27b5c6f9046608947b580b70e0a1b1c3da85350a62) (ReplayFast.packedGroup 6 0x14a409d4491824a03c419b84b5096e07244298861108e0b0439940ed81f200540028001000e000c090805500a6005c00c80a701ae263c087884b10a2211441b849105660b5416c80ed108e2184399885307761dec6fe83530a9604ea3bdc4250876111c220885910be215c12a85e1093a0682399c4a10aee05e41bd873b0f5e1dea248c12100a6005407c80d7000a0004003800300aa005c00c80a7131e043c4258eb7106e04944288845066e07240e881c3108e217436682bd0d7a011442a87331ec203cc24884b3096a12dc42b885310c2178c2bb81790d1e1ce43e287f49ec304940778f608e671af415e8001000a12e426784db09aa216c431885905da16b47ba808b0dea1b2438380b102b2194c0ba86a71ed21cca7bac24d0c2e0c5c7ac8f6b8eae3da63fe87fa9ec30ed428a844100f93ade00180050d6a1afc36086c310c6218442f82c10bbe09540ff874d0da61d6418b82e305d202c40458eb58e0e1f8e3f186f497b70b0412a87998bbe18da087c0050002001c001812100aa014c00b80150032029c07c80d7131e048c087811105ea0bec17f830317b60b6c18c84f909f6136426e884101e227545ea86b708262724754879910ce01144384ea9911a0114460479986420c743cc814e9d2f184430b88e88f33001c103812d042a3a2c31881670f3214dc1168ff088270ad412681d7062e104c0fb4c5f8fe21d325eac897008a23824eac889008a22924e4c887008a2272420c83b008a21024c7c127013a195421284fb0a0614342228449089610fc088897f139e27344e989010d7601c44d185e104aa06140d0849b093a27244ea82d9066e03cc16d8035131e0af431bc1ff062e104e3a687f10eb1068635d83f10f261b4c3d387d309ee104c31c41858392070c4c786cd057a07fc3a6874f0da61b543ac8737062e06840ba40d781f2029c00a801700a604840018001000a061432580d704960c6c1918bfb0c6e2114132825f1096213415f86f90f1e0aac15681d502ae07dc3a790b30daa0b9439b884902ea058c423463786460c6c125826704d6098474b897d12f625e415582ad057e07540ab81f70e9e42cc36a82e50e6e25dc0ba816312e9035e06b8637000e1c260008e068dc70f2c05b878b0dc31f3c3844637802a1b8407c8019000a00040038003009e048402a8017030a18dc42286e3063a2f540a7804f024203e4370863718bd2f5600280010006013c0908053002a005c422801910a22f54190831d06320b6c325884b057e3aa40aa855310be095420790b303fe21842ed85e10d2e12c442b4ea9802a212c15f831905b6192c06580a700a604840278003000e000400285791d460a1c42782f1055e21340ea824d1c052f5618e8ea917aa053a754c0cb00f11b8e00a86e1002e2114065804f000e00143718c5f01963aa416880369d53032c62b81c9006d315e62b8c55066d317e4228bd581963a4a449c2851f711b8e00a8017108a013c0018007000a2f542bc80370392063403c864b014e1b8c1568287109d18de32580cb024e027432a84250a0614342228449089610fc449807f12fe273c4e689d306320c7462f849f0d763a4c0aa853b1d52176c1f887930da61e9c3e984f7082618da754c6971ec217744ea4e93825a00da0c2c001000e061406b8e0698bf0c7c065809d0caa10942228449089610fc03f897f139e27344e9849f0d763a4c4c782c318bd3a4e0968dfc9d17154c3244e8980f237aa5dcc1c905a204b45dc8bb7066d31a60e482d1025a0642449c0cb0caa224c21284450892112c21f898f139e27344e982c3093e1aec62fc0e10e221c4c36986d50f4e1e541cc83ec8df30afc7494657824e1954286833686af1f5c3a741858cae032c07c80a70032005400b8053009e000c0038001000a0d5c01b8181030a0c6c5fd86f9108a09945eac0791d191f862e7851c8df304841358e9712fa25fc0b18977008a0d0c4c141858196013c01b8181030a05f405386e10fc20c7c19086f9029e211237cc0cb006e06040c2818702fa027432a86f90a061114224844b00fe25fc74d81550a4217fc23186988fc3053c3f04893824e317c04e46e1814e048c449810e86af195c07c80a7002a005c029812100060004002835704960c6c1918bfb054e1e3c15c8e97108a099412f884b1d2621321abc3570cae035c06580f9014e006400a801700a604840278003000e000400286e1063e1be4449884510a231a47448bd5006d3a2618c80a71d163a2410b828110963aa44274bd5814e04b44258ea917aa213a754c2bf06320b6c15782f10cc62134430824d1ea131a603d80790bde110474d803f095e0ffc2ea8f9e9127029c5ed80ad11251be6065809d0caa13ec2228449022201fc4bf8037025a3a6c2e48f648dc3032c0538bfb18d221144288ea9006e029c37c81c90dc2063474582811d113aa603d80790bde110474d803f095e0eec1ff83530ba217541e885530486411c42c885f0c2a213274dc12d05a20862634c0cb024e027462f803686af195c06580f9014e005400b80530242000c000800506ae31a418d832317f60a9c3c78e97108a099412f8079109621340eb8e8a9d2f0ae4125826704d609844bc897b1d27075c16e8e03a16607da634c3570006001c0028e8d06ae195c06580f90032005400b804f000e00146348036991b))) (q (q (ReplayFast.packedGroup 6 0x3a40728dea8417154c74586470b8e18cc0f5823e81ef048c08b84df09b2134c27f84f9097202c40468015002e01540908003000e000407b820b107221fc43b88750d6e12640ac80db10e61c3c38886dd0da61e7c3d384f7073210a4232887b0c96194c32685f710da21f41648696841703dc091811709be136427f84fb0162006400a804f0006000400287dd006e1e5435b88f10416233a3cac0050002000c02980150032023405880f70f2a2fec0918917022d22de0908bd51082275406c82e9044622da440c5531d16191c2f586328f2b048c08b84df09ba136427f84fb0972048402782c9066e07240e180371d522f54420820b0f2a0b0c06c870f0e221c5436e86d30dae1fec3ac873902ea055c44089d503be090c15488858b9e18aa440c2e91d2e3d6418b81a304a222523cac881008a2212105c5531d16191c2ed85eb041608fc31940f78246045c26f84d909a612e4058808d002a005c02a81210006001c000879511e203dc434883910f621dc43a82bf123523c635b86bb11e1248e14181dc9237126406c842907d9246636d87b081ef00040038003009e02c45fd8123022e13fc07b891789a6031a3cac123022e137c26c84d309fe13e425c81210f2a21a441c887f10ee21d415f80d90d6e1264387871102b21b7436988730f3e1e9c1cc84650c96194c326886d10fa0b3c48ac5f30d2d1e56091811709a613fc5fd804f01ee031a37ac6b7097b228c44d8981116903de09180d703920b2c19b40d7806e3a22058c12301ee023400c801700a601540908003000e000400280b104960c6c191832b065e099c135826104de2fec08b84b909f213ec26984d909ba137c04f84bd01ae02e403986f50f2a260450e8a1b02b228623caca2b145a056451446f5941e282c0ac8a0c81af005c25e80d7018d12f635b86bb14a1035e138808d002a005c02980550242000c000800501ae1bd425e80d91246246448d89270852043c2ef85db12521a5c15281ae897b000c00287110e261b4c36a87590e9e0c5c3ca81f7045612f23caca1305d2281237ac6f512320af424889148ef71b543ea46f5857e283c5088a0d093210a4364c0db07db13dc38887f10f4d035e09080d707da0afc06c87110e261b4c36a87590e9e0c5c0fb822b14460bb44fb43ed9242011448b40d793ea011450440b18246027432a842509f6140c28684450892112c21f8111022e0b6c17a82fb05fe0c0c06b80bb00e20fb433180b10d6e1aec5a540b18d92124c0588adb08262baa364cadd08262bb2331cb4515b22ba435d841287db2c6c35d8b15162e2c640acc4930161035e16d80d7144a28e450a891f05721aec12880ed916e036206bc07f05b6035c49a893f12c2256c4af89470c2a1adc12880ed025a24b415b8159062e05d43ac82378fe21cd2076c6311ec5035e18e831901ae036438887130e2a1b4c36a86d70f4e1e5439c814f025a0854076849f07da0fc4331823702f205d42b781590d362a842ee8aa2846f298411b8a628cc72c5c58d82378d760e62076ca5f162a2a640ac817481af0c7415c82c320762952058c4bb1f810236090805500a6005c00a801901f2035c07680a706362fec11b884504da217c002800304ca212c12f884d0d76260405887070d921bd4046842908161e3c4288837065e0c8c125877b021e176c2f085df10ae218425984410d2e198c33283df07fd260616e84128ef7048402a8053002e005400c80f901ae03b4053831b17f608dc42282651096214415e82b5108e1e3c39bc32b0636124475788488923058c0d44237865a0c8c12580a70006001c002826704d6098413788f512fe25ec4bc898b0892027c03989850bc210b408782bd056a25d40588ff90e0e2604364849b0dea0684046410f8d7607fc3a686d30eb21f4c18b82370c7103b607c8015000a000400380030242015402980170032029c06b898f021e2114076885109221dec18e82db10a2048402286cd05f20c04426886302a614ec2a8855310ba217c2d582511c8512460028001000e000c090805500a6005c00a8019014e03e406b898f021e1cdc0768845063a40ec4238851056e124281dc12d029d3fe609284b5006a03ca39bc0050002001c001812100aa014c00b80150032029c07c80d7131e043c39b884a9f83109c1e384f707da3dd63d387938fe21e4a3d6c6d90f5a13da75bc2f31eea213a39bc0ed01f200540028001000e000c090805500a6005c00c80a701ae263c08788510e6e3adc7bac2db05f20c0442688631ec31adc2094737800a00040038003024201540298017002a006405380f901ae263c087885101da124642782f31d6d03b607c8015000a000400380030242015402980170032029c06b898f021e20dc092884501da0b4c39b80f1096a12dc248885310c2211c399c2c50e651cde07c8015000a000400380030242015402980170032029c06b898f021e20dc07682d3024a2144422807710ae12444238737066e070c75bc6cd1d5f01143bdc34310a91cde36086c30d8a218442f885d093a0b142ee842d0ae60fc40bc87950fae1cda248c2d3039204b462b40ed800a00040038003024201540298017002a006405380f901ae263c0878851108a20dc4258eb701da124415982d505b2211c43087330ef6214c25a8f6110ae178c746813b0a523aba7b0ce8d0812) (ReplayFast.packedGroup 6 0x104082888d10ee21d45da8de7176605d418c87d082eb070c0ba8337110605fc0d44877907e01e443a887706320c8418082f305f2249a43bc1751772220a43ac1c3006e0304366c2f30921035e06b879f01b602c400c80150d991c3e26785148d9b030417981fc81af035c3cf80db0162006400a804f000e001436681fd0e1e0302439c4cd0a291c3e0e18001000e0b2438741fd83fa21ae1a18868908308c411c8e048e1f2efc5e183368df312bc1c646cd806e072409682d118ad17161af83a08aeb1b142e241fd808a010c36640d781b61e7c058808d002a014c001800101ae15d406082f706861c3c35b8bd481af036c3cf80b1011a00540278003000e000400281fd038601e406080d705963014601833683fb01e402780c30182035c16581c90df207f45da8bb3066d1be65fc8bf7066d07f6027803906860b2c2bc818f09520eec090884113920afc06c87130daa1d3c0fe81d50552120c1c541fd83ee07f412a85db0df21b0c2238e8a8deb0c0417982f90de921a642a8041111d1f763ac83168fa30c0417982f9124e1bd23cfc79f011a001c00080051bee013c7498f028f3f023400180db00f2001c742477581122292387c31d05b6048442089c9057e036438886d30eb20c5c12a86f90aa6054a0bac1c30586036438a86d70e7205d40ab81ae821b063409d40e7909a010444440db8162023400c804f000e00040028127013a19542228449089610fc07380db063a043403f80c1052e0bc438786311c3a38c41188af115d6183c579470fa07600da2bac2f3018111961ec83db0baa122a086cf03009e119206dc655088a1434093809d0162023402780070002036c03f87dd006e04340038001000a37f400380010296381c25cc5311c510436093809d0caa111403f810d0cad036e32a84450a1a049c04e804f01b5039e02780e705ee03047818127013a119637b8e931bed039e07386550a1a13ec06180c10cd61ac2086c2c9018103a607480450086265a074c9cb00822a5a073c655088a1434093809d01b701fc3ee80371bed02c60468015002e014c02a81210006001c0008005024602c4073824b06362fec08b84b909a6136426e84df01b602e4074887f10ee21d443686b705c6194c086826304ba21ec434860f056a10f635283999ed60c5a086c87f0d6e21d40ac887310d6185c4c0886904d201dc3188eb081d30cac18d826504be09b447881b1024227244ea898114e9036e091831b022e137c26c84d309f212e41978323024203a441c887f10ee21d435b849902b2036c439870f0e221b74369879f0f4e13dc1cc842908ca21ec325864d122a21f2074c1230636045c26f84dd09a62fec125804f04ca097c13688f101d20994195831b018e124406b40e982422f5442089c913aa0afc17488b71c05039e0588019002a005c07482ff01ce21bc433804501ef0d0c43840e781ee03a418182ff05f60bd4190831d06320b6c05881230032005402980550242000c0038001000a043426e811101760d0c46788b5111a228c37a88c70d6e194c25f80e70aea1454212843d1196184412888ed0d4a1fec36e87570fa20c5c31c82b70bb63a6c441443d888610f44618159118915d625f86b7076e0ecc46488bf0b5a125435387fb0dba1dd43de837b0b7a15d429d8883044704b40aa410d81d20c0c17f82fb05ea0c84058808d0032005402981210006001c00289d51d522f5453a86b71302272411184fb09b204344408e970c623c9a111c015016203a417f80050006048402982f514ea0bec4ea830317aa1adc4c089c900323aa407b83210246001c0008111044610ec2238e970c6224b6718828b81c63ac2111cbd513aa013c111828b0df224a41dd86110ea524a61a286308ea71d4c7478def122f04b401d475381c638c2145c51501cf03ac0738dea8447154c74586470bd60d1431940f781d20c0c17f82fb05ea0c8416d80b10246023400c8015002e014c0908003000203dc437883910fe21b443588670d6e0ae402280d910e21c3c38884dd076a1b7436987530eb20c5c128822310f60a2c22386530c9e145443b84ab10f903de074830305f60bd4190831905b602c40468019002a014c0908003000203dc493834306060bfc17d82f506420c7416d8916924f20fc46788b511461adc15c80d90e1e1c4436e86d30ea61d6418b82510446232c145864b0ca6193c46388cd0bea12ac34b49178242013c4ea8ea917aa29d442086b70572036445b87110da61d6418b82510df2154c0aa812d006e111c7458215041237a237cc8dd008a225207bc0e906060bfc17d82f50162006400a80530242000c000800501ee0d0c37ac6f5119d03de09089d514ea21044e4824d0df103a605881230032005400b805300aa04840018007000200145fd811709f213ec27e84ff09a6136426e84df01ee02e407482d3066e245c43f887710ea21c435b8159008a21cc4338077038e21e42d58eac922f0b4c19b81c31d52245c48d823f03c218ac123491b8aa60d4a48bc1c314ea2f5416989d511023a5c476891701c618c4710822d1c21245e3188ea7045a3a7a476c1ed178e17342eb86530c9e1a5c47640e9824203a4434887f10da1adc4c0879510d5082e2e981ea81d303a435b88f10416233a074c12101d2070c4e48a75130227543cac23f03d6174c12340e9866e)) (q (ReplayFast.packedGroup 6 0x43c15e849112e90326064897f008227e2064c0c9024a0484224809f00e6036c02089f701120d044fe40db876a10f44c5898513120d0435d8159130d03260648041008627ea064c977008a260a04ec0d70162006400a801700aa000c00380c9013a036642280db10dd02760928121013a1954354807100e6109427d850b089610fc4bf8a07146628e451a80430bc21aec12a81591462068451b849b0b8a28ba064c0d7024a02c400c8015002e014c02a81210006001c000800501b203244288041020a041c021888d1182070c07282d301d20cdc17c88a301db02241a388c481d31ad436086c3119a232c6028077030a230a072c1c3024a226c37a80e5066e1ad436086c3119a2f6c46540e5859a0b6446686b902ea12f2064c0050002001c001805500a6005c00a80190162035c06c808d01ca07dc02180c908760acc0fe40c98086041c082812103fa032435a86c10d8603a4076834111ba237c46a8185885a0b6a076c1850d861afc31880ed115223ac74b870e81db1b0c35f8089116622bc3078f270cc63052074c077180903260e182d3024a0cdc18082f305f203a447880c90682238445c88a511ba1844128879911aa10b43cf88d9095a133428a83bb077e234446d849b09ee1e943d387a90dba1b4c36a87fb0eee1f547ac841306f50326169812503860cdc18082f305f203a447880ed076a10f406483f1115223a447588bb11c6239c2168e970f3d0fc604488a702b222aa064c2d3024a12cc03b80c901e103a62a98e8b0bee220432385db0bea0d0430588df11c222e446a86b901d10b6e2ee849d051713dc7ba83f083ef0b4c0928121009e07f40e18185109a07dc286843b088e0cdc42c885f06021854318892d1e4d07de0c2884d051621541a0885903ee217c30a8465109a216442f86150d760ed40e182d3024a0cdc21e830110b618c40ac863710ad0a2e0c2884d03860a2c35a86bf0d821b0c362886310c2217c42e84c705d2094430885ab1eb21fec36e87570f7a0c5c2de82c50a76088c423428b830a21340e182d3024a0cdc16d830105e6218c42784c705161d4c42f86110f32215c21687950f3e216c25688728f3f1adc24986530eeb13dc3ba86a48f3324a431b47538d6e154c74585f70c8e176c2fa88570c162184074c2bb0c9e1274074428b85a604940e183370602218c35b82db030a213442c86171102217c31884290c6e215c0ac885b095a1e5428a8f2708f21d4c145838c8f2b131c35b83bb077e214c42e849b0b5613dc7ac87759ed21e9231bc0771d61119635f86310e1d10f6092843c83ef0ed448d40e5800a0004003800300aa014c00b8015003202c406b80d9011a04840fb8105020e010c0fe80e508760ace1a180ed91ae06143ba40e5838618dc07683b508ca0d040c2812501ca22a447486bb130222ec16682f3066e1afc31888eb0c221c3a072c089115e0acc07286bf116618c4307870f982a313c331c0e317ad0396092833706020bcc45988a10c1e0394455843d895a1c3a159c2550d760acc16c831711621d642ef86d3049b1d340ff40ed838604940c288a5049a198c07688dd0d76260445c82cd066e1b0421e88de8cc70c0417988e11ec222e231bc89d0682227c0448899030b0be40c2446583861b0c2a98e8b01da0d0432385c706020be4319443d85821e62209c5b70c75039612a86bb01c907de0028001000e000c02a8053002e005400c80b101ae0364090884b03fa3adc0c2c1c3036103b609286c30aa63a2c19b81550a520b5409d40e98d4a1a2c3fd87fd0fd9039615a8653087903660928121013a1954354807100e6109427d85030a16112c21f80d90082041407281c3030a05d407480ed049a0954578417585f21e52076c0e901da05d435d8b4701122bc20c2c2cd05e6195a0bac4130cc60ad457885e10c6d03b65718089162d03a6568808915b5039609080e915322a6c5398aa10bc2095435d81a102b2126c54e8a9506be0394071838c81cb119424340d98caa10fc2258125013a01cc03886a90196273c4e6898f1346274c2f080e504aa1aec0c281590cae274416d80bd136a0ad431b40d78162023400c8015002e014c09080030002035c12580d901da21bc4bf891f04ce09bc0828a070f3e28e2076c24b04ca09ac136889b10a220fc3e888ca81b3035c195831b049602c40468015002e014c0908003000200140ba80d9108a20e402081050086219c43881f701da0ae4161886d092221920fbc3b5065e0cac35d86bd10f621e42a685c281b3092c090826704c209bc06c810500860d0c0fb483b8a4604e2172c32306360a9c156822b8bae07a20fbca09148a1e7c49040d991ea25e44c5897b057e1aec06c87110e261b4c36a87590e9e0c5c11581f682eb035c12580b1011a00540298003000e0004002826504be09ac136817505ca37ac027883b0af23a3241dc32b063606a2172c12101ce20ec02082e5106e212c3cf885e9077212441d8887112a1f46082879f857e1aec07646c9808a010c424417581ae09ac132807881ef11041dd8f03029a0d4a06bc0b1011a006400a801700aa0484001800101ae03dc437897f123e19540838425088a112c5198a39093e1aec36440f781ae02c400a80170d52211406dc04301ed035e058808d003200540298121009e000c000800501b61e7c06b8851107e) (ReplayFast.packedGroup 6 0x1472159c6bf0d8a2c3c0de86c101ba167c2d081a10ade1ad4288833506661f5436a87c10b7e0ec4851882085171774216849d0c7a09461f787930fa5092e36186c50aad085e62e800f181507f62ec851c82b31b1436080dd0b421afc3618b1116260cbc194832103fa14742ec85d51d362b4c2ef8159057a092a0acc0dd0d8a1b042d0818702b22f4a0fec5cb0a3907de36d870283e303d44a241a18d7e1b0c58886c50a7a2c3a06ec6bf0d862c443628b0f06660cbc0d080dd0a76150c0aa8a2281bb07f419481a1065e037428b86c30a361b042b2856103e2180410b85ff0ac615bc362850d0a0e07dc2aa84010042176c194832103da0ab405386bf0d862c443608b130d6a143419a832f014a22cc08f825b086a18f43e987d50da61b5438887ef0f82094405e8945094a0b1c06f42518d7e1b1458786c116261ad458583df092e0d043478aff061a0e942df41f783ee33c20fec5170d8215940d085630d8a07f20d0c6bf0d86146c3168b110d822c4c12881a10bb617741598b0307520a2c1daccf50a6633c2145c6bf0d822c4c3618b110342177458185db056609442b185170d8a2c3c28885430516288a1d4c5630a2e1b1436186c10a22155c145c12d0df216920d0c1a10256158c2b2856f0d7e1b1458786c116261ad4010818f14a606e416281790e6a1ce436986d70f7e1fd434784eb0515068612880dd0ac6146c28b856f0d7e1b0c58886c5161e1b0458986b50a22141c19a832901ea251425282c70d1e1fbc36987bf034217fc37c85a515ee04b41d48a23037a150c2df425181ba146c28b86bf0d862c443608b1315a618042ef82b30341037628b856f0d7e1b0c58886c116261ad403280dd02560944569813b0bbe0b0412a858b03fe2bdc3a784a10daa1fcc347425181ba094415985610ac6159428b86bf0d862c443628b0f0d822c4c28883290642081c1548ae7057a177458186f90b4a04b451185570a860dee6578c95050633e2128c51b0a2e1b0c36082150c01092e1548ae681bb1afc3618b110d822c4c12580dd15a6177c28b851b0c0218b4128424b8ac6159428b86c50d8207f6288850706660ca40c8838d0b4903762b185650a36145c36186c101ba17fc0fe81f71a0503762b085630aca1b0435f8b130a0e13fc194832100ea01dc459894501ba0ab42458ae7161602b43288c5083fb15842b2851b0a2e1afc3618b110d822c4c1978329064217742ef8b0315a601d403b821903da22cc15681fd01bb1afc3618b11086a096c032811f0d822c4c4a284a5058e029c06e87110da61bec04c8511066a0ccc125858b0603018401c424b8aca145c35f85110a1a0ccc197824b05cb0d4c0aa8af3003e288a159c2b300ca15842b28517004215bc35f86c316221b1458786c116260ca4190812b031e294c09d81b9058a05e4103873905521b5c5738715057a1774581807500ee22cc4a2811f05b7129407042bd9a1a327c1418cb68567146c010856f0d7e1b0c58886c5161e1b0458986b50a1a141c0f8812b031e294c0dc82c502f21ce420486d716061fd42ee849d0d1d07c635f86c316221b04589832f0652087456985df18ca304c0f881e9196d0a2e0fb85ba849707f4010853b00ca1afc3618b110d822c4c36286b514a61684162851b0c5a092c12885ff0c0201d403b88b3128a047c12d8435094a18f40708eab0fa5094668585331a05092e35f86c316221b045898511066a0ccc2ee85df16062b4c03b8061006d07f636086c50a22141c1998329032216842d28563071907de35f86c5161e144427f8333064206bc1d08a890b5e2bfa0d0cc1300122f4a0c2c063104105d62ec81ec8143143419a832f014105665f886bf0a220cd41998bad00c2014441040e78baa039a087c5d7054607b2083c51903d903de29485cd212103b614190a081d342143c540e78d821afc33884810e55036e19983210351035e06b8cfb01b63322072c45b0795036e36286c10b4a004c631818f01b300345e740d7a16233ea064d0af199102c636286c10aca167a04ec54f0c9102360e4903a80ab015415d82b71261015649582c512ad014e1f680e080330c8427f8114802f006400a801700a601540018007000a023405880d7013a032406c80c904be036c072804301ce228c07688c081cf039c1a1834511ad039e12f808906862292072c26d04be0994195824b02422144425884d10be1aec4c0878f01ca215c21685e1021e0af4366884681cb09b442f80e508520d1442c40e5896609b442f825f109a0994425832f06560c8c18d824b0242013c0728737108e06a415e82a5021e176c2ef869710c10396259825f04ca0c8c09280f305ca03dc0b1803a81b7097c06486c901ce21a406d8041011222341a0889081b7032442886c910d50326197832b0636092c092812104ce09ac130826f0192036c083804301ca281c50a8a3901121aec51a8981087e289404f8073146610b42f0810f057a12444f840e584de09841358267065e092c0928449013e01cc07283b5087a03a41a08a0d149a291c52586bb085a1784249828a81d3022450e8a0514322884249842d0bc20682072c32b0636092c5228a09142e290435d842d0bc226040878a27057a12444f940db84de0984135826706560c6c125812512fe25e44bd898b08921aec04f898100e61e3c4c2842d0bc2)))) (q (q (ReplayFast.packedGroup 6 0x47c12d815914a606e42b985bf0f821b5437e80dd0672026206ec0dd00421afc12688b303422bcc2888335066600740c240dd8d7e1b1458781a115e60eb43618b110a821b04589815914a615cc35a81b90b7e1f0c36b87ab0eba1f0436a86fd0f7e1b4c39a8711042e037467e85df15a60b1412688b304b6047c1118431065e0ca40bc812b043a019403b8095021225120acc6bf042e088c3628b0f0d862c440d08af30a8203743608b130a220cd4199832f06520fb42ef8ad302b22bdc2b88cef087608740cb8077060110ee36286c3026604b42af433980ca10220acc6bf0d862c4412688b304b6047c0d08af308621b1458783ad067210ec01080350066251441081bf02b21ba437586ed0da61b5436b87110dfa1d743d58109012d10ee06e85110a0e0e42214c6db0e490fb635f824d1166085c3628b0f01ba1b0458985110a0e33f42b88af706720fb41c843398d7e093445981a115e600748568820849b088c35f86c5161e1b0c58881a115e6150421880dd0d822c4c35a8333065210a421d80a100ca01d40398ad3128a0b0412a863d06721f4c0cb86d30256093221dc2230d7e1b0c58886c11626177c5698075014110a610b82230d7e1b1458786c3162203743608b130a1a0cd41978a530ae633f42ef83f115a5085e36286c3034210a410b43ed80421afc3628b0f0d862c440d08af30a8210c41d686b504b618f43ea86d50672047c3758945006220840df805c8673008435f86c5161e1b0c58881a115e6150421886c116261ad415983ed0ae220840198af6842f176c11186bf0d8a2c3c3618b1103422bcc2a0843101ba1b0458985110a0e33bc2b9857114a62bdc1c88021006600d4410894507da096412d8255144622cc569812d00ea085a111c6c10d7e2c4c3618b11160617743628b0f03422bcc2a080dd0a22141c197833915ee0e440108223087633f42b98a53006600d44108945087a1192111c5070a22037435f86c116261b1458781a115e60ce457b839100421b0c588854106660cbc677857314a600cc01a8821128a119412c82551446088c569443b8d8a1b0c214c5210aa90ce62b88339198d068635f86c5161e1b0458981a115ee15c406e84ff066a0ccc197832906420d1408b8657185a2c1c4d98085116506860d086bf0a220cd4199832f06520c842148a2300c2195c410801b116510a621481a101ba001c663442981ba1afc3618b110d8a2c3c3608b130a221434283832f0ae6112452990ad10420e441a98021006a14ec4a2842907da177c21d44298d7e1b0c5888429068a2c1a1f6c6c10d7e2c4c16384a50d8a2c3c1d881bf02421b0c58886b5066a0fb2232c6c10d7e2c4c16384a50d8a2c3c1d881bf02421b0c58886b5066a177421683ed8c7a1f4c3ea86d30daa1c4437587a901be016427b80a7020200644d943a586660cbc0a941a18a2214340d0853b06a5042636086bf16261ad427f83350642129416384f701be0c5c08480a7022626ca0d0c0dd0d7e1b0c58886c5161e1b0458985110a0e0e942b9857114a62bdc22483ed0722008401980351042251409081bf094a0b1c0ac86e90da61c4406f80e1034210d417288b288931afc3628b0f0d822c4c2b98a530d862c44197843d84b20954511843b811a2b4a1f6c6bf0d862c44581842d0d822c4c2ee86c5161e0e942b88af70ae6294c06e86b506660ca431e87d50daa1bac5d190ad175a208429081bf0c1205640cb812d0aad05660108033104204840ac43a581ba2e92172c50d065e19520d0c0a701ba1afc3618b110d8a2c3c3608b130d6a14442868507066a0ca4032840901e2176c4a2863d056603343ea85730ae21b545298af70dd60e440198821037e05661d8805c81bb068406e851f17461afc3608b130d862c4406e851f0342149467985dd1606177c569850d0a0e102403a88b30a4e1444199832f05c9037635f86c316221b04286850709fe056406e8429085a10d45838b0311660ffc20080750c02171c21140dd82b21b0435f86c316222c4c286850701ba176c2ee83ff160503761d28065034215bc35f86c316221b1458786c116261ad42888335066603744a2811d094a0b1c159868f06221fbc3fb86d30db21efc38b85bf01c20ec4010818481bb0e9436286c101ba167c2d081a10ade1afc3618b11161e1ad41f6863d0faa1b543e090ad104210960df83b10b7d104e160868e87db096c12a88b300e22b4a1d2c1590d8a1b0406e859f0b421afc283833506520e941f68945006a03d21f6c1a10ade1afc3618b110d822c4c35a850d066a0cbc159825b014a22ca1d2c6bf0d862c443608b130a1a141c2ed85dd08062c0a159c2c7094a18f434787d303e31fc43f741598d8a1b0406e859f0b4206842b786bf0d862c445878b130d6a141c19a832902b2288c12c81bd056601941d283ed0c7a1f4c3ea86d30daa1fbc3e085bf09d60ec43478821058e00cc0f843ed8566019435f86c3162210d405088b2874b0acc03280dd0d821afc3618b1116260cbc19485db0bbe2b4c0fe821a85671afc3618b1102b2288c12c83c50d8a1b0406e859f0b42068458986b50a1a0cd4197828b16060acc1d2863d0bbe2b4c1f690ad1042006c45983f180ea02921f6c6c50d86155c5d143a58d6a1b0435f8b130d862c440d083c502b2288c12c828b160603742148b0707a2) (q (ReplayFast.packedGroup 6 0x1b14361855d0d7e2e1c4778a4f1692151c00f8ba2806332e484c8c8280330064199832f029e029405880db0d8a1afc5af86c116ca018c2b98a6900a203dc0188827076206fc09080a101c6019405d81d50042029429d86c316c61ad427f8335064201cc5aa842d0bba041431e8c4d15c21f543ec80710daa1b6446986eb0e02025402c80f90226276207bc0510a220cd41998300814303dc00c86bf0d822d943618b630a1a141c1978329043a02842018ae111a62d542ef909a81ef1afc05d81d500a21b0c5b185110a1a141c19a8333034228fc12c80f716aa1024180807380ca029429d86c30d7e2d8c3608b650d6a01ca0d0c01902f101ce039807711a62b8421a810482f30ccc197814e820b177c16081fb0c7a1d343f887d281ef006435f86c116ca0f14052853b0d862d8c35a832f06520a2c03280a1043a234c0378ae081b71b0c35f8b630a1a0cbc12d865511a502ee36186bf16c61b045b28019065e0ca410c8ae10bbe31940098ccc81631484125406381622e9400c8c610d7e0ccc19780ba80a3006405886c50d7e2d7c3608b6506520ccc0cb8a690ae6018c4138bcd174a01445f540bb829e31ec0a28a3e81731b6c37840a580321afc3618b630d8a2d7c0528a3f0a86317463c81451745029683b801981621afc3618b630d822d943628b5f003228fc2a180a514d204dc2b9852319dd029607b81810d861afc5b186c516be006451f8543014a325405c80db154d02e636186bf16c61b145af8019147e150c67881a317d1029636180a502661b1400c8556814b1b0c35f8b630d8a2d7c00c8a3f0a861b045b28ae10272177c294852319e5006607b80b10d7e1b0c5b186c116ca1b145af850d066a0cbc00c85df0bba2b845aa812d14d215cc5d2803d00ee029460788d3012230b200cc6bf0032209c027c51106660cd4030401981ee013c48b86c50d7e2d7c1d881bf024203dc010812b0d862d8c3608b650d6a143419a832f15c20b0412a80b911a6029403281ff0e9a1d3c36986d50dd21d643898059062e006416d896480331b0c36086bf066a038c03980190212276407f8c4c81731b0c35f8b6304aa1b045b282c10d8a2d7c0df812102561ad42838335065210d4082806500d2259407881a10da61d343f781f901720c5c3ad86d50faa05e205cc1d50d7e1b045b286b5037a276405c80bb163e2d6413d84970d1506f6197832105ce08fc06e41a18d861afc5b182550d6a1f4c0bcc63d0a760e92082c6c30d7e2d8c21a82550d822d9416086c516be0ec40df812101ee008409586b509fe0cd419081ff0e9a1b4c37486fb0eb2016404a8317020a045c4ec40f781ee1b0c35f8b630d8a2d7c2a08b3b0a761444286835280c7144419a833300c503de05886c30d7e2d8c3608b650d8a2d7c2838335065203dc57081bd034204b40bc8a6912ca15cc07a8cfd00ee17745aa41a18342148c12541bd83421afc07b8ae10a461b0c3628507066a0ca410a80f512ca155c0bcc6bf01ee2b8405886c116ca1b145af8511066a0ccc0968a6900c605e441340f78d861afc5b182550d822d9416081ef0342148c3628b5f0a220cd4199832f064206f407b86010b8e018c120882701ba04840df83b10c2632e464185350452390a0dec6bf0d822d943618b630bbe06f2126c241044708bc06e41bd990214d468141a19796003466140b18d861afc5b186c516be1b041998329064206140d081bd044614942cf80b10ac20644634855701ee28fc154854306f62c7a111c1a10d821b140c286bf0d862d8c5b2850d0a0e0ccc19482230bba2d5412681910162146428f83ff058a18d484183a9999e004c63342c59796002c62e424d8d7e1b0c5b186c116ca17745aa81a1037a1b1436081850266167c1d486c30d7e2d8c5af812d147e150c288850d066a0ccc19780631746209c00d83f111a5088e0de81a10d821b140c286bf0d862d8c5af8223025a04cc51f85430aae33ca0dec1a10d821b140c286bf0d862d8c5b28ae1037a177c11181831a06327c35f8333064206ac640819f154d088e5e9800b18c906f636286c30d821494300851b0b3d06e638887f10df5068636186bf16c61b045b281b90bbe068457041b98d821b140c2818f0d861afc5b18b5f06660cbc0de8155147e150c67985250b3e146c0dc8600837b1b043628185030e00842b786bf16be1ad428884ff06660c8429d851f0b3e15842b181bd12ca00c44138121037e0ec42df87c70db21bbc02c81af07422a9c0228b50837b1afc3608b650d6a141c27f83290642047425282c70d1e1fdc36c871701be029c156848b163e02b45ac41b98d821b140c2856f0d861afc5b18b6516be1ad412c81bd0a8606e40188965094a0b1c159868f09de1fd42df82178dae1f0a0dcc6c30d7e2d8c3628b5f0a8606f412c856f0d6a143419a832f104e00e41d885bf0f821b543ea863d085a10d45aa88d300ee02920d0c6c10d8a06140c780210d7e1b0c5b18b650a220cd4199832f0652176c2ee821d16aa019403b807512ca234c08e84a5058e038421a825b0e221b4c37d8099034228fc00d8061104d0686360832f0d8a02340c2c5a50a2e168a0bcc0cb02de15cc013803f1799056636186bf0c59042630485190c05037636286c30d821afc35a850d0a0e2c4c5878b1103422bcc1d684310a82088c10b824d1166) (ReplayFast.packedGroup 6 0x85c3d34053823a014a36bc3af0dad16d62da86f481ef047c07b4113823a044a159c6b905651d9e08e8f50898f10bc263440f823a103a36cc42f0db11b2635e86c88c6f1ae431b40a18d76028204ec6c301391d8e12f823e8d4f1b0c745463d8d7618f231dc6bb0c75037e08e80de81c3047407046a58d6e1a92351c6b70d4d1a2635b86a28c731aec31c41218d721a2202ec12100b9016609080588b731af42dc45bf8d7a16fa04cc11f0131025608f80948127047c0494097823e025a345c6b90d151a3e35c868e8d0f1ae4343468d8d721a322ddc6bd0b751cf63b1873c8eab1ebc3b347198f5e1c623a5c7550e951c363d1870c8f071f143c147798f8a1de229cc7d70a711c2e3dd870a8f571f3c3db44378fbe10da3d4c7df0f9514e63d9853889ef1ec427b47a78f5613da3d2c7a909ed1e763d384f68ebf1e9427b44378f3a10da18bc75f062d1d763ae831680b7048402d410b8236042a36ac6bf0da90b6636082d880bf04a402f44ef824213ba212c6bd08490236132808c8df30eec37c47d384ca3a6a030c12900c103c609280f081e7049407941178246045a2e1c6c50b85170636285c0813f049c04f469b8d821a6a324c6c30c911ace35f86b28c8f1b0c32346458d861912088c1230221045609181148d631afc35846af8d7e1aba356c6bf0d591a6636086988d2f1b0434b46958d821a52349c6c10d25074e09481d28ee30b547fc471f8fae1c7a3b0c1dd0366057a3abc31709ee24643b047478eae0c5a39fc3170ec61d82382c1dd02c206ce3828746835b06b418e81b28da71b4c2d786148e231ff439f46d38e221b0c35f86d28987130c3b847d18aca061c0b545e1854a1b0435f85e08dcb1e8c372474d8e9a321a3e1c9dd008220aa388c6c30d7e1c4484980dc8e23183c30b8afc8e1f3384688871119411516362870f0a8a151c2a18b3c8a8b1b143618b6d0a8a2cfa3e0c47f06d51e663cc8a7a8f3f177455d47998d861afc55886111559169628885070b4a06041c847958d821afc23e86708f1f1eec3f3472b89061caa3c2c81b0086267a369c6d316d51cd636187348e1f1b14361870e8e6f120c33847358e6a1cdc500854113f107e60fc819d034a32720fcc1f918d51dde33f80a28eb7207c02089ac8e4f1c9c5fa47598d8a1b040288b830c9e2caa36dc6c50d7e1b6a3a9c57100311d46230835c8e6b1b1436187348e9f31fc65a822d18611d3665e822d18791c865b98aad0b5a2db2369caf90c222da2018c721183600c41188c6c80c71b0c35f805100c61b4c2a28b4a8e7319745e483cc8e6f150c2a28aa08e6b2b244ff8547153d1c9e190832f04822fbc5f08bf317ca1a7c11147258b5e1b1435f8b230b5a2c9238bc6c50d861c5c5868aef0a862bc2390c031045e08e461047178d8a1b0c50f8a210a822852126cca106660c8419783290f4209343da47118d821afc5588aaf0c9e193484e470f948629142a08a308da71b0c35f806314a1185636186bf0da61854308860f14fd185635f86c30da6037430a8abe8e07194c32880a28e0319fc31a8b348dfb1afc0518ac70ca22a4a37ac5ab1032010c4ce46f1979e05cc67d46ef94ae193c53745af8b6a16bc02846ed98960a1c68446dd8dba204402388168dbb010c022899a8db72a5c5a085ad16791b6608e806b04ae026236bc01d036e009c14545ed8bda17e428e405f8396017a36ac4d10d651b4e54290951579074e1e181d300c10b6616c86988d9b0eec25485148b7b1af42de46c9836a16ea331c6c104d217d432240f5824a03d232bc5d307bd18de163868c8c27048401484a301c1182608e82c3004e0382301c5cb07f20f7207bc25b086a13dc07b80948bc3173c33945c58aca169629390a484b309640a4455f8ba2420a263c06b093e02ea19ac23f0ba618aa051c6c10d7e131c5a683350a22143427f8333065e0c8403088350146045c47989ef003a2e5c020855e898f0d0c36086bf16ea131c0278835066a13fc190811713de010c5f745a38f5e1bba263c6c10d7e131c028455f83622b3a263c2c5098d13be0df83b100b1131e2d78ace897b11fc1b4449b8b8e1246290851c88cb14a43c24113894a044c34787f708931ebc38b443d8b8e147221dc43b02ca14721f6c3ed12e62564057891287db0fb44e380ab166110ee19983290a5214940cb4431886210ec1428287191510ee6528281197910c66218c5105063112209c5250b410fc639385be87db02b405489e8875b0a14850437b850e057a180c11f094a01a408942e58f8a1c8205dc11f01750b6e3eb86fc8213100408442298eb60c5a028c04f00a21afc362883305ca08a447742c586660c840d842298d8a1afc36184ff066a0ccc1978321022e054c0a789ed0a4608a42aa8b7f068602145b8804317b9014635f86c510660b944778a4f00a2006c36286bf09fe0cd4190834316e22e5c08b804313d90a2e08f809900ba09ee37e87d70dd508a636286bf0a220cd41998347068a2dc40308b49106600740218b9683f3068c63f41bd8ffa1d420d0c7af0e01044e16380e08143177c20940638d8a1afc03185410141018e36286bf00c62d22082c4f701ef1bf43eb87a881b71b5c37640bb813206e407040b1999214b466140a5865e0c8411f40a18a8e293a039c529027101c6667837319c1018e2a18a3a80a3))) (q (q (ReplayFast.packedGroup 6 0x1b0c36086bf0a0e13fc299803106b2157c0ac862b090a087c205818519563354076864d0482169c5654359806232e414182410d8a169c54840318c96141c27f8031014b157c24282410df900c6052803101b9061603181590d7e1b0c315840b043e157c36286c10e42339c65682830e0a1d840ee85af02de1d240c2908d06da0d62390c45b01da32d41e6878b0eda0d742d7907c8d6b21fc36286c30d7e1c822d4c52f0a5a341206cc0d90d6a33c206cc52d0a6231fa031c0d900c609062d985a900a1088e2968cf283f314cc2968cf480c7018c36186bf0a1a141c0fc80a3159a088c2af85c70481088e0318ccf03f2018c36186bf159a028c2868507044617342ec8241999a0ffc3cf422398e20cbc1908241044632a20fcc1f90b9e036429a86158a66320a2d0c2a502d907e606c822701b207e42e9869f0a6a320a0fcc32f064208fc0fc43d18c9e2b12113c535190d07e603180d90a321b0436286c30d7e07e42af85c70c62089c2d0874d0b4e2b2c56483d1195117161af84848b4332dc61a822d19010f463268887184a08b463b42278d8a1b0c3608a8515062a1c2d58a7b0682155453c854119f233946798caf0c9a221a0fcc6c50062089a031c0d90d8a1b0428c851b0b42167c288850d09fe0cbc19090ad022e195403185d50abe176412180310e4e03742da81f907a229ec1d0835f068e0f621e8c0dd0a1a0cbc32a84ff0642045c36281a515f616b460d83470b8a2c120fcc5d906420cbc121803101ba175436283d107a607e43ad81a50b5a306c2e2c8ad010a26c20fcc0dd0d822a1c54086150c9a3442031c1f901b21b1436085190a3616842cf86c30d7e1444286850709fe0ffc2e2873500c62ad455b8ab90e2e2aec1d0835f06862acc2aa8a990c9a150467c40638a221434199832f0d02060c0a7887906a6018c63c81a517d1018e36286c300c616b45bb8a490a8e2d0a39ac5070a1a07e41ff832f0caa036436286c10a32146c2d0859f0a220ca43a7807d00f602343b8887906a61ef439a8681030616e410c47bd99ca0f9467945c58a0e14340fc83ff065e195406c86c50d82146428d85a10a2213fc19483210b9e175c1218423006203743de874f00fa08643e985c510f21a041a986150e6a33d23decb010b5a29f23a7c74f19d20f9c609474f87ca0fac6044235846a2a2a38bc6c50d7e2aec55a85ab155108d636286bf046a2a4a364c52d0d6b14d463c468186660cbc194832117c622043d04635994a1a7c65046278a6634422dcc29f02d908d62d58a9083f3171c2e685c901b20cbc19081f9048e00c406e85110a1a0ccc19780a5029e21e41a98717046907e62e385cd0b9203642e2803103f108d667c869f19e907e636280a501ba07e4113c5a7150507e60fc872681b3146436086c50a36167c1138cdb19920e1406c4227971e15bc36186bf0d6a141c27f83550c4e31fc3a785d30bae17346828d091a06089c2ec848519ce116c11a86c900a2028c5638b85036a1a0431a873f0f9216e2364c6110d8604fc561462786aa15bc36286c30a0e13fc441860b0abe173c2e985c719ce34242428cb51a06116c444882d10620bb4313864f110e42845c084c5076220047ac462785da182c36286c116122e0c31383b116fa1b2426287bd1ed23d62418c6c30d7e028c5c285df0bba20be84f81d8905b220c2af8ce70b9e342422d850706aa13fc24286c50d82146428d85a10b3e1afc41690ad106120b628c86c10d8a146c2cf85a106aa220c2af8ce70b9e342422d882f0ba632d42e38d030a0e13fc24286c3110e42b4416482f8a0e157c27f85cf090a1b04856882e91131b0c36086bf158e2b0c56288878c9e42aa441cd050a6e31fa440c1a3033e2f82400c6c9042e200243fc5af0d8a1b0c35f8ac90b562b3243ec5610f6521ee2b1838506cd151639a85af0a891b6e36286bf0db616bc54f85ab154905166318ba9028a31fa43cc51f049521de131864690eb129c24548738bae2182438c2d5032921be2208439069121b62ea848107b921ae85383cc90d330a4613833690cf172442a48658d16218e0f887dc90c3081c0f547e78fce04ea42fc5230a39217624087ce90b30b440e08336851f0f9474e41b38bae0814147415d827204dc0f7816f03b206cc0ae41cd839a170242bc685092e1d5a1ccc3990d45215610481e8841f0534107807280bf0ef402f48538e5e1d243e5485185021c12426c0071ad1212e6ac82811af5211e423800700063a32423cd6d00223512167c67b0ce20b3c34d484584c6191241fc23103b909260af81b303b50916124831b048920e61fb83dc906b003c74a48338cf21a6c18c86b2905714dc2978f948f9f17541ef429381c61ec4061807b00fe0a4c14e81230f9d209e27683cc904307bc0ec481f876e1702273c4e707951b96061812501d61452248c5c9092119de372872e8ceb19dc28d8674903314cc76747198e320c5a40bc013000a35f23fec19d02b90a3e14781ea8ff70ef403047f1842204ea3d4c65f0a39179e2f387418f521d023f7c2fb022d1f9e0f781da8fbf353c0038ebe8faf117427687a28fab0b5c34d47cf84ce0cda3e5c28103b6057c3e2c1ef02de04ea3ddc7ad100505ce0b983750b011ede2eb82a303d51ece2e48bbc8f63038c06347af8e961dca3d1c45d07991bd6071807e823b) (ReplayFast.packedGroup 6 0x332483d8cc90d8a143428383ff1a060f9429e8a6a82e300c40838cfb028a037436286c10a1a141c0b88c630a52148c66483ff1a0633c41f281f907921e1c3b2853d0a7e2de42bb833e83f31b1436186c116f615cc5bb4185820e051428c86c30d7e102c3158d05082230c20a2c10701ba339a083c1f90a5a05140c2816f020e145c06c85210a46089c33f8c6502e208d464f42278a0e0364290850d01ba0ffc36286c1014614d42d38b7907520f946384185828a041c0c280510b6e028c33f85350751088e22f83ac830b06140fcc0dd20f106160fc8145020e1b1436083330642061411182270c9a09042d381af1595089e29a86c30d7e1464315840b044e15f42c085b70cfe0ea2111c1850d861afc28c81f90c56102c0838223044e169c2be43a998f21484640422790d61ee2111c227028a145c22f82230a6a3102113c1f9030a051408386c50d82089c381864d0b4e29c4599816304822b2a113c5190d7e1b0c315840b079a1e2c3d585810d861afc28c862d043e18ac205867f0c9e428465b852101b1088e1998321036216e20c2c51706da0d9c0fc86c30d7e14640c241f98a6607e429183a8828b051435f86c10a32145c3388226830b0d1c3154145830a037428384ff028a12243958614828b06140a28626830b089c36186bf0a3218b410f862b0816113428b86c10ce61cac0a282711882306c5f080f9016e3ad404741458a32145c36086bf0e6d041e018853518f503760c285170446157c31381850abe00c406e853319fd037606e8185028a1a7c02880a30ae2041c00c4145828a145c11181850abe10c427f8321022e1b143608c39189e03e421d8d0b0cfe028c2d389ea828b145c0a284bc8877157c29080e6886300c45f58bf517e61a7c02880a30b6e19fc5f4852117e106165f78517028a12f411183c5030a10c41908329055a342464e85a50b5d10c60c2843b01ba10c42268517028a12f41c98c311896421c0cc8169030203220c2c51704e21a0428b8145097a088c0c2443b8a2e051425e822317de10ec19983290062065419082ad09fe04546188c4b193a1bc407c86ed131910ee5f780dd0862113428b8145097a0e4c1118519006233ec6188d09189603e42f08271016e1c1c386907f0fd2013432d81990cfe05a421d8d028bc3145c34045a58c6a1782218c517028a0da2162c677009906163768c9c810f26f44d38087109d053e32689c6828b0374083c35f0a320d1c1ef40dd8a2e088c1e284ff06660cbc19483210f82045408382ad0abe0d9c1258163030a03746188c4b0b5e2fbc07c8247029e051463f823912f5061628b85a481bb1ad427f8321022a00c43628333065e0ca40cb8033048e03741d486110d3e2bec5fa85b50f3103761978321048e061406e424b8a2e08d61628168820f145c11181070d02157c0188c99193a092c36980510a4216dc64a4107846a0c8428b87c104460cbc0ab8431020e157c12342358d920b1411a46d3994a092c3bb8c9e8d93145c11183c51a1216bc31a85e1193a1a06162816c8c6b00c467d86c30d8214a42918d030e0233c22f0c03119f6318c0b880310d861afc199832902ae064c52d860d14b108d639282348b5f34142af8ce68b531b143608b370ae62ce2126c5d70d821afc28384ff049915160c0813687a3182c35243b5825a064a1acc18707190af62af850709fe12142f08486849b19cc33882a3090d092e31a8c9c844717543ca40ed99ca428465740e78b520ed2058c78f0e5900c6162803080c7149428e403181da147c01885250446340a018c03101da147c00980b08063018c0188563009e318c073853318cd03b6018856300c61472073c0630062158c0278c63065e0ca4199832118ae176c36286c30d7e1434283855f0c560ffc62d83e50a5a090462e87170a3e0d042aa40a5a14232a2018c03101ae02945e7800d1991035e2b2818702d1029603180310aca147428f86c88063018c288850d0a0e13fc199832f014a035c018856101ce053c43c83530a3a14941ff83a10d02151438b87bd1985039e0188561014a157c07386148063035c199832f0062147c0a7824a80630294018852d19f1035e052803100c6149c28e8561044d029601880631a1233242b0801318c6013e293851c806300c4031856f1106336c36186bf0abe18ac673840b08b6209c1b680d68063192c36286c10a22141c27f832100621a7c1d0804f022e1a0405285ab0b6a2b2c5f9864d0abe121456040a58c961b0428384ff0e1e2abc2af864d090a2aaa018c03100c60294076855f0642144427f83a1022e09340ef80dd009e06160c28be117e608e45ee424d86420cbc12381e8830b1afc0c287851561061635f85af0f8503b619080630d861afc288850d09fe0ccc19780ed0742045c32a8061048e1a043158ab1133e225c40d834500861b6c00e8b9682b307c43ce40ed89fe018c36186bf0a1a18b421180630d861afc31685070c9613fc24286bf0a220e8434086d3158e338422d8cea814b00c403181ed014a0cbc1908246814b192c28384ff014900c6325803101da18d412640ed86420ca4197833300621ed4647864b0552018c36186c10d7e141c27f855f02b218ac2428c91043e102c22d875921420f343c8874b03b207bc0768831057a149430040ed8b5a0f42018c64b06520c8415480630d8a)) (q (ReplayFast.packedGroup 6 0x20c12787190215206e09181250ca6193c1204801824604943268235846a271221dc4ad087510b621685dd0c711f0e2b5836681eb00d407a426984d217dc32447bd888a0ffa025c39506ba1dac00b907f009501361ca81a50099022e07c808a8f73173c2b0867a858b0b140b047b586d20ecc1b547ab8ac2172434886788f3f172c0274515853e081c0f281eb0a3614642dc816b0272070417c817f0a291e663a2878b03b60f2c0f783e100fd1e5626f86ae8f0b08242e686068eef1f0423f87758a360f7a340c1eb04ba07b22bbc5650a4e1a02279c2f1027615dc03943358766175419a85d50f9e13cc1ee477187962f2432d47658a2614241c587348eb708240394759882242823a9c331063e06c23a7c3270662064c39b4507824a048c193831f0a0d1d3628985090a3a147c1c847378252049401b47358252049401c472b8c7e1802393c2db045106e6182830703720382392c2c70d151c86290863f0ab51c5e0c7813a8bd7081c41d455988be0f32223c5570ab2111c13485eb0c8a174c10d470f98e608e4611470786560c8c12e8139026a149c0ca4703837e0ec42de427b84b610d404b827b00b51c061b783710f491bf612f81c302a5179612d8638822b176408a85e503d904562ec82fb0abe045426983de8de7117c1e541898312063415746738d2219ca378c5670fc11bb61e080608dcb0e140c7803a8dbf06040b546db8606137c08a44ab89561a62369c2fd0d611b160c086c48d9b148c0bc46c98a5210f2362c16902d60cdc33b46c38302060c1c846c18ad60be4178816c8d7f19d433d85c90d3519de0c085450c2a19dc09d46b582b21a2a340c16b02d204dc09d862705921a0233bc2c90ced1a9e15280c68d030bcc33bc1c3055d03d625a80f48c6b12cc07a46278276099409b461583021514132813a89b7136c35845e189b61aca2d7c55302a916a623e87ce8b4b0e541ae45a184c621dc324861d00c515de12f853e8abf0bec26c81168a970e54026c35d0afe01322a3c56b02d514fe0e482cb055d145612f82ae8a23049409386f28a1b0ffc23284008a0f0aa406043b78bb20f6a0e3c3b7038e170a27fc4d9022113ce21c84d589aa0ac221dc2d501e110c613188450c92187464643cf88720f3c21143ad89d213c4279864f05c621921d4c26d0d4d037e25281f11d5608dc34680df050e05da12ac2550bbe18e21d2c54b0a390d0e248869a837306e404a433f88fa0da219bc16905e605aa19ac4a9095e0f72199c03d0072072c030432f8a0603bc1fb832980fe01ec13386548033006442c429380320a4a190c0190dc90af600c86cc8563006428a42af80320cda126c2af06320ac2120c0a313cd08d60558956844f17641ef41f989960bbc3ba41858cde03020bcc5cf08c504c64b189d701522c72097c4810185041e47b8991015a2632076c569054a05aa073c4a501c103762ec81ea81b3429c1e540a5850e058200cc019173e001c638401980321b1436180d90aaa0d140529080819315a42d040a58d861afc1978321066a18c2051cb2f015225c2028c2830e0900c65e8876880330064028854b07490066064801919b6089c0bc80508033014400c852302f100660288333065e006429481548033014406480310a22141c0518c01026202946788cef19e6330c1b980190b4e0372052c051014604c428880c90a0e30040978031014a14b467d8cc906e603740738541020d039e36186c116c215cc53340dd8d8a1b0c3608b5d16b6177c56f40a58a5a340a051d07700a101c622e83ca80a3037402880a30b4e014412080c90d8a1b0428884ff07422dba028c241046a061406e80c90a3200c436286c30a22141c1c581f900a214ac2ae80a501ce01c41a18b4e80e30324299807081cf1b1436186bf0a1a141c315855f06820ffc5b68b4f16ce0dcc2ee8ccc814b1444064850700620e2c05240518a2203242838031071608d406e8051014b15c42d3801880a314840fc85110192141c018838b048208d40c285190a2e1b1436186c10d7e0ccc19480510ce219cc226827101ce18ac316855f014a0af4205821f049a0dcc0c980ed16b628f45a78a650a8e0d042d440518a4207e411a80dd01ce014429085110192141c018838b0d8a13fc2af84850a5a330c67c83730c9a2d5a0fcc235019203741d4833f19c619fc66e852103f10ea606e80c90a66338219fc6bf0d82145c28c867304e219c422680c90d8618ac316855f0816087c66a824d214232aa125c77b0f49090606e82410b62028a120c23501ba032401885110a0e0e2c12085ab0ea5090606e85b100a108d6018818518c200c40098cc6830b00c406e8523030a14b4677418581ba061406482278a4607e62968cd8830b148c06e852d19860dcc07385110192141c60080190a46330c29486c50a1a157c1ff87bd0b4e2d4a052c6bf0d82145c28c867304e219c422680c90d8618ac316855f0816087c660824d014905c636f835a828b038c01e40dd81ba0362083c5a914b9037636286c30aba146436186bf068a31fc31590808193146436286c30d7e041c0648c7f2102036431583450ab90326064812f02f1032608380c904963272064c107019206140b886c301ba14342838cc9028a29b483d83fe828b051408383e52111032608381f919e2148c06441f9828a041c0c2817101ba) (ReplayFast.packedGroup 6 0xae440881ff09c613c4274842f085610cc21a89df13c227444f282e506ae0fb418785af0e7e06ec0df89890e4e278a2d7c50f0246095c1298989134a17dc1d4430f8a1e0cb409188050ff21a9430586450bb617cc18743578a020c7c30f86b285cb048c09282dd05c626bc12cc28907d907fe09181bd015204a440882b90e320cb408c8125064e07fc4c4801b0376095c1ab83ed0cae278c35e83b107320b744d7828913ca150c172828b00ba019403486eb134a1dec38f863d04b2176c095821c85cb095c0dd801b0246049419383310042009c06681070132065c37f812b05ca09621ccc2570376006c18b863b0b4616ba1abc71904ae04a409180a9102206ec00d82b90232144c19886b705c618ec18b80cd0b4601741d8835683ff048c0de80a90252204438c8427023204941938509073207fc183824f04b6094c4d789e5134a209c4f183b105120fb4310860b0c46278426286a510061eb43dd86a18bea1a6a310c123024a02a414483ed025220441d882b90a1e0cb408c86630c8e21143dd89e70cea14ec2ed8d0f0d161fd43fb82170f5a1a8438142898a020c7c31086b283ff06f40548123024a07fc16f82e313360fb40a8c1510a020cc418f828882a30cb4193850906621a6434d866104760542144c6b30d6206ac2e785690cf107fe0de80a90252048c4088513066207fc0df835683ff06f405483990252048c40882b90e32109c28781190e7e08a418b87f905b6168c34489d103fe269414489e50752176c2fa87bb061f1a2c4f34289837a02a409181ff134a1c64094881102320e6415c822905b60c5c2d1868913a21c9c4f18747061e1cfc3fc83270a120a2434d85fd0fa6277a0ffc119037a02a41cc82b904520b6c38c806903fe02623e9c06b002a0262144c1bd057202a42138123024a0c9c19887bb13ce18dc34585df0ae6176c4d281070fa604b40ea819302ae0a22393c513066215442ba4689803a0ebc341c0990b5f033402e439982461af435d89e3104e27921abc5c113c507fe0de812301521c640948015102106f638c832d0252048c08c8125064e142419881271216203417081bd12e21a6c2ed83990bea17cc49d808112d20ad4129806f085e2e3431d8925104e25b40df822905b60d5c04c81ff003a04ac2d7895c8c77006c0dd872701310e662848327024a06f44b886990d361724091890b05c21c64289833112de096c21a83990aea25b431d86610d060ad449d85fb0a391a0e0928129101a06fc21a825b0d76176c08c873f0fb614f431e41518f66054231dc125025220341988513037a25c438c896f04b610d41cc857512da06fc35d8509064e1a6434d85c90246242c1708427023219ec1f68569099610b413a873f100a126e30686a4885b326c64985b7192d0e66092896f0d76142419386990d3617242ed812312160b84094880d0232144c198853b0a4218f42e087db12da06fc39f82b7056a24bc49d823b0cf615a41da85568477140418f866109361aca0dec123024a242c1708129101a1c6428982bb037a25bc12d843504760e6429d842d0cfa19d421a825b0d72140408c831f0e7e1f6c31d43998cfa096c21a823b0cea1ae40928129101a140408c851306620c7c2ba896d037e1cfc3ed83990c7718ec30586b28733049419885130aea14f44b6423b8d720494094880d0246242c21385010232144c198831f1a0208ec35783ed09961a0c29d857512da06fc2db83988d07048c092890b09961ae4094880d0232195c4b681bf07621cfc3ab87db0d0618f232bc5130662170211dc6b9024a04a440681190a26182c11d853b0c761f6c39f842d836e06fc49781cd12d908ee30584271a021ae40928129101a143c09181190a261424198857519ee25b42db81bf0a8615cc39f8925125e20143ed86890c7210b412a83ed0bb625a449d87d307fe174c0f686290cad06f615d86b90cfa048c092890b05c204a44068719084e143c19681190a260cc40de867507da340411d85750c8e192467b896d0c16176c2db81bf0d121ffc40281f10e7e1a2c129849d127621962fb89688477109c0928129101a2ec400e801b12ba154c49241bd8a020c7c35982bb0d7219f4091812512160b84094880d0e32109c08c85130662182c30c86211286020c1278c3b0cf217042b4896d183a06fc1408747037a08ea213c501063e192c358842690b704a4091880f037e270242cc123024a270c0558954846b048c0928234907b048c0928127107a02ac427483189de033404a482d92de02a44f247bb815212944f3471982460494093885b0152210a377c6bb04b610d4125863a884f1424193864b0d3204a409181250a260fb440d880110461c6421381b7037e1bbc0e68b2a884f04944a88509064e192c34c8b2f094a0b1c09189bf09960bbc09388bd0252208c35b81190a260cc4213873f100a3d6430587bb165615d43068b2d0a9a2c641d784330ead1eee08c873f0f92049c45e81291046143c19683b10e061d5c29d84350c8e2cb2213c123137e132c1778127117a04a441186b70a1e0cb408c8257049e096c1298a2d15ca2cb456b882716560ec4416864704d2182c3118b271eb22ca421387ba905b14ec2a985bd16321f1c21987ac904f144c198854f0ae91c66091812507da1424193864b0d32206c4008513066217042d38b2a8217))))) (q (q (q (ReplayFast.packedGroup 6 0x49405180e7015e04a409180ad100e195c48681bf0d7a049c41b842702320cc418f88fb056a094c0a883ed0d7e0b8c2b4873f100a1a8c2d681af11f10546092812311f6142419386990b9204a440383b1024e20dc2808119063e1acc330860b0a3a17b42f889070102243c249806f181a1bbc2db8c108207028c07380af024a048c0568127106e14041938509063e12ec25f845708aa24241f686b30d6218a4312815111fa159c28e86790d3617e42fd890711f602040f3806f03ae2ffa073c1290246144c1988103101e039c1d885c11381039e28983310b82028c41e80e710b210d408c8123024a040c47f84990342065c1f684bf0f5a1f1c094880f138207e42d3870283f3048c08180a301ce216429e89c0832f028c41e80e710b2048c092810311fe126428081190a260cc418f81970b821acc4e0860b0a7a1bba0dec1f701721a0a0cbc0a301ce21640918125020623fc24c883d0976115c22a89bd086a048c09288ff0a020c9c284831f0d661ac4305862502a2159c33c851d0d3617ec2ed85f9134217944dd806904a105462108cd281cf06840918103014604940cb815101ce12ec25f89bd06ae0fb20d0c1230206109c09283270a26142419886bd0d6e1ae45c989c107da27142ba823b0d3505460918103024a23fc051883d0a1e0cb4217842b086626ec4de89b506ae0fb40a8885b034206f4323864904d2188c2f989a1134e08d4160806904a60ba43b341bd82a2216c09189c1032e04a44078331063e14ec2a9897d003601742d187c70b7a16b40d889948343048c094880f024a23fc2898509004200a41c889b682a3144c1988150832f048c094880f0a260cc41d883af138226d40a8c54d0ae9039e0518123024a040c47f84990252203c41e81190a260cc43d6879d09ee1fdc75580b903ee039c4e08575104e15344be89b50376095c34440e78146048c092810311fe1264094880f107a109c19385130a1206fc0a885db0d3608d431b85710ae626dc08380e713420c04010839081cf048c09288ff058e04a4407832d064e065c01080e700ba019400d821d025a25f20cbc5130a120e420a8c1230252203c09288ff064e142439289c50d3617cc2fa89bb1342094c3e94103814620f40948123023204941938509024e02ac260880b02a20fb435b865712a60ec408186990d361afc2ed8567032e21642f985f5129a24e40408493085e01bc3ce8c070f2611741f74197824a028c055865712a61304091815107da1adc094880b0762142419381030d36176c34c86bf0ace20f412d8435032e14f408c8cd70c7a114412541978252049440589530762046428985090a7618f43ec87ad092a0e2c4a441038252049405180ab1016195c4a983b1037e048c0a883ed0d6e040c260883d084e046411a8675092e340468385b719ee065c42c825b086a1d5c3d686850fb218f20cbc129024a202c5d8801d0036251c2a9891c82a3049405180ab0a260cc40a885c112a5054608180a301561404092831f0d661ac430585cf032e21640d0849712ae19840a841a1814620f421a825b02520494055880b076206fc35e810309820464193850906621bbc3ab87ad0a861f6448e86390bb61a6c11a867900aa0b042b483b51271065e280831f0d6604a409280ab10160ec40df86bd098220f41968119064e1424198828906ae24f44a78083049e30ac2158c2f0b6e21a431f869b1866215c11a4151824a0c9c28484970926255c4a685ed0d35040e0948125014602ac405883d02460c2417780ff01f60bac17383ed126624f432b828912a621641d8827b0036054448e40a3837a144c19880a30b822caa051c127037a22f40cb8b2d086a096c0ff812512a204a44118123137e04641938509066206fc1d880cd01461a6434d85c90206034415f82c3019e034c56b8a57051617ec00d8a2d025a118c0c94103824e22f40948823024626fc09282ef01fe03ec17582e707da09ec5478ae50476006c37e8a2c81a3040c1d881bf0eae0c5c06880d50b46068427780f90129040e0df8102819b06fc21a825b058e0334081c103020203f418b85a3034220c2066c2c7094a0ec40df843504b61d5c27b80ff01f602e427780cd01ed065e0ff81bd024e22f409289510252208c09189bf084e143c1968119064e1424350819704ae093c1298a2d15ca2b5c413828916560fb41d884cb06861a6c32283a90146182c58c84a5086607e21a1c127117a04944a88123137e04642ed85f70bea2c9c051849f085e1ad20ffc1bd024626fc2138125064e144c28483310d7a1adc35c8b9316560fb40518661068615d20cbc1bd0e8e1a840ff8127117a04944a881291046048c4df84270a1e0cb408c83270a120cc418b87dd0452168c0d0863b03e21c7c58c8727145a006c36c8b270c3e1a6c32480a30a761534252863702922cac09583b10ae6017452b8021032d1c9e0de87470d4207fc0948823084e209c39383b116551d1e09189bf024a0bbc17383ed05122b92350c125037a254409189bf064e142415f82c715ae1a840514727824e22f409289510252208c09189bf0a1e046418b87dd034207c431d8b190752187c593849f085e01ac3ab80fd012918ee0d085a308661a2230fc5db0be6028c252868a83ff04a441181bb037e28b44138b2a837b109c09481230232049438c81bd0152) (q (ReplayFast.packedGroup 6 0x93c12d824b08620942029c5090bb6049c45e850f00a601940358409164d014e094882300a6295c0db80cf024e22f40a78119012a13c427484350c1209442248747062d025605183270a12176c0698b2f0d2e1584094882300a6295c01381b7024e22f428785130dae2c6404a84eb093e0a2c593801b145a0d4c1ff85d5074902560948823024e22f40298a570dae2c6401381b70bb6033c09189bf029e143c08c860901761c4c224801b05b628b404a83a901f6094435d831681a704a4411805314ae009c0db8127117a048c4df814f094a034c128843504b60384032840f01f606e2070c0d304a2177459385db0a1e142420440d38bb604a4411805314ae06dc15f8b2b0d72033c09388bd029e143c19681190c921d1c04e854d145a2c6412b863b062d014e2ed80cf0252208c09388bd024626fc0a780a30a1e0cb4193826904821ae425280d3062206ec0df8a2d165602742ca8251163a177c21a83ab00522b5c096821d00ca0384029871301fa0b6c04a40d384d2090425281291046048c4df80a30ade140428982bf1656165458e83ab005207f406d877900b20de402180d283fb04a441180a304d2090415f8b2b0b2a2c7401485850b1e033c09388bd0a1e0cb419385090e2a184c180806500d62b5c10d8b2703fa100a15fc4a50d72033c0948823024e22f409189bf029e028c2b7850f065a046409280cd0762094432487470a7610943e387c9042e168c39f838f049e28b412583a905122c641f6843309961e9a134c0cf0252208c09388bd01460c9c28485930b12167434b859916562c7401484a304d21c540708065057e01a456b42bf865a0c9c365821a84d304a441183b1037e028c2b785010a26036c3bc821709de0de42dd839501a70d541d08b20819f053c051830b061a0b0c06982bf019e0b1c52b8ad7165e164c59583f10252208c1d88127117a028c2b7850f00ba0a2c2d1842f086a1f1c59382510b7e14ec13443f18252208c09380151179056634783ab02b10fbe0df83b107e10d0e0928129101a25440a780a3036e06fc4978593058106be2c88800823b0ec408e842480af048c092814f01461eac1da806f015606841f684bf0d6e04a44078499107a176c08c81270be617d404089bb134210bc035825300ad01be0a783b5107a028c3d585db0ade04a40918119024a049c40588ff034213041f686b7068617cc2fa8081129a24e4249842f04a601bc02bcc1708c2117c60383ef0ac606bc3cb8793176607dc3ce805701310d0e091812511fe0bbc2608129101620f4287832d046a200424b86870fda1fd47b482170d4a182c323853b084a254c2a7834312390ed605187ab0bb6053c2b7850f065a04a40918125024e02b40578807106e06841f68653097e0b8c1da8911057604843f687f51ed2085c352860b0c8e14ec212890d0a9e0d0c47a43b58246049c09288370be617d4040890711f60eb60378c1683f7048c092814f01461eac0d083ed12160b8438c85db023209dc40d82850be617d44b4893b04a601bc3ee8c5f03f50b06091812512da02a44f1401f824604940a78501063e1abc1f6850f065a191c38c81290a9e15341d682c10036007c41243ad8246049449280a913110d8613a8360871f006c12b805d01a61cfa1b0c50f065a191c0948823024e22f42a78a2d0687006c160cbb1175e1a7c5d342758a260cc431f85c284a3053c1288b2c8483053c091812504810956287832d064e1424032806b00d2086c2018ad484a3048c092882c8497053c091812515ca269c055893c8477028c2b086790cf607fe2b085970f5107e633c86750b9e17820a7c123024a03140a741e78252048c4ed882900822aaa0ebc5d3191106be1c283688343140418f86b0832f148431f855482a3148431f85568147049409180c50146053e6248535187d040e35880e781ce194432789e881cf053c4df40a38206049405180e7015e04a409180ad100e195c48683b1037e1af40938837084e143c19683270a2614240a8869b1222125c15d819707da19d41718d011a0e15c42d585b71206241467b81a1085610cc21a89091202243c32285490c360d841c541a18246049c09288370a1e04643af87571ed2093c12d86a511fa243c3058844832f049405180e7015e048c056819711f61424193869b12220aec24b81030252201c32b890d076206fc35e8127106e109c28081190a260cc418f86b30d6206842e786790f3a1e9c2b3856903e2036c34685710ae6240c083838f03260084096805d003623d20cbc0e70246028c05780ad024a1424193869b12220aec24b81030252201c32b890d076206fc35e8127106e140408c831f04a6065c359860b03421e943ab877b05ba095447e8289121d06860928123024e20dc215843512120d5c48741978146039c0578123024a02b428483270d36195c486842707da19d42d38d0682a3040c09280a301ce02bc0948123015a201c32b890d076206fc35e8127106e109c08c85db02a2244424b82bb0d161fdc3d6842f085610d44838909121e17dc1ab88fb07da094c1d641518bb6040c09280a301ce02bc0948123015a201c32b890d076206fc35e8127106e046419385090d3217240a885f50bfa17ec48789070a3a118c12d8435092619843d287ad07da1dec171863d062e14ec13a842c82a3142419386990206) (ReplayFast.packedGroup 6 0x20c15b82b5128624bc49d82430b12166404ac1e10a3902160928129003e2034035805b0dce3da42d189510246242c17081271086053c305809504a209ec041808501fa250c4b586a50c520fb204ac059024a007c4a8812312160b8405181190152034418b82b7056a24bc49d85890b32025430c851c81a3049400f8951029e028c09186bd0d6e2e4c16083ed0ac2197c2c6851c8153049c092801f1086093c129894312760a2404a405980d6049400f8951029e048c48582e10252203405484e100ce01641f680d101aa016c37380d31ed20f4206ac127024a210c09480151019034e0338125003e254412082bb0d72048c48582e1024e210c051856f0a1e0cb408c86e90b4607c418b812104b6176c322825081a3016433a8123024a053c033801f121603e461d4059824a048c0a7824101521284098801f0a020c7c02c89670bc21ac42e7823a80b3049400f8241015212744b48123029e128409884e112a20aec35c806b12160b8409388430252203408c80430216250c144825104b61d7406d878300b6016400e802112ba1be41aa839a8153090405480678c96140418f8123024a053c120801f00ce2542054c125003e254415d86b900d6048c48582e1024e210c0a780a30ade143c19681190d1a1fb43fb87f91ed21cfc127825b04a6250c128893b05120fb426586a50f5a182c21788650c8901ae092801f12a2048c48582e1024e210c094880d029e028c2b7850f023213d427583ab076204c416085950b061644120805500d61a343fc873f04ae093c12d8925128609442a785a080d7053c2808123024a0c7c32580678c9e014e35883ec803f053c051856f0246014c38c80a900d6034400f830704fe0b94128843501a609043dd86370fe60b6c06a8067013103560a780530152048c09488110e3201ac068801f060e028c2b7827f01a61eec12086370fee18ec4e887f5042e0b7c4cd82dd135e006c4c486fd0a76154421282c081a7053c0298719015201ac068801f0246049417183ed05be266c16e89af04fa04a440882b9014615bc06982c101aa041c2cc850106620c7c06fc6b10d6605e40d540d58762009c0bb873b046e168c3df805d0b7e006c29d86fd1311034e091812910221404092831f0b2216342c989d7007e1ac4359802902f22eea068c1290246053c02980a91022028c09286bd0d720b044f385910b26275c01f8029171501ae0948123029e014c054881101461404092831f036e06fc08382c10b0a164c03586b10d6603362e7867880d704a4091814f00a602a440881bf0582028c09281b7020e16544eb80290b261eec120858f0b0a0ae438c856f065a0c9c33a80e70c6e2f643fb87d1031e1124651861306020a0428e8065134a32ec2e6821c803f048c0a7805301520ae438c8119024a0c9c284801f09c613a4215842f086a10cc4f089df04a227441ab85af07da1cfc187864b103617cc34b401f8246053c02980a90e32028c2b7812500d6093c12d8253135e09444d2828907da025412087bb0cea206c31b87f70fda3da406684c513c2188c00f8621058103360948123029e014c054881102321eb41d886a50582182c00f40958146143c19385090cc617d43dc869680d704a4091814f00a602a440882b90e32028c2b7850f02320494289875d0fba0c5c3bc82170c7627440358399012a03343ab87bb094604c42c882c106a614ec1f740cd829e014c054812313122744051856f0a260cc406685bb0582033e2a885c2819b1384091814f00a602a40948811014615bc28081250a260c7c1cb89db07420d542b1834113c213141f686b10d66173c33c81ff13ae00a41bc40958232014c15c87dd00d61cfc3fc875d01b604a4091814f01522044051856f0a02049418f80d500b213840138029020e04c42ce82410d1a192c081406b8252048c0a780530152204415c80a30ade04941d583b102620b042c885950482041c01380de80a7053c05181290246046409285130662049c4df88bd1046033c029806b012a094435d8435019a1eac0d083ed05de03440698b2a81ab1d743ab80db01aa0162066c127117a025412884350d7601ac06781291046048c4df814f0146046409283270a12038459580cd037e0ec40688b2f05de03fc07d82eb05ce1a5c1f6827b151e092c2b0865f003600745168b19074a1bf2070c123137e053c0518501024a144c198831f01c20bbc1f685c302271ac435985cf1919038609388bd012a094421a806b00a6033c094882301460464289833101a7034c29d85c281a71aec2b782b30c7a2cbc3ed85930e7e06dc52b409580d6014c06781291046049c45e814f014615bc287832d02321d1c04a8b910c9214ec1f78b2b013a28b400d8baa812b053c3a3806b00a6033c0948823024e22f409189bf014615bc08c81250f5606841f686b7012a2cac0df80d10e7e13a421787f9164e1a3c2f98b2e812b048c092814f01461eac0d0836107d901ae02980cf0252208c09388bd024626fc0a780a30ade04640928313049e096c129824b04a22b5c14483ed099602542fa85f704822c9c252842f00d61a3c08987f7004e00a43d68a5702620ec42ca8b2a812b049c45e825b04a2093c1258257145a0c44051850f065a0c9c284809d08622cac34b82bf0481014e09388bd0146143c19385090bb6034c597869700a6))) (q (q (ReplayFast.packedGroup 6 0x20f412d84350146143c0948123024a142440788ff0932015c4be801b00b2021c1d583b1136e27042ca81070586009c26380bb067226ea02cc12300ae25f4094880f0052007c0a780a30a020c7c02c83ab076226dc4e086b30d62160c2c880cc80b320f40918129101e006c0dd812511fe126412d84350d7615bc08c83270a1206f43fc87c909ee116431b82350d2e197c02c89c1191a010202cc5430849015e0918129101e053c05181250a260cc402b885b036e041c2ca89b70756021c02c85c280af007c091812511fe1264094880f0052053c41e825b086a1aec051856f0232015c1f684bf012a26d4037809d010e0eac1d883a7136e27044dc85950b22071c0838235132a0b0c34682ed10c5021e0a7801f024604941f6809d097e23fc24c8029107a10d435d80a30ade143c280832d02320c9c284831f024e1eb43fb8637046a1a5c2b087b90cf6175c2ea825501ee090c2118086813b0c9c284864b0d2e2002037c1230252203c08c853b0aa201ba04ac01d075e02060de84f680af028c02c805680df04744e040598a020c7c08940578a020cb4198831f0d661ac42b085cf01a5010628983310b8500a600f814f014615bc287832d0252048c08c8125024e01040558499015a203c42789c30052015c1d48649013a26d429d80591382216c21986bd084a1f1c31d87ad049e12fc12c824a80af00a400f814f008202ac09180ad1386144c198805710b6153c2e140578bb601040a7801f015a02ac09189c300ae08d41638499014615bc34787f5042e1fb47b481250f5606841f68801097e00a4094880f0a1e0cb403783070d4a182c323853b0a9e01642df89c080df176c020814f003e02b405581231386015c11a82c70932028c2b7868f0ff21fdc09287ab03420fb435b802902321cfc03782e9049501be35b8123024e213c094880f0a1e0464198831f0c761cfc4da82ed0aa626540d585650b4100a600f814f008202ac09180ad1386049c4278129101e028c092897d003600a43d581a100ae0fb44008bb08053053c00f8041015a049c09180ab109e04a4407801b0376270c051856f0a1e0cb409286450c920164037805d0042009c0148107136e16742c5874d046a186430e861b0b9e039c0438c3a80df048c094880f065a143c32480590a76049c427801b0376095c28486eb0b460b6c3e386d90b7e26ec4e0854d136a10cc033c339013101661d883af138215344da4041803e053c051856f0a1e0cb4094812500ce01bc3248059010220f44058041012a0ec41d789530a9a251a04ac129024a202c48e801b0376025402d404182520494405812311fe01043a98932812b04a4092880b123a006c0dd8257024623fc260832d0a1e192429d81190a121bac2d180b905b61f1c2df89530a9a251c5c4843309ee0264249806508122532040c32d0a1e007c03786490a76053c0948123024a0c9c09380af100e20dc47a82570376006c040890d0a9a24045d38bab08660ebc04a87230292051c09580a900b61bac16d809900ca07d410e88fa8153048c0928331063e06940d888f8812b04940948123100e0ebc093883708661d541a540818246049c092814f003e02bc41b8129100e006c0dd8257014615bc1d884250f8e1f242d1842900ba002c0a44059829e007c033832d0a1e01bc324853b014615bc02c83a9012a04a4092883d1016254c0408946812b0cb4287801f00de192429d814f014615bc0948123024a049c0578807106e24344808081837e0ec42128433003a1f1c2d1875500ba00341a640678246049442c80af121d016600f850f065a049402c895500de027202cc01f029e143c1968123024a02bc48783b50139007e0a7850f065a04a4092801f12a2203402c81bb037e2494160806704a202742a782750c8d019e051801f00b2053c0928951025220340df82c101020d0c12081b7125e16544b184a10756163c2c281bb124a0c4418a81231216049c421856f02320c7c21a8067012e020c07e89430f5a1d8c3fb80a1012a24ea033c01f00b20d0c1208125025220340db892f0146053c4a881bf058216544b184a1061a15bc37d81f100ce1a32042c0f90202041404b4081824a04a440681bb124a049c421851306620074067895c80d71404289831f0d620e840ff856106d10166092801f0246242c094880d00b201043a9893680b30164092801f12a2053c091890b05c2049c4218119064e1424035864b04ee1a5c2ed81a107da1adc0fd8251086a096c114877b010901ae092801f12a2049c4218129101a01ac00d892501020adc15a892f011a24ea040c127024a007c421805902522034035801b124a00744ae808104a2096c35d89510246242c17080a3065a046419882290ef602a42b080d10cbe0e94069c04f02a903460518561024a007c4a8812312160b840938843029e0cb408c831f07da1ee433d84cb0bae042c12189428153049c092801f108624944ae808104a2096c21a83270a121a5c2ed80858bca14bc31e4081824e049400f88430146143c1d487ab0bea17cc49d896901020eb2035c05900d6049400f89510246242c1708129101a028c287832d0232016c2d1808501a2094432280a90cc61eac49d8b93056a0c5a068c1250252007c406806b00b6168c02c89510246242c17081271086028c1968119063e1aec12d827b062e) (ReplayFast.packedGroup 6 0x1e2081c1c500c103fe253840881f7030424540f78d3a18b207ac7410bd1039e22e835a81c3395c29a8e7c81bf14c473c40db8da618ba06ac44500f1034e2998e5881a3129c2578368819f19fc142865a819b11741ae40bb85420372035c47d00d60cd41b540ad815a076205cc4070a061012057c16f028902b610f862e815705ac19b82aa81530e0c15840a389120052050c28508be42a204ec86f07fd026632a86a9087e0d2204bc11f0ddd025629484f2810f0bcc33b401b8596006a042c25f0e0d0206294878480df060c2bb406d899a0f3a035c567067d01a62ec8860804f149c013401f85ee007a033c2d501e90176293871680b70c0c3ca40598ad605b202bc4b705b101562e6885480a70b5c258869880830c74195823e807f123c27c848c805707040d44029823e094c3ee4027831e04da00fc66b09a21ac200dc66f02ca0aa200ac5010246049418f80a3029e009c1f680150d621acc2b080cc802b048c092814f004e0fb400f8015015e02b405180410036115c27284e10052049c41b825b0252201c35d856f023206842b0865f03fe14744818599020e00fc0158bc506f2151c3be8bbb04fa014a020c64b0341006e0918125029e009c1f68029003e00540568127015e20dc21a8129100e1aec051856f0a02046418f8041060a015c00d89110d1a1fdc3d683ab07620e9c481890d120a160c0fc86b08037028c01486bb029e007c00a80ad015e048c0938125106e10d40208305004e0fb416f88f900ae006c39e827d061204a4403856f0a020cc418f805512060164083859901bd0166015817680ab161c2ce805480af048c09283270a12125c24a84931222240c483858703fe17b434b405586620c7c0b581aa8083048c092814f004e0fb4014801f002a02b409380af106e10d435d80a30a020c7c0208055020e0adc00d8497092a244448181ff0d61006e3fc856f0246046409284f70d1a006c4884055824a04a409188070232015427b83ab0762240c2ca890c80ab048c0928054808300a40a7801f002a02b40918127024a02bc41b825b0252201c35d80a30232014c083804100ab125c24a89110b3a240a020c14f024a048c00f8015015e046401486bb015a04a44038127106e096c0298107004e0fb40518501063e010448885890b321ea43584053856e06dc39f40418052053c00f8015015a048c0938125015e20dc12d84350252201c35d80a30ade046415d868d0e7e1fdc0df81b70f5a243408383ab0b2a240a013c029029e007c00a80ad0246049c09280af106e096c21a8129100e1aec051856f0232194c25f82e3004e244424b82bb0d1a1fdc3fc87ad0e7e0eac1d881b7120624342ca8106804f0054171801f097e194c014814f015a048c0938125015e20dc12d8129100e1aec051856f0232009c24a89030b2216744868107037e0adc1f7873f0a82201448086a30d4a16ac307890506822422013c0a3029e007c00a80ad015e006c17184bf0ca600a40918127024a20dc21a86bb02321d7c7b4849a803704940948123100e0eac1d889030b22243200ac01f024604940a780a300361eac02080ab03420fb425f8129101e12642ed8029107a10d435d8119002a0eac3d687d900a5005600f814f008202ac09181250146006c29287ab03420fb425f8129101e1264014883d04b610d435d89b7002a01542ca8583020e0b0c01380bb00d22684263851d0bde26ea02ac1230252203c08c89c110b60ec40404015824604a400a880e8083053c00f883d0252049440580150081014e30685e48083048c092814f0146006c3d581a107da007c47f84c10252202c2ed8029107a096c21a86bb0ade0464020805312a6015418681b7125616542c9894902b208d202ac125023220f4094880b024623fc260805312a60bbc03783ab00b206bc4a44053837e0ec40374041824a053c051801b0f56007c41e84970926114c2278235129a33b42fe8603127201b460b401b803e053c02b80ab107a0154051814f003e010424b823500ae02ac0928493129a04a4405801b12a60ec40df8029107a096c21a856f0246014c07c8043012e252c37f806b042e0fb42d385ba80ab049409480151015014e094812510160ec40df825b086a143c284805b0dd60b6c03340418252049400f814f00ae02ac405801b12a61304014883d086a1aec051856f023214f408e401d865a0cc40a9401b824a007c0a7805701561304014883d086a1aec05185010246046418f80870036247402084f70f5a02e40fb87f7003a24ac02e89490b2201540298234803b021c0948125101620f412d84350ade0cb419383310b2608d40508939025a08740328099003a05542a8894680bb04a4092880b0a1e144c0db802b00ba00744a3855106a50156043856f024a16542c880550d1a08d2020c01f029e015c055812500362474094880b075e251c2a880408037028c0a7801f0156021c094812510161304014883d04b610d435d85010246046418f8085075625242c882350036014e325864d00a5006e05581250252202c08c883d0982021c04283ab1292164411a859500aa006c0dd856f00b21a3407d87f305b6025a043c125092e125411a85911291021600d81bb00df021427b80b900b501660948125101615bc08c84eb075625242ca859100aa08d439f87f90d19015e014814f003e)) (q (ReplayFast.packedGroup 6 0x346bb8d31059a1f446ec40e184821e443a5828503f60382073c0071bc2003422e828501fa0cf4073876f0e16425c3c680b70732077207ec18301420c5c11181ef06e608b41d340f78caa140c07940e188ba0a141f2824104861dc40c180a10dc61e1c19d86b90bbe088c185811b01fa020c21b85390e01033e06783e10a420a1416d40898112038407b4269833a214207bc007069635fa070c6f10a3e148c0ea80e1002603da070c5cf0a1610741a886410c5e18ac02086ab01c103de2b3800d000e346c5cd828881c308fc2e0825f0ab9033e31f85c7050a117c37980a10f161e440f787e50e960ebc0ee867d043e03dc32c4089819e022429180e082ef14d47c440e18026001c6bb40cf8112033c290852304d20f940098f6e819f022428f85210a6a05dc142845f019e1dc4070867f1ca5022604482eb061f001c6ef42eb81120bac176c0071b750bae142845f04d20f841f282eb05b60a147d98fdb045a1c140ce8e7c85d710542e38e7d1f6609ce07c822d045109a614286f30f221d2c0ee822d1caa033e142845f04d1022604483e107ce0f9406782eb0b8e07640098273042a0c3a175c5351f6d033e067808885b7171c0ec839b03de19f40ed81e10cb5033e29a83e103aa033c20581770b8e18fc0ec862f0c56097416d417787ca001c6c440cf850a117c1e283cd04461ce43c58791045a1f943a5865b03b616c42d9867d03de421c1d781768113004406780890a6a001c6bf42cd800e1f2c6ce42738a6a3d3a044c53504e60224059c0071b19022629a840b08be0a1437980a10f161e440f786e1210a1f943a5865d03ba1a742d9821f0112029431880b31d22190c32080cb0caa01e2139c56b030632140068e1300261b147a7418388be0a1437987910e96077404486e2819f0eb429a83c90f221d2c3c590850f96033c7bd8fa1014207bc09d800d03023822067c3c90f1642143c8874b0f9614d43f2818304e6146c2b58f89019e117c14282230cba0b3417640cf9f123e0422f80ce84e70f243c8874b0f1642140ea82eb001a001c139418387921e443a5878b210a07540c182eb800e0baa0c1c56307921e443a5818302d609c43f343af8b8e1caa1d6c3c90f161f9400983ac85db14d47db82ed1f090eb629a8f4f08be0a1432e85b10b66421c72343ab8ad20b5a183c5670b920c1a1d4c21b02710ade2b382b683ff159c0ff43a79c1e3d3402e8fb0874b116c1b981708737171c31f85fe873302242ac439784621d621c7c18f08c90e261dc8387839e01821bcc4d70d590c462b18310860f1a4418343698a6e3f4a1b0c5351ee10c1e303860101a20c1a1abc0f9034a264a1a6c0071b2d0d2e29a8dba868714d46e9433f8a6238da19cc0f9016d0cd682985311f490c5e22e84e701cd0c561b4801507020ac2189c5311c690c461ce839f05620e042378368861f14d4750430d8a6a3b52185c45b079a1ce43c5876d0b620d72056c40b03de02b2051c31f0a120c9c15580a2861307cc050430788861002182c2870e610c0617e85350a6e3f7217ecf830a663e1a170c5370a6a417a16ec2dd05c23cea17bc5351fa109d6298827485df146c31f88850cc2180212bc2570c55065e31f81970ab607460e8881e85db0a1c22f85590e721e2c84285b302c10bae6bd87cb1af10b3631f821f01ed09e60bf87f084e72e743628d1c83e3171c0ecc63f0c0906d637981a78f160b343c8408b83021192014c22d03ba0a1411681dd03b209cc13c81ef027204ec0a1816f028237b42be8581036a1a2c3f681f10e2200a404581a685d314dc7e542e7830204ea028c19d00a10b96230835a85c718fc09d860500a7014c30042e18a6e3c3216fc5351d710b7629a85331e1d0b6e17e823e85b30bdc35942d78d8a060439b42d58ace0a22168c0d107ad0b36842874b0f950b1e7a685211e8d0b0e205808e858314d42989054857f14c47e642bb81f20a0416241b9870e06e215cc535200908a611481dc856f120c1b442b59ece14d47a242b38a6a14c4827427b8a6a3caa13bc2770a6209ea145c2b30a620a2a159d00d0a6a3e32145c52d1f1d0a260b2847708da06a213fc5351e8109f629a8ffa84f714b478642779e1614d4799416586d605941b442759faa14d47bf426981f21b8a12dcd6904b314d46b842578c5e0bf426d425588ba422a129c373048508d6131864883eb07d4291823484a313ec08b424f849e148c2948efa849f3b042908ec484970a0c0b0424388ba13b4120c3e500e108ee0038d28846f0b540b5423583ea149c8184229816e1c343a4421d82a604d210bc01300223a1a0ffc48306d507f67e38f2905023fca0fdc22d03b907e6140815e83eb3d6c28f8f5c83c31d2c3f541c7854205aa0dfc005001e35220dec439080103c601b803b096a03c20ddc17d02d506e61c482b0836f133c43a40df836e14d406f41b79ca214b472a41af81c601ea0d4c0a905620e741b341a18a32145c14a81ed05f205b20bbce5707ca393a0b2c39f015105660e28155806e1fec01e414f819602d20a4c2d10592151a0a3c3bd071504c633f865a82430be400c411f87160cca08ec0bd023902a61bf80a8823b0b34078411986d61ed426a411389a6044207fc3db01fe0f7a085c2ff022d041e08385330a5e39e2083ce7b0a5a39fa077c3f701de01fa082c127024a) (ReplayFast.packedGroup 6 0xe840ce823f185e08b453d88150086264a041cbed003b007429a8bde803b0cc418f81ab0a02144c1d0808301f600740c28153002a04cc151819082a7140409181250a12054c0608486830b174c287851308420d240f38352803b020c07d85d30a02144c1d0810902460494284831f0d62061421083490c6618ac113848b032a030428b81df0272154c00e4185863e14040918125064e14240f140fb830a03ea121c561009d061604185cf065a0c7c11f8243084206120e6c22d02b906560848327066206520c2c109064e0cc40c28195809e07320c2c501024604941938509066215840ca8321030a121a121c5cf0212143c19686330c5e079c32487b30cd2199c00a41e7864e0cc464681cd8eca0652041c5010a260e84084850f065a0c9c19880830b8607342c78585009e079c07d85c90baa108c1a48551077e0ea207dc501024604941938509063e0aa407d801483cf14040918125064e142418f85d90bae078e242801501860ab20c8c53518e631d422e8c3e82a71404284848705461212041c31f0a021acc0a9851307420cc40d581090a1e0cb40918127048e06444478999156229ec0418c371832184434f822f155a30ec60f88670c89054e196832706620c7c0a94191865a0c7c123812902460e542da8cdf0e1e2a220a9c1a3034a1e82099c12902461b740f3410982120cc41938735032104260408ba10102001462a41058a2614241ac838a8103020428985090d86001c0098b9a81030c9c1988133032a166c0c8832d020a054c09c850f0a260d4c284838d0b1616742ca808103c60dac1968327009e0d241ea83bf0212086a0f1c123024a0c9c18f835f002a030c02781e3054d0426287850106922f04211410582661424289838d064e0cc40ca858b0b3616742ca80810322042409681050769042609c850f065a0c9c0278557048619142e883be81030cc41938191032a04240408139042a0d8a040c50f0a1204b4082879f08020b1c040831482130cc41938191032a04243ad887d0f3e0c5628785010246049419385130a120c7c154831501821222084c50f065a1424096843d020a1e7c323810886c7090c0274133876a0ec40c7876506c60f2409281270a22041403d832102660f4c28e43c9876a0efe28781250a12049c082807b042a0ffa1dac00700222e621b1c50f0a02048c1938513063e0d8c2b383b487630efc193833103260e141d843bf8a2614241aa838b071a061c2c5859b0a3a0d541df8501024604941938509063e0c841e485d5055203ea1e4c501024604942848487090a19b406043218a1e140409183270a260c7c00a8321054d0efe287850102460c9c2898509063e175c2ec8485076b005419082ac8763004c62c43af84da07260e48152875b148c1d642058bb20bd410243ad907614fc09d43a789a2089a0e3c6950956071c34c439b8d661b5426b8226873310fc22283da861706040b34309839221c2112c1df05de01dc06341c787ea0c2a090c25d038e0484112423d87d20c22101c23d040607a203ec07900fa12cc0794351894e1344158434b86960d4422e845f204d0d468178461203d0d2e7948f2108b63c7a177c5d907b9034606882ee868715ac0b44317840208f4187408f88221e240474237846e0302147c28f1f263e6c1f48e94851f0c5c1478e98862f0fac1f38fa8840b0bec0f6417f82fe08140b5851702750c3e2ec81e8812b173410481e9012a07aa185c5cb07b90c1e01c83b906650bbe21c811884c70974131860085d70aa416dc2f501850b367e181a51ef107460ce81a51f7501460e8856b0ace08b429a8007061e365c0288d4083a309640038011001a00a429885370a6a37746b08dcb1a562e9c6a5852303a10966003801304b101ce10a8072858f149418342898dea1dfc03c425581c605520e8c16501c6142c20e83510c820ccc1a485550ab60e140e842438a32111a035c56700d5088e29083ae83f714841cd41c78ad2071a06ac0e301aa1bd20d4c2ff036105960d4847902c9077607180c083b3148417741a982ca11bc0d44029800e00a4298852d1b0d00a600380291b0614d46e54183833a1c12031c5c90ac2018a08dc52d0a5e3ed2073c0e71f5d03f6348867081cf14cc7d640e18a6241b2067c3bf039900a60148007019e14dc2998d86819f001c6c58007015b14d46ee4089834e0902014c0cf0b9e022400380290a4218fc07080e706e6095418b876f07c2425c3c681d9015a1e8a073c5cf191a3612070c5210b9e08b4073845d045a0384348834281cf0dcc12a83170ede0f8484b882103b10386290839b075e0f840f7882e8053001c00980cf011214ec01480e10a46147c16382531e9103862e781791b12094c12090a701c2214c6b440e1991a3e02014c007002600a4291851f01c2094c6b740e18a4635ca014c22d000e173c0bc802904a609043c8874b03ba0a046468d94805308b40038013191a37541b98255062e14d43b587690ede0f8c3f1871b17a2425c0ee828100523d52067c0890026004400380e101ce1484067811b01fa363208dc0cf0b8e148422e83cb07c207646bb82151a9903f6116878b0f2242143b6874b03ba09c412a80fc819f148422e80ce81c3022400380130c1614ec12982410f161e44842874b01c2363408d822d03ba09c407e411b8a46147c7b640fd800e)))) (q (q (ReplayFast.packedGroup 6 0x109600680071a2d108e29b8db4883b39140018d3c813314dc734407b80fe026403d441b801a001c68944159de2416c7398fa52006060c7e7435389f613341a98348835711c40d541fd83fa105414382831e2910564498f1083070a0c0c144138a5e360a208c411001600046b644119bfa0014691440f8a6e3c1a201c4031af510262988fbe880f3ee472e819d1f1510166c78d3b033a35ea201cd511b0200a46ac44018a6240da1fcc5312051026613380988427084c04143c98792405a1f8cf9f08b63e4a1d4c3a90a6e14d472043a99c2214cc7064265875204d20e2c5331c59013e1fc81c504ca146428b804f07f237ec1f883f987f214c42968e0c87f3004c715851f1c510fd603b863487e314c40e24269845e09a2132c5311c15071628c8517038a38e40278dfe838b148c28f8e0082d70ec40e2825480bf146428b81a102d500ce019805e84bf097c132830e87df1464130826703d10fb61ca81a321390fae28c8517059d0aee0d182ba87cf14d481543e38a6a3b921ebc0051aa90f5629a8fec879b08b41e643d38a6e3d8a1e8c5351b610f3e29a8f5e859b14d4819419f859a067c72642cd859a06740d18f988357119c0514165888205920cac1ab032a38541428e1a838307040e280f081eb0a0c33f80f4847f07ac08287cc8417148c103820b0bd61f3411f813a83c70c740f143a984be091a18ac3a906290c462908310855f175415741b9802606e20bfc28d02fd07c629081f0847f097c11f431589520c521e6c2311f390cde0d681c5066e06c21e5cd410a6a34e20cfc19f1ccd0f2677e8f39207e00a482e4183845a060a0cfc19f1cb50efe2989066873b3b442978ecc85b3135c16c42a789521334051413388420d2207ac0f503b504860998121017505ae14f85b9054e05aa168c56b0ba210842d4825704ba119c168425d873e0e74051844304b9021e29387d1010e035a1dcc37301010ed60038d50842f085c41a8f428763038c01b43af88fe12f41b2851b073e0e741ee83df060e10e425980a2875b1a4420943a989f6140c2e2422b90e6081c082822a81fb17242b080fc874308542328073075e18121c6c0e300f10d8e01c843b0075079e26c81e6809315fc024435f85620d9a1acc4af01450d461dc81028057067401587308417081c1054341845a2142198c35b098604c217fc2f105f603020f1c1e305fe0302196cd3f1a6634ec0148d34864f00440038d470a6a352a190c37308b6020218fc31f002200340038d14863f0c7c6a480011bd50c7e00480031a45023e118808e81ff174421080fe862b133c1d980a2832f18fc29085c704ae0d040cb43118c7e171c0f884b10c010416178813b0272097c082401983d600640f6425d8ba20f741ed84670836028a02cc4d909ba1dda00cc25d00b2151c3608018860f030c0f380c685ab038c3d881e701850b1e192832b04310af624186a681a3146423f83df0a32145c23f80d107b90ac6071830682b3056401b42af88fa0f72155c22701a20bba153c1eb0d020062148c1c50dd909be26783a084870aac12682f302d106566f981951bf108fe1788104846f172c1fc83da844b09bc225865483cf0bd408b41e385920bcc04141dfa12e1e343c781db0796178c32d41b9800e003468d41b7850a0a046ce41ab832a388c1408df8832b0a1c1418df48323120408782250f6d062614f81ec830b0a4411b417587b606dc1ef40958646099403e4015802a0252068c01501a1046600a8118824300540904165802a0d420a9c0150759050600a8164825300540dc4127802a0c42092c01505a901ae00a806a815300540544123802a1452084c015031101be00a806e820b005429f4087802a021a00cc015003103ee00a82bc814700541584083802a0aba040c3e50af500b60d2804a8047108442e401d88b60d6a00ac01d004600541c2802c802b008c00a80810a26142439b8390805b00540068174804b1754646401d80460054284851302820e3200ac0230a2614240518015025204940848024802b00742268015064e0c7c07d8bbf005a020a07dc023070a1d3c07d8ca70a22064207dc01d089a0054193831f03aa020e04182a6814704141c6401d81f62efc0ca8cbf004604a40928be70246311c051801d006d048e05380fb177e008c0a980f9030a300c08280fb177e008c1c28cc5032a32fc0a98129024604941938509024e01ec1fc8ccb0d362e8400b81ab102611f433f8cd0832b03ec0118bbf032a041639b801d820a00720cac195177d06ae5f381530252048c62380f9002e20420cac129024a0654084c579021231520cac023070a0f143a783bf0323300c0c2c0031741009607d8bbe804700940c28025004600b6004800b1806144462a4025801a008c09481250022004c01c8bb30a222eda011c023004a001c0a08b94804b0034011c153065a04a4092831f194e08fc637822d00722efc012881d00462502012c129024a00b40128808830b1cd45df4175800e2e520a9cc2f0a6a30620a0c1410e69020e09181250106030a0a0c0810e6d028e23f80a282670a840ba408388fe120c0414109800a2e8207dc0011741028e09181250185020e28385010145010e2e7824280571ca438d8140803b00ac0848511003a30440018ba680570074280832d0252048c289831f010600ac64d8c7d1966) (q (ReplayFast.packedGroup 6 0x3de4140816485870eac291882a84b711dc097c11b04de00ec097817588921072097c43b025e001c0ba846d0a6a365c1348ddc82eb0eac2918537086904be0038d8b1ab20ed411880f9025e35e44258165907e08a43a1844d0fc60b0c3e7412f8756148c209411b807604bc036c3b30a6e118a020c3d70fbd00ee1aa806d0ba2108412d803b0822106c1ed832f02a20ddc0f981750916148c42f813309fa05942a98545004e15b201dc25b00da01041a8846b052200ec08d818307ed11ae1938d9f00063a921a8c3271b6e000c7594291864e35540018e8282370c9c6c880031d4500ee1bb831f08420d540438181023600f401d811d02ce0a441a8813287ef0c9c6be80eb80063a52020c25b06aa01b42e8842107b60ddc1fb848703e605d443a8523026613f426881650c66154c020813900c201dc0758039004e0e2a075c06d084217441bb83db06aa121c43a84d10c66087c2128147087603ac131846a890f01b40a8843b08ed11f62988e29000236ba23bc46308eb14d4119c2331b6110ee23182b1800e003421d425b8216096c0dfc1bf108d096e12d8475079e06e403685d108420d541978377038e0544216848b09a218cc10f82b088eb3d940028db68563098c1f141518ba210841ed83f306ee0d54071847502a204a41588039078204ca094c5d108420f6c1f981290235096e009800704b511b629b8d6488d7108c0008df688d30e1c0008e1688c707143848d7c879f118c00983ce88c73d5c0028d9e80db01b404cc09908b1111e72e80071a75026604c8007088d106e20d8de5000234f222ccd3908af001c726410b88ae042c69b4457800a001c724406d80da0974036844b876a3b2a212c4251be200046aa406d889601b422444559fe2001c6d4445381d6001c0068d20889701b420ecd7b000e3e2a075cd9f00023872036c06d01d61072070c53701c1107622580070839112e29b8de2828f051c6db800d1a61051e00080071c6503ae036822d04de060c131844b06aa051c29b8db51aca366c0758326828f000c00385371f8a3c9c75880eb810e06040758145028e0ec2225c06d084f14dc1d944239aba003468c43b3876636d40068d2e876700040038e30870f347c0068d9080db01b4059c0b31f3d0716003842280db09bc0368d8b000e3e72036c23104c607142138d7d06aa0c9c1228d59065e01b41c38237031e1f546c48d8502360eca213cd7d0847003468e41c58002000c00381c51d2a0d5421182830e0a1d840d1816f070e3c92211cf071ef206041c3c06d028a0ec408d83bd070e009a1e9c84d1e8509be0e3826f07a5107629b904687a70f4c1ddc005084509be0e380070026109a131c0f9050a098a0e3c1c704cb205c7a1426388c208a20e3c007002635a200fc01f04dd0376103826503d101562ec8055041214a406e82f1048e0c8c0e3826287670dcc33f8af4803f0054021841d003d072609c81c9027509be00a841d04dd097e2ec8105040e01a428b81e905e2091c191825f07de04d41dd820708960eca05ec20700d202f437b44518a4640da1ddc2ad071a02121d9c18100f90c2609c830902750d1e106883a84df10841bb81f308ea036c2ec826e80db107c16a80e3068e01b403d43618a6e0d8219cc5350a623be212ec5370671046e12e838b07760ecc1a4401f88420edc1bb85d904de0fcc11a8667003e2f04439852a81cf046c07340db876e1764101823707e6192406d8234889f068c2a5441d8ba2148c082801504dd0b8e2e382e283830c940e0423f8ba608fa0f1c31b03c50256135809488230c9c20e41b983721042155c56b05550eb62b083ac87eb0b4c1fa411d895a0472101c5d304050b8e29182e2874314a41d0444b80be14721f0cf9d054b14cc7cc41e79b62000c7564151814611ac1ec84b3060d047e27e811e81d713e4075846b060d033e39080cf02a103661f080d88217004c69e40c9854a042c064412f81c6120442e812f03ce1ec2085c7b103ba11ec08544498a6e14d480c44478a6e350a137c42106ee03fc1ed850b04de21ba1a0c19d068110ce2ea8432888700140098db08883004c21fc535204510d62988dce880314dc20042bd866e00ea15bc5311f910abe298843481db14c481040258ace124401282ae806b0adc15e803501d910f629a8d60879f001c6b543c7886e096612c83ce854f0f841e382a6837f004c0df4337866e05a221dc5351a550b3629882cc887314d429b9040886f004c1e8c00507a110d629b9068877f14dc29a83be885314d473342cf8a6a3f0a157c2af0b52175423e856706ee107c16784b10cf210a4338443388d220e2218c15f016302c4098442f800e3562216c42d1e0200146ac442d8a6a3c140028d6083e710842e8837702ea0f6c0f98874885714dc2988f34861f3c3c29a8f3a820b081c082427b84f63c22082c30f020a03721f8c52905ad0d661d9835887330b24154438181223a821bec3f11f210d4e76883398a6a3bfa04fc399013d08d631582350c6505962e8862b02ca32c20d8c32503610b6614281da83e713f41a940f583e603d212ec4a9095e0f6200cc5d90031040e1de810284af174412e8256859f0b3c16c8832854f053c03f4127854e158c0938366814b0a1c052871d06710a9e2b1838106fa0a9c08c442988420b621f4c3e903e61b3a213c5371ae9) (ReplayFast.packedGroup 6 0x2ec0a940bd877e039a05dc14d068d02d616a80b189f2047a057c25907a5029e06c81f0814b038c1c682610ded027e058873081330674125409389a6045a03cc4d3090901de16d87b080db121428284a9066501ae1b680ae80cf1bcc153855880b3120c0ff80c309ba0c1a02ac6f301d20dea024c14f0f31011607c844e8083158c0eb40238bce076a007c2cd001d00661168262802f004c0068dfa801f3e64002c52d1f29000e0018017000a01b2001c003002e001416e40038082000c23f8099044d0016002806b0082005c12f800f0059005e035800300820014210802306ee0edc00a846708e2095c06d886f01fd003e024800500d6010412f8003001e15ac00c82ab023a0c7c0c083370af1003e002806b0082097c00180170bb206b4007807900b2015414880f9008a0c040d18287014a0b14226839305de089c3638364801f003c29a839c801f000c0d6806b0082003c002825f002e03e402c804500ce068c143899f0b620b12033c53505f9011607c8177034614d442483811b19010602080451cce001c6a0404580820f2c29a84568083019c0018045008201b616e80030ad6001423f83af01a21f043da82d7073e0c1c25a806f0721019e001804500820114002800300d6029c02d818100d9016e2b583430a8e0bcc0d88242808b011402d806705be3af202dc04500d6029c126805b00ee06642e880a70842027c30581ad078a02d4140844b033a1c145468995043e08840088007020218bc20b879b03ee024c112888a816b0c34763407780d6029c1268045048a01dc12e8ec880ef06b403b835304d2206203bcec71dae3b5476c822f034a0a1453b405b808a0f8c765404580d6000c033805b008a1744210837707b6119c12b813310de06ac1a78276808b019c02d84210ba2027c001806b035a093400280f9016a0ddc1ed846708e2095c099886f01f606ac1b3834f0782145c022800d032a0d8c01c823700ee08d40e4831b0d6101164ca89b9008a203a05ac1ad049a067c0fe8994813f1b6c5fd82fb0c65016e033805b061e01ac02d809f08aa03e41228067049a001c6c5822d016a06dc27f89a6813f3f147ce8ff10306411a02dc06705ba03e404f806b00ce016c12281ad049a001c05d8dab083a10146c78239050e29da05dc24500ce093411880b5800606dc4d3811102260e7c3ba836a813f000c035806700b6091420c841f09fe0d1416e80f9013e02a40b282390462107204fc0f9001a09340ca8841134d019e001800508fe0ebc06880990eee0f7c1ec839f0b960d6418383f300ce189c09d82d30435026600180d1075e11fc0028419083e049c0548307096a046428d83dd07ea0c2202dc19f048a06b4126809903fa016c27f8a9314ee185c546406b80d6000a04cc1ad033e182c097811b081d01662ec809e8007000c02c8085887e14d41764059800600ee3c08d7e804b001c0068d24800b0f1c0024017822a081402c8116800b0f4c01d8017000a008c012881680f3158c64440698a6a3f7a012c0130775008e012842106ee0edc2338257026621bc034400580260012007c379074e1ab2002c023002e00ec4158005001e36d46a4842106ee11c406d404d8a6240e201dc023002e00ec0268f8f1dba406c72f80791e3211fc1bb844880f314dc80c8377008211347dd81d10149013601d827f007614d40264069869e06aa026c0131f1500ee00b8023007601347b98f4b1d86392c0c18f5300820d82026c53507a500ee01d8442809700146d840498a6a034a020c4210ba20ddc16883db08e21f0c1a4886f01f500ee29a8816802f000c15a80030882005a011c00300d6005c21b82b4802f3d140098f908007000c00b8355004600ec18f810504be148c18b8377017a07ca01dc0230006005c0d9803b032221b4240885d0546043c31a855f018900ee011801700060c7c0d985d9040e10cc0f480bb01e6021437b4023800606e200fc1cf02a9000e01181bf002e0d5400f8002805b0c9c0f340038006008e00b83550046081c077801f002e01a42ec820703d20bc413881050a4e148c00a825f0242091c1cd819107d60fbc06e844d00f205bc0658107005a1c2c05a82dc805b1dbc39685a502be0d347e140238216071c137837702a21134216802300260014020804d1b61008e3ef804d04b5005e00b803b0132008c1bb841b084a118c2268453081a08b40dc842301f214d40244017802e11ac00b8355007602640118377083a111c1e7844d08e604a401681d10096066676d80071aa5012e0cc800700963fb20cccda51ab6013607c804c802f00ec04c802306ee113400b844b07c6001c29a8d56802f0b0c00b84590796001c214402d8ad2060415e4017802e066421e8007005a3c920ccc42f1e0d005e07c8017045a14d40248007045209c41408fc30ad21b7a024c2290a620a046e586cd1b2d005e07c8199000e005c7cc8395009216920ccc0f91b0e0e542a582bb18a606646bc827106150b0e1e381c684b73d7c0038d7082eb361c2968d8282cb26ac19d89a8825f3fc478a8fed1f1608e41ab411b879a03e44c9400b9e86002c70340998132000e1fb83270a6e36d40018eb0813302640ba812f023609bc01d825b02ca112c75d835304d20b0c769416582ca0cbc29b8fc506823c9a197c3ab058614c42284165879a3c1c7ce80f90586))) (q (q (ReplayFast.packedGroup 6 0x8e37a838d088a0ffc25384af009a06340a24021803a148c13a401d804a00840178023011a0b84015820700ba04ec0b7808d009e01ac29b907520de0dcc740801d211e1ff2035c20700ba023429b806b08b60ee403ac0071bad01ae29b820700ba00ac07090710772094c2268f3f018a1ec2027c08d0a6e00fe0038dbe804700bc027806b0046401c73b81831de9008e03582b9004200bc03b806b009e0094018802b0a6a02040c78023009a0514226836d06b61dcc36880991ce9008e0128021005e013c03580770102017429b85310a6a00ac01f824d1e5e07bc141885308c2039c386908d06de0dc419e80b70ea22c9c01184c900ea025c45e4081850600c4015807f01020134226841506e60cc2040c0071abd01fe4298461211a0d6c00383731b8501de035802f009e3fd473681831dd901ae027802f004a008403b807f00d6001c6d3406b88b60a0c00380811ac6038c3cc90850eda057c035801c810303fc429833d211a007203fc45b00fe063c29a8089028a0db4040408987ca034478c83e501a209043c580dd088d01fe1f280d108b60ee40038da280ef0084017804f004a01dc02e81ef00fe3ff414181db0e8a42143988e7080ff01740f7802b07ca09f40188283036a01fc8544077804201dc0038dbc80ef008403b80071b4101de01083e5005e013c012803100560a0c0da827b009a11340ef87710e5a19fc3988e6e809f0084027802b000e371a027c02f00420094015804f014214d480d9073031e189c013803101123cf4071814507620db40e780810106113403b40a1805e0094010804f005602840038de0814314c401580a1202a403c1dc8253089a3c7407487b101c60b6a050c031011200ac05080071bb10286015809d8772113402680071acd013e01580071b8100be010804f011a00bc1b48025040e0174174845b0a6e3f641dc8fe0805f00bc027c2f7009e0084012809d014a063c02e81ef0a6a3f6c7dd845b07ca0204050836d028a3c4a052c45b014a001c6cc40a58772001c6ca409d8042001c6c9407f84f601a6226804c809f00ac034404d81c60bac3d8403184220432010c025004204ac01882cf0a6a01fc026805d03de081c7f6804f2055013603f853700620b3c012804d040e023409d902d207a41140b7845b086209c414381e5014a3c9a026c07f0a620b3c0188025004204ac02690291fd2013c3e280d2809b01fc01882cf004a013405a8fe6809b00ac010812b08b601340f78211009e1a547f58fef0cfe00ac72e8407013e09c40fe81dd0f62038c04e80e903c6134c3f7812d150e04f4501404d88b600ac09c813b02de034c7f58fef086201340fe40d388b60a0c3b0815f045a1cb40768ee680ff14dc29882cf0056009481c904701a6017403f40d38056082c7f980df069607f406940df805639ac0ce809d025a0734775407f8056082c7f98139027605bc775822d0ec207f407d807e809f116c14181db04921d243a2908d210a1f9400e835d0496196c1d1819b0e65013607d86f4806300ac7de90270a6214dc810902504163f9473081831dbd009601580250a4600c4026800d009e0cfc06f845b077214c471e40df8a6238fa026c523001a0c4a018c02b004a037c29180e507f2148c25c8523005604ac0268531206a07d41ba867f003a00c40b940ed8506077a072c52301d9037e2918409057e148c15b800d009e38641908e1a81b30a1c2308170804b00940468426805f023401580d8804b114c0178025001a001c6964025805e03cc042802b07ca00940a380d18506116c07281df0f221cb43a580d10495034e7358eeb04e63ca2017c3d5005e38bc0008db2805f00ac234802f1c4a389c71980d31bc900be015802f205e02d673181831dc100be05a828301be116c0ef876f0e5a0074017815e81bf00046d640b5805614d4821404381ee1bda015c0030056010c15088728087010c087802b008605e4224402b808602d408585d7040e08ac291827503d2087c439829904e214d429880df077e00ac1018143001a04d40848e3a821f148c145410b8a6a041e0038da481b7148c00740b5808614d421c8fed015b082c007408d840e08fa021c0430a6a40ac0038dc4810b00340038d26808702140468569015a010c05a83ab010e0fc40648523055e036c129842a816b02140468427008702b409580430d9a05e405a80c90a6214d408380071ac1041e014845d049e0ee477b40b58a62041a056c4390ad21b3423e86df019209c42988e651dc63c8c22e8272811b0214046810b016a001c29b80ac816b010c00385310a6a374c1b980b51bb601cc10a86c91b9607640f8840b01f61f5c6b040b580860d541dc8253089a358407180b482170ac40464107801a08ea05dc00d000e34aa046c475001e148c05d819f0a6a3b947e1822d10a2057479280e3013a023437b4085820e021408580510671042e04282cc820f0acc042c523010a1bc421c805104b90416012843e8203042409b40ff834e01c207dc0bb0a461dfc37b838d061103ce003838681df148c3f040e98176148c084809c81cf0b943d782d881bb421418240db8a6214dc83140d98a6e3f8a069c28308b6077c396809880ff038c04e808d00fd031610382970189034609f8922819714d42988dcb000238ea04ec1370296095200bc0030139002e00b800a818b) (ReplayFast.packedGroup 6 0x1724339403786360c6400f8003005e086403a4033803e005c00d8319063a01dc0c9401b802e00bc071806705960aa402c80e3005e000c00b816f00ce09c416582a900b600cc1b6803b004e113418384fb09f2030c26f801b0716062c07e83ff052500ce00d803181c60cca00dc003003e00bc07180670596005c154805b04e205bc28284fd0a160c1c226801b0cca120c01d802706da00e401883c30326167c194852507fd009e1ad81710eda3ddc3cc8f7c8043005c001802f090a013200fc017000600bc071801f004200dc01c818d009a009c25484fd06fe1212013c0e3004200e401b818f002e00bc00f818d009a12a41c580e3004200e400b802f003e00dc0c6804d08f202a4001831510de01ea010c01f002e000c01780e3004e0ef40198465004212a403a821100f20c7403040278062018427e850b00e5007e071805f0102140c2858333060e120c1c5818f004e007c1d8408180be01ce00180e306520c1c25383ff042a0a24039405f8006038c27c84fb08f6030c26e832903fe0ffc1c780b0802f005c02f407f8a0612bc194403586fa01fa00bc0e3002e1ec4061815b05ea137408b40178ad6005c05f816d037606a200bc1dd053615ac0c2846f006a000c040834302fa020c1af8141062a026c0d783fb002d02060ee816302d501fe7c990a91f1501f61d883bd028901e6154806680ef158c1c2835e80eb1bd43de838c80db038c0aa8655063a0942035c0e3065100be02d802f038d00c6071803903960512010c031009a148c01040699b12001c7cd4045808a1162012c0250087081c021405f8192017c07180d7030e0562017c0e3040e00bc09c838d027609ac084829705fe0792033c0c701260302014c02904120b8a018c0310099017e00180e3016201b416a405b886e014e00c80ae80a3000c028831d005a14a402986f1032e0b8c096815500ae07ec259886f0a19014e29480cf026d014610785290212040409d814b042500762b582d70a4606042a3832302920072027c51b0a320b5a014c209044607c418885ed037a0762012c18102fe009428b805f034205a402181c1005100960bf818105ae18542a2851b004a03c40e78083052a0c2c17c81ec805b1b94013838910f5006629a8019005900fe00183e68057148c100814d027100a61008082804b017c14f817f0c2a0624185804f05f2020a00cc0030031007619282cb0439006600e80250032148c00780190a4600ac00e8517007e0ac200cc0290a6a40ac0148535200a00a429a801d0056014c0c0805100b639d48258f2f20c200647794053810a00a629a80291fda14d4015805300ce3b9479290431cce006481140678a6a00742b582d70465014e00e853500a208ca014c535003a00ac029802900ce0604045808700b63c647fd901104a60f22033c4530053014c29a801d00560ac40c0805b0052001c1968ddf1ac200646ab402984f600a47774053803a14d402880ba807f060436f802100a2090a012c2070086048c012851903d607a4146807d04c200fa012c2070086048c13c8025007d01460c08145076209540e78103026e145c0b4404f82f604dc0e1816680870b9c0c085170a32148c09a81690dfa07a201fc04300f9009610680950271007600e8025015a10e2012c01d0a6a14c401280071b95009629a85370416001c6ee401d803a14d480285351fa200ac8308e7503063bca00ec01d0a6a00ac7f68fc320863b940c18e66803b14d40838535003a01440038d568047085403984650a52171c171805280430c941918211009d007600e8015003a0854232802b0046063c01085310a6e009480082e320110096015801d004214c429a902b004a1194011818f0a5200c40b7803f066a412482b8373050601fc0b880691e5900fe015801d042a008429b8535205600942328023031e14a4018816f05c641848269059050601fc1b98f3100d205c2012c2f7004300742328023031e14a4018816f042a00ac298853700ce00fc0108ff7201e3fa48058373074a036413880251e2d0086298853700ce00ac232818f02de0084035807505060e940038dc880eb14c40038dd080d700ac0398465042a14a40358400804314c410a80730a5200ac1df90510b8e00841d0877f071900fe00e80230a6214dc29a8067005611940c78529006205bc10a82e3007e40748098fed1ffe0dcc1d280d904e2009478d403f805611940c7821505c614dc0b7803f00ee01e414183a500e901e60038de280ef14dc232816f0056411c1418761045a3ba201fc03f2049019e232818f042a01cc294802b00ce3f5c035c5c700a707241d0826d00a5019e0158465031e08541718d9b000e3f12012c6f5009a07741fe80788047008c29a80852055008e0658105003a11940b78215004614dc29a802500ce3fb40068e1e80cf116c141815f0766029c39740258056051a011c0f308d10086141827b10a6069c3868022803b00ac012801d0a32148c010820703d207ac178802f055a0c94191804f831a0872017c20701c60e341f786f68047019c13d4021803a148c1608021005600742938523004a00bc0278531004601ac0038dcc80d7116c1f283b901a2402a011d06520d6094c04e8f370422008a027c02f004200ac00e8523025614c481a81f520723fa422d8283013e3992017c01d0a46039429880071b71)) (q (ReplayFast.packedGroup 5 0x82c000800702e9001605e8523040e04ec0b7822b0166002400a806900020ea4002801707ca015416e4009801a0002002c0031f4e14cc2968fab04163e8a000c02507c200940028f0700023e2c007820b001500160128f9900460094002803b08ba002400d8eca80030094002803b0012008c7cc80011e0e0a0422e83ed08b100060128d7d00ca000400f40258a6a00640258f5e8047000c01f8f928023009400883d100450096009802380a60042010c0071af1007600e8d1c803f3a5400b8e068023071c09581570021007600b8d46803714d40224011801207140578003004a001c20180170022351a004c0051d963de4004803b1ef2006c7838f8b00063e4c22e845901f2023c7ce826500063e4c0378f97003a3e7c366800e8037006c0e3400b8016005c10b401d902e3d0c7c5801f003a01a200fc28508be08f40988e950fd21f943868048803b3b2c142856f08be192c1cb8f9d00460fda00dc3f7003e118a004c463004a071a002c26500060a947ce800f0a461bc46be8f9f000a3e2c04680411d2a3e5c76580910012381c015802917fa01a414780b90cfe239434a80570d2606341c1803c8013003c1528f9d0a4600147c5808d00110016231800503aa0a947ce800f0a461bc47cf80031f2600b47cb805100d20a3c00f8f07003a07f422f801b1ef203b40b7872d03f100161528f9d001e000c7c98463000a01440344005878a07540108f9f000a3de41418027005a01740f78034804f00147bc80211f3e3e5c01780f508be009a002c0211f3e0f14043804f005e0df42b58f9910be0012017cf970cfe1dc41f48285004f3a5400f8f06804300847bc80db075500860108f990ace14cc2968f9d01de3e52010c03b1afa0084783801701d50086140845d00e21b8c3c590850eda0584066804708b100762b5801d0302010c055401b88ca04ec03481ef0262078416c400980123a5200bc027005e00c400d8021028a00dc03e84a90146005c269803903b9008600d801f005e035401081af07f600ca010c04d03ba006c01080d4809b00c400d80d5002e00bc01cc399063a095201bc031002e00bc3d882c9009900c600d8145003e00c4241807d095211ec05180d5005e0e2c0318033858e0952018c01b00fa05141d8801f005e038c01382d500c2074c03f84fb058e0eb4092838a804f006c03e83b1071a0354030832b0ca90086133806c8037005c017801b063200843d8829d00990086071802f0006005c0b78033089a008426981dd04e200c41b6805b004e00ea018c02109fa00c2010c0210a06129c03540218066007c00b801b06320c740c98021053a15840ee8303006e) (ReplayFast.packedGroup 1 0x2d8817000202bc00c83f68003000400c8005015d0006008800300420002002c0130001000e0048005000201940018007003a100a002c1c7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28828 : (runProg 6 (evenMask 217) (s28828,get4 s28828 0) p28828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h98 h99 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s28828 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3884,Z7712,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1335,Z5337,Z1335,Z1335⟩,⟨(R Z2184 u98 98),Z6192,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2994,Z6954,Z2994,Z2994⟩⟩,⟨⟨(R Z511 u66 66),Z4952,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1483,Z5527,Z1483,Z1483⟩,⟨Z2340,(R Z6440 u83 83),Z2340,Z2340⟩,⟨Z3165,(R Z7170 u71 71),Z3165,Z3165⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5689,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),Z6686,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,(R Z7398 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z1127,Z5199,Z1127,Z1127⟩,⟨Z1958,Z5863,Z1958,Z1958⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6811 u68 68) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3682,(R Z7573 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z247,Z4848,(R Z7742 u98 98),Z247⟩,⟨Z1362,Z5360,Z1362,Z1362⟩,⟨(R u99 Z2229 99),(R Z6252 u75 75),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3032,Z6990,Z3032,Z3032⟩⟩,⟨⟨(R Z614 u75 75),Z4991,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1510,Z5548,Z1510,Z1510⟩,⟨(R u48 Z2362 48),Z6488,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3228,(R Z7226 u83 83),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5080,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5727,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2550 113),(R Z6720 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R Z7446 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z1162,Z5236,Z1162,Z1162⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R Z5990 u68 68) u98 98),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2782,(R Z6831 u68 68),Z2782,Z2782⟩,⟨Z3735,(R Z7611 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z308,Z4913,(R (R Z7764 u98 98) u119 119),Z308⟩,⟨(R Z1408 u83 83),Z5390,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u112 Z2279 112),(R Z6300 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3086,(R Z7032 u119 119),Z3086,Z3086⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5013,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5577,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z6544 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7314 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5129,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u99 Z1796 99),Z5767,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2645,(R (R (R Z6744 u68 68) u71 71) u119 119),Z2645,Z2645⟩,⟨Z3553,(R Z7490 u83 83),Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1229 96),Z5264,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R Z6063 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u119 119),(R Z6862 u68 68),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3828,(R Z7647 u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4935,(R Z7829 u119 119),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1445 96),Z5467,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z6384,Z2315,Z2315⟩,⟨Z3133,(R (R Z7129 u71 71) u98 98),Z3133,Z3133⟩⟩,⟨⟨Z697,Z5035,Z697,Z697⟩,⟨(R u32 Z1575 32),Z5624,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),Z6624,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R (R Z7355 u75 75) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5156,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1900,Z5814,Z1900,Z1900⟩,⟨(R u113 Z2712 113),(R (R Z6789 u68 68) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3619,(R Z7528 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z1284,Z5298,Z1284,Z1284⟩,⟨Z2136,(R (R Z6120 u71 71) u83 83),Z2136,Z2136⟩,⟨Z2962,(R Z6882 u68 68),Z2962,Z2962⟩,⟨Z3867,Z7685,Z3867,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4756,Z7716,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1342,Z5344,Z1342,Z1342⟩,⟨(R Z2188 u98 98),Z6208,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2998,(R Z6963 u83 83),Z2998,Z2998⟩⟩,⟨⟨Z531,Z4967,Z531,Z531⟩,⟨Z1488,Z5531,Z1488,Z1488⟩,⟨Z2344,Z6450,Z2344,Z2344⟩,⟨Z3180,Z7203,Z3180,Z3180⟩⟩,⟨⟨Z743,Z5067,Z743,Z743⟩,⟨(R u32 Z1629 32),Z5700,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2480 112),(R Z6700 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3445,(R Z7415 u83 83),Z3445,Z3445⟩⟩,⟨⟨Z1133,Z5203,Z1133,Z1133⟩,⟨Z1970,(R Z5875 u68 68),Z1970,Z1970⟩,⟨Z2769,(R (R Z6815 u68 68) u83 83),Z2769,Z2769⟩,⟨Z3699,(R Z7577 u83 83),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z262,Z4878,(R Z7748 u98 98),Z262⟩,⟨Z1371,Z5366,Z1371,Z1371⟩,⟨(R u48 Z2248 48),(R Z6272 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3044,(R Z6995 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4996,Z621,Z621⟩,⟨Z1514,Z5559,Z1514,Z1514⟩,⟨(R u112 Z2376 112),(R Z6496 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3236,(R Z7249 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5086,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5738,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R Z6725 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3519,(R Z7452 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5248,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R u48 Z2044 48),(R (R Z6016 u68 68) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2794 51),(R Z6837 u68 68),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3760,(R Z7615 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4923,Z7797,(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1412 u75 75) u83 83),Z5399,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u112 Z2286 112),(R Z6334 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,(R (R Z7085 u71 71) u98 98),Z3104,Z3104⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5017,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5581,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),(R (R Z6556 u98 98) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,(R (R Z7321 u75 75) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z1015,Z5139,Z1015,Z1015⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5785,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2668,(R (R Z6754 u68 68) u98 98),Z2668,Z2668⟩,⟨Z3560,(R Z7496 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1238 96),Z5268,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6079,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z6869 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3832,Z7661,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z471,Z4939,Z7840,Z471⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R Z6402 u83 83),Z2327,Z2327⟩,⟨Z3146,(R (R Z7135 u71 71) u98 98),Z3146,Z3146⟩⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨(R u32 Z1579 32),Z5665,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),Z6644,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R (R Z7360 u75 75) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5173,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5825,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z6793 u68 68) u83 83),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3661,Z7551,Z3661,Z3661⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5306,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2146,(R Z6148 u71 71),Z2146,Z2146⟩,⟨(R (R Z2971 u50 50) u57 57),Z6906,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3871,(R Z7691 u98 98),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4779,(R Z7723 u119 119),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1350,Z5349,Z1350,Z1350⟩,⟨Z2205,(R Z6218 u119 119),Z2205,Z2205⟩,⟨Z3006,(R Z6969 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z567,Z4973,Z567,Z567⟩,⟨Z1500,Z5538,Z1500,Z1500⟩,⟨Z2348,Z6468,Z2348,Z2348⟩,⟨Z3189,(R Z7215 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5071,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1636 32),Z5706,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),Z6712,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3452,(R Z7424 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z1142,Z5217,Z1142,Z1142⟩,⟨(R Z1976 u98 98),Z5943,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2774,(R (R Z6819 u68 68) u98 98),Z2774,Z2774⟩,⟨Z3706,(R (R Z7589 u83 83) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z287,Z4897,(R Z7754 u98 98),Z287⟩,⟨Z1376,Z5374,Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R (R Z6280 u75 75) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3050 u115 115),(R Z6999 u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5000,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1518,Z5565,Z1518,Z1518⟩,⟨(R u112 Z2386 112),Z6515,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3261 u119 119),(R Z7255 u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z924,Z5100,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6730 u68 68),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3525,Z7472,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5254,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u48 Z2050 48),(R Z6026 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2804 51),(R (R (R Z6844 u68 68) u98 98) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3764,(R Z7624 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z354,Z4927,Z7807,Z354⟩,⟨(R u32 Z1420 32),Z5416,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2304,Z6348,Z2304,Z2304⟩,⟨Z3115,(R (R Z7101 u71 71) u83 83),Z3115,Z3115⟩⟩,⟨⟨Z678,Z5021,Z678,Z678⟩,⟨(R u96 Z1556 96),Z5588,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R Z6566 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,(R (R Z7330 u75 75) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z1037 u83 83),Z5143,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u99 Z1852 99),Z5795,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2673,(R (R (R Z6766 u68 68) u75 75) u83 83),Z2673,Z2673⟩,⟨Z3572,Z7504,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1245 96),Z5272,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2112,Z6091,Z2112,Z2112⟩,⟨(R u113 Z2933 113),(R Z6873 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3858,(R Z7669 u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z497,Z4944,Z7848,Z497⟩,⟨Z1466,Z5504,Z1466,Z1466⟩,⟨Z2332,(R (R Z6412 u83 83) u98 98),Z2332,Z2332⟩,⟨Z3152,(R Z7149 u71 71),Z3152,Z3152⟩⟩,⟨⟨Z720,Z5055,Z720,Z720⟩,⟨(R u96 Z1599 96),Z5669,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R Z6660 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R Z7378 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z1102,Z5185,Z1102,Z1102⟩,⟨Z1929,Z5834,Z1929,Z1929⟩,⟨Z2748,(R (R Z6802 u68 68) u119 119),Z2748,Z2748⟩,⟨Z3668,(R Z7562 u119 119),Z3668,Z3668⟩⟩,⟨⟨Z1315,Z5317,Z1315,Z1315⟩,⟨Z2162,(R Z6160 u71 71),Z2162,Z2162⟩,⟨Z2983,(R (R Z6922 u75 75) u98 98),Z2983,Z2983⟩,⟨Z3875,(R Z7695 u98 98),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4822,(R Z7728 u119 119),(R u2 Z154 2)⟩,⟨Z1355,Z5356,Z1355,Z1355⟩,⟨(R u99 Z2217 99),(R (R Z6242 u75 75) u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3026,Z6979,Z3026,Z3026⟩⟩,⟨⟨Z591,Z4979,Z591,Z591⟩,⟨Z1505,Z5544,Z1505,Z1505⟩,⟨(R u48 Z2352 48),Z6476,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3208,(R Z7220 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z777,Z5075,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5712,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2508 113),(R Z6716 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7440 u119 119),Z3465,Z3465⟩⟩,⟨⟨Z1148,Z5227,Z1148,Z1148⟩,⟨(R Z1998 u35 35),(R Z5962 u68 68),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2778,(R Z6826 u68 68),Z2778,Z2778⟩,⟨Z3716,(R (R (R Z7593 u83 83) u98 98) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4905,(R Z7758 u98 98),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z5379,Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R Z6288 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3075,Z7022,Z3075,Z3075⟩⟩,⟨⟨Z647,Z5004,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5570,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,Z6528,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7294 u75 75) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5116,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1723,Z5759,Z1723,Z1723⟩,⟨(R u51 (R Z2600 u35 35) 51),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u51 (R Z2600 u35 35) 51),(R u51 (R Z2600 u35 35) 51)⟩,⟨Z3531,(R Z7483 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1216 32),Z5260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z6048,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2862,(R Z6857 u68 68),Z2862,Z2862⟩,⟨Z3816,(R Z7633 u98 98),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z377,Z4931,Z7825,Z377⟩,⟨(R u32 Z1431 32),Z5461,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,Z6370,Z2311,Z2311⟩,⟨(R Z3128 u57 57),(R (R Z7105 u71 71) u83 83),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z692,Z5031,Z692,Z692⟩,⟨(R u96 Z1561 96),Z5610,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),Z6608,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,(R Z7342 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1044,Z5147,Z1044,Z1044⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5810,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2677 u115 115),(R (R Z6780 u68 68) u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5284,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6098,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),(R Z6877 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3863,Z7680,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z4948,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1478,Z5522,Z1478,Z1478⟩,⟨Z2336,(R Z6428 u83 83),Z2336,Z2336⟩,⟨Z3156,(R (R Z7159 u71 71) u119 119),Z3156,Z3156⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5681,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),Z6672,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3427,(R (R Z7384 u75 75) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z1121,Z5195,Z1121,Z1121⟩,⟨Z1948,Z5848,Z1948,Z1948⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6806 u68 68) u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3675,(R (R Z7568 u83 83) u98 98),Z3675,Z3675⟩⟩,⟨⟨Z1329,Z5330,Z1329,Z1329⟩,⟨Z2172,Z6180,Z2172,Z2172⟩,⟨Z2989,Z6945,Z2989,Z2989⟩,⟨Z3879,Z7707,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3885,Z7713,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1336,Z5338,Z1336,Z1336⟩,⟨Z2185,(R Z6194 u98 98),Z2185,Z2185⟩,⟨Z2995,Z6956,Z2995,Z2995⟩⟩,⟨⟨Z518,Z4956,Z518,Z518⟩,⟨Z1484,Z5528,Z1484,Z1484⟩,⟨Z2341,(R Z6444 u83 83),Z2341,Z2341⟩,⟨Z3175,(R (R Z7178 u75 75) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z740,Z5064,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5692,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R Z6692 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,(R Z7401 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z1128,Z5200,Z1128,Z1128⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨Z2763,(R (R Z6812 u68 68) u83 83),Z2763,Z2763⟩,⟨Z3684,(R (R Z7574 u83 83) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4854,(R (R Z7744 u98 98) u119 119),(R u2 Z258 2)⟩,⟨Z1363,Z5362,Z1363,Z1363⟩,⟨(R Z2238 u75 75),(R Z6262 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3035,Z6991,Z3035,Z3035⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4992,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1511,Z5549,Z1511,Z1511⟩,⟨(R u48 Z2363 48),Z6490,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3233,(R Z7228 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5082,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5728,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2552 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3514,(R Z7447 u98 98),Z3514,Z3514⟩⟩,⟨⟨Z1164,Z5237,Z1164,Z1164⟩,⟨(R u48 Z2032 48),(R Z6008 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2784,(R Z6834 u68 68),Z2784,Z2784⟩,⟨Z3756,(R Z7612 u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z309,Z4916,(R (R Z7765 u98 98) u119 119),Z309⟩,⟨(R Z1409 u75 75),Z5393,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2280 112),Z6304,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3087,Z7034,Z3087,Z3087⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5014,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5578,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z6548 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7316 u75 75) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z5133,Z989,Z989⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5770,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨Z2646,(R (R Z6746 u68 68) u71 71),Z2646,Z2646⟩,⟨Z3555,(R (R Z7491 u83 83) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1232 96),Z5265,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z6064 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2891 u119 119),(R Z6864 u68 68),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3829,(R (R Z7648 u98 98) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4936,Z7835,(R Z405 u68 68)⟩,⟨(R u96 Z1446 96),Z5470,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2316,(R Z6388 u119 119),Z2316,Z2316⟩,⟨Z3138,(R (R Z7130 u71 71) u98 98),Z3138,Z3138⟩⟩,⟨⟨Z702,Z5036,Z702,Z702⟩,⟨(R u32 Z1576 32),Z5653,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),Z6628,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,(R (R Z7356 u75 75) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z1070,Z5160,Z1070,Z1070⟩,⟨Z1905,Z5815,Z1905,Z1905⟩,⟨(R u113 Z2713 113),(R Z6790 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,(R Z7529 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z1287,Z5303,Z1287,Z1287⟩,⟨Z2141,(R Z6124 u71 71),Z2141,Z2141⟩,⟨Z2965,(R Z6883 u68 68),Z2965,Z2965⟩,⟨Z3868,Z7687,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4757,Z7718,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1343,Z5345,Z1343,Z1343⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z2999,(R Z6966 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4968,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1489,Z5534,Z1489,Z1489⟩,⟨Z2345,Z6452,Z2345,Z2345⟩,⟨Z3181,Z7204,Z3181,Z3181⟩⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5701,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2481 112),Z6704,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,(R Z7417 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z1137,Z5205,Z1137,Z1137⟩,⟨(R Z1971 u98 98),Z5879,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2770,(R (R Z6816 u68 68) u83 83),Z2770,Z2770⟩,⟨Z3701,(R (R Z7578 u83 83) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z263,Z4882,(R (R Z7750 u98 98) u119 119),Z263⟩,⟨Z1372,Z5367,Z1372,Z1372⟩,⟨(R u48 Z2249 48),(R Z6274 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3046 u115 115),(R Z6996 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z622,Z4997,Z622,Z622⟩,⟨Z1515,Z5561,Z1515,Z1515⟩,⟨(R u112 Z2377 112),Z6504,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3250,(R Z7252 u98 98),Z3250,Z3250⟩⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5743,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2574 u98 98),(R (R Z6727 u68 68) u119 119),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3521,(R Z7464 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z5249,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u48 Z2045 48),(R Z6018 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R Z6838 u68 68),Z2795,Z2795⟩,⟨Z3761,(R Z7616 u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4924,(R Z7799 u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨Z1413,Z5403,Z1413,Z1413⟩,⟨(R u112 Z2287 112),(R Z6336 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,(R (R Z7091 u71 71) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z671,Z5018,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5582,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),(R Z6558 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R (R Z7322 u75 75) u83 83) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z1028,Z5140,Z1028,Z1028⟩,⟨(R Z1843 u35 35),Z5787,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2670,(R (R Z6760 u68 68) u119 119),Z2670,Z2670⟩,⟨Z3561,(R (R Z7497 u83 83) u119 119),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1241 96),Z5269,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6080,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R (R Z6870 u68 68) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3842,Z7665,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z472,Z4940,Z7841,Z472⟩,⟨(R u96 Z1456 96),Z5490,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2328,(R Z6404 u83 83),Z2328,Z2328⟩,⟨Z3147,(R (R Z7136 u71 71) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z706,Z5046,Z706,Z706⟩,⟨(R u32 Z1580 32),Z5666,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),Z6648,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,(R (R Z7361 u75 75) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5178,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5827,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R Z6795 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3663,(R Z7557 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5308,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2156,(R Z6152 u71 71),Z2156,Z2156⟩,⟨Z2976,(R Z6907 u98 98),Z2976,Z2976⟩,⟨Z3872,(R Z7692 u98 98),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4782,Z7725,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1351,Z5351,Z1351,Z1351⟩,⟨Z2208,Z6224,Z2208,Z2208⟩,⟨(R u51 Z3008 51),(R Z6970 u83 83),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z586,Z4974,Z586,Z586⟩,⟨Z1502,Z5541,Z1502,Z1502⟩,⟨(R u48 Z2349 48),Z6470,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3205,(R Z7216 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R Z773 u75 75),Z5072,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1638 32),Z5707,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2485 112),(R (R Z6713 u68 68) u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3454,(R Z7430 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1143,Z5223,Z1143,Z1143⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨Z2775,(R Z6821 u68 68),Z2775,Z2775⟩,⟨Z3708,(R (R Z7590 u83 83) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z289,Z4900,(R (R Z7755 u98 98) u119 119),Z289⟩,⟨Z1377,Z5375,Z1377,Z1377⟩,⟨(R u48 Z2260 48),(R Z6282 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3051 u115 115),(R Z7000 u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z641 u9 9),Z5001,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1519,Z5567,Z1519,Z1519⟩,⟨(R u112 Z2387 112),(R Z6518 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3262 u119 119),(R Z7256 u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z927,Z5104,Z927,Z927⟩,⟨(R u96 Z1656 96),Z5748,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3527,(R Z7475 u119 119),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z5257,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨(R u112 Z2058 112),Z6034,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2805 51),(R (R Z6845 u68 68) u98 98),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3787,(R (R Z7627 u83 83) u119 119),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z359,Z4928,Z7818,Z359⟩,⟨(R u32 Z1425 32),Z5453,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2305,Z6359,Z2305,Z2305⟩,⟨Z3121,(R (R Z7102 u71 71) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z679,Z5028,Z679,Z679⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z6602,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,(R (R Z7333 u75 75) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5144,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5798,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2674,(R (R Z6768 u68 68) u75 75),Z2674,Z2674⟩,⟨Z3589,(R Z7508 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1247 96),Z5274,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,Z6092,Z2115,Z2115⟩,⟨(R u113 Z2934 113),(R (R Z6874 u68 68) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3859,Z7671,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z498,Z4945,(R Z7850 u119 119),Z498⟩,⟨Z1472,Z5511,Z1472,Z1472⟩,⟨Z2333,(R Z6418 u83 83),Z2333,Z2333⟩,⟨Z3153,(R Z7153 u71 71),Z3153,Z3153⟩⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R u96 Z1600 96),Z5671,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),Z6664,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3422,(R (R Z7379 u75 75) u119 119),Z3422,Z3422⟩⟩,⟨⟨Z1105,Z5186,Z1105,Z1105⟩,⟨Z1930,Z5836,Z1930,Z1930⟩,⟨Z2749,(R Z6803 u68 68),Z2749,Z2749⟩,⟨Z3670,(R Z7563 u119 119),Z3670,Z3670⟩⟩,⟨⟨Z1317,Z5319,Z1317,Z1317⟩,⟨Z2166,(R Z6164 u71 71),Z2166,Z2166⟩,⟨Z2984,Z6934,Z2984,Z2984⟩,⟨Z3876,(R Z7696 u98 98),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4825,(R Z7729 u119 119),Z158⟩,⟨Z1356,Z5357,Z1356,Z1356⟩,⟨Z2218,(R (R Z6244 u75 75) u83 83),Z2218,Z2218⟩,⟨Z3028,Z6981,Z3028,Z3028⟩⟩,⟨⟨Z607,Z4981,Z607,Z607⟩,⟨Z1506,Z5545,Z1506,Z1506⟩,⟨(R u48 Z2359 48),(R Z6478 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3210,(R (R Z7223 u83 83) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5076,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5714,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2515 113),(R Z6717 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7442,Z3500,Z3500⟩⟩,⟨⟨Z1149,Z5230,Z1149,Z1149⟩,⟨(R Z1999 u35 35),(R Z5974 u68 68),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2779,(R Z6827 u68 68),Z2779,Z2779⟩,⟨Z3724,(R (R Z7594 u83 83) u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4907,(R Z7760 u98 98),(R (R Z296 u66 66) u69 69)⟩,⟨Z1383,Z5381,Z1383,Z1383⟩,⟨(R u112 Z2273 112),(R Z6290 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3077,(R Z7023 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z648,Z5006,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5571,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z6530,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7297 u75 75) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5122,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u2 Z1725 2),Z5760,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2628,(R (R Z6737 u68 68) u71 71),Z2628,Z2628⟩,⟨Z3533,(R Z7484 u119 119),Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1218 32),Z5261,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6054,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,(R (R Z6859 u68 68) u119 119),Z2864,Z2864⟩,⟨Z3823,(R Z7639 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z378,Z4932,Z7826,Z378⟩,⟨(R u32 Z1432 32),Z5463,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,Z6376,Z2312,Z2312⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7108 u71 71) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z693,Z5032,Z693,Z693⟩,⟨Z1572,Z5611,Z1572,Z1572⟩,⟨(R u112 Z2435 112),(R Z6616 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,(R (R Z7343 u75 75) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5151,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5811,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2678 u115 115),(R Z6782 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3616,(R Z7525 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5287,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6099,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2946,(R (R Z6878 u68 68) u119 119),Z2946,Z2946⟩,⟨Z3864,(R Z7682 u119 119),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z4949,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1479,Z5524,Z1479,Z1479⟩,⟨Z2337,(R Z6432 u83 83),Z2337,Z2337⟩,⟨Z3157,(R Z7161 u71 71),Z3157,Z3157⟩⟩,⟨⟨Z736,Z5060,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5683,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z6676 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,(R Z7385 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z1122,Z5196,Z1122,Z1122⟩,⟨Z1950,Z5850,Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6807 u68 68) u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3677,(R Z7570 u83 83),Z3677,Z3677⟩⟩,⟨⟨Z1330,Z5332,Z1330,Z1330⟩,⟨Z2178,Z6186,Z2178,Z2178⟩,⟨Z2990,(R Z6946 u83 83),Z2990,Z2990⟩,⟨Z3880,(R Z7708 u119 119),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3886,(R Z7714 u119 119),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1338,Z5340,Z1338,Z1338⟩,⟨(R Z2186 u98 98),(R Z6196 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2996,(R Z6960 u83 83),Z2996,Z2996⟩⟩,⟨⟨Z519,Z4958,Z519,Z519⟩,⟨Z1485,Z5529,Z1485,Z1485⟩,⟨Z2342,(R Z6446 u83 83),Z2342,Z2342⟩,⟨Z3176,(R Z7192 u98 98),Z3176,Z3176⟩⟩,⟨⟨Z741,Z5065,Z741,Z741⟩,⟨(R u32 Z1627 32),Z5694,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R Z6696 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3441,(R Z7407 u119 119),Z3441,Z3441⟩⟩,⟨⟨Z1129,Z5201,Z1129,Z1129⟩,⟨Z1960,Z5867,Z1960,Z1960⟩,⟨Z2764,(R (R Z6813 u68 68) u83 83),Z2764,Z2764⟩,⟨Z3688,(R Z7575 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4863,(R Z7746 u98 98),(R u2 Z260 2)⟩,⟨Z1368,Z5363,Z1368,Z1368⟩,⟨Z2242,(R Z6268 u75 75),Z2242,Z2242⟩,⟨Z3037,(R Z6993 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z617 u68 68),Z4994,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1512,Z5550,Z1512,Z1512⟩,⟨(R u48 Z2364 48),Z6492,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,(R Z7238 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5731,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2553 113),(R Z6723 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3515,(R (R Z7449 u98 98) u119 119),Z3515,Z3515⟩⟩,⟨⟨Z1167,Z5242,Z1167,Z1167⟩,⟨(R u48 Z2038 48),(R Z6012 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2786,(R (R Z6835 u68 68) u119 119),Z2786,Z2786⟩,⟨Z3758,(R Z7613 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z310,Z4921,(R Z7766 u98 98),Z310⟩,⟨(R (R Z1410 u75 75) u83 83),Z5394,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u112 Z2281 112),Z6308,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,(R (R Z7043 u71 71) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z668 u69 69),Z5015,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1534 32),Z5579,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R Z6550 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7317 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z992,Z5137,Z992,Z992⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5771,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨Z2647,(R Z6750 u68 68),Z2647,Z2647⟩,⟨Z3557,(R Z7493 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1235 96),Z5266,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z2892,(R (R Z6865 u68 68) u119 119),Z2892,Z2892⟩,⟨Z3830,(R Z7650 u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z459,Z4937,Z7836,Z459⟩,⟨(R u96 Z1450 96),Z5477,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,Z6392,Z2318,Z2318⟩,⟨Z3141,(R (R Z7131 u71 71) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨(R u32 Z1577 32),Z5658,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2458 48),Z6632,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,(R (R (R Z7358 u75 75) u98 98) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z1077,Z5164,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u97 97),Z5816,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),(R Z6791 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,(R Z7530 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5304,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2144,(R Z6128 u71 71),Z2144,Z2144⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6891 u71 71) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3869,(R Z7689 u98 98),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4763,(R Z7719 u119 119),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1347,Z5346,Z1347,Z1347⟩,⟨Z2193,Z6214,Z2193,Z2193⟩,⟨(R u51 Z3004 51),(R (R Z6967 u83 83) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4969,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1497,Z5536,Z1497,Z1497⟩,⟨Z2346,(R Z6455 u98 98),Z2346,Z2346⟩,⟨Z3182,(R Z7205 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z766,Z5069,Z766,Z766⟩,⟨(R u32 Z1633 32),Z5702,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),Z6708,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R (R Z7419 u83 83) u119 119),Z3447,Z3447⟩⟩,⟨⟨Z1138,Z5211,Z1138,Z1138⟩,⟨(R Z1972 u98 98),Z5887,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2771,(R (R Z6817 u68 68) u83 83),Z2771,Z2771⟩,⟨Z3703,(R Z7582 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4895,(R Z7752 u98 98),(R u2 Z265 2)⟩,⟨Z1374,Z5368,Z1374,Z1374⟩,⟨(R u48 Z2254 48),(R Z6276 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3047 u115 115),(R (R Z6997 u98 98) u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z628,Z4998,Z628,Z628⟩,⟨Z1516,Z5563,Z1516,Z1516⟩,⟨(R u112 Z2378 112),Z6508,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3258 u119 119),(R (R Z7253 u98 98) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z920,Z5092,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z6728 u68 68),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3522,Z7468,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z5252,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨(R u48 Z2047 48),(R Z6020 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,(R (R Z6840 u68 68) u98 98),Z2796,Z2796⟩,⟨Z3762,(R (R Z7619 u83 83) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4925,Z7801,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z5405,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,Z6340,Z2295,Z2295⟩,⟨Z3108,(R (R (R Z7097 u71 71) u83 83) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z676,Z5019,Z676,Z676⟩,⟨(R u96 Z1548 96),Z5585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R Z6560 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3324,(R (R Z7326 u75 75) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z1030,Z5141,Z1030,Z1030⟩,⟨Z1844,Z5788,Z1844,Z1844⟩,⟨Z2671,(R Z6763 u68 68),Z2671,Z2671⟩,⟨Z3564,(R Z7498 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1242 96),Z5270,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6084,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2928 113),(R Z6871 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3848,Z7667,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u2 Z473 2),Z4941,Z7842,(R u2 Z473 2)⟩,⟨(R u96 Z1457 96),Z5491,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,(R Z6408 u83 83),Z2329,Z2329⟩,⟨Z3150,(R Z7145 u71 71),Z3150,Z3150⟩⟩,⟨⟨Z714,Z5049,Z714,Z714⟩,⟨(R u32 Z1581 32),Z5667,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2463 48),Z6650,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3395,(R Z7370 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5183,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨(R Z2731 u119 119),(R (R Z6796 u68 68) u98 98),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3665,Z7560,Z3665,Z3665⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5309,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2158,(R (R Z6154 u71 71) u119 119),Z2158,Z2158⟩,⟨Z2978,Z6914,Z2978,Z2978⟩,⟨Z3873,(R (R Z7693 u98 98) u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4814,Z7726,(R u2 Z152 2)⟩,⟨Z1353,Z5353,Z1353,Z1353⟩,⟨(R Z2210 u35 35),Z6228,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3009,Z6971,Z3009,Z3009⟩⟩,⟨⟨Z588,Z4976,Z588,Z588⟩,⟨Z1503,Z5542,Z1503,Z1503⟩,⟨(R u48 Z2350 48),Z6472,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3206,(R (R Z7217 u83 83) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z774 u71 71),Z5073,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1640 32),Z5710,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2487 112),(R Z6714 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3455,(R Z7434 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z1145,Z5224,Z1145,Z1145⟩,⟨Z1993,(R Z5954 u68 68),Z1993,Z1993⟩,⟨Z2776,(R Z6824 u68 68),Z2776,Z2776⟩,⟨Z3710,(R (R Z7591 u83 83) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z293,Z4903,(R Z7756 u98 98),Z293⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨(R u48 Z2261 48),(R Z6284 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3054,Z7010,Z3054,Z3054⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5002,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5568,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),(R Z6520 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,Z7277,Z3264,Z3264⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5105,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5750,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6733 u68 68) u71 71),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3528,Z7477,Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1210 32),Z5258,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6036,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,(R (R Z6846 u68 68) u98 98),Z2807,Z2807⟩,⟨Z3810,(R (R Z7628 u83 83) u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z360,Z4929,(R Z7819 u119 119),Z360⟩,⟨(R u32 Z1426 32),Z5454,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2308,(R Z6362 u98 98),Z2308,Z2308⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7103 u71 71) u83 83) u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z5029,Z680,Z680⟩,⟨(R u96 Z1559 96),Z5601,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),Z6604,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R (R Z7339 u75 75) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z1041 u68 68),Z5145,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R Z2675 u115 115),(R (R (R Z6769 u68 68) u75 75) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3613,Z7509,Z3613,Z3613⟩⟩,⟨⟨Z1254,Z5275,Z1254,Z1254⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R u113 Z2936 113),(R Z6875 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3860,(R Z7674 u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z501,Z4946,Z7852,Z501⟩,⟨Z1474,Z5516,Z1474,Z1474⟩,⟨Z2334,(R Z6422 u83 83),Z2334,Z2334⟩,⟨Z3154,(R (R Z7154 u71 71) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z723,Z5057,Z723,Z723⟩,⟨(R u96 Z1601 96),Z5678,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2468 48),Z6668,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3424,(R Z7380 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z1116,Z5193,Z1116,Z1116⟩,⟨Z1934,Z5837,Z1934,Z1934⟩,⟨Z2750,(R Z6804 u68 68),Z2750,Z2750⟩,⟨Z3671,Z7566,Z3671,Z3671⟩⟩,⟨⟨Z1327,Z5327,Z1327,Z1327⟩,⟨Z2168,(R Z6168 u71 71),Z2168,Z2168⟩,⟨Z2985,Z6935,Z2985,Z2985⟩,⟨Z3877,Z7705,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4840,Z7732,Z159⟩,⟨Z1359,Z5358,Z1359,Z1359⟩,⟨(R u99 Z2223 99),(R Z6246 u75 75),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3029,(R Z6982 u98 98),Z3029,Z3029⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4983,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1508,Z5546,Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R Z6480 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,(R Z7224 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5077,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6718 u68 68) u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3503,Z7443,Z3503,Z3503⟩⟩,⟨⟨Z1160,Z5231,Z1160,Z1160⟩,⟨(R u99 Z2004 99),(R (R Z5978 u68 68) u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2780,(R Z6828 u68 68),Z2780,Z2780⟩,⟨Z3725,(R (R Z7595 u83 83) u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4910,(R Z7761 u98 98),(R (R Z298 u66 66) u69 69)⟩,⟨Z1390,Z5386,Z1390,Z1390⟩,⟨(R u112 Z2274 112),(R Z6292 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3078,Z7024,Z3078,Z3078⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u32 Z1530 32),Z5574,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),Z6532,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7303 u75 75) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z5127,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u2 Z1730 2),Z5764,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u51 Z2633 51),(R (R (R Z6738 u68 68) u71 71) u98 98),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3534,(R Z7485 u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u32 Z1219 32),Z5262,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6059,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R Z6860 u68 68),Z2865,Z2865⟩,⟨Z3826,(R Z7644 u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z379,Z4933,(R Z7827 u119 119),Z379⟩,⟨(R u96 Z1440 96),Z5464,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7118 u71 71) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z5033,Z694,Z694⟩,⟨(R u32 Z1573 32),Z5612,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),Z6620,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,(R (R Z7349 u75 75) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5152,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5812,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2679 u115 115),(R (R Z6783 u68 68) u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3617,(R Z7526 u98 98),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5291,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6108 u71 71) u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2958,(R (R Z6879 u68 68) u119 119),Z2958,Z2958⟩,⟨Z3865,(R Z7683 u119 119),Z3865,Z3865⟩⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4950,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1480,Z5525,Z1480,Z1480⟩,⟨Z2338,(R (R Z6434 u83 83) u119 119),Z2338,Z2338⟩,⟨Z3158,(R (R Z7167 u71 71) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z737,Z5061,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5684,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z6680,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,(R (R Z7392 u75 75) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1124,Z5197,Z1124,Z1124⟩,⟨Z1953,Z5855,Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6808 u68 68) u83 83) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3679,(R Z7571 u83 83),Z3679,Z3679⟩⟩,⟨⟨Z1332,Z5334,Z1332,Z1332⟩,⟨Z2181,Z6188,Z2181,Z2181⟩,⟨Z2991,(R Z6949 u98 98),Z2991,Z2991⟩,⟨Z3881,Z7709,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4751,Z7715,(R u2 (R u1 Z39 1) 2)⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨(R Z2187 u98 98),Z6202,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2997,(R (R Z6961 u83 83) u98 98),Z2997,Z2997⟩⟩,⟨⟨Z522,Z4966,Z522,Z522⟩,⟨Z1486,Z5530,Z1486,Z1486⟩,⟨Z2343,(R Z6448 u83 83),Z2343,Z2343⟩,⟨Z3179,(R Z7202 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z742,Z5066,Z742,Z742⟩,⟨(R u32 Z1628 32),Z5697,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R Z6698 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3443,(R (R Z7413 u83 83) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z1131,Z5202,Z1131,Z1131⟩,⟨Z1966,Z5870,Z1966,Z1966⟩,⟨Z2768,(R (R (R Z6814 u68 68) u83 83) u119 119),Z2768,Z2768⟩,⟨Z3697,(R Z7576 u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z261,Z4875,(R Z7747 u98 98),Z261⟩,⟨Z1369,Z5365,Z1369,Z1369⟩,⟨(R u48 Z2243 48),(R Z6270 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3041,(R Z6994 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4995,Z618,Z618⟩,⟨Z1513,Z5558,Z1513,Z1513⟩,⟨(R u112 Z2375 112),(R Z6494 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3235,Z7246,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5085,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5733,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2555 113),(R Z6724 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,(R Z7451 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z1172,Z5247,Z1172,Z1172⟩,⟨(R u48 Z2039 48),(R (R Z6014 u68 68) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z2792 51),(R Z6836 u68 68),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3759,(R (R Z7614 u83 83) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z320,Z4922,(R Z7768 u98 98),Z320⟩,⟨(R (R Z1411 u75 75) u83 83),Z5397,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u112 Z2285 112),(R Z6310 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,(R (R Z7082 u71 71) u83 83),Z3103,Z3103⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5016,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5580,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z6552 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,(R (R Z7320 u75 75) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z1014,Z5138,Z1014,Z1014⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5776,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨Z2648,(R (R Z6751 u68 68) u83 83),Z2648,Z2648⟩,⟨Z3559,(R Z7495 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1236 96),Z5267,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6075,Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R Z6868 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3831,(R Z7651 u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u2 Z470 2),Z4938,(R Z7838 u119 119),(R u2 Z470 2)⟩,⟨(R u96 Z1451 96),Z5478,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,Z6396,Z2326,Z2326⟩,⟨Z3145,(R (R (R Z7133 u71 71) u98 98) u119 119),Z3145,Z3145⟩⟩,⟨⟨Z704,Z5042,Z704,Z704⟩,⟨(R u32 Z1578 32),Z5662,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2459 48),(R Z6640 u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3392,(R (R Z7359 u75 75) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5167,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5819,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R Z6792 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3658,(R Z7542 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R Z1302 u81 81),Z5305,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2145,(R (R Z6130 u71 71) u98 98),Z2145,Z2145⟩,⟨(R (R Z2970 u50 50) u57 57),Z6903,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3870,(R Z7690 u98 98),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4773,Z7722,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1348,Z5347,Z1348,Z1348⟩,⟨Z2202,Z6216,Z2202,Z2202⟩,⟨Z3005,(R Z6968 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4971,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1499,Z5537,Z1499,Z1499⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,⟨Z3184,Z7213,Z3184,Z3184⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5070,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1635 32),Z5704,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2483 112),Z6710,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3451,(R Z7421 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z1140,Z5212,Z1140,Z1140⟩,⟨Z1974,(R Z5938 u119 119),Z1974,Z1974⟩,⟨Z2773,(R Z6818 u68 68),Z2773,Z2773⟩,⟨Z3704,(R (R Z7584 u83 83) u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4896,(R Z7753 u98 98),(R u2 Z266 2)⟩,⟨Z1375,Z5373,Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R (R Z6278 u75 75) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3049 u115 115),(R Z6998 u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z634,Z4999,Z634,Z634⟩,⟨Z1517,Z5564,Z1517,Z1517⟩,⟨(R u112 Z2385 112),Z6512,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3260,(R Z7254 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z922,Z5097,Z922,Z922⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6729 u68 68),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3524,(R Z7470 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1198 u71 71) u119 119),Z5253,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u48 Z2048 48),(R Z6022 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,(R (R Z6842 u68 68) u98 98),Z2797,Z2797⟩,⟨Z3763,(R Z7621 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z353,Z4926,(R Z7804 u119 119),Z353⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,Z6344,Z2302,Z2302⟩,⟨Z3109,(R (R Z7100 u71 71) u83 83),Z3109,Z3109⟩⟩,⟨⟨Z677,Z5020,Z677,Z677⟩,⟨(R u96 Z1549 96),Z5586,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),(R Z6564 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R (R (R Z7328 u75 75) u83 83) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5142,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u99 Z1850 99),Z5792,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2672,(R (R Z6765 u68 68) u75 75),Z2672,Z2672⟩,⟨Z3566,(R Z7500 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1244 96),Z5271,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z6088 u119 119),Z2110,Z2110⟩,⟨(R u113 Z2930 113),(R Z6872 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3854,Z7668,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z475,Z4942,Z7846,Z475⟩,⟨(R u96 Z1458 96),Z5501,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,(R (R Z6410 u83 83) u98 98),Z2330,Z2330⟩,⟨Z3151,(R Z7147 u71 71),Z3151,Z3151⟩⟩,⟨⟨Z715,Z5053,Z715,Z715⟩,⟨(R u32 Z1582 32),Z5668,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2465 48),Z6656,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,(R (R Z7373 u75 75) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z1095,Z5184,Z1095,Z1095⟩,⟨Z1925,Z5833,Z1925,Z1925⟩,⟨Z2734,(R Z6801 u68 68),Z2734,Z2734⟩,⟨Z3666,(R Z7561 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2159,(R (R Z6156 u71 71) u119 119),Z2159,Z2159⟩,⟨Z2982,Z6915,Z2982,Z2982⟩,⟨Z3874,(R Z7694 u98 98),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4821,(R Z7727 u119 119),(R u2 Z153 2)⟩,⟨Z1354,Z5355,Z1354,Z1354⟩,⟨(R Z2215 u35 35),Z6230,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3018,(R Z6972 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z590,Z4978,Z590,Z590⟩,⟨Z1504,Z5543,Z1504,Z1504⟩,⟨(R u48 Z2351 48),Z6474,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,(R Z7219 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5074,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1642 32),Z5711,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2507 113),(R (R Z6715 u68 68) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,Z7438,Z3456,Z3456⟩⟩,⟨⟨Z1147,Z5225,Z1147,Z1147⟩,⟨Z1997,(R (R Z5960 u68 68) u71 71),Z1997,Z1997⟩,⟨Z2777,(R (R Z6825 u68 68) u119 119),Z2777,Z2777⟩,⟨Z3715,(R (R Z7592 u83 83) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4904,(R Z7757 u98 98),(R (R Z294 u66 66) u69 69)⟩,⟨Z1379,Z5377,Z1379,Z1379⟩,⟨Z2266,(R Z6286 u75 75),Z2266,Z2266⟩,⟨Z3073,Z7016,Z3073,Z3073⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5003,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5569,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),Z6524,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7292,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5110,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5757,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6734 u68 68) u71 71),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3530,Z7478,Z3530,Z3530⟩⟩,⟨⟨(R u32 Z1215 32),Z5259,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6046,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2841,(R (R Z6847 u68 68) u98 98),Z2841,Z2841⟩,⟨Z3813,(R Z7631 u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z366,Z4930,Z7822,Z366⟩,⟨(R u32 Z1430 32),Z5459,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2310,(R Z6364 u98 98),Z2310,Z2310⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7104 u71 71) u83 83),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z681,Z5030,Z681,Z681⟩,⟨(R u96 Z1560 96),Z5603,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),Z6606,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R Z7341 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1042,Z5146,Z1042,Z1042⟩,⟨Z1873,Z5807,Z1873,Z1873⟩,⟨(R Z2676 u115 115),(R (R (R Z6775 u68 68) u75 75) u119 119),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3614,(R Z7512 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z1255,Z5280,Z1255,Z1255⟩,⟨(R Z2130 u97 97),Z6096,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2937 113),(R Z6876 u68 68),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3861,Z7676,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z504,Z4947,Z504,Z504⟩,⟨Z1476,Z5521,Z1476,Z1476⟩,⟨Z2335,(R Z6424 u83 83),Z2335,Z2335⟩,⟨Z3155,(R Z7155 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5679,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),Z6670,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3425,(R Z7383 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z1119,Z5194,Z1119,Z1119⟩,⟨Z1946,Z5847,Z1946,Z1946⟩,⟨Z2754,(R Z6805 u68 68),Z2754,Z2754⟩,⟨Z3672,(R Z7567 u83 83),Z3672,Z3672⟩⟩,⟨⟨Z1328,Z5328,Z1328,Z1328⟩,⟨Z2169,Z6178,Z2169,Z2169⟩,⟨Z2988,(R Z6936 u98 98),Z2988,Z2988⟩,⟨Z3878,Z7706,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4843,(R Z7741 u98 98),Z161⟩,⟨Z1360,Z5359,Z1360,Z1360⟩,⟨(R u99 Z2226 99),(R Z6250 u75 75),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3031,(R Z6988 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4985,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1509,Z5547,Z1509,Z1509⟩,⟨(R u48 Z2361 48),Z6484,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,(R Z7225 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5078,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5724,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2549 113),(R Z6719 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3510,(R Z7445 u98 98),Z3510,Z3510⟩⟩,⟨⟨Z1161,Z5234,Z1161,Z1161⟩,⟨(R u99 Z2014 99),(R (R Z5980 u68 68) u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2781,(R (R Z6829 u68 68) u98 98),Z2781,Z2781⟩,⟨Z3733,(R (R Z7596 u83 83) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4911,(R (R Z7763 u98 98) u119 119),(R Z299 u66 66)⟩,⟨(R (R Z1407 u75 75) u83 83),Z5389,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u112 Z2275 112),(R Z6298 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3080,Z7026,Z3080,Z3080⟩⟩,⟨⟨Z660,Z5012,Z660,Z660⟩,⟨(R u32 Z1531 32),Z5576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z6542 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7310 u75 75) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z954 51),Z5128,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5765,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u51 Z2636 51),(R (R Z6741 u68 68) u71 71),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3536,Z7488,Z3536,Z3536⟩⟩,⟨⟨(R u32 Z1221 32),Z5263,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6062 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,(R Z6861 u68 68),Z2866,Z2866⟩,⟨Z3827,(R Z7646 u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4934,(R Z7828 u119 119),(R Z403 u71 71)⟩,⟨(R u96 Z1444 96),Z5466,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z6383,Z2314,Z2314⟩,⟨Z3132,(R (R Z7124 u71 71) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z695,Z5034,Z695,Z695⟩,⟨(R u32 Z1574 32),Z5621,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),Z6622,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3382,(R (R Z7354 u75 75) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5154,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨Z2680,(R Z6786 u68 68),Z2680,Z2680⟩,⟨Z3618,(R (R Z7527 u98 98) u119 119),Z3618,Z3618⟩⟩,⟨⟨Z1281,Z5293,Z1281,Z1281⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6118 u71 71) u83 83),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2959,(R (R Z6880 u68 68) u119 119),Z2959,Z2959⟩,⟨Z3866,(R Z7684 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4951,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1482,Z5526,Z1482,Z1482⟩,⟨Z2339,(R (R Z6436 u83 83) u119 119),Z2339,Z2339⟩,⟨Z3163,(R (R Z7168 u71 71) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5686,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z6684,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,(R (R Z7393 u75 75) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z1126,Z5198,Z1126,Z1126⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨(R Z2758 u53 53),(R (R Z6810 u68 68) u83 83),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3680,(R Z7572 u83 83),Z3680,Z3680⟩⟩,⟨⟨Z1333,Z5336,Z1333,Z1333⟩,⟨(R Z2183 u98 98),Z6190,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2993,Z6953,Z2993,Z2993⟩,⟨Z3882,Z7710,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28828 ok28828)
