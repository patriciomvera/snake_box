import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21720 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1098966828892192776) (lf 1138821) (lf 1138821)) (node (lf 11879686289) (lf 78072707727374) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 1044942872669356082) (lf 5973401625) (lf 5973401625)) (lf 3416479)) (node (node (lf 7527046286980976582794) (lf 88521021210650) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124061) (lf 81372048343060) (lf 4094124061) (lf 4094124061)) (lf 1827037) (lf 9297870667660967264284)) (node (node (lf 13745439023113) (lf 141302814425192) (lf 13745439023113) (lf 13745439023113)) (node (lf 13826064583) (lf 8187887638) (lf 13826064583) (lf 13826064583)) (lf 69827109511223) (lf 9298140884738121613342)) (node (node (lf 1319057) (lf 945830694041829384) (lf 1319057) (lf 1319057)) (node (lf 14027448521) (lf 90167335862308) (lf 14027448521) (lf 14027448521)) (lf 3375377) (lf 9298140897932261146678))) (node (node (node (lf 319497) (lf 141296640311308) (lf 319497) (lf 319497)) (node (lf 134702591025301) (lf 1044913185855160334) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 127551536955466) (lf 50033349713947) (lf 50033349713947)) (lf 9371702673355143708688)) (node (node (lf 9346855575561) (lf 1157559255659610148) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341879) (lf 90163309215766) (lf 8523341879) (lf 8523341879)) (lf 66527500509225) (lf 7527109337371195686940)) (node (node (lf 87421711769747) (lf 639585922064695304) (lf 87421711769747) (lf 87421711769747)) (node (lf 128107132035271) (lf 84665214222362) (lf 128107132035271) (lf 128107132035271)) (lf 66528440393833) (lf 9371909852132142661672)) (node (node (lf 3691372583) (lf 666609713483513868) (lf 3691372583) (lf 3691372583)) (node (lf 117661972979858) (lf 7382319142) (lf 117661972979858) (lf 117661972979858)) (lf 3359007) (lf 9372026955618059157562))) (node (node (node (lf 92919001391241) (lf 1157515274120101908) (lf 92919001391241) (lf 92919001391241)) (node (lf 16510288055) (lf 81366679207956) (lf 16510288055) (lf 16510288055)) (lf 8389369933) (lf 9372062961325334003728)) (node (node (lf 46732801155093) (lf 141300398063658) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 135247849373718) (lf 1564857) (lf 1564857)) (lf 1679533) (lf 9150566931048665137180)) (node (node (lf 85837127537679366701088780) (lf 74774172844040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535388921925) (lf 1107970178647670810) (lf 44535388921925) (lf 44535388921925)) (lf 68177976049722) (lf 8043618181331607306286)) (node (node (lf 3087368235) (lf 7748326142271943819276) (lf 3087368235) (lf 3087368235)) (node (lf 121510330785989) (lf 107759522054182) (lf 121510330785989) (lf 121510330785989)) (lf 3547567) (lf 9372062995410194464846))) (node (node (node (lf 42334217707533) (lf 17247289366) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 738671705299648532) (lf 16711622825) (lf 16711622825)) (lf 8523604047) (lf 9372062965723380514840)) (node (node (lf 117110136283269) (lf 141300398112836) (lf 117110136283269) (lf 117110136283269)) (node (lf 5100863557) (lf 7382384662) (lf 5100863557) (lf 5100863557)) (lf 68727597867093) (lf 7379535385880762466334)) (node (node (lf 34636696838159) (lf 74770146443272) (lf 34636696838159) (lf 34636696838159)) (node (lf 61028197523471) (lf 84670583521306) (lf 61028197523471) (lf 61028197523471)) (lf 140754602934462) (lf 9372080992216517935150)) (node (node (lf 61026049810447) (lf 945832893065084940) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003847) (lf 115456908869670) (lf 65426781003847) (lf 65426781003847)) (lf 3539297) (lf 88520082333708)))) (node (node (node (node (lf 9463472261) (lf 141296371974152) (lf 9463472261) (lf 9463472261)) (node (lf 3624304691) (lf 693632410759413774) (lf 3624304691) (lf 3624304691)) (node (lf 8120901705) (lf 115454224449586) (lf 8120901705) (lf 8120901705)) (lf 3539325)) (node (node (lf 2080514063) (lf 945844442769276954) (lf 2080514063) (lf 2080514063)) (node (lf 8389107765) (lf 84665750994966) (lf 8389107765) (lf 8389107765)) (lf 1810649) (lf 9371702679952213475356)) (node (node (lf 84628054252200188107194376) (lf 141303619731572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 44535120453701) (lf 127550731649046) (lf 44535120453701) (lf 44535120453701)) (lf 65978684325942) (lf 9372080983420424912926)) (node (node (lf 2953117733) (lf 891787497976676360) (lf 2953117733) (lf 2953117733)) (node (lf 16174948553) (lf 7748524313849688014884) (lf 16174948553) (lf 16174948553)) (lf 3490065) (lf 9372080996614564446262))) (node (node (node (lf 581647) (lf 1157506477624295438) (lf 581647) (lf 581647)) (node (lf 1098981675520925844) (lf 78073513164814) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122060556427474) (lf 135248118464622) (lf 122060556427474) (lf 122060556427474)) (lf 6862999522521609830416)) (node (node (lf 82209907429036952849055752) (lf 17247387686) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325111) (lf 90167335747606) (lf 12819325111) (lf 12819325111)) (lf 136905372803241) (lf 9150422815860589019164)) (node (node (lf 120407060603019) (lf 666607514460258312) (lf 120407060603019) (lf 120407060603019)) (node (lf 128106595147913) (lf 84667361706010) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955257345633878072) (lf 9372080988917983051816)) (node (node (lf 57727112241189) (lf 738667307118805004) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369477) (lf 107756703334438) (lf 48933972369477) (lf 48933972369477)) (lf 3522857) (lf 9371909869724328706120))) (node (node (node (lf 756688309946753156) (lf 1157533965818052628) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655833) (lf 945837291111366676) (lf 3825655833) (lf 3825655833)) (lf 14832853197) (lf 8043483061248158040088)) (node (node (lf 86321931657363) (lf 17247879210) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548465) (lf 108856349114390) (lf 1548465) (lf 1548465)) (lf 16980222125) (lf 9372062967922403770396)) (node (node (lf 86322065875085) (lf 693629112224530440) (lf 86322065875085) (lf 86322065875085)) (node (lf 12249052440094493409292) (lf 84667361804314) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 14020102025499227619388) (lf 8855337970971087274030)) (node (node (lf 24741897609229) (lf 76968632827916) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 945864778902454310) (lf 117112149942421) (lf 117112149942421)) (lf 3539273) (lf 9372062998708729348180))) (node (node (node (lf 112709673787531) (lf 141300532297750) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439015923739) (lf 81367216209940) (lf 32439015923739) (lf 32439015923739)) (lf 14967070927) (lf 6420178592157042720796)) (node (node (lf 7822230218758660702340) (lf 1157552660871446598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 112713432342661) (lf 891820483057057814) (lf 112713432342661) (lf 112713432342661)) (lf 65978550091828) (lf 8043618172535514284062)) (node (node (lf 86441664369572614550765582) (lf 945830694041731080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 122059751022790) (lf 90163309232164) (lf 122059751022790) (lf 122059751022790)) (lf 1056889) (lf 9371909858729212428340)) (node (node (lf 104465417232526) (lf 76974001831948) (lf 104465417232526) (lf 104465417232526)) (node (lf 119311441748167) (lf 135248118464550) (lf 119311441748167) (lf 119311441748167)) (lf 3482023) (lf 141303619682337)))) (node (node (node (node (lf 10000375941) (lf 738678858970333196) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 693632416128122894) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 1044950569250865202) (lf 14564384969) (lf 14564384969)) (lf 6862873421732043227152)) (node (node (lf 113809185431691) (lf 141297579835418) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058221) (lf 945840589646282774) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 9371720694350722990108)) (node (node (lf 7969822190145161560200) (lf 630578717172793352) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259986953) (lf 8188182550) (lf 57729259986953) (lf 57729259986953)) (lf 136905775308983) (lf 8855220874082240544808)) (node (node (lf 95119098552453) (lf 1107960283312078856) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033618231379) (lf 90168141365284) (lf 50033618231379) (lf 50033618231379)) (lf 3473689) (lf 8043708259921224646714))) (node (node (node (lf 1122313) (lf 1157540562485264398) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 945833992576712718) (lf 1499191) (lf 1499191)) (lf 120960977617050) (lf 8043618164838932889616)) (node (node (lf 7674638256168252833928) (lf 115459526115366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516153) (lf 3355754518) (lf 516153) (lf 516153)) (lf 136355549880488) (lf 9371846795140289593372)) (node (node (lf 8043618172539944263818) (lf 693629111150755848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7969930299079227113608) (lf 1098962979258679322) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9445854497302812229816) (lf 9371909854331165917228)) (node (node (lf 128104447385737) (lf 891789696731103244) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 127550328553510) (lf 64327135158293) (lf 64327135158293)) (lf 3391797) (lf 9372081006510169096264))) (node (node (node (lf 900812294652559497) (lf 141297177182228) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825541145) (lf 6051225691885624573972) (lf 3825541145) (lf 3825541145)) (lf 16980353237) (lf 6641584554839210524696)) (node (node (lf 117108525670547) (lf 17247584306) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515681) (lf 7382319126) (lf 1515681) (lf 1515681)) (lf 62129856700463) (lf 6862963501421172195358)) (node (node (lf 8117414157133615939724) (lf 8559982879317617229832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14832738445) (lf 84670583029786) (lf 14832738445) (lf 14832738445)) (lf 16980549853) (lf 8855364992568851546158)) (node (node (lf 11879686309) (lf 945832893064986636) (lf 11879686309) (lf 11879686309)) (node (lf 134704470204565) (lf 108859839004710) (lf 134704470204565) (lf 134704470204565)) (lf 3391829) (lf 9372081014206750490710))) (node (node (node (lf 95118293082253) (lf 141303619682326) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466222637210) (lf 945837291111497748) (lf 104466222637210) (lf 104466222637210)) (lf 17114587343) (lf 7379409283991684235292)) (node (node (lf 30238650343447) (lf 141303619682378) (lf 30238650343447) (lf 30238650343447)) (node (lf 112163609419908) (lf 1107993268392067094) (lf 112163609419908) (lf 112163609419908)) (lf 139104664330421) (lf 9371783745845017919518)) (node (node (lf 1318945) (lf 1107960283042988040) (lf 1318945) (lf 1318945)) (node (lf 7583965263) (lf 945846087204519972) (lf 7583965263) (lf 7583965263)) (lf 2105593) (lf 8043618185729653817398)) (node (node (lf 3288703017) (lf 693632409685639182) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164807) (lf 108856617779242) (lf 135804116164807) (lf 135804116164807)) (lf 3408249) (lf 1157502079175065608)))) (node (node (node (node (lf 13221666949) (lf 141296639819788) (lf 13221666949) (lf 13221666949)) (node (lf 64325524299813) (lf 882783596853903374) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711884953) (lf 127551536955442) (lf 16711884953) (lf 16711884953)) (lf 8043483056850111528976)) (node (node (lf 783713206245908618) (lf 141298250334244) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341791) (lf 1107970178647539734) (lf 4228341791) (lf 4228341791)) (lf 1908841) (lf 6863008536317934354460)) (node (node (lf 50031738724379) (lf 639585915353808904) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912455614661) (lf 738675003834531866) (lf 114912455614661) (lf 114912455614661)) (lf 136356019486902) (lf 8043618178033072422952)) (node (node (lf 98967590576260) (lf 639588116256112652) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211795902611) (lf 108856349114406) (lf 118211795902611) (lf 118211795902611)) (lf 3391773) (lf 8855419042361449857082))) (node (node (node (lf 40134926016521) (lf 1157560353694859278) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 945833995261329422) (lf 65424633159703) (lf 65424633159703)) (lf 8389369947) (lf 8043681215233716191248)) (node (node (lf 115459056894099) (lf 141303753916454) (lf 115459056894099) (lf 115459056894099)) (node (lf 466993) (lf 115454224154646) (lf 466993) (lf 466993)) (lf 1974477) (lf 8043735265026314502172)) (node (node (lf 51129237069845) (lf 74770146312200) (lf 51129237069845) (lf 51129237069845)) (node (lf 5235114059) (lf 945840589646413850) (lf 5235114059) (lf 5235114059)) (lf 69827377979451) (lf 9372080991117006307372)) (node (node (lf 1044936279962452104) (lf 6051225687487578062860) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762089264516544363790356) (lf 8187691046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3440961) (lf 9372026965513663807564))) (node (node (node (lf 84671925944459) (lf 141297579147286) (lf 84671925944459) (lf 84671925944459)) (node (lf 16711622839) (lf 7305604288900155785236) (lf 16711622839) (lf 16711622839)) (lf 6376087631) (lf 9371783742546483036184)) (node (node (lf 117108525703317) (lf 141303619682354) (lf 117108525703317) (lf 117108525703317)) (node (lf 2105505) (lf 107756703334422) (lf 2105505) (lf 2105505)) (lf 111225898279995991730552880) (lf 6862999530218191224862)) (node (node (lf 52228882915351) (lf 738665108229881864) (lf 52228882915351) (lf 52228882915351)) (node (lf 52232104534087) (lf 891797396802551834) (lf 52232104534087) (lf 52232104534087)) (lf 115457138711704186634616894) (lf 9371927869829187059758)) (node (node (lf 61026184060971) (lf 76969169731596) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002018649834291348) (lf 1044950569250865190) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3440993) (lf 9372063014101892137072))) (node (node (node (lf 112711552966797) (lf 738678859909857306) (lf 112711552966797) (lf 112711552966797)) (node (lf 12617998490) (lf 81368826855444) (lf 12617998490) (lf 12617998490)) (lf 761945) (lf 7895918118056491204636)) (node (node (lf 5838725143) (lf 1157559258746617938) (lf 5838725143) (lf 5838725143)) (node (lf 5302198343) (lf 108859839004694) (lf 5302198343) (lf 5302198343)) (lf 138554908508340) (lf 8043735266125826129950)) (node (node (lf 270353) (lf 891787497708011528) (lf 270353) (lf 270353)) (node (lf 7583965257) (lf 90168141070372) (lf 7583965257) (lf 7583965257)) (lf 3482023) (lf 9371846809433940754486)) (node (node (lf 7583703081) (lf 78068681195534) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568621101266) (lf 8187887658) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3506553) (lf 1157533965012746248))))) (node (node (node (node (node (lf 1204357) (lf 1157559253780561928) (lf 1204357) (lf 1204357)) (node (lf 11879653521) (lf 78073513033742) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 107759522054194) (lf 5973385289) (lf 5973385289)) (lf 3441021)) (node (node (lf 7527046286980775231620) (lf 141297579343898) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8389107771) (lf 738675003700232214) (lf 8389107771) (lf 8389107771)) (lf 1827033) (lf 9371657643955939688476)) (node (node (lf 84626873552489231146975240) (lf 141303619682414) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14362935495) (lf 115456103563286) (lf 14362935495) (lf 14362935495)) (lf 66528440148023) (lf 9371927861033094037534)) (node (node (lf 1351717) (lf 7305793433487435923464) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 90168141168676) (lf 16174948559) (lf 16174948559)) (lf 3408145) (lf 9371927874227233570870))) (node (node (node (lf 581641) (lf 1157559254048997388) (lf 581641) (lf 581641)) (node (lf 134702322458773) (lf 78072707858446) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694811) (lf 134148606820426) (lf 67626072694811) (lf 67626072694811)) (lf 6862963493724590800912)) (node (node (lf 44531361882121) (lf 141298251022372) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228243487) (lf 891802890870751254) (lf 4228243487) (lf 4228243487)) (lf 65978214719528) (lf 7822257242551085383708)) (node (node (lf 102814874558611) (lf 666607513118081032) (lf 102814874558611) (lf 102814874558611)) (node (lf 114912455614601) (lf 84665751093274) (lf 114912455614601) (lf 114912455614601)) (lf 113643749955258445950943288) (lf 9150666016837537234984)) (node (node (lf 29689901285415) (lf 666609714020384780) (lf 29689901285415) (lf 29689901285415)) (node (lf 119860996235410) (lf 134148203560998) (lf 119860996235410) (lf 119860996235410)) (lf 3522847) (lf 9372062984415078187066))) (node (node (node (lf 110511187435657) (lf 81366410862612) (lf 110511187435657) (lf 110511187435657)) (node (lf 135252682408119) (lf 81367216078868) (lf 135252682408119) (lf 135252682408119)) (lf 6241755165) (lf 9372080975723843518480)) (node (node (lf 46732801187861) (lf 17247584298) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564833) (lf 8187592726) (lf 1564833) (lf 1564833)) (lf 16980517069) (lf 9298140883638609985564)) (node (node (lf 85837127663781805736280084) (lf 1107960283042856968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 42336231399437) (lf 84670582964250) (lf 42336231399437) (lf 42336231399437)) (lf 69277487677498) (lf 8855274920576303972398)) (node (node (lf 3892674603) (lf 9076491715581447454732) (lf 3892674603) (lf 3892674603)) (node (lf 134705007206611) (lf 1098986069003108390) (lf 134705007206611) (lf 134705007206611)) (lf 3424585) (lf 9372081009808703979598))) (node (node (node (lf 42334217805837) (lf 8657387542) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 738671705568083988) (lf 16711622809) (lf 16711622809)) (lf 6375989279) (lf 9372080980121890029592)) (node (node (lf 6641530511650192507012) (lf 1157552660737228868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5637734469) (lf 134148203626518) (lf 5637734469) (lf 5637734469)) (lf 68727597867061) (lf 7527109338470707314718)) (node (node (lf 52228882882575) (lf 882780298319020040) (lf 52228882882575) (lf 52228882882575)) (node (lf 61029271330831) (lf 1098962979661971482) (lf 61029271330831) (lf 61029271330831)) (lf 2105473) (lf 9371765743541136310324)) (node (node (lf 61026049777679) (lf 76973196328972) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 135247849963558) (lf 47834326425623) (lf 47834326425623)) (lf 3408241) (lf 141296773898254)))) (node (node (node (node (lf 10000343173) (lf 1157506477490077708) (lf 10000343173) (lf 10000343173)) (node (lf 3892740147) (lf 693632411296284686) (lf 3892740147) (lf 3892740147)) (node (lf 5973286937) (lf 127550328750130) (lf 5973286937) (lf 5973286937)) (lf 3359103)) (node (node (lf 43432789811215) (lf 1157540563290570778) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 882790193923571734) (lf 4094009373) (lf 4094009373)) (lf 2105565) (lf 6862963500321660567580)) (node (node (lf 972865490711117960) (lf 135250735743094) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 48933166964805) (lf 1108013059601661974) (lf 48933166964805) (lf 48933166964805)) (lf 69277219209270) (lf 7379481348182792060968)) (node (node (lf 3489988645) (lf 7748524298456525225992) (lf 3489988645) (lf 3489988645)) (node (lf 14027399313) (lf 891802894360690724) (lf 14027399313) (lf 14027399313)) (lf 3522833) (lf 8043681238323460374586))) (node (node (node (lf 319511) (lf 88520215674894) (lf 319511) (lf 319511)) (node (lf 1098979476296204436) (lf 78070291972110) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 999920078253867162) (lf 9371765723749927010320)) (node (node (lf 79724190736521) (lf 141300398063654) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325175) (lf 1107975676205760534) (lf 17114325175) (lf 17114325175)) (lf 132506789159081) (lf 9297996768450533867548)) (node (node (lf 120407194820747) (lf 7305577260705321746440) (lf 120407194820747) (lf 120407194820747)) (node (lf 128107132035269) (lf 945840589646381082) (lf 128107132035269) (lf 128107132035269)) (lf 136905775554793) (lf 9371765739143089799212)) (node (node (lf 57727112224777) (lf 76968364261388) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 108856349179942) (lf 51132995625029) (lf 51132995625029)) (lf 3391789) (lf 9371927884122838220872))) (node (node (node (lf 900803498022609028) (lf 88520618754068) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639543) (lf 81371242610708) (lf 8120639543) (lf 8120639543)) (lf 16980353243) (lf 9371648634557661675544)) (node (node (lf 99516071190675) (lf 141303619682346) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548449) (lf 4966400022) (lf 1548449) (lf 1548449)) (lf 138554572898476) (lf 9372080982320913285148)) (node (node (lf 121506572230797) (lf 693629112761401352) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027432077) (lf 945840589646479386) (lf 14027432077) (lf 14027432077)) (lf 114852675792889672658288700) (lf 9150485876150976970798)) (node (node (lf 11068316686594672508964) (lf 76969169698828) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 134704470319253) (lf 1044943972181000230) (lf 134704470319253) (lf 134704470319253)) (lf 3391821) (lf 9372081013107238862932))) (node (node (node (lf 95118293049483) (lf 141301337702422) (lf 95118293049483) (lf 95118293049483)) (node (lf 67623924949035) (lf 882786895388786708) (lf 67623924949035) (lf 67623924949035)) (lf 17114587355) (lf 6641539521041959993372)) (node (node (lf 7822230220957683957892) (lf 1157559257941311558) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 117111478853765) (lf 107757106135062) (lf 117111478853765) (lf 117111478853765)) (lf 139104933028053) (lf 8855274911780210950174)) (node (node (lf 999903581619609754) (lf 1044909887320277000) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 999913480378695822) (lf 882795691481808932) (lf 999913480378695822) (lf 999913480378695822)) (lf 1056881) (lf 9372026952319524274228)) (node (node (lf 104465417232526) (lf 945832894944395276) (lf 104465417232526) (lf 104465417232526)) (node (lf 135804250415315) (lf 108856349179946) (lf 135804250415315) (lf 135804250415315)) (lf 3506545) (lf 134151224172660)))) (node (node (node (node (lf 11074117765) (lf 1157515273583230988) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 738668406764765198) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 115456103563314) (lf 16711885015) (lf 16711885015)) (lf 9371630615761105649680)) (node (node (lf 96217938911371) (lf 1157559254988521498) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058205) (lf 1044919782924828694) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 9371729701549977747484)) (node (node (lf 1269787) (lf 630578717441228808) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 1108019656671526934) (lf 57729259970569) (lf 57729259970569)) (lf 140204310192311) (lf 9150368779262130241576)) (node (node (lf 99517413499013) (lf 639588114377064460) (lf 99517413499013) (lf 99517413499013)) (node (lf 5772050515) (lf 945846089889234980) (lf 5772050515) (lf 5772050515)) (lf 3490073) (lf 9371873833230728282170))) (node (node (node (lf 1677860873) (lf 1157552657113350158) (lf 1677860873) (lf 1677860873)) (node (lf 30239992635415) (lf 7748515294555805351950) (lf 30239992635415) (lf 30239992635415)) (lf 122060489244826) (lf 8855274904083629555728)) (node (node (lf 10403094675) (lf 141302814277670) (lf 10403094675) (lf 10403094675)) (node (lf 499769) (lf 107756703236118) (lf 499769) (lf 499769)) (lf 131957033337000) (lf 8043699236229295472668)) (node (node (lf 1286173) (lf 738665108095549448) (lf 1286173) (lf 1286173)) (node (lf 8560262142083443769480) (lf 1107970178647638042) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445854497302006923448) (lf 9371927868729675431980)) (node (node (lf 828759099802157192) (lf 76970780180492) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132995510293) (lf 7382384678) (lf 51132995510293) (lf 51132995510293)) (lf 3424565) (lf 9371873843126332932172))) (node (node (node (lf 9597722763) (lf 1157559254585868308) (lf 9597722763) (lf 9597722763)) (node (lf 8120639529) (lf 693635709025861652) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 9371720692151699734552)) (node (node (lf 117110136283283) (lf 141301337702450) (lf 117110136283283) (lf 117110136283283)) (node (lf 2105529) (lf 134148203560982) (lf 2105529) (lf 2105529)) (lf 69826438094895) (lf 8043555122140730982430)) (node (node (lf 8117414157133615890572) (lf 693629116787933192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 990906280989720716) (lf 7748524308352129875994) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153060609204125884) (lf 9150512897748741242926)) (node (node (lf 11611185293) (lf 76973196230668) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406084) (lf 115454224449574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424597) (lf 9372026973210245202010))) (node (node (node (lf 112710479126669) (lf 141303753916438) (lf 112710479126669) (lf 112710479126669)) (node (lf 12752224443) (lf 1098959680723795988) (lf 12752224443) (lf 12752224443)) (lf 14966972575) (lf 7526983236581629083676)) (node (node (lf 47830836387863) (lf 141303753916490) (lf 47830836387863) (lf 47830836387863)) (node (lf 116561655931012) (lf 107760327360534) (lf 116561655931012) (lf 116561655931012)) (lf 138555110105300) (lf 8043681222930297585694)) (node (node (lf 270367) (lf 74774978281480) (lf 270367) (lf 270367)) (node (lf 5436465169) (lf 90167335764004) (lf 5436465169) (lf 5436465169)) (lf 2105585) (lf 9150422830154240180278)) (node (node (lf 3288702993) (lf 738668406630432782) (lf 3288702993) (lf 3288702993)) (node (lf 135804653068487) (lf 945864778902454314) (lf 135804653068487) (lf 135804653068487)) (lf 3424633) (lf 1157506477221642248)))) (node (node (node (node (lf 13221798021) (lf 141296640016396) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 891790796242862094) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 1098987168514785350) (lf 1794139) (lf 1794139)) (lf 9371648630159615164432)) (node (node (lf 927828394321764490) (lf 141298250432548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341883) (lf 84670582833174) (lf 8523341883) (lf 8523341883)) (lf 66528037642313) (lf 8043600157037493141532)) (node (node (lf 50031738740763) (lf 5682236760618164142088) (lf 50031738740763) (lf 50031738740763)) (node (lf 119310502125765) (lf 738675006250450970) (lf 119310502125765) (lf 119310502125765)) (lf 1144050661371592886) (lf 9371783751342576058408)) (node (node (lf 30239724216359) (lf 7748272099076415275020) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 4966400038) (lf 120410819158163) (lf 120410819158163)) (lf 3440925) (lf 9150566947541339553850))) (node (node (node (lf 40134926082057) (lf 141296774627342) (lf 40134926082057) (lf 40134926082057)) (node (lf 12752191671) (lf 1044913187063660558) (lf 12752191671) (lf 12752191671)) (lf 6241869853) (lf 9371846788543219826704)) (node (node (lf 1220629) (lf 17247977510) (lf 1220629) (lf 1220629)) (node (lf 1056825) (lf 127550328455190) (lf 1056825) (lf 1056825)) (lf 1974445) (lf 8043744272225569259548)) (node (node (lf 33537051025421) (lf 882780298318888968) (lf 33537051025421) (lf 33537051025421)) (node (lf 6040420427) (lf 1044919782924959770) (lf 6040420427) (lf 6040420427)) (lf 68727731871803) (lf 8855256906177794457646)) (node (node (lf 1044936280432255112) (lf 693631310979350540) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 102762974726248130400518164) (lf 891820483057057830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3473729) (lf 9372062994310682837068))) (node (node (node (lf 1155085) (lf 2550407190) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 7748326146669990330388) (lf 12416622761) (lf 12416622761)) (lf 8523604059) (lf 9371864807339775852568)) (node (node (lf 99516071190661) (lf 141303753916466) (lf 99516071190661) (lf 99516071190661)) (node (lf 9445588753034933305504) (lf 108856349179926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161131920359472) (lf 8043591150937750011934)) (node (node (lf 34636696870927) (lf 738665108498317320) (lf 34636696870927) (lf 34636696870927)) (node (lf 61028197556295) (lf 945840591525789722) (lf 61028197556295) (lf 61028197556295)) (lf 115457138711704186097745982) (lf 9150666020136072118318)) (node (node (lf 25841409253391) (lf 945832893065019404) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 115456103563302) (lf 1761367) (lf 1761367)) (lf 3473761) (lf 9372081028500401651824))) (node (node (node (lf 6346382602072256233604) (lf 88521021112346) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12752216218) (lf 945837291111530516) (lf 12752216218) (lf 12752216218)) (lf 761937) (lf 8043492070646436053020)) (node (node (lf 47832447049751) (lf 141302814326888) (lf 47832447049751) (lf 47832447049751)) (node (lf 5839069255) (lf 115454224449558) (lf 5839069255) (lf 5839069255)) (lf 1135043461982617780) (lf 8043744273325080887326)) (node (node (lf 1319071) (lf 74771757088776) (lf 1319071) (lf 1319071)) (node (lf 5436416017) (lf 90164919877668) (lf 5436416017) (lf 5436416017)) (lf 3514795) (lf 9371864823832450269238)) (node (node (lf 7583703057) (lf 891790796242731022) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621101254) (lf 134148606820394) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3539321) (lf 1157540562082611208))))) (node (node (node (node (node (lf 1204363) (lf 1107974028146950152) (lf 1204363) (lf 1204363)) (node (lf 16174686377) (lf 6051225688587089690638) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 108856617779250) (lf 8120901717) (lf 8120901717)) (lf 3473789)) (node (node (lf 7527046286980976582788) (lf 88521021407258) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094074925) (lf 84664945688598) (lf 4094074925) (lf 4094074925)) (lf 2105567) (lf 6862945485923151052828)) (node (node (lf 84628054252200188107210772) (lf 141303753916526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14362984647) (lf 1098993765584617494) (lf 14362984647) (lf 14362984647)) (lf 69277286588502) (lf 9372026940224896368670)) (node (node (lf 29140078370853) (lf 9076680864566774104072) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432137) (lf 7305793448880598712356) (lf 14027432137) (lf 14027432137)) (lf 3440913) (lf 9372026953419035902006))) (node (node (node (lf 188431) (lf 1157560353560641548) (lf 188431) (lf 188431)) (node (lf 846777897163456660) (lf 1098956382188912654) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 67626072629275) (lf 1044950570459005010) (lf 67626072629275) (lf 67626072629275)) (lf 9371720687753653223440)) (node (node (lf 82209907429036952849072140) (lf 10804871206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341871) (lf 90164919828502) (lf 8523341871) (lf 8523341871)) (lf 65977744687144) (lf 8043618171436002656284)) (node (node (lf 120407060603027) (lf 5682263782215928414216) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107668906183) (lf 882790193923670042) (lf 128107668906183) (lf 128107668906183)) (lf 113643749955258445950812216) (lf 9372026945722454507560)) (node (node (lf 1384489) (lf 666609718852222988) (lf 1384489) (lf 1384489)) (node (lf 119861130453138) (lf 135247849406502) (lf 119861130453138) (lf 119861130453138)) (lf 3457321) (lf 9372080998813587701818))) (node (node (node (lf 110512261177481) (lf 141297176690708) (lf 110512261177481) (lf 110512261177481)) (node (lf 16510337207) (lf 891794094777614356) (lf 16510337207) (lf 16510337207)) (lf 8389369885) (lf 5829873772398985314328)) (node (node (lf 46182978224149) (lf 141301337702442) (lf 46182978224149) (lf 46182978224149)) (node (lf 2105535) (lf 3355787286) (lf 2105535) (lf 2105535)) (lf 16980517037) (lf 9371927859933582409756)) (node (node (lf 85837127663781805736280076) (lf 74774978150408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344237589254090412032012) (lf 882790193923768346) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2072701) (lf 9297996778346138517550)) (node (node (lf 3892690987) (lf 693631316616495116) (lf 3892690987) (lf 3892690987)) (node (lf 121510330785941) (lf 107760327360550) (lf 121510330785941) (lf 121510330785941)) (lf 3457353) (lf 9371909876321398472788))) (node (node (node (lf 86321394720907) (lf 17247322134) (lf 86321394720907) (lf 86321394720907)) (node (lf 67624059232283) (lf 7305649324896429572116) (lf 67624059232283) (lf 67624059232283)) (lf 8523603999) (lf 6198817663272125448220)) (node (node (lf 7822122132367603810436) (lf 141300398407748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5637767237) (lf 135247849472022) (lf 5637767237) (lf 5637767237)) (lf 66528305913909) (lf 7600896314765679738910)) (node (node (lf 86441664369572614550798358) (lf 891787497707978760) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912858267791) (lf 1107970178916728858) (lf 114912858267791) (lf 114912858267791)) (lf 1056895) (lf 8043618184630142189620)) (node (node (lf 104465417232526) (lf 76974001635340) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426781003799) (lf 8188182566) (lf 65426781003799) (lf 65426781003799)) (lf 3441009) (lf 88521021857818)))) (node (node (node (node (lf 11074084997) (lf 725164211797442572) (lf 11074084997) (lf 11074084997)) (node (lf 3892756531) (lf 7748326143371455447054) (lf 3892756531) (lf 3892756531)) (node (lf 8120901657) (lf 7382581298) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 43433863553039) (lf 1157552657918656538) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 891797393312530454) (lf 8389107757) (lf 8389107757)) (lf 1810593) (lf 8043555121041219354652)) (node (node (lf 972878685320454292) (lf 141303753949302) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 57729259987013) (lf 134148204118038) (lf 57729259987013) (lf 57729259987013)) (lf 140204444672215) (lf 7600842277067709333544)) (node (node (lf 3490021413) (lf 891787501197901832) (lf 3490021413) (lf 3490021413)) (node (lf 16174948497) (lf 945846087204814884) (lf 16174948497) (lf 16174948497)) (lf 3408153) (lf 8043699252721969889338))) (node (node (node (lf 581655) (lf 88520215805966) (lf 581655) (lf 581655)) (node (lf 1098981675319459988) (lf 78073513197582) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 999920078253867162) (lf 7527109330774125920272)) (node (node (lf 7674638256168252850316) (lf 141300532297766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819226783) (lf 90168141053974) (lf 12819226783) (lf 12819226783)) (lf 136904835670185) (lf 9371783744745506291740)) (node (node (lf 120409073868939) (lf 9076464691784659927048) (lf 120409073868939) (lf 120409073868939)) (node (lf 128106595131529) (lf 1044919782924927002) (lf 128106595131529) (lf 128106595131529)) (lf 136905775554745) (lf 8043618180232095678508)) (node (node (lf 89464347826477860678582280) (lf 76968632696844) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327135158341) (lf 4966465574) (lf 64327135158341) (lf 64327135158341)) (lf 3457325) (lf 9372026963314640552008))) (node (node (node (lf 900812294115631236) (lf 1157540562887917588) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825639449) (lf 1107966880112623636) (lf 3825639449) (lf 3825639449)) (lf 14832853149) (lf 6862900447727854010392)) (node (node (lf 117108257235091) (lf 141303753916458) (lf 117108257235091) (lf 117108257235091)) (node (lf 2105533) (lf 115454224187414) (lf 2105533) (lf 2105533)) (lf 69826572574799) (lf 6862945487022662680606)) (node (node (lf 121506572181645) (lf 7305604282303086018568) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832738501) (lf 1044919782925025306) (lf 14832738501) (lf 14832738501)) (lf 14020102025499227422780) (lf 9371846805035894243374)) (node (node (lf 11068316686594672508940) (lf 891789696731234316) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311307415701) (lf 108859033698342) (lf 119311307415701) (lf 119311307415701)) (lf 3457357) (lf 9372026971011221946454))) (node (node (node (lf 112710479093899) (lf 141302814277654) (lf 112710479093899) (lf 112710479093899)) (node (lf 67623924949019) (lf 891794094777745428) (lf 67623924949019) (lf 67623924949019)) (lf 14967038159) (lf 6715326497336932417564)) (node (node (lf 7822230220957885309060) (lf 141302814277706) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 117111747289221) (lf 945863679390810134) (lf 117111747289221) (lf 117111747289221)) (lf 139104933028021) (lf 9150422816960100646942)) (node (node (lf 8191210140627843104910) (lf 74774172975112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 122059751022734) (lf 891802890870767652) (lf 122059751022734) (lf 122059751022734)) (lf 2105599) (lf 9372062981116543303732)) (node (node (lf 3288719405) (lf 945832895749701644) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415303) (lf 4966465578) (lf 135804250415303) (lf 135804250415303)) (lf 3539313) (lf 10805583994)))) (node (node (node (node (lf 13221601413) (lf 141296639721484) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 78068144455694) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 115456908869682) (lf 14564368585) (lf 14564368585)) (lf 5829873768000938803216)) (node (node (lf 113810124955787) (lf 88521021800474) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091061) (lf 84669777526806) (lf 16980091061) (lf 16980091061)) (lf 1712289) (lf 6862999529118679597084)) (node (node (lf 32437673631771) (lf 9076428662987640897544) (lf 32437673631771) (lf 32437673631771)) (node (lf 99135754527527676485877768) (lf 134148606820374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139654621749462) (lf 9371729708147047514152)) (node (node (lf 94569275629700) (lf 639588115450806284) (lf 94569275629700) (lf 94569275629700)) (node (lf 6040485971) (lf 3355787302) (lf 6040485971) (lf 6040485971)) (lf 3522841) (lf 8043735281518988918842))) (node (node (node (lf 22541666230281) (lf 141296774529038) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258023) (lf 891790799732785166) (lf 65424633258023) (lf 65424633258023)) (lf 6241869909) (lf 9297996761853464100880)) (node (node (lf 14161191059) (lf 17247879206) (lf 14161191059) (lf 14161191059)) (node (lf 499761) (lf 108856349081622) (lf 499761) (lf 499761)) (lf 136355079848104) (lf 9371864809538799108124)) (node (node (lf 15944730714125) (lf 74769341005832) (lf 15944730714125) (lf 15944730714125)) (node (lf 8560262142083443753096) (lf 84670582931482) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9445854496202495295672) (lf 9372026947921477763116)) (node (node (lf 1044936280432255140) (lf 76973196099596) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 64327672045589) (lf 134148203626534) (lf 64327672045589) (lf 64327672045589)) (lf 3375425) (lf 9371900864724097204300))) (node (node (node (lf 10403029131) (lf 1157560354097512468) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 693635709294297108) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 9371765728147973521432)) (node (node (lf 86321931657349) (lf 141302814277682) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450145) (lf 135247849406486) (lf 1450145) (lf 1450145)) (lf 69276682272814) (lf 9371720695450234617886)) (node (node (lf 17044242358287) (lf 9002704737087451774984) (lf 17044242358287) (lf 17044242358287)) (node (lf 1695823) (lf 8560181047596826542106) (lf 1695823) (lf 1695823)) (lf 69827243729007) (lf 8855401021365870575662)) (node (node (lf 846773498580074636) (lf 1107962482066243596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117540287063797563540) (lf 135247849668646) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375457) (lf 9372063002007264231514))) (node (node (node (lf 112711552868493) (lf 10805526550) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 1107966880112754708) (lf 104466222637210) (lf 104466222637210)) (lf 778333) (lf 7600770212876601507868)) (node (node (lf 3691192343) (lf 17247977546) (lf 3691192343) (lf 3691192343)) (node (lf 116561924366468) (lf 108856617779222) (lf 116561924366468) (lf 116561924366468)) (lf 138555110105268) (lf 8043699237328807100446)) (node (node (lf 270365) (lf 74770146476040) (lf 270365) (lf 270365)) (node (lf 7583965261) (lf 1098968476816818212) (lf 7583965261) (lf 7583965261)) (lf 3416479) (lf 9297996782744185028662)) (node (node (lf 7583703085) (lf 78067875889166) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 108859839004714) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251) (lf 88519813021704)))) (node (node (node (node (lf 122889) (lf 1157540562351046668) (lf 122889) (lf 122889)) (node (lf 93091568025198314593337364) (lf 78070291939342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 108859839037510) (lf 67626206978123) (lf 67626206978123)) (lf 6862900443329807499280)) (node (node (lf 927837190414786698) (lf 1157552658589745188) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309039) (lf 90162503909398) (lf 4228309039) (lf 4228309039)) (lf 66528037642281) (lf 9371765730346996776988)) (node (node (lf 49481915793435) (lf 639585916427550728) (lf 49481915793435) (lf 49481915793435)) (node (lf 128106595147973) (lf 7748371185964799000602) (lf 128106595147973) (lf 128106595147973)) (lf 139654554370230) (lf 9371846801737359360040)) (node (node (lf 3154452519) (lf 639588121087950860) (lf 3154452519) (lf 3154452519)) (node (lf 119861130461395) (lf 115454224187430) (lf 119861130461395) (lf 119861130461395)) (lf 3473693) (lf 9298140900131284402234))) (node (node (node (lf 110510650499205) (lf 141297176461332) (lf 110510650499205) (lf 110510650499205)) (node (lf 135252682408119) (lf 693635708220522516) (lf 135252682408119) (lf 135252682408119)) (lf 8389369941) (lf 9371864802941729341456)) (node (node (lf 29139004497941) (lf 10804936746) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 7382286358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2072781) (lf 9371909845535072895004)) (node (node (lf 51129237069837) (lf 891787497707847688) (lf 51129237069837) (lf 51129237069837)) (node (lf 6040436811) (lf 84669777657882) (lf 6040436811) (lf 6040436811)) (lf 69827243499579) (lf 9150404811357684154414)) (node (node (lf 8560118009301034107016) (lf 693631311247785996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311307530437) (lf 107757106135078) (lf 119311307530437) (lf 119311307530437)) (lf 3506497) (lf 9372081008709192351820))) (node (node (node (lf 24740957921293) (lf 10804838422) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 9076491719979493965844) (lf 16711622837) (lf 16711622837)) (lf 6376087583) (lf 9371909843336049639448)) (node (node (lf 117110136316053) (lf 17247977522) (lf 117110136316053) (lf 117110136316053)) (node (lf 1613893) (lf 4966465558) (lf 1613893) (lf 1613893)) (lf 1153054011328954544) (lf 6863008537417445982238)) (node (node (lf 52228882915343) (lf 738665110645800968) (lf 52228882915343) (lf 52228882915343)) (node (lf 43435743043599) (lf 9002956948562189631514) (lf 43435743043599) (lf 43435743043599)) (lf 140754603131102) (lf 9372026949020989390894)) (node (node (lf 61026049810471) (lf 882782497342373900) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587159) (lf 1098993765584617510) (lf 48934106587159) (lf 48934106587159)) (lf 3490145) (lf 9372081032898448162936))) (node (node (node (lf 7526974222789667537028) (lf 88521021145114) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094124085) (lf 81372048080916) (lf 4094124085) (lf 4094124085)) (lf 729169) (lf 8855148809891132719132)) (node (node (lf 5838921751) (lf 1157559260223012968) (lf 5838921751) (lf 5838921751)) (node (lf 5839118407) (lf 7382581270) (lf 5839118407) (lf 5839118407)) (lf 2023543) (lf 8855419026968287068190)) (node (node (lf 1319069) (lf 1044909887320309768) (lf 1319069) (lf 1319069)) (node (lf 7583965201) (lf 90168141103140) (lf 7583965201) (lf 7583965201)) (lf 3547567) (lf 9371873831031705026614)) (node (node (lf 16174686383) (lf 78070291808270) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 135248118464554) (lf 5973401685) (lf 5973401685)) (lf 3375485) (lf 1157552656710696968))))) (node (node (node (node (node (lf 9799024772) (lf 88519813840904) (lf 9799024772) (lf 9799024772)) (node (lf 16174686353) (lf 693632410490978318) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 945864778902454322) (lf 5973385241) (lf 5973385241)) (lf 3506557)) (node (node (lf 1171471) (lf 141297579540506) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 84665214124054) (lf 4094074909) (lf 4094074909)) (lf 1826977) (lf 8043537106642709839900)) (node (node (lf 84628054252200188107210760) (lf 17247977582) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 115456908869654) (lf 1646665) (lf 1646665)) (lf 69277286588470) (lf 9372062969021915398174)) (node (node (lf 28590255439909) (lf 882780301943144456) (lf 28590255439909) (lf 28590255439909)) (node (lf 14027432081) (lf 891802891139465252) (lf 14027432081) (lf 14027432081)) (lf 3457297) (lf 9372062982216054931510))) (node (node (node (lf 319503) (lf 88520082276364) (lf 319503) (lf 319503)) (node (lf 1098981675520925860) (lf 1107963581577871374) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510733439131) (lf 115456909099090) (lf 121510733439131) (lf 121510733439131)) (lf 9371729694952907980816)) (node (node (lf 82209907429036952849072136) (lf 17247322150) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341855) (lf 945846087204503574) (lf 8523341855) (lf 8523341855)) (lf 136905372803273) (lf 8855274910680699322396)) (node (node (lf 102814874558603) (lf 666607514191822856) (lf 102814874558603) (lf 102814874558603)) (node (lf 119310502125705) (lf 891797393312628762) (lf 119310502125705) (lf 119310502125705)) (lf 113643749955258445145505848) (lf 9372062974519473537064)) (node (node (lf 22542605918217) (lf 693631310174011404) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 8187625510) (lf 1744981) (lf 1744981)) (lf 3506473) (lf 9371864833728054919240))) (node (node (node (lf 110512261243017) (lf 1157532866306408468) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655861) (lf 81368826691604) (lf 3825655861) (lf 3825655861)) (lf 14832853205) (lf 6862891440528599253016)) (node (node (lf 46182978256917) (lf 141302814277674) (lf 46182978256917) (lf 46182978256917)) (node (lf 1548473) (lf 107756703268886) (lf 1548473) (lf 1548473)) (lf 16174915757) (lf 9372026939125384740892)) (node (node (lf 85837127663781805736230924) (lf 693629111956094984) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12249052440094493458444) (lf 891797393312727066) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 14020102025499227619420) (lf 9371783754641110941742)) (node (node (lf 1417261) (lf 738667307253137420) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 108856617779238) (lf 134704470319301) (lf 134704470319301)) (lf 3490121) (lf 9372026969911710318676))) (node (node (node (lf 95117487743115) (lf 17247387670) (lf 95117487743115) (lf 95117487743115)) (node (lf 67624193450027) (lf 81366679339028) (lf 67624193450027) (lf 67624193450027)) (lf 14967070935) (lf 6346391615862070296604)) (node (node (lf 7822230220957885309074) (lf 1157559257807093828) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 117111747322053) (lf 8187691030) (lf 117111747322053) (lf 117111747322053)) (lf 68727329169461) (lf 7822257243650597011486)) (node (node (lf 86441664369572614550798350) (lf 74771757056008) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 122609439662223) (lf 90162772361252) (lf 122609439662223) (lf 122609439662223)) (lf 1056893) (lf 9371864822732938641460)) (node (node (lf 12752126127) (lf 891789700221157388) (lf 12752126127) (lf 12752126127)) (node (lf 65427317907479) (lf 1108019656671526950) (lf 65427317907479) (lf 65427317907479)) (lf 3457393) (lf 141302814277665)))) (node (node (node (node (lf 13221568645) (lf 1157509776025010188) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9076491716680959082510) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 8187887666) (lf 14564384981) (lf 14564384981)) (lf 3539327)) (node (node (lf 5301854223) (lf 88521021702170) (lf 5301854223) (lf 5301854223)) (node (lf 8389107741) (lf 84667361607702) (lf 8389107741) (lf 8389107741)) (lf 2105561) (lf 9297933718055750565916)) (node (node (lf 972878685320454280) (lf 5682227753418909384712) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 40136939708425) (lf 135247849963542) (lf 40136939708425) (lf 40136939708425)) (lf 140204444672183) (lf 7895990182247599030312)) (node (node (lf 99517413531813) (lf 1044909888528777224) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728595) (lf 90167336058916) (lf 1728595) (lf 1728595)) (lf 3424537) (lf 9371864826031473524794))) (node (node (node (lf 581671) (lf 1157532865903755278) (lf 581671) (lf 581671)) (node (lf 9002857885867424645268) (lf 882783596854001678) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122060556427418) (lf 7822257235954015617040)) (node (node (lf 7674638256168252850312) (lf 17247584294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516157) (lf 2818883606) (lf 516157) (lf 516157)) (lf 136355549880520) (lf 8043681221830785957916)) (node (node (lf 8043618172539944263826) (lf 666607519828967432) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8560262142083443769540) (lf 84669777625114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905775456441) (lf 9371783753541599313964)) (node (node (lf 89464347826477860678565896) (lf 76969169567756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46734814781461) (lf 115454224252966) (lf 46734814781461) (lf 46734814781461)) (lf 3506477) (lf 9372062992111659581512))) (node (node (node (lf 900812294652502148) (lf 1157552657516003348) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120639541) (lf 81372047917076) (lf 8120639541) (lf 8120639541)) (lf 14832804045) (lf 8043492068447412797464)) (node (node (lf 99516339626131) (lf 17247977514) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515697) (lf 127550328487958) (lf 1515697) (lf 1515697)) (lf 69826572574767) (lf 8043537107742221467678)) (node (node (lf 8117414157133615939732) (lf 7748326140072920563720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931085) (lf 1098962979258777626) (lf 13758931085) (lf 13758931085)) (lf 14020102025498824769596) (lf 9371864819434403758126)) (node (node (lf 11068316686594672459788) (lf 76970780311564) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121510330671253) (lf 1098987168514752550) (lf 121510330671253) (lf 121510330671253)) (lf 3490125) (lf 9372062999808240975958))) (node (node (node (lf 112711552835723) (lf 17247879190) (lf 112711552835723) (lf 112711552835723)) (node (lf 67623924883483) (lf 81368826822676) (lf 67623924883483) (lf 67623924883483)) (lf 17114587351) (lf 6862900449926877265948)) (node (node (lf 2080579607) (lf 17247879242) (lf 2080579607) (lf 2080579607)) (node (lf 116561924391109) (lf 107759522054166) (lf 116561924391109) (lf 116561924391109)) (lf 136905641074869) (lf 9297996769550045495326)) (node (node (lf 999903581619609742) (lf 1098953083654029320) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 999913480378695822) (lf 90164919844900) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105597) (lf 9372080995515052818484)) (node (node (lf 3288719377) (lf 666610812726706190) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631495) (lf 8187691050) (lf 122609976631495) (lf 122609976631495)) (lf 3375481) (lf 725156514947497992)))) (node (node (node (node (lf 11074183301) (lf 141296639754252) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 78068681326606) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885001) (lf 127550731649074) (lf 16711885001) (lf 16711885001)) (lf 6862891436130552741904)) (node (node (lf 113811198697611) (lf 141297579933722) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228341815) (lf 1098962979258581014) (lf 4228341815) (lf 4228341815)) (lf 9445732885817342951584) (lf 8043591149838238384156)) (node (node (lf 50029859676187) (lf 630578722809937928) (lf 50029859676187) (lf 50029859676187)) (node (lf 99135754527527676485861384) (lf 135248118464534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139654621749430) (lf 9371765736944066543656)) (node (node (lf 98967322140804) (lf 639588115719241740) (lf 98967322140804) (lf 98967322140804)) (node (lf 6040502355) (lf 107756703268902) (lf 6040502355) (lf 6040502355)) (lf 3375389) (lf 9371909862027747311674))) (node (node (node (lf 40133852274697) (lf 1157559254183215118) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258007) (lf 78073513459726) (lf 65424633258007) (lf 65424633258007)) (lf 6241869901) (lf 9371783738148436525072)) (node (node (lf 14161240211) (lf 141303619682342) (lf 14161240211) (lf 14161240211)) (node (lf 499745) (lf 4966367254) (lf 499745) (lf 499745)) (lf 1117024664621220008) (lf 9371873816738053865500)) (node (node (lf 33537051025429) (lf 74769609441288) (lf 33537051025429) (lf 33537051025429)) (node (lf 50033081294923) (lf 84665751126042) (lf 50033081294923) (lf 50033081294923)) (lf 69827377979483) (lf 9372062976718496792620)) (node (node (lf 1044931881915941000) (lf 76974001405964) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 64327135043605) (lf 135247849472038) (lf 64327135043605) (lf 64327135043605)) (lf 3408193) (lf 9371927886321861476428))) (node (node (node (lf 10403045515) (lf 88520619147284) (lf 10403045515) (lf 10403045515)) (node (lf 12416639145) (lf 693635709831168020) (lf 12416639145) (lf 12416639145)) (lf 6376087639) (lf 8043618169236979400728)) (node (node (lf 99516339658901) (lf 17247879218) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105521) (lf 8187625494) (lf 2105521) (lf 2105521)) (lf 13577380161132323012656) (lf 6862972508620426952734)) (node (node (lf 34636696870935) (lf 693629117593239560) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535523139655) (lf 9002902905366661087258) (lf 44535523139655) (lf 44535523139655)) (lf 69826975227999) (lf 9150548926545760272430)) (node (node (lf 1433647) (lf 76974001537036) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 8187887654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3408225) (lf 9372081016405773746266))) (node (node (node (lf 95118293049477) (lf 17247977494) (lf 95118293049477) (lf 95118293049477)) (node (lf 104466222637210) (lf 81372048048148) (lf 104466222637210) (lf 104466222637210)) (lf 778329) (lf 7822131141761518780444)) (node (node (lf 47832447000599) (lf 1157552661676752978) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 945864778902454294) (lf 1630279) (lf 1630279)) (lf 136355885252788) (lf 8043708244528061857822)) (node (node (lf 270361) (lf 882780298319052808) (lf 270361) (lf 270361)) (node (lf 5436448785) (lf 1107975676205776932) (lf 5436448785) (lf 5436448785)) (lf 3449251) (lf 9371783759039157452854)) (node (node (lf 3288670225) (lf 78068144324622) (lf 3288670225) (lf 3288670225)) (node (lf 999917878962176198) (lf 134148203823146) (lf 999917878962176198) (lf 999917878962176198)) (lf 3473785) (lf 1157532865501102088)))) (node (node (node (node (lf 188425) (lf 1157552656979132428) (lf 188425) (lf 188425)) (node (lf 93091568025198314593222676) (lf 945833992576614414) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626072694859) (lf 1044943973389238342) (lf 67626072694859) (lf 67626072694859)) (lf 8043492064049366286352)) (node (node (lf 1187857) (lf 141298250924068) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 90162772344854) (lf 4228309023) (lf 4228309023)) (lf 62129453998121) (lf 7379535384781250838556)) (node (node (lf 49481915809819) (lf 9076437670186895654920) (lf 49481915809819) (lf 49481915809819)) (node (lf 110514274869385) (lf 738675009471676442) (lf 110514274869385) (lf 110514274869385)) (lf 2039929) (lf 9371864816135868874792)) (node (node (lf 3691323431) (lf 666609713215078412) (lf 3691323431) (lf 3691323431)) (node (lf 981902380739747986) (lf 127550328487974) (lf 981902380739747986) (lf 981902380739747986)) (lf 3490077) (lf 9371927876426256826426))) (node (node (node (lf 110512261111941) (lf 725164212334313492) (lf 110512261111941) (lf 110512261111941)) (node (lf 135252682408119) (lf 81366410772500) (lf 135252682408119) (lf 135252682408119)) (lf 6241820701) (lf 9372026932528314974224)) (node (node (lf 46731190542357) (lf 17247387690) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 134148203528214) (lf 1564861) (lf 1564861)) (lf 2072749) (lf 8855419025868775440412)) (node (node (lf 51129237020685) (lf 945830694041600008) (lf 51129237020685) (lf 51129237020685)) (node (lf 1679437) (lf 1098962979258712090) (lf 1679437) (lf 1679437)) (lf 69277555056698) (lf 9371765740242601426990)) (node (node (lf 32438747504683) (lf 693631311784656908) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771155) (lf 945863679390810150) (lf 134704738771155) (lf 134704738771155)) (lf 3522881) (lf 9371927887421373104206))) (node (node (node (lf 42333143965709) (lf 8657354774) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 693635714663006228) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 9372026936926361485336)) (node (node (lf 117110136348821) (lf 1157533969039278148) (lf 117110136348821) (lf 117110136348821)) (node (lf 46734412161093) (lf 115454224252950) (lf 46734412161093) (lf 46734412161093)) (lf 2007157) (lf 8043600158137004769310)) (node (node (lf 52231030431771) (lf 74769609572360) (lf 52231030431771) (lf 52231030431771)) (node (lf 61028197556239) (lf 945840592331096090) (lf 61028197556239) (lf 61028197556239)) (lf 1153061708849987774) (lf 9372062977818008420398)) (node (node (lf 61027123585067) (lf 76970780409868) (lf 61027123585067) (lf 61027123585067)) (node (lf 52232641470487) (lf 1108000964973576230) (lf 52232641470487) (lf 52232641470487)) (lf 3514795) (lf 88519813898248))) (node (node (node (lf 7527046280383705464964) (lf 141297579278362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094124077) (lf 81368826920980) (lf 4094124077) (lf 4094124077)) (lf 106390194915959185433296928) (lf 9150296715071022415900)) (node (node (lf 1253401) (lf 1157560359734657128) (lf 1253401) (lf 1253401)) (node (lf 118211393167559) (lf 134148203823126) (lf 118211393167559) (lf 118211393167559)) (lf 69827109511255) (lf 9150566932148176764958)) (node (node (lf 1319065) (lf 74774978314248) (lf 1319065) (lf 1319065)) (node (lf 14027448525) (lf 882795691481907236) (lf 14027448525) (lf 14027448525)) (lf 3383707) (lf 9371900852629469298742)) (node (node (lf 11879686313) (lf 945833992576483342) (lf 11879686313) (lf 11879686313)) (node (lf 8120901719) (lf 945863679390810162) (lf 8120901719) (lf 8120901719)) (lf 3391869) (lf 88519813742600))))))
set_option maxRecDepth 524288 in
private def p21720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22862b9857111fa22840d884b6992715c42b685168ff31fe43fb830d0ff9311e29483170bee17a42e24c3385ae0b4c0da81bb001a001a3c3c2dd0f0b02ec1ec45a98afa16a23c1c5730ae212ba3bfc5710ade0b4c16684fb05ea006400d82248ef7063c117477983f60df4054476383f60df426d473f8512153a395c28f088a14a42a787178be21a7630085fe8cab15c42b984b08b2b30cc45b42938afa165210fc5710ade0b4c166821f0526326c11284f48b672404476841f11ed0a4e10f82d3059a16cc14984df045116ae42a8521109d0a4e32a85b3030615b42b987850ade1e242b18493091e122c02d81d30e56132c3bc81f5051a073c1a785ab0b5a15d42bc85e30c0a153c23d84450872135c26d869d0f061cfc24c8293186e0cd232ac5b3043e15b42b887870ae61e142b787890ac6124c24582d9059a054c34e8445051e153c2ff85750bc618ac279877918fa132c3bd818f06ea1c5c0fc849d09b518ae16682d3045116ce10f856d0ae21e1c2b7878909160b64166876309ea138c32a88531046054c315869d188e04d4449421f8ada15c43c3856f0f12158c05d8c930306005c3bf87630332138c144824f0982087c3bd85b3088215dc301854e8eff324c64f86550ada15c43c385730f0a15bc3c48493059a0b141398777194e13843bf877918fa132c0c787170962127465247798ada0b1416682730eee15c43c385730f0a1de4257849b194b2354463826b1201327e2b8856f044613d2649c0bb0ada15c43c3856f0f12158c16682c5192632ac3b184f509c60a2412789091196327c260877b0882153c30185770b66087413582730eed327e2b685710f0e15bc3c48c9319561d8c27184f50ae61e142658c9f067e0d3c47e849b1949324e2b985710ade124c24582d7059a07542658353192632861e884f2992732846494cab8ae215bc16982cd195613cc1134cab802215bc2b687890916121416682c501a6037c34e8c7f04ee10bc3bb878319530464651c53b112d32862b685710f0e15bc3c482d3059a328232acca3002202ec02d856d0ae21e1c2b987850ade1e2416682c50306074c395819903ea0a340e785ad04e615e43bb859d194e13843bf80dd01be195434e8177088a051a653c909119609ac46c4ca380b615b42b887870ae61e142b787890ac6123c2458c9b0306074c39584cb03ea0a340e7834f0b5a0f642bc877f0c0a138421e854e993715b42b887870ade1e2416982cd045e1d8c27188a11936214a64fcc9f00b6126405d856d0ae21e1c2b787890ae6158c39584cb051a0cfc1a784af060e328c65284f309ea037406f86550d3a05dc12a840d088a14a40a38c630be1329617088e6994715b42b887870ade1e2416982cd09be328627182270ec5327e2b685710f0e15bc3c485730926122c16b82cd03aa132c257835305ce13cc3bf84e1192532762b9856f0926122c00d877d86a6132a39fc56d0ae61e14249848505ae0b140f4836d0e7e13443be462b8ada0b3424582d902a61a744118853026a18ac4494c8f89160b64166815301660542623c56d091e0b6416982cd016608a408688530ec602f432a462b8ada122c16c82d3059a18ac42981530d3a323c0038c47114208bc3b18c9b84222362623c56d091e0b641698c47001a1dfc08880bf0ca9324e46588230ada0b5c1668c93114118ae089856d0ade1e243f48563017618ac34e8c99888a0a3c64bc143192b167c2bd86070a9d18ae2b68149192a03543158654992b323c003462b8ada124c16c82d705a6002c00b8803016218ac01a81b30e2d324e0ea81c90e55324605b8006991f22dc2b682d7058a015c465883703ca076c39f4c8d859a0b1413a4c8b86860cea644c493091e00540048334990f02dc642c057000d113610d818c825311340948150853b12a429a4247853a091c15e4c8383fe063c0d9468f99060a0c13f868e99071a2c14686aa990315a41ff845708fd31c61c28c8082db31c40a34127858a12140b64123824e048c0034293852605f40678125029d3206173833098ff01540034131882a0f5a097c131000a04ba63ec2e7089e0d4a63dc5b7057931e60c781bc98ef015403d4c758afa1782639c5770be531c623f85990c02175a637c6010b5517762bd85dd08fd31b614685cf8882073c1a485af0bbe173a305c60d0c1531ae5c98421172116c630085b0902712b429a481183fe0a440c7881310220b6a634c1ff0522063c0ea4c6782fe0f7c24782da98cb063c1488226917b22fc45e82da914b229445382da85530aa413843df82fe043a1eec28f18c90d161ef83dd08fd0cde19b834498cb159c22282bd028e16dc631c6010b3131862b584d918bf0af42f385e90b753176111819898b70d5419e4c59802e001a62bcc4911b608e44334c55875a0e52629c019000d038607080d3000d314609a811c989f0f6c1cb4c4d87c20e5a625c2690419312611a8c44988f123c245801700360f62622c23310e5310e05a8006988308d41064c3f8ae215bc16982cd09ea1c9c1124c3d8426082a393c5710ade0f2c2794723867e0cea267c5730ae215b43938723099e1c4a61dc5710ada0fc428a4c3980a602ac04e4c37801230d60298006986700bc4754c3187ee1452434c02b005e21a2432c86f03ba2192617c1dd038930b646381dd11f530ae16b82d30369) (ReplayFast.packedGroup 6 0x124c24580c901aa001c0368352825b15c42b6817502ee1b2433080d901ae1fa4273876c82571eac1d385710ada124c16c82d700320d3c17982b7025605dc0bc86610c82010c058412b8ae215b415b8019074e0bcc3d5834f087a02ec249848f090a0b6416982cd06ae11dc1fe84070f9e19841ac839102260fdc1ef80430746001c320812b025204b402b87070d921e8c1b58299051e050c3e08597011615fc2d08166872315b415b857106ae0ff43e783a7091612142178359091e12141d183f686d318342d04359891e121405a83f686af15c42b682b70ae61f6416e843d0ac6124c242835706d20d6423f436980320adc1b485710ada124c24280b307221f54095870708c61f04642836a825702cc0958006872315c42b68493090a116422e87c10e0e0dac04a800686d315c42b6848b090a0da421787d486d315c42b6848505b20b1422e816b0e0d0d661b883690f810d5e21e80bb0ae215b4247848b090a175c2ba85d107720e3c21487d507220fdc3e742b7874e1eac16e833f087a02ec2b8856f0ac6138420283bb0ba2174c2ba85770bae180c2a782b709e6158c47588f106720d5c1ac847e8f570e9c3fb80d30ade15cc26580770ae215b4249848506d2165427084e70f821db444c87ab11be23941ad88e0913315cc2b882d318ca12c23fbc01905e91eae2b8856d0926123c16e82df065e1eba3bfc109195a051a069c0d30b6715bc2b884f2830f15c42b6851507b60e4a069c1870e3a0f2c3bf85b30926123c2428c9f19260fe4659819101a630dc1b683048e4f0154093471d85a60b1411d418787961dfc2b8856d0926123c242871d065e30c42b985710ade0b4c162823d043e132c65981c7041e088c25881a5030e226c62488988e3b1dfc38e85b285f70bec171471d801615cc2b784cb1966088c06e80d3032232bc02545b38ae615c42b68493091e122c24282d705a6320c19887b50fee0c3c3d687af1966088c0de87270e3a10a424e85b30f550c3e3fc8313061d1fde64187b5091e124c19885730ae215b416b82d30fee237c47183110f5a1ebc24e871d194a32ca641cca70ae615c425882d30ae615bc2658c83196532d620f8396994f124c24783350ae615c42b78493090a0b5c16684cb1966088c0ea830109e600441b680d31869329611181bc81b315c42b780d901ae13ea01cc0390ff931ce33085030cb931162b8856f0ada1f7428187d0919715c42b784f501be13ca185c56f0ada121416282d902de1c242b887dd0ac6124c247832f1066238c474886d0f62058c185847f0a5231cc2ec430f861e23a23ddc2550e551ee62b98571096e15b43ec865f0e4a1eb4250803b0ff91ede46d8c45117103462b8856f01a2033c27d47b58ae615c4249848f066212ba3bfc3d10efd1ece19682f08f4f08cc10f478f8afa162a3b3c0350ff91d3e0aa88328e3f124c16c82d7010a020c02980ae8d6b124c16c82d7008a02c2133c23d046a087a03bc5710ada1eec2b987b90ade0b3416284cb00ee099c63484b10e3e09cc24e8ca50f1d099e2b7856d0ae21eec3de87671966138c133465b816e0f5a133c903119615b416b82c503ce22dc0ee874e832315bc2b98ca7099501de03b856f0ae6132c2b685710f761ef43dc856309160b64166805b03a6064401887b50f661edc3b38289049e32cc46588fd0fd2126c24e87a70e3e0114023863d0cb607ec1be840d0152160c2c285870aea15dc2bc85ff0b1e16ec2a7854902120af422280bb04ce1ad40a781230f1d32ce2b8856f09e91ede02d856f0ae6132c0e9819100621ed42b6857105a60b3465984f30f6e1ad406f8224996715bc2b984cb03a632c616982cd044d1ed62b8856d0f7615bc3de82d3059a137c27184e10ece1ed411780bb01be037435a865b02ea11141478147081a09540848cad8b3218042c641918ae215b43dd856f0f7a06442718cad0ecd06462b785730996074c2b8856d0f761ee416b82d30f6606f438f849d11fa13d44808cb100aa06423d9c56f0ae6132c02d856d0f72158c249848505ae0b1424c87b70d6a01c431e817903f60df426d85eb0af61624052808703d20db43a7808d0f651ede2b6856f0f7a158c2458485059a0b140ba8445051e153c303857b0b3e05140898277085e1e3c08c87b6996315bc2b984cb0ae215b43dd87bd0f72158c12981f9093a32c403886b5088a0a3c395854f08fa181426d85e78af2179a658c5710ada1eec2b987b9093a07e412980770ac6123c16c82d30c7a01f41be84db0bca15dc2f98529080a10343da865b01be0442657c067000d32b62b6856f0f7a15c43dd84e10f6a0b4c2b984cb03a60b3426f822f01be1ad414784450ac605d405d805b028e167c2bd86070a9a034c03b8c7f032315b42b787bd0916121416682c504ee10bc3c7853b0f6d01de2b78573099615c42b687bb0f7a158c24782d905a60b340c8807700221ad46578009022232b432d8767081a095439584df002608ba657c5710ada1eec2b987b90932126c64487a6995b15c42b687bb049e15bc3de84e30ac6123c16c82d3032201dc00886b502221cac206865a832315c42b687bb0ade1ef42b987b90ac6123c24582d905a60b34653800d0326064400b87670e3e04440a984e3049e127432d86b5195710343954ca785ae0b340ea4c9b8ae615c42588047095d)) (q (ReplayFast.packedGroup 6 0x7940588c670c7e197c051807700be1fc4080803510161c94069882309c61dac63484ca814715b42b885730fb20b5c16282cd05a60794633865f04aa103424982d900d602c431f856f0fb60a3c22280a305d2138427187c70ed6118c63e87ad0f7200dc3f8870500ba02ec3bd873485d3028c249806b09160d4c174856d0ae215cc3ec82d7058a0b34169859503ca319c32f8255081a0b64058863f026615bc3ed856310061cac4118101006e00d424c805d10a61eb4392873518fa04ac07640a3892601ac24583530ada15c42b987d905ae0b1416682d30b2a0794633865f04aa103416c80b10c7e15bc3ed828f088a05d42b1848f090a137c2e9854f0bfe15d42eb85f10a4a13f41fc87cd07ca0f9c40e87fb014611fa0f2c56d0ae615bc3ed8445051e079432f85710fb2103412a877f09be16542b182d3058a153c2ff85750be2149427e823f043e08dc11c88a88eff15bc2b685730fb61114147803108c6079432f85710fb2103412a8705017a1dac315c0bb0c551c160ba877e83cb118c2b7856d0ae61f6c147844502ea158c24782d903c9118e2b9856d0916121416c82c5022605ac382811708c51dfe0848cad02851d9e005800683cb0b4c08680bb03ca325a38bc7170a490ba62b9856d0032003c17482ed0f5a1f1c3b3877e8b9f15cc2b784ca8b2b173c2ba85ff0b3215bc2b685730fb60a3c22285710fb2158c16982cd0622153c2a6876b09be08a42b7856d0ae61f6c147844502ea122c24282cd058a02ec0a1827302261e8421785948eff15b42b9849305ae0b6403580b10c7e123c16981110fe600dc32f47678ae615b424782d905a602ec05f81110cbd173e2b7856d0ae61f6c147817500d615c43ec85630926123c24582d905ae16342f887670ed61dfc32f840d04aa041c0828031017602fc05887c70c7e00d401b87250f5a1eac0c1818f0e6a01742e783350f4e0f622e7c1f305ba0b9c03b83770b9d1eae2b182d705a60b3411781bd0f4f137c24c85288eff15b42b987670ed615c42b7848f05b20b4c08681e501ba13cc43847678ada15c42b987d90b1a1d9c32f848f05b20b4c086856f0ada15cc3ed85710fb2138c107806b10e213ec069876d87a20ada3b3c24f02ea103405e81048ebb05dc22280bd07711cfe08b8ca28b5716ac42947378b2217a42d2472782ee1dfa383c3f1047d174e2b8856f078e13ca2e8c4fd047d16e615e81070b72163e2fa858e8aff004405980068aef16e415e442d90e2200c080885286af0b6402987268243122c16c82cd0242053a035c5d30ada15cc035865f05a60b34216857f0ba2001c2bb8357045215cc2b8856f0ada123c24282d3058a08ec279821f01ee1f341cc8c9307f10d5e2b985710ade15b43b584f50ade15b42b987db0ae21f6427183568aef15cc2b6848505b20b4c16280b302d615da2e9c57300d615c416b82d3002600240d987b9096232222e8c56f0ada15cc3ed848b090a0b34162805300aa09dc217883b0f42165629d87d28aff10b42b6857300d6197c24282d905a60b14043816f0aef1c14078823b043d10b643085730ada0f7c432875c87bf0b5c16281e6855305dc08480a903e3163c2fa858483df1f1c06f876a83cb15bc2b685730fb615c43ec84e109c61f1c06e876a8193078445a406b85ae0b4c16682c518ce0024035800705b20b4c247810d0ade15b42b987db0ae21f642458485058a02cc05a80cd019603240b587c709f61b1c38284e11126045c21687d280d70b64169848f021a02ec2b7856d0ae61214162805302de1c140f286c700da01ac26541e582e6015402d856f0ada15cc3ed85710fb2158c1668445051e0ee42cc85750b6e079439a81ef0e4a094c0f882bd053e0a6410f82a90f4107be2b68573008e01043d6863f03e60f7a0f2c56f0ada15cc3ed844502e6016c1dc85990aea160c029803105ae0b14033806f0c7e01dc1bb80a903de07943ae43df8ae615b41bd81750b06123c16980a9006200dc1ef865e88c710bc3e944598bbe164a22bcc2d1165100e46088e503ba22aa01cc49f00710ff60598c8487730a3c0a34391816a0e82188c4e30e7d0c3e18787f911be0c4447140cf819e13841d3839086af236445b82d3058a0d5c43843918ae215bc279859486af08ec3d3412b85ae0b4c63c40db893a1d9a067c12b01b6033a068c3690ba9033e2b685710ae61f643d58493090a034415b80cf06e20df43e0864101560daa15bc493025b122c1a9412788fe03962c785f50bb103462b685710cc215cc3ec8493091e0b6416b83310f5e0de406780b10c8200dc3da87f8819f15c42b687ab00b60044072806d000e033c068876d09ce0d5a072c56d0ae21984203812d087a0e9c05d85630916121436480e5051e02cc05a835902da10ac3e784570fa9036e09685710ada04ac3d5843d0176124c24582d9056e1b24147839109ce1db406580db000e0ee4383835300de01a463b8053024d0ee6249848b077200c41a9856d0ae215cc3ec805b00de01a40a387370c8216740fa837d01520eee2bc8586877315b42b885730fb2158c249848f0916121419887af08060de41a9805b00a605b41b584630f810e462b8856d0f5604ac15b86c9051e04b421e80bb0ac6124c245854f0c0e15ec2cf814700b60d4a1abc8eb0ae215b405a835911f221c41f187ce856f) (q (ReplayFast.packedGroup 6 0x140c09440958462324c247848507f2137c02c82cd09160b640a982d3021a01dc07f8177012a044c2b985710ade15b42b180f7193202fc3e483d50326132a07fc56f0ada311409487d081ef1034124817700d615b42b1848f09163264222828f03ca02fc2a7849d093617fc30385750af617c42cf8525028a140c39887c50e421ea402e806307aa1ad4173863c80ef15c42b7856d0ac6194c32586610cc619740cd828d088a092c1ff87170a9d016604a805909be15c42b7856d0ac6123c245848505b20b5c16982cd03aa07bc0a98191000e02dc07f810d01ee192c3308663088a0a3c2a785ff0aea17c403b821f1926092c1fc865d03360ffc29240778ada0b641698059012a0b3416b81d503de123c0c88007021a122c0a980ff01ee192c0ba856f0cc61114147811309be158c2a786070af6167c0a280b70926061c01880b10982184c02f807681ff025402c82cd05ae07540c88007016e15c42b782d3058a21ac15188670462324c624886081ef03fc16682d703aa016404a81ef0322001c05b827509160b640a984df00d615c42b7856d0ac6123c2428101030e087c64980f707f21f443e786bd03ca02f424e876918d21c820c3c2cd05ae07540c885710ade123c24582d3058a08fc27a84f318d20e9c1ea81cb030e1fea13ac5710ade0b4c1628845107a213413a82a3843e08fc13bc187074e13ca13ac231046e324c42a41ef816631620f2c2551955072e18f804e833715c42b68c7283270b9c1814191832632ca094c0f710e5025616682c504ea025206fc69d0b6d035606a86c50d5a046c34140d583ca1bc408b879e812f207c4468135109d02562458485085e15b4049879f09160b3416c8151012a123c24282d3058a025c44b80cf110e107c445810d02d6216432c86f101e203cc10f87070f2d025e2b6879f090a0b64162811702d61bc2049c517012609b413788be812b15bc2b686cb0d8a1ab429d85170127233c13488dc80b3137c2b6848b05b20b3416280d502a2016406781cb04e215f404a819b012e037c04981290d8a1ab4341811b0a2d04a616682c504e215f42b685950f3e1bc413b81170ba622340c881ee812f0b34162827109160b640a8806b0ada025c151879309a2208409488908547122c16682d902a20b1413880970ada01ac28b81190f7e13444108129826a214204bc56d00d615bc36586b70d8a1ab42688128812b0b3416282710afa021c2b7856d012a025c06f82a30d961a0c36286ad0a76046c44b457d8916121421742a3859a0b14138859502ea15bc2b685630f4a1e7c3788445051e153c22e82a3022e18240b3857d0b4516562b681e50a2f21fc44b826b110509de2b6879f0de2045c443888b083e225a0e5c059019e122c16682d901aa054400084df0ae615c42b7856d0926121416284f309960d4c63e842f04ee174c1808091012a025c06f81cb0b2a145c40d8817101e20740df84210f3d145e03585710ade15b42b1848f05b20b4c28b811100ba1904321863b0c26126c20487ba8b2b15bc2b687390daa1ccc39f872e8a2f123c16c82e985a6043402541cb8ada1a440e581bf0d59072e03585710ade15b42b182d705a61b2430d86910d5a1a0c347817906fa07ec14c82e90d12118c2ff86050aea15e42db85e30b5a0af426d81cb04aa126424d81830c9606f402386b088c715bc2b686cb0ac6122c242854f087210bc36242e9893a094c14bcc5f09b507be03585710ada1e8c24e871a83cb046408a8702833715cc2b884b106020c740c8c49309160d4c0c8818f1965016606a805881bf15b406f8692825314ec48340df8ade15b43b0875919521d1a06ac06b0ae615c42b7856d0926122c24282d905ae0b341628057015a033c0a980d500ee0dd465984cb18d20db40f4827309621c7410f851701be05e40fd812900be205440c8235104904a603585710ade15b436486cb0d5a1a2435b869304960a0c14b849d09a2318206fc06b0ae215b432086210c4e12740cd88b281b3036430d80630c49036602f80610d21035624980570b6631f4249848506da0c02067c4930916034c1a980a387a216ca035c5730ada124c24582d905ae0b3403580a30d8e054c647815101aa002c06f80d901a6033c0038057056e02b418f804a819f0b34035848b05b215b42b980a30d8e054c06f80d30ade1f6c15b83d1019e1f1a06fc2cd00d6122c16c856d0ae6028c363815301aa002c0f78151191e15bc3ed8007024604a43d087d30a76242206ac1ef00d603540f2882281ab0354035856d0ae6028c36382cd09160b640a9856f0ae2037c3b684fa81bf15b42b980a30d8e0b34035848b05b2054c06f85b283cb03542b6857309260b5c16c806b016218fc0f7848b059a028c36381531006028441b81e500320d4a0f2c56d0ae60b64035848b059a028c363815100ae323c00340d58ada15cc24982d705b201ac058863f03de122c16680a30d8e0544647815301a6200c41180a1106e079402b8725006a197c06a800683df0b34035848b05b215b42b980a30d8e054c2b787db0ae21f6427084e303dd07962b6857309260b5c16c806b016218fc2e782cd0916028c363815301a60544647856f0fb615c43ec8c690ed6138c4018823014220dc02b8007002e0752051c06b0ade15b42b987db0ae21f6424982d905ae0b4c16682c50b2a) (ReplayFast.packedGroup 6 0x23441a40d38bbe1622036c1fb06fa029202cc16f02c61c2201fc03f0932137c2b7856d0ae21f742b9856300b2034c036866304aa103429485f30bea179407f86b5096103fe24c806b0ade15b42b187630c8501b601f8c9b00d9034e01f806d0ade15b40698c9b0cc5034e02d806d006200fc24c84df0ade15b42b887dd00d6158c0bb8255081a14a42f985f50b0a034c3bc864281a715c4036803f00b215cc02284b080db01642b7856d0ae21f7426f82d905a601b424781110cc6095401f84990ac6103429485f30bea179407f865501a60bfc3e1806b06e201b4659803f093215bc2b6856305a60b34112818f0e7207d426d40d38ada15bc16c82d300da123c08886630ae2034a07fc0590ade15b416c82d300da123c088866309260cc42e980fe825715c42b6851481ff123c24283f701b715c42b680d38a2a15bc2b682d3058a033a02cc571007e15cc257403f80da15bc2b685710fba01ac16c848f05a6034c088866300b215bc2b685710fba0b64169806d091e034c0888663081a0954166848b007e054c02d814f00aa137c035856309260cd41998c8905ba174c0038121024a1c243eb80fb09fa149427985150be20b9c17f86010f7a1f0c2e58375086e0cda069c2cd00da122c16c803f02a6053c02a811309be15bc2b685710fba01ac2b1848f090a0b4c0188009000e048c05b8121024a1e9438487d7021a03ec14c817308ba198c27e8255081a149427985ef07aa183416e85a101fe05943d880f3063e066a04bc64300f3036c394403f8ada15bc03685710fba01ac16c8493091e0b4c095803f02220cd433180598f62126c0f2403f825615b42b780d30ede1b2c0ba806d09be15c43ee806b0ac6124c24782d3058a00c40e58255081a01e424d849d0f621ca4197803f008a0164321805b03f60df405485890b0e177c2f485f90b22149408384fd012e001c1ab870901e2090c3c4409785a60b34002807b031e089203cc56f0ada15c43ee81cb081a0954018812b0d9605d403684df0ac60b6424282c5109e01e429480bf0bf21f2c2ef8593020e025c004813f000e02dc1cd816b111a1f5c08b8708827f15bc2b6835700aa014c384874f1119025e13a856f0ada15c43ee81cb04aa1b2c0ba84df00da04ac03c88e3109e124c2478059012e207c19788e9016e04fc3d883090616015c61942758ade15b42b887dd09be072c12a840d0ac614a42fb85e90b4a01b401880d30ede01ac16982cd0e5207e40d781830449072e2b7856d00da064e16c848f05a6072a03cc56f0ada123c24583d500f21f2a095c56d0ade01b426f85710fba01ac2b182d9091e0b4c16e812b0f62064c01880ff04aa072e0868662832701ac2b7856d0ae21f7424d884f05b2123c16981110ffa06460e58662825715b42b780d30ede1b2c03685710fba01ac16c8493091e0b4c0c881110666198c02c801503261c7c0958729093a079642787fd0397040443641938ae215bc17384f2832315bc2b685710fba064412982550e52011c3314191863e00c42e9806d09be15bc2b685710fba01ac2b1848f090a064c331840d0396127439480450c8607ec1be81e50a4a13f41fa87d104ea1ef417387cb017e21340c8884884eb05d4221805f0152162c2c385c10bd217842c8847f07ce041a0f2c06b06fa07ec2b7856d0ae21f7420681750be617e42fa85df0b0a164c054810900be02fc3de82e70f95072e2b7856d0ae21f740c98663081a0c7c01885d302ea01b426f806b0ac6123c242884f11ee14a405f85f30bf21f2c2fa85df05ce17642c987bd020e0dd4221834503370fdc3e84193863e00c42e9817509be15bc2b685710fba01ac2b18043008e190c39481fb06fa127447b88e90322148c2f984f30bea0b9c2c287bd00be02a20c8c56f0ada123c24284fd07c20fd43e840ff86f2126c2048c4681a7083c65940cf847e033a051c055192101e642788e3075e23da037c8f710da0f8c3e8406d80de03fc0058c5d187e01b424c856f0ada034c05182b7012a016c05d85710916121403c88cb06ae01a4365842b0e12190c0c887d680db15bc2b6806f01a6028c036833f0ae21f740358493091e0cbc3d8849b11c616cc1d382e481ff01bc036856f0ada124c24780ff06661ec4187812987a2006417940ff80de01b405187b4819f03fc3c4406f80de033a03cc4f501c213ca037c56d0ade034c03c86cb00de00442bf8129000d0646035837d03f605e42b7856d0ac6124c242843b022e0504443859f0b32177c30085eb0b061364052835f010e0db43e141298ade15b42b882d90916121416280b5085605ac3eb8709022e03ec13b888a807300e43d8406d81a6016402d8095025201b403481910ade15b416682c5012709c404987a48323137c03585710ada158c16b82d303221b24348861b03ea0a340bc837d08c617fc30285750af2160c2f185ad01521d8c0e78031093212740c181bd0d11064605d84df0ac6061e0ba828f01ed03ee2b7856d0ae21f74247848505a60b141fc823f0fa2087c28180fb10e504a62b8856f0b66038427a40f7888a32541dc409580aa15fa02cc5710ade01640698ca1056d016602c871d043d01de007831f05e1016602c80770ba615bc2b982b7099501de1188c9305b20b4c247810d059a122c0a9805909be15c42b6848507f201dc04a86c90d7a)))) (q (q (ReplayFast.packedGroup 6 0x1f9c03585630ffa04240fc85930bbe17ac26d4069807200f417b856f0ada15c43ee806b0f620de424d840900d20c542e285e90b221e0c3f38071017601e43318255021101e62b6856f00f21dbc01c806b0ae21f743d8849b00d21e0c03887e706f2102401e82f7062a170c2fa85d90ac60b6424282c501ba035c0b7886d0f961b2c3848163087e11fa03cc06900d615bc2b685710fba1ec424d87830ffa00e4038800b01761f9c01f88fd113a0de4204803d05ee0c542e285e90b22171c2ef85bd0ac60b64249848505ae0b1412784e5043204243e58663019a001c0b7886d027e1c240b080ad057a07ec3214071807e23f444e856f0ada0b4c16682a280d315bc2b687b105b2124c24782d705a600c40578643006e01660878662808720dc4198521107101061e983ad0f9500e616b8039058a07a42b6856f09260b5c16c80af0c8612140344039807202ec0c1856f0ada15c43ee806b006201040fc8071008a010c3948663093a094c02c8177081a1cdc08440718ada15bc3218493090a0b5c16281eb00d30db4046405984a606ba020c031030600f417b803f0ade15b42b887dd00d6158c16b82c50f620de424d8409062a22842e385df0bd61e0c41980410c8607ec26c88b303c6066a020c7830ade15b43d88039002e0b6424982d7015a0164020801705e60bc4034807501c20662020c06b0ade15b42b887dd093600fc247848b11c60f4c02087ca80b31e0c035856f0ada15c43ee87b1093600e400b80b5000e04fc436404180d615bc2b685710fba126c16f83ad0f7a23dc0348c428073060c01e803f0ade15b42b887dd00d60b6424982d705a60b3401c8643015e02b400680410f62126c450807105e201d41148198808300fc2b7856d0ae21f74035831f065201140388729093a23f201cc03d007e15bc2b685710fba01ac16c848f09160b3401c804102a61b2c02c831f06520f6403887cb11fa214c41180c3093a01743b78729031e1ce202cc2d90072003404f848f05d10106018806b06fa07ec0bc803d05ee15bc2b685710fba016c054858b0b0e17042f485e10b92164402087b10936102418a4041806200f401f856f0ada15c43ee806b0ac60b64247848b090a0b1418f832907b21f2c202804100e220dc47e88e7093a0ecc394847f008e198c12a8059020d01c62b7856d0ae21f7401f848f09160f643e582d3059a04c2020c853108e16ac1d68c3b109900e601e803f0ade15b42b887dd091e122c16982cd0072016c00980410f6201c44298079063a0f640e5c7cb02631394050c2290edd01e601f88530ade15b42b887dd091e122c16982cd0b5608a43b784e50f9630ec1eb40718ade15b402d80410f620b64169848f0222198c04f803d007e15c43ee806b091601cc36580bf0f960f6418e807100f101062b6856f05b20b4c24781110cc600fc2b887dd00d600dc098880303ca1fca01cc56d0ade0b64169848f0222198c0c1803f00d6122c166815301421b2c05f80bd0f961dbc1ec804100ba017c39c87bd031e0b9c39486550071010616e856f0ada15c43ee806b05a60b143f88131006a1ec439482e71022173a01ec56d0ade124c16b82d9007a02bc02040a190161fcc0508828826310341be81fb02f2126c01b80a9062e162c2e085c881ff03c411d878880e700fc2b7856d05b2123c24582d3059a02ec088814f0cc6015400380b7026208a43e580c10edd01c605d803f0ade15b416982cd0d9602fc05e87cb0ede0b9c117818f010900f62b6856f00d615c43ee803d09361ec424e8729008a0102033c03f0ade15b416982cd10a608bc420876f04262112032c03f0ade15b416c848b05a60b3405d8153045e1b2c05e876e807b15b42b7803d0083072c321403d808203fc19681f9006200fc2b7856d0ae21f7416c849305ae00f405680450086016c394866304a605dc206807300ca1f2c033873900e21b2c05f82b702120a1c2c9876f0bbe32c42d38183035d019e2b78573038e132a032c56d0ade01cc3de85710fba103402d803f091e122c1ec83d3017602d4003806500ce1b2c39c844305161c9a039c56f0ada15c43ee840d00b600fc247848b00d201d403980070e721b2c14582b70f960f6405a83d2856f02fc21f872683eb00c401f856f0ada15c43ee806b05b2124c247848b05ae11f423d837d06ea190c3de80ad008a010c03a807300b61ca433187390d96094c1458727017e07d2151c84f045e086c3b741f980d615bc2b681f903f61ca4022864283cb00fc2b7856d091e122c16e83b703c9072e249848505ae0b140e54275807e15bc2b685710fba123c24582d3059a08bc1ec82438ede13943e540418ade15b43d88031007e0b6424282c502de1c2402086630f0623f4419886d02c6090a020c56f0ada121416282d902de1c240b9806b0f620de401885730ae2158c07f84b70082190c0fd8275014e09de2c485df0bd61d8a13ac56f0ada124c242808b06d61f0a07dc23b0a3603ea07fc56f0ada1214249883301fe23a2121c1730ade15b42b887dd081201ac24d8379007e158c247848b090a095407987d107f613f429385f30bee17e42fa85e90bbe17642e2859308fe0c5c08483b505ba07d605d81e587b21f2a0e5c36f03d602320cdc1eb0ec103fe476836b06ba1f0a046c56f0ada1f0c035876109a215bc2b687c30ec2) (ReplayFast.packedGroup 6 0x14c2b7856d059a0b142bf8092807b016401c8053010e15bc2b6806b05b2122c166803d006202ac0038643008e05e40fd837d014e1b2c2c0814f02460484092860d02261e9438487d70b420a6422e8166807b00fc16982cd0ada15bc247803d09160f643e585710fba04c42b6856f05b20b4c24781110cc600fc2164059807a0024009801100f101062458493007a0d4c0204047807a00fc2b7856d091e122c1ec87cb008e02fc0c940478ade15b401f848f007a122c1ec87cb0ae21f7416982cd0262214a020c06b0ada15bc3de8375008215c43ee857305ae0b3416284cb03aa011c3218059008a06c43d881e70936115c3b04059807a15bc2b685710fba01ac2b98729096212740324047808200c401c80870ade15b42b887dd00d6158c16c848b059a05e40fd80a70b12161c2ef85e90bd616443b1849b093a1ec4394804718d2198c3b78255081a042405d80bd02a61b2a020c03d0ade15b42b887dd00d6124c24780410f7a016419a87b10936019647688e30686207a02cc4990ada15bc02087bd09260b5c16c80b10c8605e401e8039010e01ac2b182c50ec617ac2ef81e70b121d8403684030686230c45781dd11dd0106249812d007b00e4043856f0ada01ac2b985710ac60b64249848f09160b5c16982cd007a1264021806500b2014c02b81510d9605d403780b10c8607ec1be87630bd6177c2c480a700da017c3de804100ce04443318037017e1ec463887ca808315b42b7848b0072019402c8057059a0b6402981510d96124c16b85710ae600f403780b10c8601ac0ba80870ac612643b185eb0bbe1624036805d0e72017c3de80050086123c02084b118e231a4075406f865a12ba033c03900ca0164029880b007e214c2b7856d0916015c16682d902a21b2c01e80430ae21f74249848f05ae0b4c05881110fe6190c3318035006e017c02e87290f621ef439c8c7118d2090a032c03f0ade15b42b887dd05b2124c247848b05ae0b4c166800f002a006c00c8153016208bc08886cb0c861dbc33180bd10a61fcc27280370f960bac3d84059800e00f4021856f0ada15c416c848505a60b1402c80b501660d640b580fb0e110166032803d007e15bc2b685710fba0b6424782d3059a0104429832d0222198c02c81ca80cb00f42b7856d05b2123c24582d3059a02ec020832d0222198c02c87cb017e1b2c039815280b300fc247848b07ae0e6406d40418f0600f601c8087007e15bc2b685710fba01ac249848f05a60b3401e80590f961014020849b093a1ec43948333008a011c01881f90c86198c0bc837d014e09542c385e90b22042405d80c101410106020803d0ade15b44748065109e0064033800680cb15b42b780590f9615c43ee803f11fa1394315876e80b3010401e805900ca01bc038801b000d01be01e805900ca0104629406591d215bc2b68065109e019e05a835900dd019601f88fd0ade15b416982cd0176023202cc041007a00e4043803f0ade15b42b887dd00d6124c247848b093612743d8872906660b9c1758045006207e402387bd000e190c331837502f2095420680a70b16161c2e085e90bc2164408480bb07ae0e641cd87d10fae10dc6404041807a00e4043856f0ada15c43ee806b05b2124c247848b059a014c02b81510d9605d4033849b093a1ec43948333008a00c40fc80470c86198c1be8255081a029c2c385e90b22042405f80bd00ca1f2c3b782e7031e173a01ec06b0ade15b42b887dd007a1ec424d803f091e122c04f806700360bcc003804103de196a020c06b0ade15b42b887dd0f62126c646888d11aa15bc2b68040807b15bc2b685710fba01ac18f803d093a1ca416982d7037500f618f803d05a6025c2b7856d05b2123c24282c500ce07bc0b5886d00b215bc2b6870905a60b1407f406791aa00e42b7856d059a0b1402b8066812f1ff42b7856d05b2123c169884f02220642046c22911aa08543b7406784e22234020c8c704d21e9201ec56f0ada15c43ee806b05ae0b4c0de8729093a027a01cc56f0ada15c43ee806b05ae0b4c01e803900ce01040218833093612743d88729063e06f2021c5730ae20c74257404180ce00f401f856f0ada15c43ee82d909260b5c0208c3b0086023432180af06521e0a046c0670fc601ac2b18499011a016c13b806c8083019c417803f106e15bc2b6848f09160104418408d807201a62b9856f0926122c16b82cd0119019e01e82d9091e0b4c03480670652043c2b7856d0cc615b42b7849305ae0b6401e806900ce0ca40578643090a0b4c162816f0e12022c3e182ff0256033a03cc03f0ade15b416c848f09160b4c166822f022209d41ec876f0cc6025c429406780d200e401e803f0ade15b42b887dd00d6123c24582d705a60b3403c822f00e21dbc24e8729037a0c7c023806707b2198c04bc0c10f9501e601c856f0ada15c43ee806b00f21274615872880f302ec034856f0ada0b6424782d300f2198c04b810e80f315bc2b685710fba103403c409f807e23f444e856f0ada0b4c166822711aa084c3b7409780d200e401e856f0ada15cc16c84930916121416b82cd058a0c7c005816f10da1c240aa888d0166001c09f808d83aa1df203cc03d011a00c418f81f500f1023601c856f0ada15c43ee806b05b2124c16b82d3015e06f404b40798ade15b42b887dd04aa)) (q (ReplayFast.packedGroup 6 0x33603588ef019a106c19d40cd80d623bc46482d3059a0b1413980eb0b6e08f4066403980d6232447780390ae615bc19d80e5038100e601c81c481cb071c2ca40d78d3a07b2057c1b30ca901ae03580af0b4a035a057c06b118603742b8856d187614542dd88c480d70b34162827300d608c446d88f304d616d4284406b89fa0b4c162823f09fa1554072821e80870b14169838509fa08fc24e838500860b3416282730ae2122c242806b119203ac46b80cd04d610a43b985d30a42240a035c385093a010c27e80dd0aaa035c03580af03ba14a224ec38509fa010c2b98571120e237446785a10b5a22ec0ee873d0e7612742bc45a18b420e1606e85a311ea21dc1c2801f1011168e16682c504e616f448288db11e6233413588b903ba14262d185088b7b03742b8856d187614541ed8231118632d44624231992608c42db858911a116de06e8c930ada15c428a83db046230ec65a858911a5010e06e82cd058a09cc02185710ada23b446389010b6e23fc61d851511ee16ee1ed8cb48b6f037402188d5120209ac47688fb0ada15543a385b5815e1422294c2d705a60b3416288bb115e2294284c5730ade0ce419e833f0072142426545078a421554283406b808615c42b6875f00d60b5c169849d09361c54294874c8b67008440445ad9176243411a88dc8b4715cc2b685a30e8d16ae0d98329095d169646785551199168e26687428b430b4c16285d08b3f195447d459983ba07022cac33f0995164e2b9856f067e0d0c26581d3104116460d488b48b1707240c4458984d608322c3c447085d15fe00d82f08afb258c00f8ab28af70c1c181457983ba068a2bacab90ac7007c4b44561964e008c4a3455f9756157601189608ab727440298a1e8ab326ec0298a068aa71a7463d454f874e106c1d1454d80562b822a5c02b176515261ed83a70741151e0108535805624fa16dc88b11120b6a299c521094914c611a8208834708d40d14529863e06ea293c3ad14e51496010898a8a47008449e451b86aa30e228bc021130114260e381c286f310841bc4503964e02cc53644f580e2259400f8ab4896706c419484b289bb0e4c18383db0605136e5e483ff805a2ae20ebc32d07fd02160eb81c481030214000808089b309640b1438580ee0c7c19f8384848b0c7c1814241848a0b0412044d784d23102268c237041912de11b8c4a896300ac4d4449f863a0bc223fc3c705e911f6183838488a311441d14463802a0bc222bc3c70742114600182f4887b0c741fb830106aa0ce41ed833f07ba0bba1ebc23707ad10b65a383d716ad10ae0158aa28813003c18f82f2880b0c641804403863a0c021ffc00f05e50fee01683f9804624d21fbc31d06050fd65b683e7805a2a721eec3a707250f5e109820887a7006c1dcc421076b0cec1ca83b3867e0e9c17a439b8a4213a21ccc01b06ad0e16188830086f30c24198c33d07b60cc21b8c42118b60c021b5c21104110d761d7839286b3015400a800686af09a41a2c20b0386083c0e38198866f00b4558433380360bd2198c35506090c461aa8338861f08dc55d430b804a2882184c421072d05de2f381f482eb0f443fb416d82ea05b201ec177007903de0ba80f685d7159c39542b7880e0ada174c17507b9027e203809e80e7159c039429d8ad20c4212bc571053908ee12b823a85bf15c440942d98ad214a20a2c1750289050e0ba8142828305d40a0414782ea051a15ec5650ab10a8e2b2855a82f3159c2a440a982f202a2052c17901490a262b584da821305dc084410582ee0412081c1770205041e0bb810684ef159c2a542758ace153a138c5670a8d099e2b3854c84a715ac26b424f8bbe171a123c5e90b99090e2f485ac844f17d42e142198c02172a0fcc5e108fd07d62ed847e83db175c23f41e98baa11fa0f2c5bd0579076e2dd82bc82cb05cc0b240a782f2029a0b4c17302d102362b7808c8397005c62e406d82f201b20cdc56b0ec5064e0098c9c8163060405840ad830202b20a8c17d02a105ae0bd816a832315cc26e410b82fe042a086c17f021905be2b8853482cf15c429941638ae214c20b0c56d0ac1054e2b6855e829f15b42ae413f8ade154a098c2bd08fe31d42df412d8b6a0af2095c2bd0b8216fa092c02b154d048e02980ab00fd04860e0819d0311044620f833c81bb21a4456886901b9043e290850881c315cc2b8870d0ea612743a840df8ae2037c070871309361c2a064c0c903b6078c46440c98192229a066c0cd007215bc10f80cd0a721e0207fc5550a8503ee212833c81db108c1cb40df8ae615c406f40eb916a235c119886e81cf07240e140e598ae21843db82371151036e2b9857101b5038624e849f0e95037e3ad871109421d2206ec02d10c1036e3ab870f093a1d5206bc8cd05ae0b1416982cd114a099c45e40d184660832067c55509a903362b7821f0ee214dc3ba40398a7a14ec01c40c3861a0b82057c4d309a201aa050c4250675027e0ba80bf04a2042204bc3850892125a049c56b09b1023627884510aa501e62b7825d09da14c2039c28f0a9901c600787b280df03b400180e680cf11fc068816880830a242b381ed048e037c020406589921fda02cc017032d011e0bc805f0886051a020c567087a139c2a7403f816a0f2c1d1403d84aa103423f80e5020900e6020803d0072) (q (ReplayFast.packedGroup 6 0x5fc0be864509d613b403786770cd6030442b415382f605f403185a101aa19ec14c852909be05c4132852304da13ac27686b90d2e09340608c7b0b6208720a1c17b02fa1afc08a86fc807705ec0be8063090e0b0c0a980d509220b440b38529030205fc25484a700a20b340a18035007618e2166c17b02fa1a1c08a86ce83ab04bc0ea4243806a0944054813b0255075624882d102ce0604318817f0cae12a42538719028b014401a8143900e20142aa87fe825f125416a852b0321036603180d90f3503ae031817b02fa03aa06cc17b02fa15ba042c06302f605f43b886dd022e1a6203dc1c90319018e0bd817d025e21f403d817b02fa04bc44a848705961234161816100c604fc042408d87e20e92042c17b02fa04bc447888104d60b340ee887a80f705ec0be812f112a05ec0be812f110209ac042406380f6018c0bd817d025e03640a184b90976023439640d982f605f409780d91129050e0bd817d025e1e7c3cc8885111e133419e407b82f605f4097807b110105062aa850a80f705ec0be812f112a01ec13581c280f705ec0be812f112a09ac03182d105960b5416181c703e605044068885083a107c16d803f107e01ec14581450b3a090c0b281ce80f705ec0be812f107e225416882cb0d5a14dc355807b10f208941088694828305ec0be812f011a01743568537097a1aaa046c1c7030205f4040880d00c20174350406382f605f409788950b46018c440818102f605f40bf826b0c3a184430b86370c52117421d82a7017a0a1c0a180f10419018e165848d02f605f409788950302168c29d813f00c61f940b882d502fe0234440826b0c3a188c30886170c5e117426484c50876101c05f85a50c6620fc1ba822303da0754631805b0281168e0bd817d025e22540c0863101b309ac440406382f605f4097889505a20604165848d05aa0b0c29d813f00c621e4442841f05b600fc41f8881044a09ac108862880c705ec0be812f112a060429d81c700f620342d185a500c6036429e86168b4b18b429e863c8b47060425e853a80f70b2c0bd817d025e2254168818105aa0b0c2458013011a01ec4428005083e0e8c16d453b8b4614ec29b86368b4718d429e86428b3f06c40ca44af8a5612ba2cbc41f0675036e06d853b0a721c0a06dc0db0dd11656149878f0b2915c62b8837d03f604c40f28139027a034c22c806d02aa04122b8c1fb0ae100f60fd840d04aa0a3c01e857182be05740ac81e501a611642b8403d851e11141be81fb081a095409881f902b6055c3c7806d026a00f214fc17b0dd205f4153829f01aa143c3b8459388b2034c20585968aaf12440bd8251049a1b3c36d84ef04c1143624882d102f6183c30482bd09fa058c26f84eb0b3d136624382c30a1a054a157c50f01a909de12881f7006a079415780d30b25024e0bd817d022a143c06a81810c3e0df4140849105a205c403c816709b215b4380849909be242c13b86050c0e179c2ee85570125143e24382c30a1e054a2d0c487058605822cfc2770e01165e01b837b0b2b04242c9c13501510abe01a81f7055e04222c8c4ef0d7115e60c0817b0c3a07ec375457782f605f437681170d510b4e0bd817d05a515ce0bd817d02fe191c08b864c8ae301b409a81048adf1b0408a86fe8adb045422287008a5305ec0be817f0c9e0454324452382f605f429e853901d5146e0bd817d0a6e0b4e16986ee8a1300ac01785228853133c21444fb84ba13bc0b74201840202c2267c30307020c12148c291044912761e487f6892f0ebc1ca449387e20c120b2c2110415050e0a1816506d2165a157c58f0aed09ee15782b104f6051a247c18102fe069401a80510fdd122e00981d3033112161948300812707ec1be809283e30954206810703e2029a231c4230729105620a840f06050a5614a808c80cb019427d4429866a0c0a01cc4670071104e20f839488230e240c843df889e09e21eac1950522065a1c2c47102c100e6208803887070d7c19e4353876e0b8a16fc491030212340bf8049001e002c1ea41fd870607f40c842d78826059a130c26105bd0736222869d18c631bc133814504de073215fc419021909ee6568104812f0d3c23140398072025a13cc039092d08b613c82bf04f508ae11682c7045503ae075870085a7045c35542cd8e8a1d1c29b8740858b09ac105423d842a0822118c6b30dea04543c6421f8cce1b4c08c86d0809702ac02541b587ca0e4a0c9c01b0329062619e8355189e0c12091c233041103ae3ce81150d850396004812281c310841ca40df875a0b8a06ec1e10389036e29b86f0819b13f415e40c98aaa1412057c26b038901ae10d818a80870724226403987be010c06e85730ae20b5c16980390b56195201cc0430072228c467806b01ba15cc2b8856d05ae0b4c48088bb036a07740d480df0e22133c38a84cd01c20bfc28a80db09fe2432021c03900d6233c02180af11ea15cc2b7849309160b5c16988bb03ba07040e384cb03260cfc1a98195004e0ce40dd851b107502be32a81b10b6622ea035c907007301ac477803906aa02bc44f80cd0312071c06440cd834a16442cf40c98ae615bc265833f067102be01c835500d623bc02188e50b260ce2034c343067100e601c804300d6239447780dd0926123c16b82d3019220d418080cd0b2601a461c80af0669) (ReplayFast.packedGroup 6 0x1b60bf817d00761924126806d0d2d011e01e817d00761a94031817b0cf60a640c08619008e11d404585a101aa029407b80a70b02036c30580cc81ef05fc0be8649030200cc30c40db811605f401d86a501d60a0c2b3817b0cf60a640bf864909220b440b8858301a61a740f2817904aa137c0b180d8814b05ec0be8063011600ec33d815510e9011e07580470117121c161817b02fa018c075803b0d4a14e405f404782fa00ec35282830ace00f40bd867b053205fc324806309220b440b882670bfa181c304860b0256092412a824d0d36036434b850f01aa119415e85dd09fa101c2c88162807b05f401d86a502f6060430c806306ee0df411884b9028500ee031803d008e022c01d817b02fa0a6c049c5a101a9022e0c0817b00c600f408a861f02fa15ac2b381430e02130c26286f50102017c3f04047830205ec031803d022a187c0be81f303f6087c25d8142807705ec031803d022a0a04294817102fa0b2c246803b08ee11e42008407081a102c37d86f901b21bcc26c855701aa04ac286852309d604fa01dc17b00c600f408a852902fa011c1248255049a1b7c06c86db0a1e035403680eb0ada148c03986070bfa182c045845f0df6144401d80930285022e0c0817b00c600f408a861f02e217741be82bd028613f401d406d85961234276813e808f06040bd8063007a045430f82810a5212440b8817d092a076c63d81e50bce11642c986f3008e09dc036808b026215b42218139087e08c408486f9098600c41738143066a126414b408b80c600f408a817b0d9e1bcc24a82d50116094c0a184ab0321022e043817b00c600f408a8487092a0d8c1b686f680db05c401e828118f6011c095860903b60eec0c0817b00c6045430f848702fa0b0c07b80a508ea017402f821f04621324075826702c2036a023c18102f6018c01e81150c3e0a040be837706fa08c40a184c3098e03ac10f805d039900f6031818102f605c40be849505aa05fc37486570c6204dc023803d00da03642b4840d0b420354153857101161e6207bc1db02620eec09e80a4817f058406a408b811612640c8408b8ad20bac16c879d0bf6131409581f30e5901b601e8047026e0604318817f0cae018c24882d102e20a7c03687eb02de126414b879904ae129c38c8051006a2002036c063053e00f40238137030218c40bf865702f61ba40b8817d0b4203542b2806d0f3207ec2b8812b08f2101c304879504ea13ac3ce406d82f605f403185a103aa035201ec047026e0604318817f0cae05ec374806302e205f415d824904aa093404280d90eca143c06a8465007a13b427780eb0f2a111420380bf04ea03dc303805d00be1774396823106fa131c3cc403d82fe195c12a80d904a21c6415c849105a20b2c24682570f3204fc01e80ea808f0b2c24684df008e04fc3ce4047830218c4023872d00ba07cc0bf865702f61ba4031844501160364206825500da02ec174815704f501b604580d909c21e54271876502fe195c12a806d030218c4023872d00ba07cc26f813700c6124416882cb091a08bc1ec818305ce073c3c585930b5d022e26f81810c62011c39681f3007a1e642b3813702fe195c031849105a205c40b7829f04ae129c38c878b04a2164c0f2406d89be060431880470e5a07cc01e879900ba05fc32b849105a205f43c6808100da03640b78257094e123c38c406d830218c41bb80470e5a01740f984df026e05fc32b817b0dd2018c24882d10596123427184e1081a09543b2879500da02ec11783d903060b74636406d888a159c174815f02d9011e26f8137030218c40bf865702f61ba4031849105a20b2c03680eb0ace111402382b903ee07ec38c879904ae131c06c878d09c610341bb805f0eca063c11780bb028e05b42cd81590b1e0412023c06d01d60604318817b0dd2121c24a803d0f32131c3c6837700be011c1dd80a5010e022c09d4047830218c403680eb007a1e64263878d00be04dc0bf865705a20b2c2ce80470eba02ec1148764807b11142b38137030218c40bf865702f61ba4031849105a205c40be803d06fa03640b7829f0932066c2f585ed0bce034c095824304921c6404282610a1e1e2c06a840b08ca07d2036c137030218c40bf8657098a13243cc878d00be110c036859d028e02ec14380bd0ec90a1e16882cb045101b60c0863106fa07ec24384950776091c2f3806d068e094c043835f02770db43c8413780c60acc15a828b02760a1c09b828f0e5a1d943ce84c50f320b340c0863106fa05fc32b849101520aa40698407081a17ac3ca80d90512126427d42cd830218c40bf80330cad035e13a837701ad0a5e0fd837d052d08660be81810c321a9403181f303f61a34262814283db130c28d417786fa05dc0cd414586ee017c0f68219068d01be0bd817d00c6087406081170ae605fc27584ed00de1b9c05f82cc8183018c10e857309be05ec0be817f0b4203540a284eb09da01bc351869501820b3642b8425109505160bd817d0cde0a9c22e81810c2e15cc24882d102fe0b4c28d843904e217f4302860b0bce0af427e81670932066c35384a9094e0514342421d89be018c24882d1030205ec0be817f0232046c30a86450b42035429e845b05360874340828302f217f4302860b0bce0af427e81670932066c33e84a9094e0514332421d82f6))))) (q (q (q (ReplayFast.packedGroup 6 0xd4342806d03f207d42ee878f0526091c30380370d16018435084c3010a022c1694037810e06040be86170ae6095420682d105960b5426282d3053a1a540c7822f017604240188037037a12ac34f4061830205f430b8491092a07cc03080a9069200c401b82dd0d3e12ac19a4085810e05f426384c30d1e099c169406d8076018c028811702fa00d434281810c2e0dec34f84ab00d900d6031803b022e021c0c0817d0c2e117401e857304aa10342b4848702f605c4161808506ee1a8426182d3006a022e29b80be806b045c0be81810c2e05c42b9845d010e02141bb86a109860b4c263868f006a07dc02e826702ae180c2c78106810f05f421c843705a6130c3504085806a07dc037c07903f21e3c053405d830205f430b817108f60ddc35084c709861a3c169812b0c12099a028c03d00c600ec2b98255081a12440c0817b02fa123430e866f087601bc36680350b420354028808706ee0df437186eb098e087c145805d104e0adc393834f0f0a1b9a037c17b03021874031817d00de15e40f9821f098e1b8c1bb85a100a101be01d817b02fa19bc21d81810c3a00f4031857304aa10342b481710b42035422d80850dc201bc043805106ee0df41b986e30dd61b9426384c303fa087c16986d70516099c152855280a3018c01d817b02fa0354043845b0cde10ec01e8573081a15a40b882cb091a17743038050810f0b2c246813f0a3501be0bd81810c3a05c424c84ab00dd021601b837b00e716540fc406f82ee1baa036c49505aa0642028c073027e0b4a01ec03b00c61244168818102f605c40be817f007a045c21d81190c3a1934376806d00de09840b782570dc2126402886eb0af2102c2b5819b0bd6164c2ee824908b60abc042406f80da00ec031803d022e05ec08c86ed092a0b54037857909520642037c4df007a018c01d8119022e05ec376806f05a60a3c21d82750c0a179c2fe860b02fa168406a851b08b601b40c0861d09220b4404382b1057a13f40b384990952014414486ea810f137c01e80630076046408b817b0dda01bc169828f087609d4304817d0b4203542b2817b02e20b54161812b054a079c36b406d8076018c01e811702f60464376817f0c9a060430e843b02fa1b3401a806d09be168403780d505a6146c1478275100e180c2c7809f0dce13bc36c80bd10ae00fc16f406d80c600ec01e811902fe05ec08b864d0302187401a81f70dda1244168817d02de014403680a900ba017c10f84c10dc501b60bd81810c3a0b44248816f00a212640bf864d006a07dc128848d0b0a034c2c782270bd6027c14486e70dd6129c370840b062e1e1c084405186fa0dec37584a70dc100f601d806309220b440c0817d00da03040b7803d010e15cc30b805101160df41bd86a7094e1a7a045c18102fa185c342803503ee022c0534051830205f430b8685006a07dc128817b0cde0b44248816f093205c4165815502b60144353856b03360a5c2f585ed08b216a408181af0176060c10b822f0d2901460c0817f094e01443fa408b830205f430b8685006a07dc128817b0cde1174168849102de12640b8848d02fe1614069878f0b1e089c2f582890d4e129c028869f0fbe102c18b81f902120b7421a80bb07b21a8a043c2d1092200ec060816f0932018c0c0817b02fa0b2c0bf811b0c2a1914332825103ee00d4045867d094e014433887ff1002102c1bd80a50b4e06bc0d68183010e029c2c2858f021202ec10d822f0cd5021e0bd817d05aa0b0c04381e303d619a2052c17d030205ec30a837b02fe19142058487092a034c12780a7062a021c17b836106de19d2045c17b02fe05f4031803b023619140c08615006a07dc128837d033617ac2f680d30b52029c01381ac807b018c01d806d05a21244060816f093200f4130808b030205ec0be85730c2e19bc353869f03f60df40cd80370bd6034c04480a681170b44248803b018205bc24c8063030205ec0be817f02361854322867d0ce207ec1be819b081600dc2f580d3049e029c014831480db05ec0be8577023619fa01ec03b09220b440be803d0d52030412b403d8076018c24882d102f605f408d867f043a095a01dc06309220b440c0817d00761a9430c803d03ee07ec343814300da036412b84a9025e059a036c03b007a018c0be86a5030218640fd814300da07dc34382b902f619ec0bf864905861034045810701e208ec34d408b807600f410c80eb02fa060430c81f30d1a018c35281fb0286131c3598441056a163434e808b04cd01e60aa815d024e041a036c17d030218640fb868702fe192416882d5006200dc35784ab0375011e20682550b7100f60be8181007618640bd867b0112011c01e817d00761a94031817b0cf60a640bf8649030218640b882cb091a01b4132813f0b4203542b2846502a6036412a812d03b60da41dd8169003e029a036c17d007605fc32481810c3200cc023803d02fa00ec352817b0cf60a640c08619092205c405380d3014a033406c806d00f21a5c3f6827d03c903360be81810076186401e817b0cf605fc32482d1058607c4078823f0d3502960be81810076186401e80a70b02182c06986a502f619ec14c817f0c92018c27e80a501b207c407880f302b21a6c35d82bd0a260352052c04702fa00ec352817b0cf60a640b8806d0fda079413f84bf0d19) (ReplayFast.packedGroup 6 0x99c5838acd160609ee1358c2e84cf08a413d811301720414133427d883e315213dc277045103d613580f484ef04ec079815303ba0714135824c84e300744b9426188422f5a114c26104522a72133c2671596038456942678176137c132cacb10c62b5c21080cd04da15041a181870239098655c813b028d09760158acc839f08dc0e74259846608dc5ef40498006012212bc26f01fd0956211826f01da03e408f42538056299a0c7c02b031d06e60dc80b5016e2952128c025144d093e51480251585093654d80b3149d092653380b3164105ae0b58514848f2cd40598a76848729bc0598b28847f2a640598a4c84772ccc0598a748463007c012891c845f000c1ab422b86ae2ac2114c0031562089e1ab8aae843f007449a421d9446009455e421994d202cc59142178a5613da079ca4b01662a52065c02713f9011e0d68003000a036c023405983620ca402c821701e501660d88059019603ca10bc05d096907f60cb83d5045107ee010893883f3007c4a341f7803e00ac4b341698a3214540b4830483eb00ac0964159805605620f9cbaf03e3009c51841ed89f213cc12e82d683d700ac5b841e980562bea0f2c02b1741078e0158be283b70c1c1a941d584da03420e7ca9904662cca0dec545037907360158ba4837b083c27c41b994f602cc59c41b795ee02d452241a187e20c0a082c26901eb08340d081c48157009c502407d86960412023c0ab008e01f419180f4835f0d9c1b28278835b0fcc1b3830483370094503418f804a287a062c2110189053613c814b80060014055814d06a201f207ac14b04f1031606280f5041105fe0158b2082fb00ac5ca4179815601f20bbc02b175505c6015817081b70fb406d413b875e137409d4171804a28720b6c02b173105ae28c816985560e120b3c2370281057e1f6830282bb290c0598a8882b709640b7415995be02dc544415795be02d45214155969202cc53f413382662ae20a9ca4101662a1a0a3ca3f01662a12096c12d14e202dc529413b875e0b8a098c13b016a04c20a2c2f905c1050e52380b515f504fe210833d05fa0c2209eca4701662a3a09dca3d022602dc09840e1875a038209cc02d156d04de01783e681a70edc0694133816a28fa098ca4901662a42097c47302d504b605a80b31655049e0d4858a823700bc5584119805a2a7a06bc21501ad045e011895e822b08440c5410d8a3e1292084c02f156501260558048820f00bc55f40bd804600bc0168934810f06ac043404b803e2912023c0ab0006012c023804c8137001404d40638006001410d8062813702ac61c809b055a05aa040c081017904161a88278820711f417040f789ba0b8a079c0030652013a078c0b5045503be13480eb81fa083206dc327060503661348c3c81af09a410540d587d20c9418140d383160b8c25084e8819b108419d40c184de30ba05fc3e9060502f60378a1a8153084c29840a5814a284a053c3290605029601589f2813f15ec17140938426048a045c02b1535022650e802b13f9021e0c584e50949021618682e2810709ac61e4081805e01e601689f480e709b4105406f805627ea036c02b13fd018e063844d0266071c041403d86fe00f2025c009009501860dc82cf036d017e20b826080bb098c15f405186260b8a023c25f021900f61c082f080770f1c1d0800305e500de2198481086100d600981d3032900ce0bd817d00c6024c01e8063007600cc08c817b02fe05f408d864504aa10340c086150ad205c429e845b053600d434084390506099c30386090bba04ac1bb837d03e619cc33e84c7043d00d6019829b0076116c29e803d00c604640bd817f02fa046c3228255030218542b4849102e2125401a8437086a19cc33b84c3099219f410f81fb04fe0a5c09584990936183c33882a3057a0b9c26684ff065e19d417f8678806b018c01d80330232046c01a829b08b614f401e817b02fe05f4322840d0ad20b440b882c303d2182c15e84fd0a0208fc336403582fa06040bd861506ee0df433984c30cf900ce01d817b02fa018c01a8037022e168406a845b0302187421d84df007a15cc206856902e200cc19f837700be05142ee84250c0e209c1388081097e0b4a019c03b00c600dc08b817b02fa168406a845b087600f42b98255081a15a43718033097205ec0c0861d02e21bac2bc837d00e500ce0bd81810066187201bc063007615cc0c0817d0c2e00cc0bd817d00c600d42d080d5007619bc22e81810c2e137c01e857304aa10342b48171006e011c3538051056a07cc34584c7098a1a8406b82d280a305f40b885730302185c0bd866f08ba011c35382a700de0ddc02e81ed0d41011e0fd837d00dd00de0bd817d0cde018c01a85a101aa0a9c01d81810c2e15cc01e856902e210e421b8435010e0b4c35086a30d4e132427881fb0d161a5414280ef008d00d601d806300a2045c2b9806d00c600ec01b8051022e05f421b86a1086a1a8c0c08617006a1a9c01e857301120182036c17d030200cc30b4061830205f430b837d03f609542068491091a029c2c280d30b1e17ac084819b0176126c1ec82e70d3d00de0c0817d0076018c02881170c2e00d4353837d03f6117401e857304aa10342b4817103f21e3c0198079014d00d60be803b00c6014408b845d007a15cc2068569090e05ec0b882c3010e)) (q (ReplayFast.packedGroup 6 0x28e0098ab703a6060455d80c3156a039455c80a304562a12072c04506f20512061c0c300520cfc07289f4828b07fc54240b18686051419c407580ea02c41c582f084ab0c7412a42058a7a13520d3c1a7035225f2063c135042a031a0d9c52b095e12d410281b2851f0fbc1e0820084ab0c0c1808255051d05ee1e382ef02f60bca14ec1a504850a6e001829987e20a5e1d283a1060a133c2348447082a0802149c46906fe0802147c46d03d50a2e00780a703ae01dc242840f089e11b412a820083430c740d0403d807a1012038c34f00e106ee1fb8403063a11b40dd4289839207020cdc017033506ee00c82f105e60dfc0dd42878686040a142c02113190a0e1e5839084c70814255841080eb0e1c03a41638832098c0b1405f89f2017a13ac43904e90a06105839509ce150213cc41707020802139c237046625c2132c34f05e90986010894284b7009c5174259816a00641e4803284ab0dfc19582f084a711b4178837f03d509361e38032849327140298a10840700240c081b100b232bc026c3290099038e163825b01c500e65af826b169500ce1d08033007107ae01981ea837700cc0dd41af806606ba100c03304f101d603a820083ff002463f417b800605ea0c0c00d0b3d05ee17683a281330d7c0f080ce806700cc101809900ae07fa04cc2d50586079c0c0817b013207fa019c487091a10bc0194203804e009442e41ff905600ac416403380660b2c161827283770f341e7827882a307fc0dd40b1840602c2056c38d015903a61e183a281c7038c074845302a1091e1238b1f163a107c58d424798d610942118b8c8487006c0cb423f847e2f84595842517a508fe11f8423083e2ca211fc2611669081e224842e825f04bc5df8bc3076229aa097c12f0a4e29c2097c3b7075e2f7204ec099025e0272056c207015900e601c82f28477285410cc025155d00e617a8039074507ae17982f1081e0f7a08bc117173105760ae8b988337088c0cb41878ace061a07cc02b033503be07780f904d206f6136802b174d03e6210811f01f20e5a0c7c0211311051e00f897281a3009c51b40c5841e082a03dc2110a61011606880c515860344062804500f5031601680c481fb147c25a40c5808a0314068c0fd01a2044e1d7811281fb03f40688045029a2bd207ec0d1075e051c07e80d1075e01142098c0481fb034407e83af028f0f8c1c940fd81a200ac0a383af01fa0e4a0bbc2330b11051e0228b9881a305dc068818f005e051a0c7c02d02ed03f607e858882ef01140688177151a02cc5224177808a0344015850281d7009c51a40d181d600b40688ac3005e03aa083c02b15f103ae068804515f2034402280c481a3041c075811b01a1041e01680d081d7041c136842301d505760168aae820f0344211802d020d04f60168123805e2aba083cc55020d034602280d117d6095456d40eb827a0e52068c0450246034455a80eb1731055629584f281a303440828ac882a700ac56d413d874e04ee10581bd0a8104c60bb8ada824709b41378bea82270bec1c940c580562f4203dc02f15f101161c78037008a01ec5f64045806e011403d80c504aa303a062c07b006e0312079c46f029d031609d8154813714ac0b4407b808a00dc1bc813b00560862022c03715ba00dc09d837902b900de01b802b026100de03d8037008a2e7412c858917c101ee55c8037827600dc015803700f608d404d80c501db041456540c5846a0de404dc1530b12093203dc037008a2b54082823e808f00945144037808e01140798037075e03140da8b76806f03cc022807b006e2e941f280ed174d00de079807b006e0f941bc809a806f01ec0798113008a08b45f4842304d2090408980370ee203f4076407b81e6011403d40f382762adc1bc81468173009c504407d86ae2e6a023c07d0056011a03ec047008a01f45ea83e501720d7412140b987ca026e0768bd680fb04ec023804500f6044c05c807d07ca0c2203ec42100fa03845f3407d8446122c64589d480f7092411d82370b12091a023c13b008a011c1bc8003047e051c0a98531041e06640e3859901e5011e001813d06ae2b2a022c07d013604c4022804703d608440918b9c808f01f404d813103d604c40228211017602e403d802b1162274400f818f008e25a203ec09b026201f40988003029608a6135834483eb08cc1b5414d883e125a04dc13b008901f60158b9c808b01f40228113006e08b401981310172052c0158bd3084a00946458a1f13a206b400f809b12d1052e0158be080fb01140fa8130808b04c403e8113017200dc1168033008a03be0778bf903aa2e6a077c02b17ae03ae07780ec808b0dc4015802501d60c8c0668343008a036c51489d7035a0532075c02b003e01fe1338972808b09b40758cb4806b000c00281d3006a011403f409b8296036c0d7809a80fb04c403e8229016600ac1338b28845300ac123407d845204c2023c1ad01b601f402342298452094c2c482330486107c07e8396845300ac53b410d841e043427b413184ca08a45838acd04d605940988105157109de1088115033e0822132c22904ee044c05c80bb04ee0a04141826d020a30f41324283820a2b5a140cac3084603b41ed830506aa0cf455b427784ee051c108820b158609fe1358aae84cf107c1988cb481cb074c07242298452) (q (ReplayFast.packedGroup 6 0x86c0d581010216194202ec0390076004402480df02c501260d0816280230bcc01c8b35163200ec04d8049164a011420f8b2f0706165c1a18497137601545298011000d012659282f316560124598805d164e02141db812d0052021c503405d96562c9414c83f1025a076c181404982c6023424c8b2505e60a641f880b5060a0c0c542842906aa0c1c0b48069012201744dd80f9034a012204dc03905e600ec0c48b2502c62cd4596809b04fa2cc204dcb350b76026a0c4c039165600ec01c8b2d02c60fc454280a703f105161f8809a810f0c340428335010e251a086c02d164d02e61ad8110807300e417340ab869e1fda01cc10d030200e2054cc35017102362448483085e0b32045c0df07e202341d083bd0b0e11ac0ad4039856a00e4179808b083e01140108c8b0056009c1914039856a00ec173803905e60fc4182830306aa0c1c17183a700f70e7420d833c80732ce45ad8039185d013e0088c3480770bcc027803b16562cd411f8b33031206e4593406b8e460bd201dc04f00762c64055816301be2cc40358181128d01ae59682af164500ee02780ab05e601ec4a3803b165603f459a403b809e02ac03d894703ae0e9c1968b19055a00ec529806b166101ee027801f1509013e0a280ab05e606c4027807b03d6008401581ed151202a417d41ed951202a465a82c312a907ae5a880a916c501ee179807b03da0bdc0f58207005e062c5a3821114b1081e20f81a9189a2d520f5c3d103d507b61798181004225444ab894b0352107c1ca8115074e24940f5c2db0fed01ee03d81eb196a0f8401080fd129907ae5ac83e10042255c1ee81d680f70a2c18e812900f505ee2cb83b308250436010833081fb09240eb404f836202ac02780fd021a08e4017842c821b04340c081ea821b008419883c90811013e055804f0042253c017818116a5013e05581b1009e037c173404f821a05ec02780fd96ba02a45a5404f8042013c1968328809f0ab40f5800f03ae0e9c07e81ed034a013c25a41ed805e045452c40fd969e295c035c21b00d613a40d280fc82f705ec5a582350042253c1968129065d05ee1e3825903ae01ee010894b00f6249201dc3c702f600ec1778467040d0436145810d037607ae010894b12aa249411a823c821b0a2c086831d078e0b7c201829305dd06060078245063e094c180410d8042253a06fc1ed04c502ae08682f3030202ac5b2841f1666011424b8c8b14ba270c0088c3503d502ae0c082f301562cd40dc8267164d02ae0c082f30156037a124c3a70825037e17b81b9196a0f9454640ab81560604179824901160d1c1838349035200ac04880de86932cec1a48b4c868f16ec18140df81be2a5a124c2f3068e09221a4c26b18810d1e20f8c8b092e01140888355090a0084492890f1292254c0088099186a246a124c04505e62d4429880210422255c52f84850ece0d54034802704910cee0108956815706041c782f31632091c05541b987c232d2055c045092e322c52889b9002230d40554181837206020e2c35b03ba0714102833c866b30dc18c89ba866300ac498432f86d6296a172c34305c90cae1aa8068865300bc4a6432780560c8e4f889a7186e24c20e7c1cf16450c6e0108948837306e459a8b211646073c2c442f7805e2d620dcc1b1047206e45af8b390b122d2a0dcc1b900562a6c2c48a8883732d0c59b8a87167a08240b3821105ee0f6c0dc83a0847308d411c8a8886330d0c19d854f05c90bee0178b5685cf00bc0158a8c85c30bec1814163964e00b4542404f82c6013a101c94b141630dc4df41eb804e283a0d8c02b1505043615a8b24815b00844a540658446072c1e8806481230b8c1d3810d031500f6007831f060600f41f981ea809b00340d88485040612cc02680910159098e1738457017e098c18241ed87e20fbc1f483c703da0b8410042fb85f60c02179c2f316510c5e5bb821114e90c560578b1685ff2edc0158ae485f70fa40d7414f88e2053a17cc02f15910bde108821314aa0f2c59f42f380562a3a178c40306aa0442176c3230401056e28a815b0a39064e0e3819285d7106c09d42e9801e321a173c3c7073907b60f6845508960a52170c31905de0dfc202429f87e60a7a16fc31d02f50b6e19f859685b3009c56142d79472009c5f0414b82962c1a16acbbf004e28ca0cac00d03290b4e5e2841f177d0b46013899a80ab156402b805513290b3e2158b6c859b0efc1f5839c817f0c6c05f42cb96ce0b26010895a85570aac50b4231805624e210fc21f005608c210fc21f13ea008448c421f804e009410f40cb8056032a0afc31b02bd0b1e5d7802b15bd01b60368a1e85870f6c12242bf955e0af600f895e857707e454242b980562b1a15bc02113090ad60158a8a856700ac57542b180562b62066c33f01990abe109822a83230b242538190855b00641e482f2845706ac0c541cf839e08aa061c0b301850a561e38450852711a4103426388920a4a0e9c34f03a6122c0c9801b05ea15fc14a826309950aae0128ab0855309a40e242a783921662152c02b15a10a8e11a823715790a7e1f6820084572a1411a8a9883032ccc0a2c02b153103960158af68187109c1e2839e8147002c6434035806a30dc4fa80a31566030c0148ab4806b00d455980a381462aba01ac097069e00d2061c31f012d) (ReplayFast.packedGroup 6 0xd60238011006a021c05b8359190e0ba406f801b0132034c0158b0d161225041578aa881a700ac0ee825e8133011c04380df0022321c00d82e9006a00ac5698acf153e0abc49b4087806a021c1528099161e05dc614409985460502043c047006a021c0ee80df013200ac1548a98813308d426b802b152e2a6c2838a92810f00d40158160806b011c008808700ae321c174801b01be00d415f827f03a900d601a8aba810f021c5f18ba1054606f2043c047010e2a14557809901be2afa04cc269187a0e6454e4087808e026404381f916662f9c1348c3d07322dda043c08702fe075204ccba5046e026404382bc808f004402380d315c22ac456280ff016e321c095c021127207fc00689af054e2a8207fcae101d32a24617826f15cd034e023854b0056034c0238ba9016e2eb400f896103fe0c644e540d38056011c5ca809f976e2eb459182571771011e023809f15a22af458780c9846a1624588409f808e00440ca8c87013e2b045788b0b01922c4c01089430146003452680d3155503260748260813f0654023809f002202dc06481dd046a004464381a30b3200840578209030a25140068aac81932b1c56580210632067a04fc195016e011c5578ab3157604ac55f8521158609ac07f80c908360f6c1cf83a7013d04ae42f885b016e137c561826b0aaa03fc05781c30a7e106c0ef81d9051a09d41d2860907b604ac2c4824b01910656023819515322b040828ad4832b06540e6416182c22a1a0cac1e309ae077401c85990042068c0e38931034a06520f1c235150e08341368ad6839b2abc5428ab704ae2b0a023c04703ca078c151802b037b16245f241418b1231041348b60808f011c0a0802b051200441398c86828305040e64047808e06f40a0c141046e00ac04cc099174d05060088141008e321c144802b04e72fa41358589003e082c13980a3001a0c5a144c02b046e0a24147c589028d0a260088c8700ae003413fc2370b120ad45bc404784fe00ac5f48b3317aa09b40578425008e0cf213fc02b03f308dc25b85891669075600f897082ff12dc0fc414182fe03a40e680b7046e00ac5cf895f172e2e9c18982e30a920502074c0b701d105fe0bf81bd974a2d040ea8bfc82ff05fc0de84d083230c741fb82e103220d34177425f815e09465568289136d091658a823d149d00ee05b803b0021030e1ed8305018606ba074c0e9052e0fbc1f4801105da0b820b0cacb158a2b5456b826d0aaa10942a14099973e2e942838ba281130b040b04011813200440444219804a2ada067c355019d059e59089c9012a299a052c0a5004e059a0cbc02b15e505c61088a6e813302640138011156d02660b88011813208644fc80990432280c500801104f627da0a8c19702a2066210ec20f053908660138010813300ac008405995ae0504568404789a6150a01fc287136900d654e8abf055e24d2008c03f145200441f88299060a02dc1aa80fb140d004601f8011008e2862008c03f145200445138099006900fe008802504a2009401ac21f006a0a1c4d5401180b2086401f83f10022087450b8a191426091406f891d055e289210ec011007e0fc4012821f048a2aca008c03f05ba0874514829907e202dc182801106aa03ea10ec03f05ba0fc414c80b7060a00441aa80250439094655980478302087a01fc047153a2ac4561803f147e084413f820a807f09fc61e8abf007e0f2c1754047808e094404cc2ab046e00942c48a1480b3026410f804d80b2003402680068133126404c40d38436034a071c25f01c506461de828e82e70e240c8406782e6019a15ac2370412084400f8a7712e602d43b342ad84da10941568abd01ff03fc56042ad84da109419e8355090a007c4b680ff12e10a0e05b8283007703a414b83e900750a0e643829b055a2a745b98b7716ea08dc0a0823d07b629841828303099e0a0a156cc8705362abc5d283d717450a0e1b383250186080210cc2b50133026414180390432285c5148a2304da109407f8a2707e20ab2141c0b70532086450b89f51452284c5138a23046e050410483db0422084c4f782831449095e212825684e309c4514421d81f62b0a0b3c025153903a605b80e881330aac10e82b5055a0f6c1f88099004a28a40b38a2681332b0c4fa809915810ad61858aba855b029c10f40e9884e03a214fcbb113962ea413ec32b0909098e00583fc84a70d94202423980562a920dfc02b126504860d48c41024206fc0d14207824e3042102c05700d107b6010897c83d70de401c403b87de00ea0c7c02f031d05e601089288293002c02b814902f1078661b89da83b700ac57641b9809e24520d8c02b148d067e49b8c371359054e0178152833b00bc046418980562b720b4c02112e904b6010897a82030404104410b8392162c0ce81c08203067c0c540f980562bd2066c02b126d01de066807681e300ac4c940dd805e10aa05fc0b30ecd026e0138998812300844bc408d80562b22037c02700dd022e1d782e4810b253c0428a0c810f0f1c2044085986e2702034c00f000d01861f28cb480bb0a7c0b4404983c203741c1835f040900ee100832105c100e61798039166a004401d8049164e02e4597404983020aea01dc039150a043401c803b00222c64595804900ba2a145988b2d07e2022c122812d016a03c44a38061017e)))) (q (q (ReplayFast.packedGroup 6 0x1f40ac806c80fb019c01d803900da07fc03e8085011212141aa80a904fa04444f240a996fe27740e481c103ba300a044c07d03fe02240548343017e165c5c140bf8686049c2cb8c18815307fc4f2841f004e266402b84970ece268a044cc0116fe049c4ee4085807601b40338039010a01f415883430b2e2fba042c1ff13b101f60088bff03fe004414389e080db060401d806d010a00ec0338ba9164607fc03e4085808a2ea203ec287139501b601d8011175d00ee0c08055002201b403e806700aa0bcc01d806d001a001c02b80ca80fb00dc159406d80aa00ec03382f300fa0034003805700d901f60088037177900ee0c0805500fa08e401d407d80aa019c179803b00fa0214044826b02ca06c2044ca8103ea2c02042c00b07fa009c07a8a3680fb00ec03e8055047101f602a806705e600ec03e808504662b2a042c36b14f101f600583fd011100ee03e806700aa0bcc0088bbd16de00dc0ff89cf0392021401d818c810b002c1fe806c80fb2e6c02ac18100fa0a1c03e8055010a009c0548011006e0034003805703fe03c2054c01100fa00dc0338055004e00c41934085810a02a403e8055017e042c1a1802b0b2e2ab205fc06700aa01f405480bf004e00e4258827701ea2694131899c817f004401b80be810b01f402a8067018602141438011006e003400389c100ae0b42042c011006e00c402d81ff004e0212061c0a9002201f401b805501860a1c00880f513d9030e03380bf83fe00e2054c01100fa00dc02a80a903fe030c05f800d018a001a05fc0c300fa02a405f8054818b009c06240bf802200dc0ff8027018a02fc0648277075e104c5be40c994fa029c4d040c580ae28b40538996818701f40088037015207fc14389da815301f402a8067018600e45a180a90b2e0d0c4de40c38022019c59c40a9802200dc00680a880fb015403e8267032d015603380c3019e034c14380c5002200dc0ff89d7083e032420f8011006e07fc3b3805501ab0e0c4e940c580222f841358011006e07fc4e881c3038e07245b8800d018a0662069c0c300ce004459580d31376029c59a40d38022030c01b806700720034003805b00aa08fc1c18b2e819f030c0678011006e07fc06989c9014e2e9a069c0111739033e0338b208187019c59280c3172e00445df82d3178a0326135801108260e9c09d812e8187002c1fe8a1900220b4c1c18bc0814f107c64540a3872a108c0684089804e28aa036c2191439019e0368067013d01b6033806d01120414047c0ef15950226033806d01de2ada036c06700222f4c00881e880cf06041bc8011058e0de40338089002200dc143806c811300445df807d8022076a036cc370022078408289d080cf019c1bc801103e5019e03e806d011e09b407784210112044420985970a8608341d583a90682159423082a100ce047a044c26d08420222047c06d01de280c03680ef05b101b6047826d002201b42128088811f004416b4089867a023c08f407d86f2004416a407b826a109408e403580422572008c011006a022414d8c8700f60bcc03e809f83122eb203ec07d005603b2044c011006a0fc418181ad092605ac13c829b190e01ec1798299016a0e3c04f808915ba050c56580d715fd02260088035053202d41f881ad092605ac18184170536321c13c809f0112029c0fb807b806a0a6405a83f106060a6c249807b02d6051429784ad03fa004401a83f10536321c01c807b053206841818493028a0c1c1aa838f0146030c5718ad906a6055a061c0fb15ae2ab406c8b14814700ac008803507e20a6c643803900f6029c249835501f6051a03dc011006a0fc41818493035a01ec0b584170112037c214407b806a0044249835507e206b406d81af02d602241e1807a8113056c044816e813f14b41e18551073a13e41498225052205cc2654099884a09bc628408792ce007c55b4059828e2b0a023c01f1585010e00f8a9c807705c45b7403580760bfc01d8043158a00d45588ae103ba2b9c0fd80cf0909010e015803b006a2ecc051803500762e545dc8bad0932004400f8961053e095c0048c87164500fe0ea8ac08077010c01d804715aa2c3c0ee83148077010c01a8011046a011c02c808700ae00ec051803f15fa09ec580403f813207745778b0d047a292c04a803e81331624122809503de0942043c043008e016404c8241045a032411a84d7153609ac2aa877680b3011c0218235006a004406a824115a2026456b8555010e00ec569823d00b2030c520408795ae027c54340478056010e01a8011008e2b045d280870076010c5f3408796662f541568be8808f00d40088047157a2abc56181cd04d6015c01d8abf187a082c54e821503de28fa023c035010e011c06940a381460042023c0470022015c026827e81a707e404340a384a60642043c237006a09045d08ba70aaa021c5d180990146004402b8ba7050607bc11e8a6681472e9c590809f845a09b43bb409981e6053c182408797422e9c2aa823700762c84116826d003e1ddc4af80f3014d010e0ea8c87016e028c0ff800d14ea27540218b76808f08dc14740358022011c01a80870132015c05b8359190e314c06f801b013e034c60b89e3024e2e02069c02b0255027e5da89cb14d2010c5b44099810e00d404c854d005603a204cc09f1765021e01a817d1589) (q (ReplayFast.packedGroup 6 0x59402540c1878e0a5420d847f001e017400880c10a12045c135813a818314242af40ab807e0632048c06f010d022e017808680bb0304026c011012100fe5368211175500c6043803114ce00fc0458b96807f0a2c15f403180222e740188b67009a005c4af8b95003a01e41fe80aa806300c40dd8b968063060c0438011173a2e5401f82e5074e0eb4067852b02aa085c110855100ba00c40d9405d86420172067cabf005a007c5e7803b12dd033609c8bc7002200f42048bd317aa0e9c0da8ab68197007403c40878272021c5e340098012001a064c02d17910316012802b00f3087c03c803b1435030600880c8815b00b45d54097805a025a051c011014502460488bd0815300a403c406d956e2ad406180c11576031454e806d126a06ac01f8115043e28fc05480ac818b030c55a80111572006c55b817b1585030e55a803b15862ad449a801115722acc022801d13ea2adc20f841319160ebc4d5804f147d03060088ab9156e0bc456140b3803e2592055cb2101de2aba049c0290125019e008806717a5028e09c8bc6810f00ec043409d866e2eaa04bca1b0127009455a4091805a2b0a044cbd1004625ca042c02b021626c2037c06f00e300ec0384083803605ea039c1a5032501c60a9806f007600ac17c806f007600bc01580f515f101be010823100420334010802b01ea2512035c01b04990196489897f014e25ea02dc01102a501561358280800b09640024019805e01ba002c019000a00bc035401980aa006412e8175067e067401d809c803301c402a80cf003201cc032803b034e07b4060818b00b6084c0bd8bf680b7016c5f6407380aa0972032c05500320192038c05504ba0154017809080ab033c02a807100e602140444073810602241a780c500e609ac1068c3d04662c12039c0730292145a044c08901ea081c4f04089984a049c4f6408385ae03d40f8407180aa033c00c825500e20224041827b00fa27aa044cc13181230540e28c068107309c15389ec80e301c4017809680ab033c02a80830112024c06180cb0b1208cc03e89b28127016c0514089803202ac04283a70112024c23180b305e5024e6118c0f01262c02044c019011202ce0598c34819727a40938c20814700641da842102160ff44e2408380aa033c051808301a203d4061cc0b024e277a041c019010605ec0148a3b024e2672041c05b0106279c0938c1e814702ac04a83a70186028c17940c3805e02ac1d3841301d6020e018821e80ab006412a805507a2075c0c7802f003209540bd828480ab006412a80cf00aa00bc60d8c050106307202ac02f019e015400c825502f6030a02ac01904aa02ac038818f0032095412480548187042c4f340ad835a057c12982008123024414580ac8123006412a8090812f025c18e852481832fbc5fd82af12fd02fe0178090815b2fd407e8bf0813b01d42cb812c80eb00844bf406b81f2039402d810680cb00bc5fa8bf302f62fc202fc3d1039604a40cd817504460194264805e800b06ec00c80bf000a030c12e4005807602fc060854700320ff401d81d300d602b4002820f0332090c0a881d100ea0b040f3809c818300ec10f40bf803200ec10f83fd029600ec05f4073982603045a5406b8196083c056806b00e60c6a035c06b166d02b616280ad07a6030460640cb8032032a057c027015d033e06e8019019e02941fe81250072034c1338b7a81a709bc1338c2f171d033e5c98b91014a00641da83fd048d032e065824280ab041c01580548197038c0a840c9805e041a062c02b160d030e015817b159502fe05f833b06ae0de45fc40bf981e0f4c5a840af8042248201fc183007d00de008803681530d341e787f680b7107c02d409f954e0044551409b9306262c12c892a802b00541324089877200e2042c34f02e901f613580e680d70de45f6405b80320ed202ac0231289010e58c80ef1539010602181810081011e007824c806b00d409b8011059d00d609b8035008600c45328b8b1712107c20983a7075e2e14007806a806b04dc5c38b6f007600d2021c0470042010a023c1bf12b1010606e83f4807f019c020843d008e00fc033802100aa099c4c84047807e0084033803f0082016c03e8039004e011c015805504ee015c042892280fb09b4620405b80aa263c090897e808f01541338920807f011c02a803e808f010403e840306aa016c0338111008d01f602d807d0422045410481ab061d01f6020807d00ce099c5148a7700320ff40f5407d803a016e033805500fd0106020806700b601f40108011006e01544c8841f04ee24b40138c8b0372247a03ec021046a019c1b5802704ce004401b8055125e24840278917021625fa02dc04100b6015415b405b8082008411a8055130e16244bb404180fa01540338379007203dc1d780890082040c00f83431355010602d809502ce210c53b826b083e162405781c3041601042a04089924e0a1c04a891080fb01542be40678112019a000c00104a9019e033807c8113008400880550a6902160598c5280fb0154008896880cf004400f8ab8807700ec04f8031830201b401d806700620ac40228158806301f4006806d0076019c0038085006207fc02b8287013500c6036803b00ce00c40138287040502160068007168a015c12d407d80da00ec03e8085008a0ac2042c0670076) (ReplayFast.packedGroup 6 0x5e00183390b2e0d7c5ed40138016005c05e8003002600860378091003f020c0044013800a000c00d806f175e00a403c80530025005e05e802f00060294005805300722dc45bb805b010d004e1ab8b2a801b0c1400a400b8016004c002806f003e0034010806f002e01aa010c3451751007e037857c802f00141358bc48027004c001806f0011004e0058091000a01bc00b801f014e05344cf8013045229a200fc005000601bc5d78229001a15d200bc01f000a000c037801704522eba00fc005017601bc2cb83430042008c00f8223019e00cc5914023800a107c13780e1007d00862cb8343083e005c0378095006e035403c400b80d2002c010800300862dc2010c00b010e000c0058b7916e2165c0058b6b0686271c04a8034801700840178015007606fa002c005027a0052002c06f0476002c0028037004e0bcc0478bec8017009c002804d006e002c1bc89bc80170a1c0124005804e0094002800b0046298c1d780310056008e009800d00de008c016403181ee0052011c499004e257c4e480310045002e002800a805b0014016800b802e002c165402d80de00145b3800d004e00945cf8a6712be0ebc02840278006009a012c003004a009e0378b9c804b009c037802502b900ae0028118804b00140128b6703020b22012c06f155e009400d806f00f200dc0438b2100ee0af2013c06f172d0016002802b001e00840168045004e0192022c071001d00ae15c800e800b003c038800f005606a4002811502d10016007800502f100ae016800f004202fc4be897b05e225fa013c00f005a00ac0138045009627da022c00f00ea003c010804512f500b60158003159900ae015800f805a003c0438045822232d417e8267002900b60018b9d175e019c016403f823a061c2a0403180622e7a011c023002900b60438015005a000c1ff402d8306005401f8029004600b409f8079007226ac024804b008a044c4b1403f802a00fc03e800e807f02c45d4855d009e04fc59180570151005601f805516da003c00a8047173201f40984055807e10ac04680150109011e03789cc807f005403789cd008e01bc043803f1775011e001806f001201bc04380a7000601fa01fc00300de00fc5e44015800601bc00a403f8106003a019c41f00a9007e24589ba803325ac5968011806e032a001c0110006018a008c059000700fc008806d0102021c03d8b6d0032000c0448b268007007c0088965001a27340198003177500ce008804704b200cc0678a6d074e031a03dc07b010201b401f80110032009403c80b3002227340458b2704d2039a045c1c90022098c0554019810201b401f80110116259402580188117007c01f4081805600fa03dc06d007e00440b6406d805a00fe01f806f014500fe01f806f00da01ec00683f880f700fc037806d00f60204542407b807e01bc113403f807e048c036403f807e0b74036801100f500fe045806d00222a745598047019e036405e803f00a62a12045c02f00db01bc03640038022000c4e640818022020405e4089803e2594040c00d190e00fa03dc0bd005a00bc01f804b156602c44d5406b80de2ea2034c06f16d100fe01f808080c700440984059805a0262022c0451221001e00d8006802b00545e4400380060c62029c0030409013e00180688067000c019404d800630d2025c003186d01260018358808b0254493400f809a0026001800917c2021c0078bd1005201e40248205008901260078088808b04fc59a400f849e00240078be080132f1400480450162021a022cbd100760162004c9d7008a0022007c049001e0162024c087006e0de459a404580222f8407b800300222f841d78a77009e00ec02240198032025a022c0af04e100fe0138092800f000c003403780063212004cbd10052002402980788013000c011800912e5000e031803f010e000c01b801f0091000e001806300f62f42001c06300f600fc0228003177605ec043403f806e00ac0358037007e00b40088bab00222db405b8011164e08bc5cc403f80d600fc0258036807f01ac05b8011006e043401f806b002200dc0168b98807f01ac13480b5002200dc016803f041501ae035806300ce018c0648036807b00f42b1407f80de2f2203dc02d006d01ae5d78063805600da02ec26900f62f8201bc06300de2acc01b804500d500de02e803700de000c11340378116018c01b8ae9007624ec010807e806f022c02e8063008a00dc04f81b704220404061408b80c60424022805d026e00bc557813304220b14561405d80c62b64022811b00b9018e04d808b0132048c0318137005e2b0c55e826b187a033c02380b9157102660378ab080c7074c0378087155e2b0c4d5808300c60264099409b80de01fe0368ab080d701bc031ca85016e2ae202ecadf00222b6a02dc4211899012601d807e802b00545dd8045156a007c02d80c4802b00541d38bd100922f24209808680932f445e681d316da00541d3834f008e127404380cf14da2e6402484f51795012610d80491436018c115805b986e2592025c0110159011e023801100b60272023c0c100ba00440258047016e0cfc03780cd0142058a025c0c1067e0174008804b00de01ac05b808701421582025c0110096142408b404b80220b7412c805d04d6012c28483fa809700441678011071e012c0b2809a8097))) (q (ReplayFast.packedGroup 3 0x2c00980910002000c00a800500de007a002c005000601bc02f8181003625a45d78a71003a001c03c855b006e017459540018016024400980150302006c03780cf000215fc199849f060e0e9c006800907a60062004c06f019e006c24f857f060e0ccc1d3800d001201bc0c089710122006c1e9801116650036001806f17be2f64004c39b043a14ca000c00b000e0cfc0488311000600140058013002a000419f806f019e024400683db00122f7c5ec83390a4214145ed84d3099a070403984a28013024419f83db061201bc00d8001019e002403c8037165a2ccc0e7810e8013000c048806f002e0022006c0130019) (q (ReplayFast.packedGroup 1 0x3c0018001000a00840054001800601bc26d800300de2ae4001800b00de00f400040058082002a000c06f000600045bc8b7716e2021c0308a9c8003) (ReplayFast.packedGroup 0 0xde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21720 : (runProg 6 (evenMask 217) (s21720,get4 s21720 0) p21720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h75 h83 h89 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21720 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z6018,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1241 96),(R (R Z7064 u75 75) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2249 48),(R Z7691 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3875⟩,⟨⟨Z297,(R Z6306 u89 89),Z297,Z297⟩,⟨(R u32 Z1522 32),(R (R Z7271 u101 101) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2472 112),Z5071⟩,⟨⟨Z567,(R Z6672 u125 125),Z567,Z567⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7376 u75 75) u101 101) u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3006,Z5305⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6832 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2061 112),(R (R Z7518 u89 89) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3392,Z5700⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6088 u119 119),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1349,(R Z7101 u83 83),Z1349,Z1349⟩,⟨Z2313,(R (R Z7807 u101 101) u125 125),Z2313,Z2313⟩,Z4798⟩,⟨⟨Z354,Z6392,Z354,Z354⟩,⟨(R u32 Z1579 32),(R (R Z7309 u75 75) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2648,Z5139⟩,⟨⟨Z645,(R Z6747 u125 125),Z645,Z645⟩,⟨Z1850,(R (R Z7411 u83 83) u85 85),Z1850,Z1850⟩,Z3054,Z5407⟩,⟨⟨(R u3 Z953 3),(R Z6905 u85 85),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7574 u83 83) u85 85) u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3460,Z5749⟩⟩,⟨⟨⟨Z184,Z6180,Z184,Z184⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7176 u75 75) u85 85),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u48 Z2362 48),Z4902⟩,⟨⟨Z475,(R Z6456 u85 85),Z475,Z475⟩,⟨(R u96 Z1644 96),(R (R Z7330 u75 75) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R u117 Z2770 117) 118),Z5184⟩,⟨⟨Z693,(R (R Z6775 u75 75) u119 119),Z693,Z693⟩,⟨Z1925,(R Z7432 u85 85),Z1925,Z1925⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5537⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6939,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2167,(R (R Z7593 u83 83) u119 119),Z2167,Z2167⟩,Z3620,Z5836⟩⟩,⟨⟨⟨Z263,(R (R Z6244 u75 75) u83 83),Z263,Z263⟩,⟨(R u96 Z1457 96),(R Z7202 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2409 48),Z5055⟩,⟨⟨Z505,(R Z6540 u101 101),Z505,Z505⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7349 u75 75) u89 89) u119 119),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2958,Z5258⟩,⟨⟨Z741,(R (R Z6807 u83 83) u89 89),Z741,Z741⟩,⟨Z1996,(R (R Z7485 u119 119) u125 125),Z1996,Z1996⟩,(R (R Z3261 u119 119) u125 125),Z5586⟩,⟨⟨Z1164,(R Z6985 u89 89),Z1164,Z1164⟩,⟨Z2203,(R (R Z7617 u83 83) u125 125),Z2203,Z2203⟩,Z3764,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6028 u125 125),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7070 u85 85),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2259 48),(R (R Z7705 u89 89) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3879⟩,⟨⟨(R u3 Z305 3),Z6322,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1532 32),(R (R Z7296 u75 75) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2477 112),Z5087⟩,⟨⟨Z591,(R Z6708 u125 125),Z591,Z591⟩,⟨Z1819,(R (R Z7384 u75 75) u119 119),Z1819,Z1819⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5312⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6848 u101 101),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u112 Z2073 112),Z7532,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3397,Z5707⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z6104,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1356 u89 89),(R (R Z7106 u83 83) u125 125),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7851 u119 119) u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z4827⟩,⟨⟨Z379,(R (R Z6408 u83 83) u89 89),Z379,Z379⟩,⟨(R u96 Z1599 96),(R (R Z7316 u75 75) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2672,Z5145⟩,⟨⟨Z653,(R Z6752 u85 85),Z653,Z653⟩,⟨Z1854,(R (R Z7415 u83 83) u101 101),Z1854,Z1854⟩,Z3078,Z5417⟩,⟨⟨Z993,(R Z6918 u75 75),Z993,Z993⟩,⟨Z2138,(R (R Z7578 u83 83) u89 89),Z2138,Z2138⟩,Z3515,Z5778⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6200,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1419 32),(R Z7181 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2376 112),Z4916⟩,⟨⟨Z486,(R (R Z6480 u85 85) u119 119),Z486,Z486⟩,⟨(R u96 Z1649 96),(R (R Z7334 u75 75) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2780 118),Z5191⟩,⟨⟨Z702,(R Z6781 u85 85),Z702,Z702⟩,⟨(R Z1950 u54 54),(R (R Z7436 u89 89) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3180 u54 54),Z5547⟩,⟨⟨Z1101,(R (R Z6959 u83 83) u85 85),Z1101,Z1101⟩,⟨Z2171,(R Z7598 u83 83),Z2171,Z2171⟩,Z3660,Z5851⟩⟩,⟨⟨⟨Z277,(R Z6260 u75 75),Z277,Z277⟩,⟨Z1483,(R (R Z7216 u83 83) u89 89),Z1483,Z1483⟩,(R u112 Z2429 112),Z5059⟩,⟨⟨Z509,Z6580,Z509,Z509⟩,⟨Z1751,(R Z7353 u75 75),Z1751,Z1751⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5263⟩,⟨⟨Z749,(R Z6811 u83 83),Z749,Z749⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7490 u83 83) u89 89),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u48 (R u32 Z3283 32) 48),Z5642⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z7015 u101 101) u125 125),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2217,(R (R Z7632 u83 83) u125 125),Z2217,Z2217⟩,Z3830,Z5942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6046,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,(R Z7081 u125 125),Z1315,Z1315⟩,⟨(R u112 Z2273 112),(R Z7712 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z4740⟩,⟨⟨Z330,(R Z6336 u119 119),Z330,Z330⟩,⟨(R u96 Z1556 96),(R Z7300 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z5101⟩,⟨⟨Z617,(R Z6718 u83 83),Z617,Z617⟩,⟨Z1828,(R (R (R Z7394 u75 75) u119 119) u125 125),Z1828,Z1828⟩,Z3035,Z5336⟩,⟨⟨Z921,(R Z6883 u125 125),Z921,Z921⟩,⟨Z2084,(R (R Z7545 u101 101) u125 125),Z2084,Z2084⟩,Z3436,Z5727⟩⟩,⟨⟨⟨Z141,Z6144,Z141,Z141⟩,⟨Z1360,(R Z7121 u89 89),Z1360,Z1360⟩,(R (R Z2346 u101 101) u125 125),Z4854⟩,⟨⟨Z405,(R Z6422 u83 83),Z405,Z405⟩,⟨(R u32 Z1628 32),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2676 u114 114) u115 115),Z5156⟩,⟨⟨Z668,(R Z6764 u75 75),Z668,Z668⟩,⟨Z1866,(R Z7420 u83 83),Z1866,Z1866⟩,Z3101,Z5498⟩,⟨⟨Z1031,(R Z6923 u75 75),Z1031,Z1031⟩,⟨Z2146,(R (R Z7582 u83 83) u89 89),Z2146,Z2146⟩,Z3564,Z5788⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6220 u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1430 32),Z7188,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2386 112),Z4939⟩,⟨⟨Z492,(R (R Z6504 u89 89) u101 101),Z492,Z492⟩,⟨(R u96 Z1653 96),(R (R (R Z7339 u75 75) u85 85) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2797,Z5211⟩,⟨⟨Z721,Z6787,Z721,Z721⟩,⟨(R u118 Z1970 118),(R (R Z7443 u89 89) u125 125),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u118 Z3201 118),Z5562⟩,⟨⟨(R u118 Z1134 118),(R Z6964 u83 83),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2182,(R (R Z7604 u83 83) u125 125),Z2182,Z2182⟩,Z3708,Z5862⟩⟩,⟨⟨⟨Z287,(R Z6284 u75 75),Z287,Z287⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7220 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2435 112),Z5063⟩,⟨⟨Z518,(R Z6620 u101 101),Z518,Z518⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7360 u75 75),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2991,Z5267⟩,⟨⟨Z777,(R Z6816 u83 83),Z777,Z777⟩,⟨(R u48 Z2038 48),(R Z7494 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5658⟩,⟨⟨(R u32 Z1212 32),(R Z7053 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2229,(R (R Z7652 u85 85) u101 101),Z2229,Z2229⟩,Z3859,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6060 u89 89),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1325,(R Z7097 u83 83),Z1325,Z1325⟩,⟨(R u112 Z2287 112),(R (R Z7722 u89 89) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z4763⟩,⟨⟨(R Z347 u67 67),(R Z6352 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1575 32),(R Z7305 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2628,Z5127⟩,⟨⟨Z628,(R Z6732 u75 75),Z628,Z628⟩,⟨Z1845,(R Z7398 u83 83),Z1845,Z1845⟩,(R (R Z3049 u115 115) u121 121),Z5368⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6890 u89 89),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z2113,(R (R Z7569 u83 83) u85 85),Z2113,Z2113⟩,Z3452,Z5743⟩⟩,⟨⟨⟨Z160,Z6164,Z160,Z160⟩,⟨Z1380,(R Z7157 u125 125),Z1380,Z1380⟩,(R u48 Z2351 48),Z4863⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6444 u83 83),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1636 32),(R (R Z7325 u75 75) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 (R u117 Z2763 117) 118),Z5173⟩,⟨⟨Z678,(R (R Z6768 u75 75) u89 89),Z678,Z678⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7427 u85 85),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z3109,Z5508⟩,⟨⟨(R Z1039 u83 83),Z6932,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2158,(R (R (R Z7587 u83 83) u89 89) u125 125),Z2158,Z2158⟩,Z3616,Z5813⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R Z6236 u75 75),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u96 Z1446 96),Z7193,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2403 48),Z5011⟩,⟨⟨Z498,(R Z6524 u89 89),Z498,Z498⟩,⟨(R u96 Z1657 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2865,Z5236⟩,⟨⟨Z737,(R Z6793 u83 83),Z737,Z737⟩,⟨Z1988,(R Z7460 u125 125),Z1988,Z1988⟩,Z3234,Z5580⟩,⟨⟨Z1152,(R (R Z6971 u85 85) u89 89),Z1152,Z1152⟩,⟨Z2188,(R Z7612 u83 83),Z2188,Z2188⟩,Z3760,Z5870⟩⟩,⟨⟨⟨Z293,Z6294,Z293,Z293⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z7230 u85 85) u101 101),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u48 Z2461 48),Z5067⟩,⟨⟨(R u3 Z530 3),Z6644,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u3 Z1772 3),(R (R Z7369 u75 75) u125 125),(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R (R Z2997 u114 114) u121 121),Z5293⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6820 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2047 48),(R (R Z7500 u83 83) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3335,Z5671⟩,⟨⟨(R u32 Z1219 32),(R (R Z7057 u75 75) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2238 u75 75),(R (R (R Z7666 u85 85) u101 101) u125 125),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3863,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6020,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1244 96),(R (R Z7067 u75 75) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2253 48),(R (R Z7693 u89 89) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3876⟩,⟨⟨Z298,(R Z6308 u89 89),Z298,Z298⟩,⟨(R u32 Z1523 32),(R Z7293 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2473 112),Z5072⟩,⟨⟨Z586,(R Z6692 u119 119),Z586,Z586⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7379 u75 75) u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3009,Z5306⟩,⟨⟨Z883,Z6839,Z883,Z883⟩,⟨(R u112 Z2064 112),(R (R Z7521 u89 89) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3393,Z5701⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6092,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1353,(R (R Z7103 u83 83) u119 119),Z1353,Z1353⟩,⟨Z2314,(R (R Z7816 u101 101) u125 125),Z2314,Z2314⟩,Z4802⟩,⟨⟨Z366,(R Z6400 u125 125),Z366,Z366⟩,⟨(R u32 Z1580 32),(R Z7311 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5141⟩,⟨⟨Z650,(R Z6748 u75 75),Z650,Z650⟩,⟨Z1851,(R (R Z7412 u83 83) u89 89),Z1851,Z1851⟩,Z3074,Z5412⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6906 u89 89),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7575 u83 83) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3467,Z5751⟩⟩,⟨⟨⟨Z185,(R Z6181 u83 83),Z185,Z185⟩,⟨(R (R Z1411 u75 75) u83 83),(R (R Z7177 u75 75) u89 89),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u48 Z2363 48),Z4903⟩,⟨⟨Z478,(R (R Z6464 u85 85) u101 101),Z478,Z478⟩,⟨(R u96 Z1646 96),(R (R (R Z7331 u75 75) u83 83) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2774 118),Z5185⟩,⟨⟨Z694,(R Z6777 u75 75),Z694,Z694⟩,⟨Z1931,(R (R Z7433 u85 85) u125 125),Z1931,Z1931⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5538⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6944,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2168,(R Z7594 u83 83),Z2168,Z2168⟩,Z3654,Z5837⟩⟩,⟨⟨⟨Z267,(R (R Z6247 u75 75) u85 85),Z267,Z267⟩,⟨(R u96 Z1458 96),(R Z7203 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2410 48),Z5056⟩,⟨⟨Z506,Z6548,Z506,Z506⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z7350 u75 75) u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2959,Z5259⟩,⟨⟨Z742,(R Z6808 u83 83),Z742,Z742⟩,⟨Z1997,(R Z7487 u125 125),Z1997,Z1997⟩,Z3264,Z5597⟩,⟨⟨Z1167,(R (R Z6988 u89 89) u119 119),Z1167,Z1167⟩,⟨Z2204,(R (R Z7628 u83 83) u119 119),Z2204,Z2204⟩,Z3827,Z5882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6036,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7071 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2260 48),(R (R Z7706 u89 89) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3880⟩,⟨⟨Z309,Z6324,Z309,Z309⟩,⟨(R u32 Z1533 32),(R Z7297 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2479 112),Z5091⟩,⟨⟨(R Z613 u75 75),(R Z6710 u125 125),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1820,(R Z7386 u75 75),Z1820,Z1820⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5330⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6849,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u112 Z2074 112),(R Z7538 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3399,Z5712⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6106 u75 75),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1357 u89 89),(R (R Z7110 u85 85) u101 101),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R Z2343 u101 101),Z4848⟩,⟨⟨Z380,(R Z6412 u83 83),Z380,Z380⟩,⟨(R u96 Z1605 96),(R Z7318 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2673,Z5146⟩,⟨⟨Z659,Z6755,Z659,Z659⟩,⟨Z1856,(R Z7416 u83 83),Z1856,Z1856⟩,Z3080,Z5453⟩,⟨⟨Z1005,(R (R Z6919 u75 75) u83 83),Z1005,Z1005⟩,⟨Z2141,(R (R Z7579 u83 83) u89 89),Z2141,Z2141⟩,Z3528,Z5782⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6202 u101 101),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z7184 u75 75) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2377 112),Z4920⟩,⟨⟨Z488,(R Z6484 u85 85),Z488,Z488⟩,⟨(R u96 Z1650 96),(R (R (R Z7335 u75 75) u85 85) u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 (R Z2786 u114 114) 118),Z5192⟩,⟨⟨Z706,(R Z6782 u89 89),Z706,Z706⟩,⟨(R u118 Z1966 118),(R Z7437 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3181,Z5548⟩,⟨⟨(R Z1117 u54 54),(R (R Z6960 u83 83) u89 89),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z2172,(R Z7599 u83 83),Z2172,Z2172⟩,Z3672,Z5852⟩⟩,⟨⟨⟨Z281,(R Z6268 u75 75),Z281,Z281⟩,⟨Z1484,(R Z7217 u83 83),Z1484,Z1484⟩,(R u112 Z2430 112),Z5060⟩,⟨⟨Z510,Z6592,Z510,Z510⟩,⟨Z1753,(R (R Z7354 u75 75) u101 101),Z1753,Z1753⟩,Z2984,Z5264⟩,⟨⟨(R Z773 u75 75),(R Z6812 u83 83),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z2025 u101 101),(R Z7491 u83 83),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R u48 (R u32 Z3284 32) 48),Z5649⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z7018 u119 119),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2218,(R (R Z7634 u85 85) u89 89),Z2218,Z2218⟩,Z3831,Z5943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6048,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R Z7082 u83 83),Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R (R Z7714 u89 89) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z4750⟩,⟨⟨Z340,Z6340,Z340,Z340⟩,⟨(R u96 Z1557 96),(R Z7301 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z5114⟩,⟨⟨Z618,(R Z6719 u85 85),Z618,Z618⟩,⟨Z1834,(R Z7395 u75 75),Z1834,Z1834⟩,Z3044,Z5337⟩,⟨⟨Z926,(R Z6885 u75 75),Z926,Z926⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7551 u125 125),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3437,Z5731⟩⟩,⟨⟨⟨(R u3 Z146 3),Z6148,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1374,Z7130,Z1374,Z1374⟩,(R (R Z2347 u101 101) u125 125),Z4855⟩,⟨⟨(R u65 Z437 65),(R Z6428 u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1632 32),(R (R Z7322 u75 75) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2677 u114 114) u115 115),Z5160⟩,⟨⟨Z671,(R Z6765 u75 75),Z671,Z671⟩,⟨Z1869,(R Z7421 u83 83),Z1869,Z1869⟩,Z3103,Z5502⟩,⟨⟨(R Z1036 u83 83),(R (R Z6924 u75 75) u101 101),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2154,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2154,Z2154⟩,Z3566,Z5795⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1431 32),(R Z7189 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),Z4965⟩,⟨⟨Z495,(R Z6508 u89 89),Z495,Z495⟩,⟨(R u96 Z1654 96),(R (R Z7340 u75 75) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2807,Z5217⟩,⟨⟨Z723,(R Z6789 u119 119),Z723,Z723⟩,⟨(R Z1972 u101 101),Z7454,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R Z3207 u125 125),Z5563⟩,⟨⟨(R u118 Z1140 118),(R (R Z6967 u83 83) u119 119),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2183,(R (R Z7605 u83 83) u101 101),Z2183,Z2183⟩,Z3710,Z5865⟩⟩,⟨⟨⟨Z288,(R Z6288 u75 75),Z288,Z288⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7224 u83 83),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u112 Z2436 112),Z5064⟩,⟨⟨Z519,(R Z6624 u101 101),Z519,Z519⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7361 u75 75) u125 125),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z2993 u114 114) u121 121),Z5272⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6817 u83 83) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2039 48),(R (R Z7497 u83 83) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5660⟩,⟨⟨(R u32 Z1215 32),(R Z7054 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2232,(R Z7653 u85 85),Z2232,Z2232⟩,Z3860,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6072 u101 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z7098 u83 83),Z1327,Z1327⟩,⟨Z2295,(R Z7773 u101 101),Z2295,Z2295⟩,Z4767⟩,⟨⟨(R Z348 u67 67),(R Z6360 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z7306 u75 75) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2645,Z5133⟩,⟨⟨Z634,Z6733,Z634,Z634⟩,⟨Z1846,(R Z7403 u101 101),Z1846,Z1846⟩,(R Z3050 u115 115),Z5372⟩,⟨⟨Z941,Z6894,Z941,Z941⟩,⟨Z2116,(R (R (R Z7570 u83 83) u85 85) u101 101),Z2116,Z2116⟩,Z3454,Z5744⟩⟩,⟨⟨⟨Z161,(R Z6168 u125 125),Z161,Z161⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z7162 u125 125),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u48 Z2352 48),Z4867⟩,⟨⟨Z459,(R (R Z6448 u83 83) u125 125),Z459,Z459⟩,⟨(R u32 Z1638 32),(R (R Z7326 u75 75) u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u118 (R u117 Z2764 117) 118),Z5178⟩,⟨⟨Z679,(R Z6769 u75 75),Z679,Z679⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7428 u85 85),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3115,Z5528⟩,⟨⟨(R Z1040 u83 83),(R Z6933 u83 83),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2162,(R Z7588 u83 83),Z2162,Z2162⟩,Z3617,Z5815⟩⟩,⟨⟨⟨Z247,(R (R Z6241 u75 75) u83 83),Z247,Z247⟩,⟨(R u96 Z1450 96),Z7195,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2404 48),Z5028⟩,⟨⟨Z499,(R Z6528 u89 89),Z499,Z499⟩,⟨(R u96 Z1658 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2866 u54 54),Z5242⟩,⟨⟨Z738,(R Z6794 u85 85),Z738,Z738⟩,⟨Z1989,(R Z7470 u119 119),Z1989,Z1989⟩,Z3235,Z5581⟩,⟨⟨Z1160,(R Z6975 u85 85),Z1160,Z1160⟩,⟨Z2189,(R (R Z7614 u83 83) u119 119),Z2189,Z2189⟩,Z3761,Z5871⟩⟩,⟨⟨⟨Z294,(R Z6298 u83 83),Z294,Z294⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7231 u85 85),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u48 Z2462 48),Z5068⟩,⟨⟨Z531,(R Z6660 u119 119),Z531,Z531⟩,⟨(R u3 Z1774 3),(R (R Z7370 u75 75) u101 101),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R Z2998 u114 114),Z5298⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6821 u85 85) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2048 48),(R (R Z7504 u85 85) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3337,Z5679⟩,⟨⟨(R u32 Z1221 32),(R Z7059 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2240 u75 75),(R (R Z7686 u85 85) u125 125),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3864,Z6004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1245 96),Z7068,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R Z7697 u89 89) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3877⟩,⟨⟨Z299,(R Z6318 u101 101),Z299,Z299⟩,⟨(R u32 Z1530 32),(R (R Z7294 u75 75) u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2475 112),Z5077⟩,⟨⟨Z588,(R Z6696 u119 119),Z588,Z588⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7380 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5309⟩,⟨⟨Z894,Z6846,Z894,Z894⟩,⟨(R u112 Z2067 112),Z7522,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3394,Z5704⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z6096,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1354 u89 89),(R Z7104 u83 83),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2315,(R Z7822 u125 125),Z2315,Z2315⟩,Z4812⟩,⟨⟨Z377,(R (R Z6402 u83 83) u85 85),Z377,Z377⟩,⟨(R u32 Z1581 32),(R (R Z7312 u75 75) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5143⟩,⟨⟨Z651,Z6749,Z651,Z651⟩,⟨Z1852,(R Z7413 u83 83),Z1852,Z1852⟩,Z3075,Z5414⟩,⟨⟨Z989,(R Z6916 u125 125),Z989,Z989⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7576 u83 83) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3512,Z5752⟩⟩,⟨⟨⟨Z186,(R Z6192 u89 89),Z186,Z186⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z7179 u75 75),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u48 Z2364 48),Z4904⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6468 u85 85),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1647 96),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2775 118),Z5186⟩,⟨⟨Z695,(R (R Z6778 u75 75) u125 125),Z695,Z695⟩,⟨Z1946,(R Z7434 u89 89),Z1946,Z1946⟩,Z3158,Z5540⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6945 u125 125),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2169,(R (R Z7596 u83 83) u125 125),Z2169,Z2169⟩,Z3656,Z5842⟩⟩,⟨⟨⟨Z275,(R (R Z6248 u75 75) u85 85),Z275,Z275⟩,⟨Z1476,Z7206,Z1476,Z1476⟩,(R u48 Z2411 48),Z5057⟩,⟨⟨Z507,(R Z6556 u119 119),Z507,Z507⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7351 u75 75) u89 89),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2962,Z5260⟩,⟨⟨Z747,(R Z6809 u83 83),Z747,Z747⟩,⟨Z2010,(R Z7488 u125 125),Z2010,Z2010⟩,(R u48 (R u32 Z3274 32) 48),Z5603⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6991 u89 89) u125 125),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2205,(R (R (R Z7629 u83 83) u119 119) u125 125),Z2205,Z2205⟩,Z3828,Z5895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7075,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2261 48),(R (R (R Z7708 u89 89) u101 101) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3881⟩,⟨⟨Z310,Z6328,Z310,Z310⟩,⟨(R u32 Z1534 32),(R Z7298 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2480 112),Z5097⟩,⟨⟨(R Z614 u75 75),(R Z6712 u125 125),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1821,(R (R Z7392 u75 75) u119 119),Z1821,Z1821⟩,Z3031,Z5332⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6855 u125 125),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u112 Z2076 112),(R Z7539 u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3433,Z5720⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6118 u83 83),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R Z1358 u89 89),(R (R Z7117 u85 85) u125 125),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R Z2344 u125 125),Z4850⟩,⟨⟨Z403,(R Z6416 u83 83),Z403,Z403⟩,⟨(R u96 Z1606 96),(R (R Z7319 u75 75) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2674,Z5147⟩,⟨⟨Z664,Z6762,Z664,Z664⟩,⟨Z1860,(R Z7417 u83 83),Z1860,Z1860⟩,Z3082,Z5459⟩,⟨⟨Z1014,(R (R Z6920 u75 75) u85 85),Z1014,Z1014⟩,⟨Z2144,(R (R (R Z7580 u83 83) u89 89) u101 101),Z2144,Z2144⟩,Z3531,Z5785⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6208,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1425 32),(R Z7186 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2378 112),Z4926⟩,⟨⟨Z489,(R Z6488 u85 85),Z489,Z489⟩,⟨(R u96 Z1651 96),(R (R Z7336 u75 75) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2795,Z5197⟩,⟨⟨Z715,Z6784,Z715,Z715⟩,⟨(R u118 Z1967 118),(R Z7438 u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z3182 u54 54),Z5550⟩,⟨⟨(R Z1119 u54 54),(R Z6962 u83 83),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2177,(R (R Z7601 u83 83) u119 119),Z2177,Z2177⟩,Z3675,Z5859⟩⟩,⟨⟨⟨Z282,(R Z6272 u75 75),Z282,Z282⟩,⟨Z1485,(R Z7218 u83 83),Z1485,Z1485⟩,(R u112 Z2432 112),Z5061⟩,⟨⟨Z511,(R Z6608 u101 101),Z511,Z511⟩,⟨Z1756,(R Z7355 u75 75),Z1756,Z1756⟩,Z2985,Z5265⟩,⟨⟨Z774,(R (R Z6814 u83 83) u119 119),Z774,Z774⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7492 u83 83),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R u112 (R u96 Z3300 96) 112),Z5651⟩,⟨⟨(R u32 Z1203 32),(R Z7021 u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2223,(R (R (R Z7635 u85 85) u89 89) u101 101),Z2223,Z2223⟩,Z3832,(R Z5951 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6052 u83 83),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R (R Z7095 u83 83) u85 85),Z1317,Z1317⟩,⟨(R u112 Z2279 112),(R (R Z7717 u89 89) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z4751⟩,⟨⟨Z341,(R Z6346 u125 125),Z341,Z341⟩,⟨(R u96 Z1558 96),(R (R Z7303 u75 75) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2485 112),Z5116⟩,⟨⟨Z621,Z6729,Z621,Z621⟩,⟨Z1843,(R (R Z7396 u75 75) u125 125),Z1843,Z1843⟩,(R (R Z3046 u115 115) u121 121),Z5339⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6888 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3439,Z5733⟩⟩,⟨⟨⟨Z158,(R Z6156 u119 119),Z158,Z158⟩,⟨Z1375,(R Z7144 u125 125),Z1375,Z1375⟩,(R u48 Z2349 48),Z4857⟩,⟨⟨(R u65 Z441 65),(R (R Z6436 u83 83) u119 119),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1633 32),(R (R Z7323 u75 75) u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2678 u114 114) u115 115),Z5164⟩,⟨⟨Z676,(R (R Z6766 u75 75) u83 83),Z676,Z676⟩,⟨Z1870,(R (R Z7422 u83 83) u125 125),Z1870,Z1870⟩,Z3104,Z5505⟩,⟨⟨(R Z1037 u83 83),(R (R Z6928 u75 75) u119 119),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2155,(R (R Z7585 u83 83) u89 89),Z2155,Z2155⟩,Z3614,Z5801⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6228,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1432 32),(R Z7190 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z5001⟩,⟨⟨Z496,(R Z6512 u89 89),Z496,Z496⟩,⟨(R u96 Z1655 96),(R (R Z7341 u75 75) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5221⟩,⟨⟨Z735,Z6790,Z735,Z735⟩,⟨Z1977,Z7455,Z1977,Z1977⟩,Z3222,Z5573⟩,⟨⟨(R Z1142 u85 85),(R Z6969 u83 83),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2184,(R (R Z7610 u83 83) u101 101),Z2184,Z2184⟩,Z3758,Z5867⟩⟩,⟨⟨⟨Z289,(R (R Z6290 u75 75) u125 125),Z289,Z289⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z7225 u83 83),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u48 Z2456 48),Z5065⟩,⟨⟨(R u3 Z520 3),(R (R Z6628 u101 101) u125 125),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7362 u75 75) u101 101),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2994 u114 114) u121 121),Z5280⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6818 u85 85) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2044 48),(R Z7498 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3331,Z5661⟩,⟨⟨(R u32 Z1216 32),(R (R Z7055 u75 75) u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2236,(R (R Z7659 u85 85) u125 125),Z2236,Z2236⟩,Z3861,(R Z5966 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z6076,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1330,(R (R Z7099 u83 83) u101 101),Z1330,Z1330⟩,⟨Z2303,(R (R Z7775 u101 101) u125 125),Z2303,Z2303⟩,Z4773⟩,⟨⟨(R Z349 u67 67),Z6380,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z7307 u75 75) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2646,Z5137⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6735 u83 83),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1847,Z7404,Z1847,Z1847⟩,(R (R Z3051 u115 115) u121 121),Z5381⟩,⟨⟨(R u3 Z942 3),(R Z6900 u125 125),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7571 u83 83) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3455,Z5745⟩⟩,⟨⟨⟨Z180,(R Z6172 u75 75),Z180,Z180⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7173 u75 75),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2360 48),Z4875⟩,⟨⟨Z471,(R (R Z6450 u85 85) u89 89),Z471,Z471⟩,⟨(R u32 Z1642 32),(R (R (R Z7328 u75 75) u83 83) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R u117 Z2768 117) 118),Z5182⟩,⟨⟨Z680,(R Z6770 u75 75),Z680,Z680⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7430 u85 85) u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3121,Z5529⟩,⟨⟨Z1041,(R Z6934 u85 85),Z1041,Z1041⟩,⟨Z2164,(R (R Z7589 u83 83) u101 101),Z2164,Z2164⟩,Z3618,Z5816⟩⟩,⟨⟨⟨Z261,(R (R Z6242 u75 75) u83 83),Z261,Z261⟩,⟨(R u96 Z1452 96),Z7200,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2405 48),Z5046⟩,⟨⟨Z501,(R (R Z6532 u89 89) u125 125),Z501,Z501⟩,⟨Z1712,(R (R (R Z7345 u75 75) u89 89) u101 101),Z1712,Z1712⟩,(R Z2891 u119 119),Z5247⟩,⟨⟨Z739,(R Z6798 u101 101),Z739,Z739⟩,⟨Z1990,Z7471,Z1990,Z1990⟩,(R (R Z3258 u119 119) u125 125),Z5583⟩,⟨⟨Z1161,(R Z6982 u89 89),Z1161,Z1161⟩,⟨Z2193,(R Z7615 u83 83),Z2193,Z2193⟩,Z3762,Z5872⟩⟩,⟨⟨⟨Z295,(R Z6302 u85 85),Z295,Z295⟩,⟨(R u32 Z1520 32),(R (R Z7237 u85 85) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2465 48),Z5069⟩,⟨⟨(R u3 Z532 3),Z6664,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u3 Z1783 3),(R (R (R Z7373 u75 75) u101 101) u119 119),(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z2999,Z5303⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6823 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2050 48),(R (R Z7511 u85 85) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3339,Z5686⟩,⟨⟨(R u96 Z1236 96),(R (R Z7060 u75 75) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R (R Z7687 u85 85) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3873,Z6008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R Z6026 u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1247 96),(R Z7069 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R Z7698 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3878⟩,⟨⟨Z300,(R Z6320 u101 101),Z300,Z300⟩,⟨(R u32 Z1531 32),(R (R Z7295 u75 75) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2476 112),Z5083⟩,⟨⟨Z590,(R (R Z6700 u119 119) u125 125),Z590,Z590⟩,⟨Z1818,(R (R Z7382 u75 75) u125 125),Z1818,Z1818⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5311⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6847 u125 125),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u112 Z2071 112),(R Z7531 u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3395,Z5706⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6098 u125 125),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1355 u89 89),(R Z7105 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2328,(R (R Z7829 u119 119) u125 125),Z2328,Z2328⟩,Z4825⟩,⟨⟨Z378,(R (R Z6404 u83 83) u85 85),Z378,Z378⟩,⟨(R u32 Z1582 32),(R Z7313 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2671,Z5144⟩,⟨⟨Z652,(R Z6751 u83 83),Z652,Z652⟩,⟨Z1853,(R Z7414 u83 83),Z1853,Z1853⟩,Z3077,Z5416⟩,⟨⟨Z992,(R Z6917 u75 75),Z992,Z992⟩,⟨Z2136,(R (R (R Z7577 u83 83) u85 85) u125 125),Z2136,Z2136⟩,Z3514,Z5760⟩⟩,⟨⟨⟨Z187,Z6196,Z187,Z187⟩,⟨(R u32 Z1414 32),(R (R Z7180 u75 75) u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2375 112),Z4910⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6472 u85 85),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1648 96),(R (R Z7333 u75 75) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2776 118),Z5189⟩,⟨⟨Z697,(R Z6780 u83 83),Z697,Z697⟩,⟨(R Z1948 u54 54),(R Z7435 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z3179 u54 54),Z5541⟩,⟨⟨Z1095,(R Z6946 u83 83),Z1095,Z1095⟩,⟨Z2170,(R (R Z7597 u83 83) u101 101),Z2170,Z2170⟩,Z3658,Z5849⟩⟩,⟨⟨⟨Z276,(R (R Z6252 u75 75) u89 89),Z276,Z276⟩,⟨Z1481,(R (R Z7215 u83 83) u85 85),Z1481,Z1481⟩,(R u112 Z2428 112),Z5058⟩,⟨⟨Z508,Z6560,Z508,Z508⟩,⟨Z1749,(R (R (R Z7352 u75 75) u89 89) u125 125),Z1749,Z1749⟩,Z2965,Z5261⟩,⟨⟨Z748,(R (R Z6810 u83 83) u101 101),Z748,Z748⟩,⟨Z2021,(R (R Z7489 u83 83) u85 85),Z2021,Z2021⟩,(R u48 (R u32 Z3280 32) 48),Z5624⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7008 u125 125),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2208,(R Z7630 u83 83),Z2208,Z2208⟩,Z3829,Z5930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6044,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z7080,Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R (R (R Z7711 u89 89) u101 101) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3886⟩,⟨⟨(R u3 Z318 3),(R Z6334 u119 119),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1535 32),(R (R Z7299 u75 75) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2482 112),Z5100⟩,⟨⟨(R Z616 u75 75),Z6716,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1822,(R (R Z7393 u75 75) u119 119),Z1822,Z1822⟩,Z3032,Z5334⟩,⟨⟨Z920,(R Z6873 u125 125),Z920,Z920⟩,⟨Z2083,(R (R Z7542 u101 101) u119 119),Z2083,Z2083⟩,Z3434,Z5724⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6132,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1359,(R Z7118 u89 89),Z1359,Z1359⟩,(R (R Z2345 u101 101) u125 125),Z4852⟩,⟨⟨Z404,(R (R Z6420 u83 83) u101 101),Z404,Z404⟩,⟨(R u32 Z1627 32),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2675 u114 114) u115 115),Z5152⟩,⟨⟨Z667,(R Z6763 u125 125),Z667,Z667⟩,⟨Z1865,(R (R Z7419 u83 83) u119 119),Z1865,Z1865⟩,Z3087,Z5463⟩,⟨⟨Z1015,(R (R Z6921 u75 75) u89 89),Z1015,Z1015⟩,⟨Z2145,(R (R Z7581 u83 83) u89 89),Z2145,Z2145⟩,Z3533,Z5787⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6212,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1426 32),(R (R Z7187 u75 75) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2385 112),Z4932⟩,⟨⟨Z491,(R (R Z6492 u85 85) u125 125),Z491,Z491⟩,⟨(R u96 Z1652 96),(R (R Z7337 u75 75) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2796,Z5203⟩,⟨⟨Z720,Z6786,Z720,Z720⟩,⟨(R u118 Z1969 118),(R Z7441 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z3184 u54 54),Z5558⟩,⟨⟨(R Z1121 u54 54),(R (R Z6963 u83 83) u101 101),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2180,(R Z7602 u83 83),Z2180,Z2180⟩,Z3677,Z5861⟩⟩,⟨⟨⟨Z283,(R (R Z6280 u75 75) u119 119),Z283,Z283⟩,⟨Z1486,(R (R Z7219 u83 83) u101 101),Z1486,Z1486⟩,(R u112 Z2433 112),Z5062⟩,⟨⟨(R u3 Z517 3),(R (R Z6616 u101 101) u119 119),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7358 u75 75) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2988,Z5266⟩,⟨⟨(R Z775 u75 75),(R Z6815 u83 83),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z2028 u119 119),(R (R Z7493 u83 83) u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5652⟩,⟨⟨(R u32 Z1209 32),(R Z7040 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2226,(R (R (R Z7642 u85 85) u89 89) u125 125),Z2226,Z2226⟩,Z3858,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6056 u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1324,(R (R Z7096 u83 83) u89 89),Z1324,Z1324⟩,⟨(R u112 Z2285 112),(R (R Z7719 u89 89) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z4757⟩,⟨⟨Z342,(R Z6348 u125 125),Z342,Z342⟩,⟨(R u32 Z1573 32),(R Z7304 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2487 112),Z5122⟩,⟨⟨Z622,(R Z6730 u125 125),Z622,Z622⟩,⟨Z1844,(R (R Z7397 u75 75) u125 125),Z1844,Z1844⟩,(R (R Z3047 u115 115) u121 121),Z5362⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6889 u85 85),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7568 u83 83) u85 85),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3451,Z5742⟩⟩,⟨⟨⟨Z159,Z6160,Z159,Z159⟩,⟨Z1376,(R (R Z7151 u101 101) u125 125),Z1376,Z1376⟩,(R u48 Z2350 48),Z4858⟩,⟨⟨(R u65 Z450 65),(R Z6440 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1634 32),(R (R (R Z7324 u75 75) u83 83) u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R Z2679 u115 115),Z5171⟩,⟨⟨Z677,(R (R Z6767 u75 75) u85 85),Z677,Z677⟩,⟨Z1873,(R (R Z7423 u85 85) u89 89),Z1873,Z1873⟩,Z3108,Z5507⟩,⟨⟨(R Z1038 u83 83),(R (R Z6931 u75 75) u125 125),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2156,(R (R Z7586 u83 83) u89 89),Z2156,Z2156⟩,Z3615,Z5810⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6230 u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1444 96),(R Z7191 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2402 48),Z5007⟩,⟨⟨Z497,(R (R Z6520 u89 89) u119 119),Z497,Z497⟩,⟨(R u96 Z1656 96),(R (R (R Z7342 u75 75) u85 85) u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2864 u54 54),Z5224⟩,⟨⟨Z736,(R Z6792 u125 125),Z736,Z736⟩,⟨Z1978,Z7458,Z1978,Z1978⟩,Z3228,Z5574⟩,⟨⟨Z1148,(R (R Z6970 u83 83) u125 125),Z1148,Z1148⟩,⟨Z2185,(R (R (R Z7611 u83 83) u101 101) u125 125),Z2185,Z2185⟩,Z3759,Z5868⟩⟩,⟨⟨⟨Z290,(R (R Z6292 u75 75) u125 125),Z290,Z290⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R Z7226 u83 83) u125 125),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u48 Z2457 48),Z5066⟩,⟨⟨Z522,Z6632,Z522,Z522⟩,⟨Z1765,(R Z7363 u75 75),Z1765,Z1765⟩,(R (R Z2996 u114 114) u121 121),Z5287⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6819 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2045 48),(R Z7499 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3333,Z5662⟩,⟨⟨(R u32 Z1218 32),(R (R Z7056 u75 75) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2237 u75 75),(R (R Z7664 u85 85) u101 101),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3862,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z6080,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1333,(R Z7100 u83 83),Z1333,Z1333⟩,⟨Z2312,(R Z7786 u125 125),Z2312,Z2312⟩,Z4779⟩,⟨⟨Z353,(R Z6388 u119 119),Z353,Z353⟩,⟨(R u32 Z1578 32),(R (R Z7308 u75 75) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2647,Z5138⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6746,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1848,(R Z7410 u125 125),Z1848,Z1848⟩,Z3052,Z5389⟩,⟨⟨(R u3 Z944 3),(R Z6904 u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z2131 u97 97),(R (R Z7572 u83 83) u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3456,Z5746⟩⟩,⟨⟨⟨Z183,Z6174,Z183,Z183⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z7175 u75 75) u83 83),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2361 48),Z4900⟩,⟨⟨Z472,(R (R Z6452 u85 85) u89 89),Z472,Z472⟩,⟨(R u96 Z1643 96),(R (R Z7329 u75 75) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R u117 Z2769 117) 118),Z5183⟩,⟨⟨Z689,(R Z6772 u75 75),Z689,Z689⟩,⟨Z1924,(R Z7431 u85 85),Z1924,Z1924⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5531⟩,⟨⟨Z1044,(R Z6935 u89 89),Z1044,Z1044⟩,⟨Z2165,(R Z7590 u83 83),Z2165,Z2165⟩,Z3619,Z5831⟩⟩,⟨⟨⟨Z262,(R (R Z6243 u75 75) u83 83),Z262,Z262⟩,⟨(R u96 Z1456 96),(R Z7201 u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z5053⟩,⟨⟨Z504,Z6536,Z504,Z504⟩,⟨Z1723,(R (R Z7346 u75 75) u89 89),Z1723,Z1723⟩,Z2946,Z5253⟩,⟨⟨Z740,(R (R Z6806 u83 83) u85 85),Z740,Z740⟩,⟨Z1993,(R Z7473 u125 125),Z1993,Z1993⟩,(R Z3260 u125 125),Z5585⟩,⟨⟨Z1163,(R (R Z6984 u89 89) u101 101),Z1163,Z1163⟩,⟨Z2202,(R Z7616 u83 83),Z2202,Z2202⟩,Z3763,Z5875⟩⟩,⟨⟨⟨Z296,(R Z6304 u85 85),Z296,Z296⟩,⟨(R u32 Z1521 32),(R (R Z7240 u89 89) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2471 48),Z5070⟩,⟨⟨Z565,Z6668,Z565,Z565⟩,⟨Z1796,(R (R Z7374 u75 75) u101 101),Z1796,Z1796⟩,Z3005,Z5304⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6828 u85 85) u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7512 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3341,Z5692⟩,⟨⟨(R u96 Z1238 96),(R Z7061 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2248 48),(R Z7690 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3874,(R Z6014 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21720 ok21720)
