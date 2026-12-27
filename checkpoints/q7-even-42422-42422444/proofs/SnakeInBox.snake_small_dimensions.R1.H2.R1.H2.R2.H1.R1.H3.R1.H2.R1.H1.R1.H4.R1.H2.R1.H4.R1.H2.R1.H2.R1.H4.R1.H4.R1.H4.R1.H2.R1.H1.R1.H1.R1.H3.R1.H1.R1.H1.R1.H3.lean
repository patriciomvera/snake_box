import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25735 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 6862891436130552741904) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 1107996566926999560) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 882796790993436694) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9224444004624952574026) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908618) (lf 9371927859933582409756) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577388711) (lf 9076563773175485513740) (lf 16577388711) (lf 16577388711)) (node (lf 5973286937) (lf 7305649328194964455450) (lf 5973286937) (lf 5973286937)) (lf 140204578791611)) (node (node (lf 120409073901723) (lf 137449758998536) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 8781388847497343172622) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 8781559996377811468324) (lf 6376087639) (lf 6376087639)) (lf 3277083)) (node (node (lf 11678318759) (lf 108856348950536) (lf 11678318759) (lf 11678318759)) (node (lf 128107668906183) (lf 7231871355800711905300) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 9224317886243199926314) (lf 136905372803241) (lf 136905372803241)) (lf 3490145))) (node (node (node (lf 319497) (lf 9371909843336049639448) (lf 319497) (lf 319497)) (node (lf 11879702697) (lf 16778215432) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 1098971775351734294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298276040563618513108)) (node (node (lf 1220755) (lf 7896044219945569435678) (lf 1220755) (lf 1220755)) (node (lf 16711622825) (lf 111060070252556) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 7748515301152875118618) (lf 51133398212635) (lf 51133398212635)) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 11409825834) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 9076563774274997141518) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 9076680881059448520742) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 1044936279962468516) (lf 747687700647411720) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8634004080183119200394) (lf 7453367392674450538516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 7748542345840383574084) (lf 16040943819) (lf 16040943819)) (lf 3309935))) (node (node (node (lf 10403029131) (lf 9371657643955939688476) (lf 10403029131) (lf 10403029131)) (node (lf 16308986039) (lf 8559955859918876213260) (lf 16308986039) (lf 16308986039)) (node (lf 119311307415701) (lf 1071965570347876374) (lf 119311307415701) (lf 119311307415701)) (lf 140204310192311)) (node (node (lf 7822230220957885309074) (lf 8043618178033072422952) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550758555) (lf 7453151216593801478158) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066955) (lf 9002956948562189631514) (lf 122610245066955) (lf 122610245066955)) (lf 9445881521099197104318)) (node (node (lf 86441664369572614550765582) (lf 891789696731021320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 115458251046926) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 134151559610406) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 26941055131685) (lf 1098969576328445960) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 115458653700116) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 9224480030123436720196) (lf 132507192090799) (lf 132507192090799)) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 7822257242551085383708) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685058197) (lf 1107962482066112524) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215052822) (lf 1126015363751493654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445854497302812229816)) (node (node (lf 101165808427156) (lf 8043699252721969889338) (lf 101165808427156) (lf 101165808427156)) (node (lf 16980091067) (lf 1071934784021905422) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 9002776810074652622884) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 160532187643941) (lf 1125977980355592200) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 891794094777614356) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 108863060230186) (lf 16443547845) (lf 16443547845)) (lf 3539279)) (node (node (lf 1433647) (lf 1071964470836232200) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 1098962979258581014) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 137452242026566) (lf 132507191877809) (lf 132507191877809)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 7822176171160722800656) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1071972167417741320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 11140382742) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 9003056058540317540434) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 927837191354310794) (lf 8043555122140730982430) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639449) (lf 7748515293456293724172) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 9224110711864247484442) (lf 16711885015) (lf 16711885015)) (lf 9372081034555501002938)) (node (node (lf 8043618172539944263818) (lf 10805739540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 7305658328797149446158) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 8781596025174830497828) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 57727112241161) (lf 130849265860616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045380) (lf 8781397857995132813332) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621449384) (lf 137450362978346) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195235))) (node (node (node (lf 581647) (lf 6420178592157042720796) (lf 581647) (lf 581647)) (node (lf 11879686289) (lf 1126035154961088520) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 909834881834975254) (lf 64327135158293) (lf 64327135158293)) (lf 9298262528114529304756)) (node (node (lf 1728659) (lf 9297996769550045495326) (lf 1728659) (lf 1728659)) (node (lf 67624059232283) (lf 115458116829196) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909840411) (lf 9224254827052323602458) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 121508719730837) (lf 1044946175029739594) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548465) (lf 9076680867865308987406) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 9224263840848648126502) (lf 778321) (lf 778321)) (lf 3391789)) (node (node (lf 1342130966160048171) (lf 11006148616) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 108861583835156) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 9076707919149887209540) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 8043555121041219354652) (lf 11476787339) (lf 11476787339)) (node (lf 133053390700724) (lf 693631310174011404) (lf 133053390700724) (lf 133053390700724)) (node (lf 9003002018649834406084) (lf 945866977925742614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371592886)) (node (node (lf 2080579607) (lf 8043744281021662281772) (lf 2080579607) (lf 2080579607)) (node (lf 4094124085) (lf 9002677718788222386190) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 134150754304026) (lf 122610245001371) (lf 122610245001371)) (lf 1056889)) (node (node (lf 999903581619609742) (lf 9395339272) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907840344261) (lf 134149948997646) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445732885817342951584) (lf 9076897053841562697766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260741)) (node (node (lf 97318390292645) (lf 891806189405683720) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 134150351650836) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 9002920943954426413126) (lf 140203773485263) (lf 140203773485263)) (lf 3187075))) (node (node (node (lf 7526974222789667537028) (lf 9150422815860589019164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443154581) (lf 84671790792716) (lf 16443154581) (lf 16443154581)) (node (lf 135804116164807) (lf 1126027458379579414) (lf 135804116164807) (lf 135804116164807)) (lf 69827377979499)) (node (node (lf 32437673631771) (lf 8043744288718243676218) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 6051225688587089690638) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 8560172045895129923620) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 125905692598437) (lf 909808493555515400) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570228418) (lf 1071938082556788756) (lf 117661570228418) (lf 117661570228418)) (node (lf 1908841) (lf 9224263843047671382058) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 91277957943850287122137102) (lf 909835981346619400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 765702099425329174) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464106941382832) (lf 115462277578826) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539327)))) (node (node (node (node (lf 11074117765) (lf 6862891440528599253016) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 15570108424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 185823237144659) (lf 1125991174495322134) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 9224444009022999085138) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 7822230222052832739358) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7453376395475658784780) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 7305676349792728727578) (lf 14564368537) (lf 14564368537)) (lf 2072701)) (node (node (lf 15944730714125) (lf 1318934) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 7231889366900686536718) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9224443983734231646244) (lf 8523603999) (lf 8523603999)) (lf 3227941)) (node (node (lf 97318121824421) (lf 882790193923571720) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188956235) (lf 7231889370199221420052) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925227) (lf 9224480015829785559082) (lf 1925227) (lf 1925227)) (lf 3342691))) (node (node (node (lf 1677860873) (lf 7526983236581629083676) (lf 1677860873) (lf 1677860873)) (node (lf 16174686353) (lf 78074720927756) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771155) (lf 1071964470836232214) (lf 134704738771155) (lf 134704738771155)) (lf 1684415537923154006)) (node (node (lf 46732801155093) (lf 8043708244528061857822) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107355) (lf 9224317869750525509644) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 108861986488346) (lf 67626072694811) (lf 67626072694811)) (lf 115457138711704186097745982)) (node (node (lf 8117414157133615890572) (lf 16510099574) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450145) (lf 8781541969884674048014) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 9076707902657212792870) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)) (node (node (lf 96218878664843) (lf 765703198936973320) (lf 96218878664843) (lf 96218878664843)) (node (lf 121509793849541) (lf 9224263830953043476500) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 9224317900536851087428) (lf 69826572574799) (lf 69826572574799)) (lf 3309941))) (node (node (node (lf 13624500363) (lf 8043564128240474112028) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 882782497342144524) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1098989367538040854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 113643749955258445950812216)) (node (node (lf 47832447000599) (lf 9371783754641110941742) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 747675606019391502) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 6272640672762163413028) (lf 138003407790235) (lf 138003407790235)) (lf 2105593)) (node (node (lf 270361) (lf 1125976880843948040) (lf 270361) (lf 270361)) (node (lf 7822338331541218279556) (lf 9224443971639603740686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 7748515309948968140842) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 103915460059277) (lf 1071950177184858120) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439695047) (lf 738675003700232214) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788374702) (lf 115462009143366) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309947))) (node (node (node (lf 7527046286980976582788) (lf 8043699236229295472668) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859460773) (lf 8560036924712169029644) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068102) (lf 16778215446) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69827243499579)) (node (node (lf 1270064576834273307) (lf 9371927876426256826426) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 7748326143371455447054) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 9224254832549881741348) (lf 16980353243) (lf 16980353243)) (lf 3293461)) (node (node (lf 1026919682631073957) (lf 1071938082556772360) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 6272586620770541846548) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 9002920928561263624234) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359063)) (node (node (lf 97318524477583) (lf 1071965570347876360) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 945846087204503574) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 9224317903835385970762) (lf 16443662547) (lf 16443662547)) (lf 878304192522305566)))) (node (node (node (node (lf 13221798021) (lf 7822176175558769311768) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 1126027458379579400) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 945849385739436054) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 137455463252086) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 936836693155233932) (lf 7379535385880762466334) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416622761) (lf 9002902897670079692812) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 9002776804577094483994) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 51129237069837) (lf 1071946882073083940) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056831) (lf 8560054940210190172174) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 7305793449980110340134) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 128105521160359) (lf 10334978056) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813212455051) (lf 9002776801278559600660) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 8781541999571487998020) (lf 8255266891) (lf 8255266891)) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 8043492070646436053020) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308953269) (lf 9224011624975863758860) (lf 16308953269) (lf 16308953269)) (node (lf 134704470319301) (lf 909835981346619414) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672215)) (node (node (lf 99516339626117) (lf 8855419026968287068190) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819325099) (lf 9076870017950147264524) (lf 12819325099) (lf 12819325099)) (node (lf 138003542139091) (lf 111061009776666) (lf 138003542139091) (lf 138003542139091)) (lf 140204310388959)) (node (node (lf 52228882915351) (lf 76967290437640) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663171) (lf 8781559984283183562766) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 9224317884044176670758) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 1053937981860438154) (lf 945847186716147720) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989769868) (lf 9002920916466635718676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584177088541573198) (lf 135253084520516) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3309943))) (node (node (node (lf 42334217707533) (lf 8043600157037493141532) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 1044912086343401484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 14093533206) (lf 47834326425623) (lf 47834326425623)) (lf 136905775554777)) (node (node (lf 31337759301641) (lf 8855392017465150701620) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 909805195020648462) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 7453250307880231714852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 1319065) (lf 909805195020582920) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 693635708220522516) (lf 1630279) (lf 1630279)) (node (lf 133056612303042) (lf 9076680883258471776298) (lf 133056612303042) (lf 133056612303042)) (lf 3244363)) (node (node (lf 792728653582860428) (lf 909834881834975240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439694991) (lf 891797393312530454) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385)) (lf 3473789))) (node (node (node (lf 43433863553039) (lf 8043744272225569259548) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437512784544570728470) (lf 9224119711366920847372) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973401673) (lf 1108019656671526934) (lf 5973401673) (lf 5973401673)) (lf 140204713140411)) (node (node (lf 102814874558603) (lf 137449759055994) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 9002704740385986658318) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 8781541981979301953572) (lf 14832803997) (lf 14832803997)) (lf 3473689)) (node (node (lf 1368103) (lf 90162369576968) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8559982885914686996500) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 115460130095146) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 96218744414351) (lf 945866977925742600) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 1098968476816801814) (lf 14027448521) (lf 14027448521)) (node (lf 2023667) (lf 135253487173706) (lf 2023667) (lf 2023667)) (lf 1117010368419266646))))) (node (node (node (node (node (lf 1204357) (lf 8043483056850111528976) (lf 1204357) (lf 1204357)) (node (lf 131404458746023) (lf 1126010965704917000) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 909818389160312854) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9224471026222716846154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764490) (lf 6862945487022662680606) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322663) (lf 9224137725765430362124) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 7453223280784909303834) (lf 8120901657) (lf 8120901657)) (lf 140204578660539)) (node (node (lf 6862900449933387776138) (lf 88520215674894) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 9002749776382260445198) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9076707901557701165092) (lf 6376087631) (lf 6376087631)) (lf 3293467)) (node (node (lf 12215189671) (lf 111055640641544) (lf 12215189671) (lf 12215189671)) (node (lf 128107132035269) (lf 7305658332095684329492) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 9224416965435002257450) (lf 132506789159081) (lf 132506789159081)) (lf 3514795))) (node (node (node (lf 581641) (lf 9371927857734559154200) (lf 581641) (lf 581641)) (node (lf 11879702673) (lf 1099009158747635720) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 1107978974740693014) (lf 1744981) (lf 1744981)) (lf 9298276040563618513076)) (node (node (lf 14161191059) (lf 8043618172535514284062) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 8781559983183671934988) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 8781532969282489057306) (lf 67626206978075) (lf 67626206978075)) (lf 1153060609606975676)) (node (node (lf 121508719730843) (lf 13288874054) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564849) (lf 9224137726864941989902) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 9224254833649393369126) (lf 14966972575) (lf 14966972575)) (lf 3260715)) (node (node (lf 1044936280432255142) (lf 882795691481792520) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634058123378647646346) (lf 107762072190996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 111063828348996) (lf 16040943787) (lf 16040943787)) (lf 3342703))) (node (node (node (lf 11476770955) (lf 6862945485923151052828) (lf 11476770955) (lf 11476770955)) (node (lf 16308953235) (lf 81373255860236) (lf 16308953235) (lf 16308953235)) (node (lf 134705007206597) (lf 1098987168514752534) (lf 134705007206597) (lf 134705007206597)) (lf 1144050661371822294)) (node (node (lf 7822230218758660702340) (lf 7822320299542938452008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845856939) (lf 7748299121773691174926) (lf 16845856939) (lf 16845856939)) (node (lf 138003676356819) (lf 127553684439066) (lf 138003676356819) (lf 138003676356819)) (lf 9445881518900173848766)) (node (node (lf 122606218076303) (lf 909804095508938760) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521434181) (lf 9002956941965119864846) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 135251071254566) (lf 1777873) (lf 1777873)) (lf 3178821)) (node (node (lf 33538124898341) (lf 1107976775717404680) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556239) (lf 8781695095570539806740) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 7748542346939895201862) (lf 140203907735759) (lf 140203907735759)) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 7896044218846057807900) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443220149) (lf 1125976880844029964) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 15570108438) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302006923448)) (node (node (lf 972878685320454292) (lf 8043708259921224646714) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685058221) (lf 1098956382188781582) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 9224137738959569895460) (lf 8389369947) (lf 8389369947)) (lf 3293453)) (node (node (lf 160532187676709) (lf 81365337014280) (lf 160532187676709) (lf 160532187676709)) (node (lf 963883583378350274) (lf 909808493555531796) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443547813) (lf 8781541985277836836906) (lf 16443547813) (lf 16443547813)) (lf 3162451)) (node (node (lf 61026184060971) (lf 1098986069003108360) (lf 61026184060971) (lf 61026184060971)) (node (lf 131406606491791) (lf 1107970178647539734) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789224625) (lf 9224444002425929318470) (lf 132506789224625) (lf 132506789224625)) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 8043618164838932889616) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 1098993765584617480) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1071947978161569814) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 134154512400466) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907356971112272592904) (lf 6862972508620426952734) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 8781532961585907662860) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 7231871359099246788634) (lf 14564384921) (lf 14564384921)) (lf 9372081034554964132026)) (node (node (lf 8043618171440365453450) (lf 1125988427461771284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 7748380186566983991310) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 9076743930354720194596) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 57727112224777) (lf 135247849242632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9002758786880050085908) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 9076870034442821681194) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3228003))) (node (node (node (lf 319511) (lf 6641539521041959993372) (lf 319511) (lf 319511)) (node (lf 16174686381) (lf 5682236762817187397644) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 945863679390810134) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040562678857908)) (node (node (lf 1220629) (lf 9371783745845017919518) (lf 1220629) (lf 1220629)) (node (lf 67624193450011) (lf 8781596011980690964492) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 7453376403172240179226) (lf 67626341195803) (lf 67626341195803)) (lf 69827243729007)) (node (node (lf 8117288054694580748428) (lf 13557309514) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548449) (lf 9224254820455253835790) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 8560199068592405823526) (lf 761945) (lf 761945)) (lf 3359023)) (node (node (lf 1342130966965354539) (lf 1071946878649925640) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388872717) (lf 8781541973183208931348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764498567338) (lf 9224281871739832057924) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 9297933718055750565916) (lf 13624270987) (lf 13624270987)) (node (lf 133053122248850) (lf 738667307118805004) (lf 133053122248850) (lf 133053122248850)) (node (lf 8117540287063797563540) (lf 1044946171204288534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050111280234678)) (node (node (lf 30238650343447) (lf 9298140892434703007788) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 9224038647673139658766) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 135250265948186) (lf 138003407855819) (lf 138003407855819)) (lf 1056881)) (node (node (lf 1318945) (lf 1071933684510195720) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 135249460641806) (lf 112713432342661) (lf 112713432342661)) (node (lf 2900074) (lf 9224480013630762303526) (lf 2900074) (lf 2900074)) (lf 3293509)) (node (node (lf 97318390292621) (lf 909820588183601160) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 135249863294996) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 9076707920249398837318) (lf 140203773485231) (lf 140203773485231)) (lf 3219847))) (node (node (node (lf 7527046280383705464964) (lf 9297996768450533867548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7305649320498383061004) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 15972810774) (lf 135804653068487) (lf 135804653068487)) (lf 69827377979483)) (node (node (lf 50029859676187) (lf 8855419042361449857082) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 6125012664882062114830) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 8781532974780047196196) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 125905424130181) (lf 945837291111350280) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 1098959680723664916) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7748542331546732412970) (lf 66528037642313) (lf 66528037642313)) (lf 3293523)) (node (node (lf 97318524510375) (lf 945864778902454280) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 882795691481792534) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011328954544) (lf 8781596046065551425610) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 878288799225069596)))) (node (node (node (node (lf 13221601413) (lf 8043483061248158040088) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 1071984262045827080) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 882798990016725014) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 135255903092846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 8043591150937750011934) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639145) (lf 7748524300655548481548) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 7748398207562563272730) (lf 16711885001) (lf 16711885001)) (lf 68727732084829)) (node (node (lf 33537051025429) (lf 2105366) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 7305676343195658960910) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 7305676356389798494246) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 101716168335525) (lf 891797393312530440) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246157188972619) (lf 7453250299084138692628) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255299691) (lf 7453376426261984362564) (lf 8255299691) (lf 8255299691)) (lf 3178857))) (node (node (node (lf 2751668233) (lf 7600770212876601507868) (lf 2751668233) (lf 2751668233)) (node (lf 8855234388183685070992) (lf 8781289767206029213708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330785989) (lf 1098986069003108374) (lf 121510330785989) (lf 121510330785989)) (lf 1684415537923153974)) (node (node (lf 1243039680132481045) (lf 7896161313535881281566) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845873339) (lf 9003056020057410568204) (lf 16845873339) (lf 16845873339)) (node (lf 67626072629275) (lf 8781541976481743814682) (lf 67626072629275) (lf 67626072629275)) (lf 115457138711701987074490430)) (node (node (lf 1302559) (lf 16778535034) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9076689875064563744782) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 9224281855247157641254) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 129205167055019) (lf 882796790993436680) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 8560199058696801173524) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 127556503011396) (lf 69826572574767) (lf 69826572574767)) (lf 3211639))) (node (node (node (lf 1155085) (lf 6862999529118679597084) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 891789696731103244) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1107996566926999574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 113643749955258445145505848)) (node (node (lf 5838725143) (lf 8043744282121173909550) (lf 5838725143) (lf 5838725143)) (node (lf 8389107765) (lf 765690004797308942) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 9076545771971115532324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 270353) (lf 738668406630367240) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 9076897040647423164430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 107763548586026) (lf 1990891) (lf 1990891)) (lf 3424585)) (node (node (lf 97318390243469) (lf 1107978974740693000) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717255) (lf 747682203089190934) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913600174) (lf 8781596043866528170054) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3342715))) (node (node (node (lf 1171471) (lf 8043708243428550230044) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 91268860657676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101254) (lf 1099009158747635734) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 13946297033705294348346)) (node (node (lf 1270064576834289691) (lf 9372026973210245202010) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 8559982882616152113166) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 7453376408669798318116) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 1026915284316102788) (lf 1107966880112607240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 7231817312605183361044) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598065704) (lf 9076707904856236048426) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424599)) (node (node (lf 131403519221927) (lf 1098987168514752520) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 1044925280483049494) (lf 5436416017) (lf 5436416017)) (node (lf 2007283) (lf 8781695125257353756746) (lf 2007283) (lf 2007283)) (lf 981891931754414110)))) (node (node (node (node (lf 882795696851353733) (lf 7895981166252251250712) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288670225) (lf 15972810760) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 1044928579017981974) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 9224480053213180903534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936845490254913678) (lf 7527109338470707314718) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416622745) (lf 9076689873965052117004) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978131) (lf 9224137733462011756570) (lf 67626206978131) (lf 67626206978131)) (lf 14020102025499227422780)) (node (node (lf 85837127663781805736230924) (lf 11140382753) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 93468018163726) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 7748515307749944885286) (lf 14967038159) (lf 14967038159)) (lf 3457321)) (node (node (lf 128104984289445) (lf 1098962979258581000) (lf 128104984289445) (lf 128104984289445)) (node (lf 129207314800843) (lf 9076563777573532024852) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 9002902928456405270596) (lf 8255266859) (lf 8255266859)) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 8855148809891132719132) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550840467) (lf 666609712141336588) (lf 12550840467) (lf 12550840467)) (node (lf 117112149942421) (lf 945864778902454294) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672183)) (node (node (lf 117110136348821) (lf 9150566932148176764958) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325083) (lf 666610811652964366) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439131) (lf 8781559990880253329434) (lf 121510733439131) (lf 121510733439131)) (lf 9445881521099734106334)) (node (node (lf 34636696870927) (lf 693631310173929480) (lf 34636696870927) (lf 34636696870927)) (node (lf 1728707) (lf 9002920913168100835342) (lf 1728707) (lf 1728707)) (node (lf 1826977) (lf 127554489745446) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 1053944578930204810) (lf 1044926379994693640) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990906280989720716) (lf 9076707892761608142868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584177088541573166) (lf 137452107808836) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375481))) (node (node (node (lf 1207006484530167821) (lf 7379535384781250838556) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622741) (lf 9395421196) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003799) (lf 1071972167417741334) (lf 65426781003799) (lf 65426781003799)) (lf 136905775554745)) (node (node (lf 84628054252200188107210772) (lf 9371900851529957670964) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 945833992576483342) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 7748398213060121411620) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 1319057) (lf 1044913185854963720) (lf 1319057) (lf 1319057)) (node (lf 5839069255) (lf 747678904554274836) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 9224254835848416624682) (lf 16443580645) (lf 16443580645)) (lf 3293515)) (node (node (lf 846773498580123788) (lf 945863679390810120) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405532717199) (lf 909811792090447894) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 130855172161606) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506557))) (node (node (node (lf 3154370575) (lf 8855419025868775440412) (lf 3154370575) (lf 3154370575)) (node (lf 12416639143) (lf 7305676342096147333132) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 1126034055449444374) (lf 8120901719) (lf 8120901719)) (lf 139105067163835)) (node (node (lf 120409073885339) (lf 88520215609352) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9224065669270903930894) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 9076689887159191650340) (lf 16980353229) (lf 16980353229)) (lf 3490073)) (node (node (lf 3154452519) (lf 91262015422472) (lf 3154452519) (lf 3154452519)) (node (lf 119310502125765) (lf 84672327663636) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899561) (lf 8781596028473365381162) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)) (node (node (lf 131403384971431) (lf 13556596744) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948559) (lf 1107975676205760534) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 137452510462026) (lf 16846315731) (lf 16846315731)) (lf 1144031966183538774))))) (node (node (node (node (node (lf 1597573) (lf 6862900443329807499280) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 1044950569250865160) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 945847186716147734) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9224480033421971603530) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786698) (lf 8043537107742221467678) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1107989974287311014) (lf 7305793435686459179020) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 7748371185964799000602) (lf 14564384981) (lf 14564384981)) (lf 9372081034555501134042)) (node (node (lf 8043492070650799079562) (lf 10805690382) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 9076536752677232869390) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 9224281854147646013476) (lf 8523604059) (lf 8523604059)) (lf 3326235)) (node (node (lf 12215238823) (lf 115454224023560) (lf 12215238823) (lf 12215238823)) (node (lf 128107668906181) (lf 7748380189865518874644) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 130853293113386) (lf 136904835670185) (lf 136904835670185)) (lf 3539297))) (node (node (node (lf 188431) (lf 6198817663272125448220) (lf 188431) (lf 188431)) (node (lf 16174686383) (lf 1126030756914511880) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 1125993373518610454) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040563618382004)) (node (node (lf 1269907) (lf 8855274911780210950174) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 9076707888363561631756) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 9002893898167406329882) (lf 52232909905947) (lf 52232909905947)) (lf 1153060609606779068)) (node (node (lf 103914386137229) (lf 1126008769299300422) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564833) (lf 7305793436785970806798) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 7453376409769309945894) (lf 17114587295) (lf 17114587295)) (lf 3309867)) (node (node (lf 1044936280432255140) (lf 891802890870751240) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8634058124478159274122) (lf 9224254823753788719124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 8781560013969997512772) (lf 16846250187) (lf 16846250187)) (lf 3408241))) (node (node (node (lf 13624254603) (lf 8043537106642709839900) (lf 13624254603) (lf 13624254603)) (node (lf 16308986003) (lf 9002677717688710758412) (lf 16308986003) (lf 16308986003)) (node (lf 121510330671253) (lf 1107994367903711254) (lf 121510330671253) (lf 121510330671253)) (lf 1144050661371822262)) (node (node (lf 7822230220957683957892) (lf 9371846801737359360040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16845856923) (lf 81373390077966) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066907) (lf 9003056027753991962650) (lf 122610245066907) (lf 122610245066907)) (lf 1056895)) (node (node (lf 855771900802187406) (lf 945832893064773640) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 178126521466949) (lf 9224317870850037137422) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777825) (lf 137450094542886) (lf 1777825) (lf 1777825)) (lf 3195205)) (node (node (lf 24741897609229) (lf 1125991174495322120) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 9224416953340374351892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 111063962566726) (lf 140203907735727) (lf 140203907735727)) (lf 3506553))) (node (node (node (lf 112710479093893) (lf 8043618171436002656284) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056213) (lf 7305604284502109274124) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415303) (lf 1071984262045827094) (lf 135804250415303) (lf 135804250415303)) (lf 9445854496202495295672)) (node (node (lf 118759605141657) (lf 7896161328929044070458) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 1107963581577740302) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 7305793448880598712356) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 99517413531813) (lf 747678904554258440) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263121064130) (lf 945837291111366676) (lf 113263121064130) (lf 113263121064130)) (node (lf 15369543845) (lf 9002902914162754109482) (lf 15369543845) (lf 15369543845)) (lf 3195219)) (node (node (lf 61027123585067) (lf 1107993268392067080) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 1125984577425457174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 9224480031222948347974) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3473791)))) (node (node (node (node (lf 106662426919044) (lf 7822320286348798918672) (lf 106662426919044) (lf 106662426919044)) (node (lf 8781505959783715651726) (lf 1108000964973576200) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 50033618231379) (lf 1098969576328445974) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 135254024044626) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849072140) (lf 8043564129339985739806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9076680866765797359628) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 91269800181786) (lf 14564368585) (lf 14564368585)) (lf 9298289549712696230074)) (node (node (lf 8043618172539877081226) (lf 108856349040662) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 91268994875406) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 9224317882944665042980) (lf 8523604047) (lf 8523604047)) (lf 3490079)) (node (node (lf 89464347826477860678582280) (lf 137447140933640) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360290627659) (lf 9076545763175022510100) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117020815994978472) (lf 9224443987032766529578) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260771))) (node (node (node (lf 581655) (lf 6862900449926877265948) (lf 581655) (lf 581655)) (node (lf 11879653521) (lf 6272532573176966791180) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 1044942872669356054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 29139004497941) (lf 8043681222930297585694) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 9002956940865608237068) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 7748524308352129875994) (lf 67626072694859) (lf 67626072694859)) (lf 69826975227999)) (node (node (lf 8117414157133615939732) (lf 14093533217) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515697) (lf 7453376396575170412558) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 111061815083046) (lf 1056857) (lf 1056857)) (lf 3522863)) (node (node (lf 1342130966965370923) (lf 1107975676205760520) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912724082885) (lf 9002902902068126203924) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8560235113882099269700) (lf 1957999) (lf 1957999)) (lf 3539313))) (node (node (node (lf 11476885643) (lf 6715398554930970476572) (lf 11476885643) (lf 11476885643)) (node (lf 133053390684306) (lf 747674506507763724) (lf 133053390684306) (lf 133053390684306)) (node (lf 9003002018649834406036) (lf 13556596758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 3691192343) (lf 8043618181331607306286) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 693632409685639182) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 137449289236506) (lf 120410684874907) (lf 120410684874907)) (lf 2105599)) (node (node (lf 270367) (lf 1098955282677071880) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 137448483930126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 7305793452179133595690) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 103915460059301) (lf 945849385739436040) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 137448886583316) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 9224281872839343685702) (lf 140203773255855) (lf 140203773255855)) (lf 3244411))) (node (node (node (lf 7527046286980976582794) (lf 9371783744745506291740) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 7748371178268217606156) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176198) (lf 16375513110) (lf 999917878962176198) (lf 999917878962176198)) (lf 69827377979451)) (node (node (lf 50031738724379) (lf 9150566947541339553850) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 7231817309306648477710) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 9002893903664964468772) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 99517413499013) (lf 1044916484389896200) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1107966880112623636) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 111062083518506) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 97318524510351) (lf 1044943972181000200) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 891802890870751254) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 9002956974950468698186) (lf 16577896691) (lf 16577896691)) (lf 878304192388087836)))) (node (node (node (node (lf 11074183301) (lf 6862900447727854010392) (lf 11074183301) (lf 11074183301)) (node (lf 3288719377) (lf 1099005860212703240) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 891806189405683734) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 137454926381166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 6863008537417445982238) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 108861046964236) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 93468823470106) (lf 14564270233) (lf 14564270233)) (lf 68727732084797)) (node (node (lf 51129237069845) (lf 137449758998550) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 7453250295785603809294) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 93469628776486) (lf 14967070927) (lf 14967070927)) (lf 3309861)) (node (node (lf 128104447402149) (lf 945840589646282760) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 93468420816916) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 8560181070686570725444) (lf 7449960523) (lf 7449960523)) (lf 3211625))) (node (node (node (lf 4899151881) (lf 7822131141761518780444) (lf 4899151881) (lf 4899151881)) (node (lf 12550856885) (lf 9002650696090946486284) (lf 12550856885) (lf 12550856885)) (node (lf 134705007206611) (lf 1107993268392067094) (lf 134705007206611) (lf 134705007206611)) (lf 1684412239320891446)) (node (node (lf 1243039680132513813) (lf 8043735266125826129950) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103916399583387) (lf 130851279847436) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 9076689881661633511450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204578889967)) (node (node (lf 17044242358287) (lf 1126035157578367094) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 7748542316153569624078) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 115459861659686) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 837765199746654346) (lf 891803990382395400) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793849485) (lf 111060607123476) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 130855037943876) (lf 62129856700463) (lf 62129856700463)) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 8043591149838238384156) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661720085) (lf 909804095509020684) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1126010965704917014) (lf 1761367) (lf 1761367)) (lf 113643749955257345633878072)) (node (node (lf 47832447049751) (lf 7822239241346715402292) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 882783596853772302) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 7231889378995314442276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 1319071) (lf 765690004797243400) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 9224470993237368012814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8781532978078582079530) (lf 1925315) (lf 1925315)) (lf 3457353)) (node (node (lf 103915460010125) (lf 1125993373518610440) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 765696601867108374) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788145326) (lf 9076743949046417866822) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3391869))) (node (node (node (lf 25840603766799) (lf 7896161312436369653788) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 9002758782482003574796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 1108016358136594454) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13946306040904549089338)) (node (node (lf 102815008792731) (lf 88520216551438) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 84671925010446) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 7748524313849688014884) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 1026919682362613892) (lf 1125981278890524680) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 7453178241490100633620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 9224281857446180896810) (lf 132506789388489) (lf 132506789388489)) (lf 3391835)) (node (node (lf 131403519221903) (lf 1107994367903711240) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 11006148630) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 9224416983027188301898) (lf 16846348531) (lf 16846348531)) (lf 981891933633462330)))) (node (node (node (node (lf 122889) (lf 8043618169236979400728) (lf 122889) (lf 122889)) (node (lf 7583703057) (lf 16375513096) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 11408850966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664461493)) (node (node (lf 936845490254913676) (lf 7600896314765679738910) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622837) (lf 9224263826554996965388) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 7305793443383040573466) (lf 51133398278171) (lf 51133398278171)) (lf 14020102025498824769596)) (node (node (lf 86322065875085) (lf 11141390374) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 8781415869095107444750) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (lf 3506473)) (node (node (lf 8560118009301034123428) (lf 1107970178647539720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478226456770) (lf 9224137730163476873236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 9076689904751377694788) (lf 7181262891) (lf 7181262891)) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 9150296715071022415900) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308936851) (lf 7453151215494289850380) (lf 16308936851) (lf 16308936851)) (node (lf 134704470319253) (lf 1044943972181000214) (lf 134704470319253) (lf 134704470319253)) (lf 136905775308983)) (node (node (lf 6641530511650192507012) (lf 9298140884738121613342) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845889723) (lf 6051198666989325418510) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139083) (lf 9002920919765170602010) (lf 138003542139083) (lf 138003542139083)) (lf 9445881521099734106302)) (node (node (lf 52228882915343) (lf 738667307118723080) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 9076707889463073259534) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 9076843010646034153510) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 1053944579064422538) (lf 11140382728) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 9224281845351552991252) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 9076870048736472842308) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408249))) (node (node (node (lf 86321394720901) (lf 7527109337371195686940) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187381) (lf 1071933684510277644) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 1098993765584617494) (lf 65426780905495) (lf 65426780905495)) (lf 136905641238713)) (node (node (lf 84628054252200188107210760) (lf 8043618185729653817398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 1044913185855029262) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 8560054952304818077732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023)) (node (node (lf 1351717) (lf 9529573384) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 765693303332192276) (lf 5839118407) (lf 5839118407)) (node (lf 15638241477) (lf 7453376411968333201450) (lf 15638241477) (lf 15638241477)) (lf 3342667)) (node (node (lf 846771849111306380) (lf 1044942872669356040) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131406606491847) (lf 1044919782924828694) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 134153707094086) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539325))) (node (node (node (lf 113811198713999) (lf 9150566931048665137180) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 7748398199865981878284) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1126035154961088534) (lf 5973401625) (lf 5973401625)) (lf 139105067032763)) (node (node (lf 102815008776339) (lf 1318920) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 7748371179367729233934) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 9224263839749136498724) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 100617059377319) (lf 93461307113480) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 8781343814799604269076) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 9002956957358282653738) (lf 128108474212521) (lf 128108474212521)) (lf 3440993)) (node (node (lf 105015105904783) (lf 1071967769371164680) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448465) (lf 1125990074983677974) (lf 14027448465) (lf 14027448465)) (node (lf 2056435) (lf 9003083075740035301450) (lf 2056435) (lf 2056435)) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1204363) (lf 8043492064049366286352) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 14093533192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 1044926379994693654) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 127557442535506) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 6862963501421172195358) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 7453367388276404027404) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 90170288537626) (lf 14564384969) (lf 14564384969)) (lf 9372081034555501134010)) (node (node (lf 8043618172539944263826) (lf 909815645347594260) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 9224110705267177717774) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 115459727441956) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 1384489) (lf 180232) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045382) (lf 91269397528596) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117024664621449416) (lf 135251339690026) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162467))) (node (node (node (lf 319503) (lf 6346391615862070296604) (lf 319503) (lf 319503)) (node (lf 11879686313) (lf 1126034055449444360) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 891820483057057814) (lf 46734814781461) (lf 46734814781461)) (lf 9150688575524852891828)) (node (node (lf 14161240211) (lf 9150422816960100646942) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 9224281840953506480140) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626341195851) (lf 9076680874462378754074) (lf 67626341195851) (lf 67626341195851)) (lf 1153060609204125884)) (node (node (lf 121506572181645) (lf 945866983227408458) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548473) (lf 107761669537806) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 108862791794726) (lf 778329) (lf 778329)) (lf 3326251)) (node (node (lf 1400875) (lf 909817289648668680) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7453376399873705295892) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 9002920942854914785348) (lf 16846250155) (lf 16846250155)) (lf 3457393))) (node (node (node (lf 10403045515) (lf 6862963500321660567580) (lf 10403045515) (lf 10403045515)) (node (lf 102266796671122) (lf 9224038646573628030988) (lf 102266796671122) (lf 102266796671122)) (node (lf 134704470204565) (lf 1126008766681628694) (lf 134704470204565) (lf 134704470204565)) (lf 1117028513516011702)) (node (node (lf 7822230220957885309060) (lf 8043618180232095678508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150619963546) (lf 8781316789903305113614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356811) (lf 130852219371546) (lf 138003676356811) (lf 138003676356811)) (lf 1056893)) (node (node (lf 999903581619609754) (lf 1044912086343319560) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747322053) (lf 130851414065166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 9224443984833743274022) (lf 1712289) (lf 1712289)) (lf 3227973)) (node (node (lf 11068316686594672508940) (lf 882798990016725000) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912858300615) (lf 130851816718356) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 8781560015069509140550) (lf 132507191861423) (lf 132507191861423)) (lf 3539321))) (node (node (node (lf 6346382602072256233604) (lf 8855274910680699322396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443154597) (lf 7748326142271943819276) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631495) (lf 1108013059601661974) (lf 122609976631495) (lf 122609976631495)) (lf 2056315)) (node (node (lf 1269787) (lf 8043735281518988918842) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1125977980355657742) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 7748515306650433257508) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 95119098552453) (lf 891794094777597960) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661167575234) (lf 9932292116) (lf 117661167575234) (lf 117661167575234)) (node (lf 1099005867796758692) (lf 9076689890457726533674) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3227987)) (node (node (lf 61026049810447) (lf 1126007667169984520) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 747687700647411734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731607728) (lf 8560235117180634153034) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506559)))) (node (node (node (node (lf 10000375941) (lf 5829873772398985314328) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 1126015363751493640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1522266157846528083) (lf 1107976775717404694) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 137453047332946) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 6862999530218191224862) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9224254819355742208012) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 7231889373497756303386) (lf 16711885013) (lf 16711885013)) (lf 9372076526007534436538)) (node (node (lf 1286173) (lf 108860308766742) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9224119712466432475150) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 134151425392676) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 89464347826477860678565896) (lf 747682203089190920) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246156383649867) (lf 9224119715764967358484) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621220008) (lf 9224471008630530801706) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309923))) (node (node (node (lf 581671) (lf 7379409283991684235292) (lf 581671) (lf 581671)) (node (lf 16174686377) (lf 7305550241306580729868) (lf 16174686377) (lf 16174686377)) (node (lf 119311307530437) (lf 13153894422) (lf 119311307530437) (lf 119311307530437)) (lf 69827109511255)) (node (node (lf 46731190542357) (lf 8043699237328807100446) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107371) (lf 9076743917160580661260) (lf 12685107371) (lf 12685107371)) (node (lf 50033349713947) (lf 8560181047596826542106) (lf 50033349713947) (lf 50033349713947)) (lf 115457138711704186634616894)) (node (node (lf 8117414157133615939724) (lf 16375881844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 108861181181966) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 8781559997477323096102) (lf 729121) (lf 729121)) (lf 3424565)) (node (node (lf 102816082665643) (lf 1125990074983677960) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 9076689878363098628116) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 115461874925636) (lf 69826572574827) (lf 69826572574827)) (lf 3178869))) (node (node (node (lf 13624369291) (lf 6862972507520915324956) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700690) (lf 765688905285681164) (lf 133053390700690) (lf 133053390700690)) (node (lf 9002984002601856041108) (lf 1071967769371164694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440393833)) (node (node (lf 5838675991) (lf 9297996778346138517550) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 738668406630432782) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 9224470999834437779482) (lf 138003407855771) (lf 138003407855771)) (lf 2105597)) (node (node (lf 270365) (lf 1107962482066030600) (lf 270365) (lf 270365)) (node (lf 8412670172896167502018) (lf 9003083042754686468110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 7453367404769078444074) (lf 1990885) (lf 1990885)) (lf 3211591)) (node (node (lf 95119232770189) (lf 11408850952) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 9224443974938138624020) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374734) (lf 8560235114981610897478) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3277179))) (node (node (node (lf 7527046286980775231620) (lf 8043681221830785957916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 7748380185467472363532) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621101266) (lf 16509747222) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727731871803)) (node (node (lf 50031738740763) (lf 9298140900131284402234) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 7453178238191565750286) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 9076680879959936892964) (lf 14832853197) (lf 14832853197)) (lf 3277077)) (node (node (lf 810742502202318980) (lf 9932275720) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 1125981278890541076) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 8781559999676346351658) (lf 66527500509225) (lf 66527500509225)) (lf 3391829)) (node (node (lf 131403519221931) (lf 13288128520) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448841) (lf 909817289648668694) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 9076743951245441122378) (lf 16846332147) (lf 16846332147)) (lf 981891931620196380)))) (node (node (node (node (lf 13221666949) (lf 8043492068447412797464) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 1108013059601661960) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 909820588183601174) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 135256305746036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114910844559503) (lf 8043600158137004769310) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622839) (lf 8781541968785162420236) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 8781415875692177211418) (lf 16711884953) (lf 16711884953)) (lf 14020102025499227619388)) (node (node (lf 33537051025421) (lf 10805788698) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 7748398200965493506062) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 9224137740059081523238) (lf 17114587355) (lf 17114587355)) (lf 3326245)) (node (node (lf 128104984289447) (lf 1044919782924828680) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509478091) (lf 8781415872393642328084) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 108864805060676) (lf 7449960491) (lf 7449960491)) (lf 3260777))) (node (node (node (lf 22541666230281) (lf 7895918118056491204636) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282405011) (lf 9076437672385918910476) (lf 12282405011) (lf 12282405011)) (node (lf 121510330785941) (lf 1126007667169984534) (lf 121510330785941) (lf 121510330785941)) (lf 1684415537855774774)) (node (node (lf 117110136316053) (lf 8043744273325080887326) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393259) (lf 135249326424076) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 9224263834251578359834) (lf 121510733439179) (lf 121510733439179)) (lf 140204578824415)) (node (node (lf 34636696870935) (lf 666609712007053320) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630403) (lf 111060204470286) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 9002956955159259398182) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 1053944579064430763) (lf 909818389160312840) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990906280989769924) (lf 8781559987581718446100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 134153572876356) (lf 69826438094895) (lf 69826438094895)) (lf 3277175))) (node (node (node (lf 42333143965709) (lf 6863008536317934354460) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 945832893064855564) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 1044950569250865174) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554793)) (node (node (lf 13745439023113) (lf 8043618184630142189620) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 891790796242731022) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 7305676355290286866468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3252619)) (node (node (lf 1319069) (lf 882783596853706760) (lf 1319069) (lf 1319069)) (node (lf 8412670172895966150788) (lf 9224480000436622770190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 9002893906963499352106) (lf 1990851) (lf 1990851)) (lf 3162443)) (node (node (lf 846773498580123812) (lf 891820483057057800) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131406606491851) (lf 882790193923571734) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144045712696787118) (lf 9224317901636362715206) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 8043735265026314502172) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9076545758776975998988) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1126030756914511894) (lf 5973401685) (lf 5973401685)) (lf 140204713140459)) (node (node (lf 102814874558611) (lf 88520619204628) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 8781343811501069385742) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 108862657576996) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 1026919682631049348) (lf 84664140349448) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 7748326146669990330388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 8560235099588448108586) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 105015105904807) (lf 1126008766681628680) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448525) (lf 1071946878649925654) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 130855440597066) (lf 16577880275) (lf 16577880275)) (lf 981902379597906006)))) (node (node (node (node (lf 188425) (lf 7822320290746845429784) (lf 188425) (lf 188425)) (node (lf 11879702701) (lf 16509747208) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 1071950177184858134) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664330421)) (node (node (lf 10403094675) (lf 7822257243650597011486) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 7748542315054057996300) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978123) (lf 7453367395972985421850) (lf 67626206978123) (lf 67626206978123)) (lf 139105067245757)) (node (node (lf 103914386186389) (lf 1125991177113255974) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 9002776797980024717326) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9002893904764476096550) (lf 14967038111) (lf 14967038111)) (lf 3162411)) (node (node (lf 1044931881915957412) (lf 1125984577425457160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8043708269824413548682) (lf 7305793440084505690132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846282987) (lf 9224263857341322543172) (lf 16846282987) (lf 16846282987)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 9297870667660967264284) (lf 9597722763) (lf 9597722763)) (node (lf 12550856851) (lf 7748299120674179547148) (lf 12550856851) (lf 12550856851)) (node (lf 134704738771141) (lf 13288128534) (lf 134704738771141) (lf 134704738771141)) (lf 140204310421719)) (node (node (lf 7822122132367603810436) (lf 9371927861033094037534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001528610987) (lf 6272559595874242691086) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733373595) (lf 115459056353306) (lf 121510733373595) (lf 121510733373595)) (lf 9445881521099733975230)) (node (node (lf 52231030431771) (lf 747674506507681800) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 9224281842053018107918) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 130853024677926) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 1417261) (lf 1071947978161569800) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 8560235087493820203028) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 9224444001326417690692) (lf 132507192090831) (lf 132507192090831)) (lf 3424633))) (node (node (node (lf 95117487743109) (lf 7600896313666168111132) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058213) (lf 1098955282677153804) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 1108000964973576214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445854497302812360888)) (node (node (lf 84628054252200188107194376) (lf 8043681238323460374586) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 9529638926) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 8781415881189735350308) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 160531650773029) (lf 1107963581577674760) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 882786895388655636) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 7748524317148222898218) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 846773498580074636) (lf 13153894408) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 10334978070) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074449) (lf 135253218738246) (lf 132507192074449) (lf 132507192074449)) (lf 3359103))) (node (node (node (lf 113811198828687) (lf 9298140883638609985564) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292327) (lf 93467883945996) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 7231862351899992031258) (lf 5973385241) (lf 5973385241)) (lf 140204578857179)) (node (node (lf 120407194820755) (lf 2105352) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 90169483231246) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 7748542328248197529636) (lf 16980353181) (lf 16980353181)) (lf 3244315)) (node (node (lf 100067236446375) (lf 107756703105032) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035271) (lf 90169885884436) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 9076743933653255077930) (lf 136905372803273) (lf 136905372803273)) (lf 3473761)) (node (node (lf 131403384971407) (lf 1098989367538040840) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 765703198936973334) (lf 14027432137) (lf 14027432137)) (node (lf 1990867) (lf 9076870052035007725642) (lf 1990867) (lf 1990867)) (lf 5829873768000938803216))))))
set_option maxRecDepth 524288 in
private def p25735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a636985e88bcf1b4c2f345e58da617921a8c33506a10d5e19a8356883b0cec20e441b8676106a77fc59d07210d3e19a834e86cf0cdc1b34365866e0d9220fc33b083d108619d8420873b0ce41ce43a586720e921cfc339073d0e8e19c83a28d4f1b3c35346658da21992361c6cd0d85198e36886628cc31b44330465f8da2197a360c6cd0d811afe36686be8d7b1b3435e46bb8d9a1aea352c6cf0d491a8e36786a29cf7056c77f47bf80a239ea38cc7c10e311cfe18e85310f7e1cfa39ac73506393c8e0158c629e430c743a0873e86d30cdc1f083689e3f16642cd8d6c9e17165c6c44ecd88ae387625683930f3b39fc20a42118a9638743ce420b84160c8c10847e18b263c2a395c7e10e551b7e36f815e8d3b012434e4e7d80923b323adc6751cfa1d6a78ec1f903093c6e0fc85590482061278cc04901113c5e32786349c8313341d247b78f3e1eda3e7c79f0f9d1c3e2ca8e408dbf152c36f870e8f6b1ed43ce4f158b261aac3e64f138d5619d2711c59909660e4a3e6c6751c461f32788c4b11e193c3e0e281aa9cdf078471347d38cea39bc20a47278e4e19d439987d29e1b1e3420a4f0b8d5616f23cdc7cb0f351e463c8854a9e13167472348cb918e19b44654f0780ee01e44464f058966166471d4f03829e02bc14580de8c1f183c30d85589e03145c36145bb8b7615b43194eff881208c404d4efd85da1a9277dc3ff09de15222eec6cb0bb93be6367829d0c2a1982098c15702613bde0d78eac9deb17e40548420818f0b6434d40c1818e000c0604ef38a6614dc1dc4ef1890e146c1fc85489dab14c476a81408dcf0a3c24185310dce036a777c045073d038e24580e29d9b07e40de47a78f4e0d0a146c00f1d99063e146818e9ddb1eac374c7830dd13bae10e83f501193af60208ebc9dd317b4773c55b0ab109ce2b182728237053c16c811a8d3b07e4044411b89d61a7408d48bf813e398a455c5ed0ab122062f9855890db15842ac48419156220443680ef108122ae45f88ab01d623c2772c3370ab13b8e1a383ba917f03b407488be9dc30ab40d547a9809200321aac56506a91c6e3d4871a8def1f0437b4edf801e027c00647398e720c7276ec15101be024476dc6f70f821b92398c7e10e611bee3c186fa9db3012c006411b85b2046a76bc0a308393b5638587788dcf1bdc3e0877c8dbb1b74373470b8fc21c2a3d9c7cb0f650d6e1ad83429d87158c0ba48c586e62312714c3450dd73b0c0b046e18dc21baa3a7c35f0e9e152a36bc6d71c513b4e054800c9da31c241a247878f0e152a723c54b1c8e0e3a3d3cec302bd1d5636e87a68c571ea43aa46258c56153c3124ecf80220032766c04300193b2e05584529d93003c0064ec7808a00323eac7d70fa91ef6216876f0f793b1676283448dab152c36a87869d8b1d3438b81629d871c543a5c7770e953b062f885588dfb1b8437e4ebf814a00323a1c3410e13152c3a186df8f921e1a34ec7090dbe1f6c34e4ebd814e003275dc5fd058a02941274eb9808e0432718c3a91c613ade0538eb5808e0032759c25702c5212e36685210a91211e2c0866485af0b5c16782cb10950b5e42382d710d503e619b836881ef03e407b800c9d6314c435787df0ef104260ab84f302113abe0ab82df06020cca756c21f03b5042628a8548820f042400381069d4b0cd41fc85151d523a942a48395091a0d5a2f5c6d3080a17aa29cc5390a760cca755c6d30bd53aa627684ef06ad1cde39b831c9c3f152c70f81a89d4b0fe475285489d4f0cd41aa4e9f9d3e0c72752c37b07cd3a8e19b800c9d4317e412647bf8dc21e1236dc6db0f7d1ca63eb87288edf1f5c3b747818dbe1e042984e9f8e6a1f7e3f087de9d3b34342578d049d37124c3314e9981e61d9c37fc7b50dfd3a5e15e85fd04fe092274ac2bd04fe17f41274e938b0a1992748c5a5076d1cbe3e0872e9d1f17d42ac4e8d8b4e1562745c2e3044e0cca070c15901c13a2624683ff068e0e22743c26b032605d2738c3351ce112462488e809c7f38fc0d54e858bfa1562741c4f508a503960ac849501c93a060ac80e4828b055418281449cff1d643b34e7d8eee1f4273dc3390b520e9273cc6b50c9539de2d382c3037939d62cf855886c70cdc1b146b38d8a1aca383c6c709d60c7408d87370fae1c1a739c6cb0bba0c743d387a90e7539c621d841e9cdf1d9c736c7b50f9939ae2b185589cd317e42ac4e67814200323b8c7e10ee11d7e3f0875e84e709cc0bb47898f12152a3a8c7770ea139961de8e368db31b643934e63802a00323acc7b50eb11c86390815f0dae1c42730c4251ca11c5e36c87169cbf0ce400983b306ad1b5636a870f02c539762128e5b882639661a28e579c5e1d8a72ac01700191bb63e486ec9ca7115420a476b8eee1daa3c6c78d0a9539462a584130f1b1e343b4c79f0ed1393e1be85869c9b044405a4e4b8f1a152a724c7c90e1d391e70e87589c8b38840d54e43874e38ea71bce37072539062a583bf0f1e38f41c94e31872238c41a04e3f8e4a38f63bb875a9c7738dc1c84e39802638aa71bce230eb138d61c88e33868a38c63ab8e2f8f921d0a716c347076d016e088805a9c5700fc006474f8f121f2c3a74e298e4206aa713c54b1c3e06b2712c7b50e41388e36b878b8f16152a710c54b1c3f1c8470ec7b50f15) (q (ReplayFast.packedGroup 6 0x2052826c0510375412e030809ca09301440de5047808a0ecc1d050458e960d0a821c457108d1d3e317874e8c631aac31850418f0a1e1a81fc16503ad40f62fa846ea077095c0b05039838a3aca81bce2f0e3d1f862ce87e09e5b09dc128824a8fc33cb41c7421184221f8281ac64f0c6140ce2c9854aa06306fc0af502f86d61d0a393c727035940b63e78722a0571094423440f884a103a814c0a90841409e1d48e468e431c840d5416d800605b412650258faa1de2811c0470206017404050218846407e3848342a03b405c31b501b895a105280cc4ad1e19405e3db8e4a8daf1b5c3b345af8ed616ba80ac2c1037916be2d7854aa0271e243c78572a023011c0a34f3f838a3cfa36fc1c50dbd403e2e686c286370a5c331415382a61df43bd86dd0dee023c18d80dea01b04ac09782e50185402e27684d8a01317f405082650499401e00c8352a00b0ba40ed50038a9a0e041b384890b0d4006199827b1fff06640c14ffd844a179a105c20b041a08840c14ffb891a12141b14ff9804200ac4bf4ff78bf6133c053841e9feb02240418ff3844602727f8c021005626024d9c9b3003e30027f7c23702dd3d060f08f409fdb14742374feb8a420f927f4c36b06cd251652b801f12893f9e34c87d50e6d3f9622d84109fc7108c24c841e9fc306540c14fdf803a00944c44fdd84ca3e6a7edc455084610727ecc4cf014e3e327ebc3b700d93af619d8ebc9d6f0cec75b4fd5828e02227e9c2e3043e0cca7e8c021005626127e7c0f9155b0d94243846e947f28fc2158aac9f9b1a3c34384f11f453f2e32785729f93126477f4fc78bde187c346460d884a18327e2c4011d552e2e2128b8a9eab17f412f8f549f8708ac2f34f95805e3e527e0c36f132d3efe1fd83649f7b06540c04e9f9d3e1ac27ddc26704953ee6257878b0a961d643b58f3c9f6f39ac3734fb5890e147c2374fb3803a26d27d8c0111c553ebe2088fad86d611541b34f6b89f201b2796cf6b0eb9268e054824e80e301c44d14cf599ea00b45f84beb9e5a0e4a038c01f17d501b6038800100d93eae2fd841f083a118c26143cb87963da27d4c68d0d0e0c343664fa782fa163a7d2c57d03013e8e17386a69f430a5c3304f9f87963e761bf83649f3702a412647118dae1c427ccc5fb06fe0e042618f8d083e119c21a85489f2f028c21b841e8ae3193c2b84e5986d639627cac02313713e3e7c7841e898712e426185489f27007c4d94f91887210747c7c00306ad3e362fd84209f17024c0334f898b3e3b9a7c3c2c50f3d3e161fd85e69f070e4c7c0ce7f082525e6016802312f13dfe2cf886c9efb07cc7bdc19703013de600e8ad49eef32942148b72824304140ab81210a913dd6330858e9ee710a42084ee78bde3b9a79cc4af1e713dc673f83929edf19842c44f6d8c9a16227b5c6d903513da61bc83648d170df41b246898d16154c34441e783ce06a27b3c76908210d7e1df835e8e1b1c3418e4f6586fa0d9a7b1c58b0b0e0a847b0c4890cc13d7e19a855d0ab13d761b584231d4d3d6e1528277049d3d661b989929eaf193c3054847908e152a509ca13003e31927aac2b304993d4e13681931d851f2e2b287ca84df09bc0bb42ed89fe0bb40984f518d6e173a7a7c2a503553d360f98f4b832206027a4c2691c813d1e22b845b17d93d161fd8f449cb339641b24f45845e3aaa7a1c18b02bd3d0613b81849e7f1e2c71281a903c21e1c7248181030e057a79ec6e7072639ae22a8e6a9e7712bc1b28367077a115479cc3931cfe1b9a79bc18703013cd63b587149e6708140c04f3187c20d92797c2eb0d4d3cae0c2818303c2061c7954f2d877a0d92795c72103513ca60af8f2783523c960c381e103013c2e0208013066a0032436c3350bde21b2781c64f0c6b1e243d986349e03349c0168c089dfb167c19b87ae9dbf1e043f34e938aca0d5a2ecc2671c8115c631885710d5217642e74e8b8aca00641ab4e6b877a03e272cc3bd071d39062fe82c51c73029412648478ed610423ebc78d0dcd1f2e00c81768f9339fc1c847c19cb210423d7c5ef1cd51e7e020809f023a042a3cac4af07251c1e12881628dcf12bc20a415182a21b9a0a7c14f0e0d1e4e0278e408f0711fc78140c78d8e031a3bbc0411dbd1b4636888468e830a6474547338da23a4a32ac6c90ca9194e36486528d5f1b1435746b18d8a1ac2045c1530115194636486508d2f1b1c34b409182a60242046c1530119037e0a880de81b7054406d40dd82a2037234cc6c70d311a6e363869a8bb71b2c2ed472d8e821cb2386c7830e191c1639987048de71ccc37947038eee1c0a378c7770de11b8e3bb86e28ee71f043b947538f821d4a3bac7d70ee91c063cf87008ddf1e7c377478f8f961e523c2c7c90f5d1dfe3e487928a971e3c2a545318f0a14c23bec77f0a611dee3be85308ef31dec298473d8ef214c218ec73d06391cee39d831c829b0cd471c408f82a6023a0a0c14d02813bde2c98f0a8d9b1b347804e9b8da23a6a367c6cf1df93bd619d8ef481c70564071435580320d52777c3391ddd3bae16e8ef684e700541394ed782a63baa754c33b1dad3a1e19a8ea88da70054743409d82b6027204cc15b0131026e0ad809a825b055c0964353866a0d4a095c157025504be0ab812e87430ce41d0414982aa05220a3c155028d) (ReplayFast.packedGroup 6 0x191473c84890cca167c23682bd22aa437c2bd86d1032e15642e783330a720ce419b854707cd11b614085f90c8a1224124824f13461a1c347800b0c2a11b40c185590af644e28aac2b322aa0b9c1244ea58766004c82383a3225e3a941a9519b85220a128ccc4571ee5465e89f8548a32b087c0ef519386ca03e41b584552269464605282b10499463e157824d000e06ea8c6c1c502bd11b6289846ca31707e40c051898b46174a8c3c4f3025d461635f8f890d85460e28f8146a1b316a486c5181853a1864332517f845202728bec43f088615228bdc5a303fe06f28bcc36707f203e274cd15109623a628bbc3a307ee0e92838c06d00ce13bc83850af8582013400a8265048e09342a9854f202a06ec0ba821f061207348575175858241328b9c5250d7d45c62cb854a8f270ce40538793099a154c210516f83fa07b4199516d814a0934148824ea1770ecc1cf4ec3860205dc85d8ec2a2d70dec7535169884e104a389c5a107491bbe3778712a2cf16a418f82bf221244028b2c37d0aba162a40cc45b20a5202640480391031458e35a85cea2c3099c761515f801e02fa72bc1fb0ba5103e2128e57081d414e2c99052a2bb056c0aa915b87aa020a71fceff0b3a38fa8acc6f70e71240e16c869880eb01d447dc8fb003e240a8abc5f3049545562fe82b30d0d454e14c829103051bc62159130806b1bc43a580b3006a0d0a898c3730c9e0d0c8988572a2a312c420a41dd85620cca098c4f3026107660ec832903b9453e19683270522076c0b74edb843a0fd42ee4475851e120c06e8edb011d11c623a853508e1453603a82fb0281452e149822102fa068a8a4c28f0ca1451e2928148a28b12c420951438aa645060c281830496093c18182210532098c199513f891a12141b3513d89b6136428a913b88ce03e289cc64b0c8a1194332423d8a9e08f40bb51378a6614fc1f441d583a6075419951358822395e72b8342a2670c3428e86410d8544c63a58798a25f012c1ea83a086ab0cdc1b08ef1200e13d41aa512d81f2174c2ea859f211d17a68708fbf0bd144ae2f58fbf1d5544a61b280f9090e0e22851c225214643841b251278b420f6c1d0512588b21042891c4011ff944861fd85e4a23f060c18482911fa544762b28174a2371a8c353853309e21b0c347511989e21a9288bc295030544560dd81bd039a0724889c1f7066506c60ca855f000205cc0d88fbca22306bc7de510f87f6428c0dc81c91d5544362b188aaa217145c34186bea21316a418883072091441e249848f06a944162d4830906024122881c311201d4406344868f0bde1a9a875c0190aca01442d490e502ee05cc0dd82db21d543fe29090fd861a1afa749c0510b523a4c86c50fb8b9e43e62eb90f7844a3aaa87ac5130a92121c24283549de33bc428d8355090a1522749c0190aca3a4c1d19007091a145427683f90a9143ce2d490d90f7e43c61b280f91df7144c77d5025a04a1a62877c4ad082543b62d181b8a1d716a482681b90606088419950e989fa04c2873c4f9026143960bb829902e5438e1b98340a1c310142f450df840a061286ec4f50a91436e0b982e302e9436602883a0a1af148436050d5854215ec0d2500f8a42403a869c3fd013543462c281a4a19f01240fc85a3217f42fc73e50cd88ae3ce2865c1bd05ba06e2864c1eb218f08bc0c050c58b46175a77dc4871df542f60c090bd0379430e1d8837b0a91430602885a9209242fe0c090bd83720c0485dc293216142e60de90b1037142de185851f029142d61828148a167148c29285d6a09b16a482650b1844e0b7419950af85260cca856c42b068542ae20986f30ed942a60ad8155089707e40404273889209cc22550a79cae104a852c5ff0839428e1fd85c7044a17a2850c1fb0309427e20285e4a13b146c2a44f458ba2175c7a28180a137132c1d150998bfa093284bc3050a3204040a3509584ce0922831c5fd0495026604e80990446418a849c04b0b4a0e8a848c63d1f413f9e24486628a5f14ac296852f0cda0bd47f3473385421cca847c51d211d404604380850a3e0c2c808508f861a190435f508d85d61a92845c231013942262f982630491421e2e085e6a10b3aac2f390838d4a167c773cee70d4d420600780bca0ff157c0b846118c220b9c2ac859f0d4941f627784f5083d41ee03780690452026a83cc53d024e10dc800c0c5017e0a6c7404199833209f40c148ff91fe40027e9c8ff1fa53e6647f8f98824323fc0904fab91fe3eaa261c8ff09853bee47f8efa9de323fc7784ea591fe3a92084c8ff02111d0647f87409d5f23fc757454991fe1522199c8ff066541de83388bca0eb03ac43548d18b521562467c8cf11a219ac46646eb8dd60d0a729c4991ca541ce1dc907180260eda758c4291ca1238628882ff1d6122be17f86b0911310943e048878bea3a32438c871115e03a44704827904e222407688869227116c42348ff91fe007c489506f803205ca836c76b07260ef472980f8a0d7115473280f8a0d30ab40d6506791de03a443f5065809a02940864e71814639c2831c049037141862578412a0bf1b6c3bd505d884a0d0a80bd0170c61416e020811d00dd41661d3806e9ccf003c7335057801e047404f80c4a0ab012c04450538d561f4a786c45b1e19414602784cd0745413e450889501a2))) (q (q (ReplayFast.packedGroup 6 0x144449082a71e421fa435885b11c6e24aa154c15710fa1b242a0832b0d4a1a9c2f7860102aa20e4179815b10061fbc0a58547066215a47c4855b0caa179c3e3887b043a3c8416582c91092215410c868f0b4e40fc2c442198a760c9433b8ee9230903460aa815710720bcc0ad880308ee151c34882cf01a221f4154868908be15a42518219042a0874424885110f617147e144a38d221a24241828f0d8e055c0ad880302aa20e429d814b064a3c8439a87c70ec21eb439586530c5a1b0c2d6857b1ce621ec2e185c510e621442878077078a00bc0f4445f8d220a3c24182a90d121b1c0ab815b100614ec0a5854706620c94755887b043a0fd479087c708be194c739862d0b5a1b0a22fc7dd02ae0cc42a38eab10f61a4404581550a8215ac43786970d36193c30184e9126221dc43885f5068e3a4434642a9811624ca13cc5f90152093c3208ef481a31a4404580d101b31a2449940d18d22151429d832f064a034436186bf0cc2167c2f7868c81a30b3c363815502ae20e4179815b100611dc045814b0a8e0cc4316863b10b2032c14389150d6a179c43d821d0e6a1cc413c408b8a76055c192866701161afc06c863b0c720aa4251847701a203a443c845f10b103460aa8897116e034448844a382aa228c47488dd08bf035448842a98cce14ec19286bf0c5a1b042a0832b0d4a05540a58159094612c425582a9063211b4363862f01d6142c82788a108fa1dec3b9845e8c5f05540ab882d0c2f215c0658910855305540ab861681b3022c2a0832b0cce1a940aa815701b20aa430bc0ef01da19bc41f42a98cce14ec19286bf0c5a1b040ad81570b020aa430b850b01d620041fa83ed10ce170c42f46178632120c14785410656199c352846d0d8e12ac251815b0296055c2a3833102a61e042b487c51d56194434a873f0a7203ac400821d10cd14e60ad8155100a087445242a98cce0c6429d83250d8216b435f862d0a720aa22c0c15502ae229c075886888db05540ab846c8a73056c0ab850b01d60bec400884f07ea1714433450b82b6055440283f507da22942e1889c863305540ab8159102203ac40a42a9862e0c6425584a302aa052c0ab85470662120c0a987810ad21eac75585db114a03ac43340d98cce14ec192808b0d8216b42a0832b0d4a056c0aa814b0a8e0cc40ac80d91d56160415488a3101623bc40e88ed11d61b1c16c828f090608741fa850b0dc21bf4790813b026e0aae76b811101b50aa60ad815502960aa4155847701d222ec45e88070a7222e22c0c15b0296055c0ac886510fe21f4401881310f60aa415585398d8e0a3c10e83f51e42142e3d685da81b3199c29d832501161afc31686c10a820cac352815502ae15a406c82a9055614e4285887d01d222ea285c4770c5a056c0a581570d920a3c24186530f761f0c3e387310eaa3c842c081530c2e03a4287850b0272200c439887904f208542e686411099185e2d6815b02aa201c76d82151172171444645818b5a056c0aa857b01d2201c76d83ed1172170c458457b8b5a056c0ab88031db60fb443d85c310e514e615685410656199c352815502ae13543f7887f0d2624bc49085a31dd1135607484eb117911de0aa815702b2205c074881282a71b24147848320be194a06cc5ad02b605540a5815702b2228c40588ef10ca207447686c709d60a3c24186530f861f143aa8edb11d6170c471850f07da1e02045c5410656199c352815b02aa052c0ab85470662056442086c50a721354451880b11de219440e851109d6036423b8219043a086c10a88cb11d623044678fc31d5616042c185c711da237c471848300720fcc03b877d02a61b74088808a88ef055c43285410656199c35288ef09d60b640aa88a30a220bfc0ac881d02b6202c362814b0a8e0cc423b831d1e421fa4359862d0af623ac755861711da15fc46f83f309021cfa30bc15710ca150419586670d4a23bc275866902aa228c2888159103a056c40586c5029618bc24188e90f020fcc1f688df0e9e238c1b089228af7052c79087ad02b220740ad880b0a8a0cbc1fa8edb0e7e15a4241866311d911de0aa88a30a220bfc0ac881d02b6202c3628545065e052c1458287051e0a2446088dd11da235c0a088eb07ea15ec33191810c5a18f447386b311d211dc76f457b8ad216142ee88df0f5612043c041418a8e0cc42c08eaa81b3150419586670d4a05540ab88410a72135443288ef09d60b64451851105fe056440e815b10161b1429d814b0a8e0cc42d685e711d616cc10e83f50b62233c47186170af60f941f480730cda1df439e873f0dba1c2c04780d9028119b623e848111d20d8446f461782b220740ad880b02aa228c0a58331064a082410680730c2e23740be88c1006e0a2c335c08f0dba1cea2bdc5410656199c352853909aa151c19885ad0bce23ac2d885410656199c352853909aa238c2a38155114614ec2bd83eb03f2248c017891c8c2f032c143870d028115ee1ea8905026a244229cc15502ae19c4336907689ab05540ab866b08db41d445443e7850217e42cf86b50c8a11b4125800b030a060c2ac81f305420f9c3d790d488db17e4140859f0d6a45543228ebb1cf20a7429c846d0d0a0af4289818307ce185c2ac8339067613540c2854103e60cca29cc6b5050217e4322861503060f9e14085f90d6a) (ReplayFast.packedGroup 6 0x173442f8077023203442c082590596215c43180cb08fa3b52068c48301a104660ab87ed0656150427184df10d6218406dc60f0d4d03460ad815710020fd410e86cb0a8a052c2a387810e7a1eac3af85dd078a15a42b58359070e216a057c15b02ae015407588010fda0c640aa831705fe04ec09b82fb05ee210442788570af60964433858107ea00c423a405582aa055c02a88a301b623ac05782ff05f621042bd88cc815f055c02a886502aa228c3fa85470662036c47585e71d56045483382d909d616b40ac881d015e23b4241828f01a2056c405808b0296046442085110d621f9c3f487811e420fb410a88e30b8e233208cc5470662179c0ad880b02aa228c0a5857b0b86233447182150a1e0fb439f41178a2222ba08ac32b0a82420a06dc15900aa207405788ed09060a3c06887f502ae21940ad880b02aa228c0a5832b0a820cc410e83f5027a419c35286a70bde045406d82d105aa044c08b88d7118e3b7430e80371182059474681d6822b1fd40ac881d02b6202c0aa88a302ae0bfc09d813705f60bdc4208475119a237410c80372296230206dc13907ea087439f831d022a046437486fb1dae04d406d4139843a04e209ec21d09060a3c16c8141027304fc09e8139063a1ba437d82aa82830b6427583f5043a120c147873f0a6204ec09b86e11dae04440a840af81a201543fa8159103a055c432815b10160554451808b0a8a0cbc0a5832b0a820bbc057828b050e0a2446088dd11ae050412c88eb10820fd4288819d0d4e198439990670c5a237c275848111c106760ac881d02ae21940aa88a30296180430c861511ce419c273847f2049034602a87f502aa228c04581570656151c2a083310d961b1436388f911d6210483386771dce3aaa057c05505e60bbc0688159103a055c432815b10160554451808b02960cac2a0831d0e6e1bec3ea80af118200dc3c188e7033a1a9c833831589d6031a057c05505e60bbc068815b1016022c0a080af07ea23aa179c7f502aa228c0ab82ff05ee210412c88dc85df055c02a886502aa228c195854105a20b6446b863b20cd02be0ac881d02ae21940ad880b02aa228c2a2814b063a1cdc37d87d5059a237c399819d11ce139c23f80af0e7e04e406d42cd8df61ba424084a2833b1804309906709d61a62068c15b1016086c10e88c1028223aa02ac08b02b605540a5815708ee034407482cd0fe6201c02a85270a5a14ac23f847d0902120c45a88b7115a22ec0ce82cb10820bbc1798f210436087444284ab11710bce2a2815505160a2444288930c321cca177c545065e05543f487dd0d5e18b433086010c2613a2165c5450a760cbc19286390553198c8c28660833b05543f9815705de0bd444b8259108101560aa80d101d2056c40387f3059a11dc045832f0296055c195819d110a00dc10d828b0552210418a88b90d960fd416582ef112e096445d856d00aa3b7404880ab015a1b9444986db0e3219540c7860102ba09d202ac28b043600dc0aa815706560cc402980550222209c06f81df0df2057438d818e85970a2c10d8037063a0b2c37482f2862b056c0aa88070296151c19885e70b8615ec4588087111a0fb478382f111ea19aa154c4770516056c0aa80e9100e086c01b82cd0296151c19886c505ea0b2c790831d02221fa437480910a520fd435888b90b5a179a0cec15501a203a40ad88070fe611dc045814b02ae0cac2a082a9033a0c54143828f0512225c45d8893028222e41fa825910821714316863d116e142435787e70f02135431dc6150d4d17160aa815701d21fcc12c884102b6201c1fa82cd0a8a0cbc0a58ef90cc63e8426a88bd0d1215a430089350d321f643ed87550f021ab476d42598a8a14ec19783250c76198c8c28fa0833b034407481550fe6022c0ab825905e20bbc17a888d112e21040be819d0b8a172c317853b064a1afc2fe868c8c5f1ad449945c58a760cc419285c4833b05f4197832b0a820cc435286a70cee08640ce45c58d861b0410485f50b4e1a322bdc547066217142f3425981a203a4154815b02aa201c045814b02ae0cac2a385410662096410a821d111a22e484385e7095616b42e385c5115a22c4420910107e6143435286b109aa3b7a274c6991179096606880e902aa0964449847702b6201c0a582a9059a1ce437b8f210fba0cac2a084e90d4e187c28588b484b3052c06880e905520b3439c86f708ee02b412c80de8a1702bc01880de89d30344074808b02aa135406388bc8957151c19885831d55128e01c83f308bf037c179c11101210aa60aa86cb0d9222e40a088ba84b303440aa80e908ee056c018880681a311dc197815b02aa052c0ab832b0a820cc40ac883910060bcc068887f0d4e180415486150c262154060887705920a24058847f11ee0b2c422814110f6087439c86f70e5e037c12c803902ba434443742cb806e086c8ac80de85531504195815701a221fc35286a70bde055441c82f30fde11dc2a3833110fa0a3c24182a91d5621ec165867708be0b2442a861d0ab1117e0ab815b10060fd410e8483051e1b24300853b02960c9479087c70f5a452431686c30b5a176a0cec7af03390b2e0ab815b10060cc42a380d110fe11dc43e828f09060aa4755887b043a1b242a0832b0d4a1a9c2f7815510720bcc045814b0d1e21042c885a50b4e)) (q (ReplayFast.packedGroup 6 0x1874308407580ae015407780ed02aa055c28288410a0620cc2e6882905e216b40ac880f0fd6140441b82cb107a0a3c0ad87ff007220ec1fa821d0116052c739856b105e0d8408b908f124a0614017891e8073015402b80ed01de05540ab85470662179c01c85050a0621042e188328073015402b80ef01da01dc03a815502ae1fac2a383310bce3aac08a883f059e138c363856902b61ffc0ac880f01161514197814b0f0214c43bd87db0e3a1bf43a986990c0201e4417803906ee0cf4056883d0cc2240435a8688815b18040aa815902ae203c2a28541051e180c06f8ecb106901e6300807702aa055c3f585470662179c7558115107e15a40ad87ff02b2203c197832b019212ac41e8825051e181401b821b031e20ac06f815d015609d203bc15502b2055c4078481090620bc064883c80eb015c0aa805501de03b40ab87eb0a8e0cc42f38eab022a20fc16786c70b5a056c3ff8159101e022c0a5852907da0fcc419882f0196171c0648841105220f417a8215051e3a7a02bc0550116056c0aa814b02ae0cac2a3854106620c6403a87f1105a201407580770b020a3c02b852907ea0fb4452889d0bce032c2e390850b5a2104445846d05fa085416c8e9e80af015418c80770b02120c14780eb02aa055c03a882d09ca056c402808b0296151c1988057108214143c085310fce1b8437e80790bce16b435883170946031c44c80370956220a03cc055063201dc2c08483029605540ab8075105a139407580571082141409c405780aa0c6403b858109060a3c075815502ae01d441684e502b620140a58547066202b429880570bce046202bc0eb00aa0c6403b8581090605540ab8075105a13940a580ad0a621bf437087810f8a0a3c0ad88050fe2151c1988137113a04ec755857b0ad20454445865508da085403c86030946023444f8057113104ee0aa807501d6015418c80770b02120c0ab882d09ca052c05681398a620a3c0ad8119100904de0758055063201dc2c0848302aa055c03a882d09ca052c0568531051e056c40280cb023314e401880c78dfa1b8422f40ad80aa01dc2c0815502ae01d441684e50632022c28084a9094a140c450889d0196229406380ad023224cc08bc6b5022d04660aa836107a622642b58928822f151429d8472815b120c0aa8157105a1fc429d832b0a820c9436186c10c5a18fc06885a50d1a1564353861d0c02186c4479149113e02b43de40d18a76151c1f28469124d031e03a815500aa140c44e80cb0a721404450831900ee1604241828f02b620140ab882d0fe214ec19585470a820c942b480c70d861b04316863f0ca61f14166889906c23fac2d28ee90d4e1a32063c56900ea0554452805502ae20b4272815b100a1fc404585ad022a3b6c23687a50faa031a065c5470662170c2f3407781d6055403a87f100aa055c06580d100ee140428288a105962102075c15500ea1fc404581570656151c2a083310d961b1436388f9114a21044548eab04321a9a068c15500ea055c41687f100aa0c640458545065e11fc23e8481113e228444c82cb1082032429c805701a2198c33291810c7a184c447889508da0b4c056828905f2053a068c0c90a72055445287f10596032c0ad88050a760cac2a3854106620c942b48585110600dc14580910dca1ba438c87ab031a17740bc85ad0b6616c4445889d04120d841f285a92202240202bc15502b620140ab882d0a8e150402980571dc6226a064c54706620322065c15502b620142a3833107ea0fcc4528899019315fc755407780aa05540ab8075105a13940a587810a621f6c37e805502aa055c03a882d09ca0c64045832b0a8201dc30086a7018e11b203bc15502b620140ab882d0656150448188a90d4e184c30a889f111e0a24285407580aa0c640ad81550296055c195854102b203ac283880100ea2104362807710ce0fd406486a50d4e440430085a501961604309861510c2214c06084df08fe02c43bc89070ede12bc21640cb8a820cac06486a500ea44042d2854d0d4e18040ad815700aa03ac400807710ce0fd40aa88410d8a141c18c8547051e120c06881190ad6216c065815700aa03ac03b88670a0e055403a88410d8a056c40083f50a820cac06486a522020c6424185a712421644045814b0f021f9c3c881170db216cc0d64119829624a432a84a120bd0346326815b02ae200443383f50296151c2a085690b0e19543e287810197138426f885d1c5a2182064c07501160362057c32b0a82167c880407782ae01d402a80eb0fda022c2a383310bce3aac08a80d880eb056c0ab805501d620040aa8547066201dc43385e70af6170c427808700e901de0ab805501d61fb418c808b0a8a14ec197832500ee02bc064858104b2215c06589150d6a0aa2064c15b02ae03ac400884f07ea1b2c28383190296120c068873d0e1603248a640d182ae0cac2a084e310d6046435240af80aa03ac0ab853b064a034203bc0af00aa03ac29d8157064a01dc068c6c30d8218b42fa80d10b0204dc271886b023319dc08c413780aa0c64241828f02b6055c075880107ea087436580af0a0e052c19585410662054c39f87810ada1f1442186510c021a9c236868d05ae0b4c2d3903f10a503460ab80eb0fda0c6412c861680ef056c0ab80eb10020fd436587ed0a0e0c640a585ad0b96) (ReplayFast.packedGroup 6 0x2a4125827f04f603ac2b58041008614e407d456b8a9e02a4125827f04f603ac2a684e701f6390429cc2b3097223fc09681970ad6060207dc5390652065c163818101f615ae10f822300d914e60ee8eaf06660b74036809b0a7e14dc26c44e7855e139c0f583328a630cf41d3907d1c520edc0c385430bbe0ffc7ba44e7855e06e40e5833281ab12a42948b4116920cf406a84e70acd14be56c859d15a5139e19e84e681ab2bfc19e844f01aa2b7a273c00f0a9e0284293824b04f6139c1c080e509ca02f4093844889cf0d9c1b2851b08de121427340d58a9e2b1412b852f0e9a1d2437987690166104406b845b01aa257a297c34306d60d9c22a84110ec61bb412b80b301ae2572296d0a7068514ae7248e2f0f0a05841a1856f0c1514a65978511805a2b7a0a2c4af072103561408511049223540a280d51121149e05082810495144614080a50495135626a8ac48a1f2d1c2c98b4c88ef11dc5a0450b8152092a284c2a501d5141e231836689b7136c1b3450589da13d41d145038b3a0e4a275c59d163513a61e980f889cf122c272c00f0185138e16180ea89bf43c41d244dd86d6407a26dc455108d13562158b4889573a0405e44a9961a00ac56f44a3895a2bea228c2c11c71113e228853d089d12867c08390892305843038572890316642ce8b2288ff2d342cc8b3688fb12b42cc8e5088ef10945a44475876a1522018c54109ae00c2236c02d15a110b60158ada87eb0b1c21683f488bf0f4c225c36501f20e8477d83a4885b0e9c1e28ed088132b0c2158b4287eb0ca416e82df07e701142a683a121a601b21f6ce8101ca0f962458362878b2c6c2cd8b4c877302f424880c486ef0e841d283a70932396a1aac425084e2b22192ce511da20c7624c83a70745043e08781bf00dd07be0e581ef03710c662c9901683bb0c040ee43178b361c9a090c04102410bfe0228ea485f7158c76142f98aca0d5217bc33521e90bd619a8ef085e70de486142f1a17a061210ec00f20f102361fb808c80eb087403a42ef8526453a16cc0a5215d0b5e2cf8e8e85ab07dc0c04099a2fe0262168d0c103090b3e0f58f4a859b15847c841a18bfe40a20cfc1a1065a067a165c5a31cad0b262cf9162847b000c11e42ab8096456a154c00f20b50a9e02290ba851f433c86f4289843e421a143c5a52135096602490a88437012422542198be6425210ac1fb218908461609064833b17fc7ee418f8b3a0e3a0aac04d2029032e2d480ca815f0c1c05741538616460a0a8c04922f5053e025915c82970c4c8b941418626451a09fc4930e6504f619a91068277122484841398812422a09bc0a921490466183910a822f13ec84641158b524122077c5ff134503b62b2900681d717fc7cd40df89fe1b3a06dc33911a103661b9834281a3060c0c281930322444a065c0510745032617584f70d49023629f854307f20d4c1a88561089901d61fa808d1dda01d2063c4dd0a66136a058c5f30c4d02be34185170d8102b62fd8558812301141d1408f838a1b52045c68d0d1217d480740798b26084203bc3db0e2501d610e85da80b31aac31b403182aa055c0838031122d015e0fd818080ab1e741c84039895a38ea018c545065e056c0aa814b02ae0cac2a081590116015402b80ef01da203c3ff803910761b2c10e83f500ea01642d68031108202bc17a86a50d6220fc3f187e50fbe138c16787d50eaa1cf434c85dd090618042b48665107900c602c85ad00ea055c02a805701de056c0aa80ed0ffe00e441d83f50d961fac0a5832b0a8201dc0188edb0f561e0427184df107e20d435286a70cee183a018c05500ae03bc076805900ea055c0aa80391076022c317856900ee055c0ad81550ffe0fd410e86cb0fd6056440785450a760cbc1958541064a1afc331859f107a0a3c2b5882f006201e404784e309be20fc06d8834811f01dc0ab815b02aa1ffc1fa821d0d96052c3be86dd004a023a018c15702b605543ff81590062203a03cc15702b605543ff8159101e052c2a3854101ba1be437b86dd0ef6024427084df00a620c4771883480b3022c195854100b21a9c06c815700aa015c077815501da150419586a7107e0b3c271807502b61ffc01c883b07ea1b2c045814b00ee1de43ea869a80ef055c0aa87eb02b2203c23e8483106e0b2c41e405980ea055c02a805701de056c0aa80ed0ffe00e441d83f5043a1b2c3f58159101e022c0a5860100b220fc27182cf0d321f6c3c0847f08fa120c41a8837107a1864165882b10820a24297405980ea055c02a805701de056c0aa80ed0ffe00e441d83f5043a1b2c3f58159101e052c19585410d4a17bc02c86150c3e187441e88350ab23a34147848309be19dc3c0884105ea0c74153892080b3150419586a500ea055c02a805701de056c0aa80ed0ffe00e441d821d0d960564407808b0296151c198832510560b2414480771082440417a85a50b4e0c7479086e90fd21ac42d98829041a01cc76b80530772076c4188059104d01de0ab81551056150419586a50fd6056440786770c1e20d406080b1121101d602a805701de055c0aa80ed0fd614ec1958541064a140428284a9094a140c41b8841106601d436186c10c8218fc06885a50ab21a34353861d049101d60ab805500ae03b407781550fd60cac2a08075059e0b2441f882b0d4e)))) (q (q (ReplayFast.packedGroup 6 0x1b166a985971b691ac60528bd68d5f08b433646ad8a9a43ea34ccc6b0b2e307234bc00718121a5612c86938a9a19de0fc90bf1e3919c6017866f805a25ea336c181030a0a4c0d2449183161242296c4250a5919ae0168c188ca3095c21486508cd31854333c9ef003e30fa32acf352075194e06b82570852062c328c0b30dde40ea321c605187519064f4801f187118ee1b790ac8c73008c4c34637805a2fba317c427068518b621489e28c3710ac7054617858606ea30ac0230c2700b44c34605803e27aa301cc2b0bbb007c4ed458f805a31622c0c02d18c115fe00f89f48afb2eac78a8bae8af7311c00f89f68a8f164c6ed454185023c72298cddb0b2e3582254c427175111de14086468803153435a90f905910fce212842717590dde011896286ab00b4636433180460cbe016897e865700b45b34287861e051a0f7c97919ed056e003854d06ed055e88d8fa8824f07ec0f780d584f60612033c0d50a5212a48a98067015211dc0a4833d0a9e159c093832905ca0b8c0ab8423083a0cbc23484730cc20a1c0c3857d06ca0ef4054854f0846107c24c825104c20d540b087151c7a0e4c0ad42878802163c036415782ae019a0acc5152015055e19e812705c60b941958329063e159c8a980a908ee0524128854f04c20a1c0ac846702ae15fc198820d0302061c2be8e2906ca0e9c2c083e886633e7c298809b00d9056e56c801f12b1055e23a83f2824f159c8a980a908ee154413a800f001a01140ab857b04fe0a0411a812682af0cc42a0854702ae056c2e18fd6824f1544007800d008a1ddc8a9854f0a9a0ccc0cb8f7d0302100488d8fd304463ea40368127017644f420f457b830603bc0cb856b11fd11de2a8854d00860a342ee827480cf11dc03344a38e2a01be3a58e3d1cb20d02033c06f00ce010c2398041166e128c1b380f906d60ef41a187470eb20e4c5a084af15e9128e03780670082010c59b845508e6180c1a18b4106d63cec57a4067867a159c033806f22a615442a6800d001e03ec13a831f06520b9417382e305b615ec1b380f922f20dac2be809b0686060483887490116042c3b48b4108262cdc25784a28af7153c16d824f05c60b941948551001a003c07d8455027618142bd83a70afa01b4869836480cf454c00380030142019c13a46078e961dac1d7cfaf068508ee00380a1047501be19e856722a615442a6804500de003400780fb04ea0c7c194832b075e117c303820d1f4a0d9a037c0a100dd184608e80be865f02a42a7841d08c6119c20f854d096e16b4307832b02ae0cbc8af82748c1f011423a8549078e0e822c7ce7b01360dfc2c7457b8c0a180c1d3834300da0dac2bd460788aa0ca417282e307e60e9c302c3450c071d243b484111681177e2a7854d0572093c18481bc8bbb0abc17181ba8bb70e941d0851309de135a2e2c3d108e9170e17181d68b630a7433245ad8536122e2458e808903120459f859b162914e62cd878680cf0b94171853906520b94171809b00cd13ae295878689ab12bc250423b8a9a08ec8a981bb05c609d21d7c2e305b64132037d1530006011413a832905ca0b8c0378067075e026a239c4eb166d03961848fd281ab12a407280d48333165c3c840e588460cf42a784d508ee028c754841f09ca0394289833d0ace122c23981991d0116061fe806c8a7301bc201806683df001c2a6853903f607bc0c281bd0af30c041994475875e11d2204c3d122750d56581842b157903ee1aa840881ab12a406a852901f60cf4072c0e50acd15ae18084aa8293153c0a441218e2e078479b816081f7048429480d501f612a20a4c463227e1072090c52901aa12a419e8567070204842a7833d008a153405480eb049615e413f81490b5a107c282856a8aff2b3c00f8952824312a406a8529067a159c1c0833d0a9e153405480eb049609ec2bc82b90b5a04822b6c56d1672165c58a456d8b2a167458e456b808a139e1d29177213912ae181818488a714cc29a845287eb14fc2a18452844b1ad4342421d80d20ba40354159883a15ac2104149899613341fa41218086139a084c30f02910396007810908c6119c051854f01d6092c13d813b02b20604090836506fe0874072854902ae02f2090c361044a04820acc1971d5e12aa084c0a30a9e3aa407c9179084210dc89f8515021215240ac80bc876b088c04d412186c2163c1fd85c70bcd03ee19e8567050e153c054824b04f603ec200907d0afa0edc1fb836481f70cf41c085790a9e02a412580eb060209ec09080430afe0d942be837f0b5a06042c083b501f608342b6841e8aff0cf41c085790a9e02a4125827b01d60c042d6857e8af304dc0d0856b89da114a090c0a90a9e092c075830104f60e0419e82870a9a119c85b85ad0ad60ed42738579083e1b0c1b2845309ee15f41bf8685030204841068329058d16b62a085470b010e06231838106cd1606233846311f615222bfc3b5226e03ec229841e876b3e7c7be809b06663abc1da45798a9e02a4125827f01d615ac20f84530a7e13e489b8f7d11fe026c1dac2dd00d90a1e2a7846906ce03e48bc85790afa0e04323864303020a0c2e6852121ae0fa40228287076a132c229841a8af739ec2c74401a0fa0edc2a183ff08023dd22b7c3110d8115b610f82231ed50896112858e8a7307ec86540fb8a9e) (q (ReplayFast.packedGroup 6 0xea40e28e3e875f10941d744618ee2118244dc4ad20d6406244cc02113f514b6258852c912f1664393c4ad0e4d22561d48a5a9127224c2cc8593189d224e62a859518ed22462cb859d189d223e00e898c911b109c2ed84ad11170ef47c148858636189a342c6c30d09220e213891290ff009462a487d8a3a1b0243dd0310369037606e8c1890f300940528aee90ef12c4439c2ad1e2921c60508b9290df394c1cf486b87aa03e23f9c0070fe51936211864c90d3007c4af486787c23ccc3ec828b0b060d92326c64d0c4d21960508bb690c702945f148619c961edc02c485f89f241ea37dc5a5074900c600586f5006109be0e6826e8063036c37d82450061217600e898890b714fc29b83ff09ae0e7a42cc01f1401215e0128afa90ab007c4e5485383f6168c17845458bda15122edc4272325151632b86268a770f4c2d0812701f215642ed853b0a8a40f2428c0a517c9213e05080a516e121260528cba9083073c0bb47f38bb603e23d8c42512251e9e2d381bc8e7317f473a47298006065438dc183046e05d237dc0d101b5032631380c90c451be61bf85e683a307440da46f58b4a3a12379c5fd1d191a5e00f89648c1b007c4cb45c5803e27f2241cfbd032a05d488f817288bf00744be442da2a63f4a18ac0071216049c5e7428b87c2081489690de842f18a4310829d1fcd071e2d285c4831b0634585802518090636013842c82f72fc40128afc81a3090c11e81cd01a1049e2d0845e822700945a840ad8b4a02b206ec025162d02d60128c7a806718540938033187d01ae0528bd880670284019812716cd00ce093877b0df6049c054806b0e7210ac12b8c5910921eec3d686f30e2e1b643d880b501663934759860d0c16044c1458033042e120c06e86f50df21f54394871b062a071c0c6859b02f641a2035c06b003a2142035c127109e214c420842702f215a437d81270006001c19e869715be31342ce84af1c6a21441d383a903160dcc06c8a5b0f4e1d1c0df875900d61fcc1c94853824e30240108851824e261a427c7db15bd212637d903b0e2e1eea420c0a9024e316237dc1270df620ee0508b668df7049c37d877b814a2f7a37dc1270ef6109c42491930f5a0ef441d8c4d0fe21cdc2ce8c6b183a1bec420884d804e3022424c12717e921160528bda908716747dc484198d61e9456f483f884e464c1de87f0907b11a41b3483b8fb6049c41b4839803a25ba41bcadf003a261a41ac45522a11eee21387ba906700945974831804a2b12417c0a9014a2bc2093c0a9024d20b62cb8df6905710ac06c4829804a2c32200c6ad08023fb2093c1270f93007c50347a58f921e92413c3a9155120960548d78903b02a450347ff81521ffa40bc01f13f113ae215825709d5205600f89ce9027007c408c02512b9203e00f89bc87bf0f7c1e68548900f11ac1ef80f8900b01bc2a54803804a2baa400caf9003a266a3ffc6151ba1056e257815a8fdf1fbc64b47f3877a1fca0adc59502b5033e06784108fe7025489447ed8b2a0f0c71b46958b2a16746c2438d803e26620adc7370ed63edc71b4127814200940ad8669014a1fb48c983bd0fe61eb4093838d0b3a1a543f8c4af0e4f0e4c73f91688d2b2bd41f08737198d0e361de8c95163612bc1f091690fe23612093c15b004a19a405287ed23261fcc0d383bd014a056c0158727095e45a43b3875907260e342ca83a9024e0f8434a8d3e824f24145188b0d024e2d1a3f9c3bd158a2dec1f084af178e104c3f8c5951ee11fbe2ca84da8fdb109c3f5c01f12dd1f9e0158b868fcb007c4f747378b2a152a18ec4d10745056e0ad8025063a1cdc59b47e38b2e136a39bc0a1176a109c3d6919307c237dc39b91711ad91f7e0158d2c8e6f00ac39b44a98962394218ec7db003e25720adc0250fbe18546e284a90c2a15345978d6102b60c741ed87e28953185405084a88fc745c46ed47df804a185459786950056349a3eec02507c22c52343c61d0d0d1f6e2a6860f800e053a2e2c5c5098e12f430747d986d20f8410290df1e661abc80847c982a207fc1f080fd1e311f1e3b587b88b8b0e942e283a28f8b007c4ad47c3804a2bca26fc01f134d053e0a784de8f7b0f540a790f28f771db43a683ae8f5b109c30344db884e136c3a9431d800e1d2c3b58345063a104a26dc36b09b51eae0038369040a437c1f0815301111e7658089190f391e9600383e102a20da40ff8089060a460a094c12901811e761ea90f28f071534003878288cb11941b347838a0a465a26fd12f07aa137a3c0c0a918551dee0548c588ee710a420945eb814202945ba45e1859210042f085ea8edf00b46144761805635023afc3bd01111d5622c86e68ea7109c80f474f8b3a1cee257854b1c6e1dac1aec35d0dcd1ce6631855b18d91cde6968695166d1cd625787c90e6710948304731805a305a295c42b0a551cbe0168a568e57148c0a3472795ea325434a8c8c8d2f1a5c60e471d860a051a38cc02d14a11c3617481ba8df7153400386fa8dc3109c370470b884e10945e446fd884e109452246fb83f606e40b481808def3c9c8c646ef8852449234bc69715bd1ba60148acc8dcb00b45ea46e1884a2e6236ec02d18390ed6215901e80fb01f41da46db89a20e9236ac02d18251b460168c708d9f00b46124695800e1a52365c0290a21) (ReplayFast.packedGroup 6 0x3ff21cac4ef072a1362577c2670ac605c2325c5f90502192a575c0ef233603aa386c04d0e1a040a56dcadb1a36347c2148b8095b72b6c5c58b8495b710ac2138d3695b33a1c26b4aad955a11c2568c0a502062b3e185824e9593073412f81bb0a9a154c0bb800304991cae040872b0109142e2ff850a958705c40b7854f0006092a27fc4ff025d2af62fc85fd0d79295e160804d03691fa60268ebe8e5b1cb43f44a4585720b0c35f42fb85f60932513c5f1083d0a260ca855f02e20a247de43dd87ba3d42059c0d70165139e24284e6844b167c1124a0989da1214289854893b7276c753439187520e42425d17710960e924f1c291052e188a0a2c6e71cfe05124edc3571df6107a4e5cea706a6121486e49c386fe3efc2c349a587660d4a440c55b1101019603280b921d12196008886490b70fe442d482d8006408a34ac695105902b619c80ac8deb0ce437a411b8d8e046a471c55f11c5268e2cd8ee084df005413746db8b3641a230bc5a70c2d0b362f882cc863b013c18e4495809e1b6a1f2c49507c9267608e8102900700ac401497b866e38aa4b3c045024d257e2ce8dc492b7443c2e8495385163ccc49ac22f225519de11382eb03b5096612c80490ced24ce8478f449263007c4db492f8a6e1002495c597168d24a600f892792ce00544d24925803e26ea349c2590d25120e2af84829247007c4d84921803e270a48fc02b1a85247600f802b13792466740853d025d240600f89c491eb007c4fd48e5809206ea349c0490d25238e0028482919f0ce476c48b387aa0d920a7c04b029d1d4622b835f8b2a0efc2a588470ea20d7c19f8e46915702945ee4875884a3d9a047c597011d03a6472887501d222ca3f2c59d0b2e371a147c259051d18e622b913480631f9431c8030863b169418e46db8b4a1b6a454c913014a32d2446c0a11765222e2cb8dda90f3002c4434871884e0d6a23ec42708f900c63f28031187d21960ba817703260752427c283040206123f2c02d00621f922b7c1850c8a191c28e856e909b007c4c945e78b1a08bc2f3484996a2165459f48438b4222aa41fc45720a520c660a87f3803e27223f7c59b1ac10d6e3c388471c5e0d6a3f3c7e71b9a16746b447e78b3616646ae47dd8fba378c2cb8d688fbb166c2c98d628f7712c42578dcc8f3b115c1df8f388e4f12c46e6460f89ae032a2edc02d1a4d00c620580308a77116c43043159a0a164c68041138fbe3132018c1130066002c003860f014a1bcc18a80310bb616a406d853b0fe617cc12283bd037606f40df81e10f761c5c3de87271d661e740128b5316aa01e45a7479d98f231ec03c8c728e4f1ef439380250f3a2c1403c8b068e4f2fec5fe807917ed00c6005803302261bcc05285db0b521ef43f983d1006217ae414884d15bd176e08983150c1e1c9c00580330de602942f585db0fba20fc012847e8bb7176c1de84270f4a228c48988ce8bd7002c01986f3014a333465c85990bd51c9e00580330de61dec6268c710b321c9a18ac1130c1e0294050883b17962dec0128ac50f4a1ef45e383151769183e019800b022617e42ac859109b6183a3eec025166d1c9e41f8c4c8c1f028441d87e701420a0478e88308bd70294050888d19710c562ca88e28227044c18a860f0bd6176c39380250066002c3ee86f507aa2c8c47a8b1c8fbb00cc00584db0b223a14456460f862a044c05287270066002c003853b10e21f742ed4315822600cc00583150c1e1fbc41f85910b2a16642ac85fd1b191fbe3078315022602840ad8b968c1f0c541c587270066002c39c85eb0bb620fc1f088a88bd7044c0508b94862b044c052884f084e1fbc052803300161ce464d85991115044e3938033001617ac43c83150bb624042ac85fd09b6165c2cd811307aa380218ac0a10066002c30785910b2e166c2ac88650bfa0c5209ac1351d31183e30780a10066002c5da86f5179a3c4422a80f907aa20c2307c0a51086009426d85910b2e21243078af690f316747dc859d09b6210e05280a116f517ae05280a10e4e00cc00580070a7617ac5da85db004a0f8459b45eb800e002c01980a50a76210c48c85eb0bb60f8443c4919801600cc39c80a501421674446cb7b111a333248bc51d0d752456257876d0eba3cf2485c6ab062d1fc620383888fc716742cc8c248e4f1c9c41d8c1d0fc631aa393c83b0bb60f4c626883b0bb60f4c1de803300161ce445387f10e4e2142484c01d141d241e00e8a08920b16643c84903803e2832480c59109b50c4e18986c291ff16742ca8c1e91f7166444d48f9805631ba3b2c01f12c110463b2841091ef164c78948f58b26136a430c59310c123be4e7801d163520b64168d6c91db167460e48e793f6007459b48e3895e3c32470c4ad00b21f1c20a48df875229ca46ec01f142d235e00f8a1e91ab007c4e948d1803e2672467cccb0fe237e2465c01f141123066a285931a7d22f600f8a0e917722ec6c085931af522ee2cd85971c2122e645c8d6b0b32360245cc59b0b3a37c245bc025168122d60158d34916300945a241138b36165c08948af8b36165c70a48ad9aea164c6b748a9804a1202453c8a11e3e3622451c8a3114b16642ca8e14914737ec2c98df69143166c2ce8dfa913f007c5134829805620a225fc4bf0745222e256888b2325227671e906c8ee3))) (q (q (ReplayFast.packedGroup 6 0x3f0e0018fee854f03e47b482a69f3317f47cc439980020d441cc83649f8311a47dfc421083a03e48bc851509da44fc2a441c7808a071a2bcc2db0af13eee28a83f70a913ede0e48333060e0c440de46f9892619822c6c58d0df216227d7c221065a0c8c2d38e909397146c4e5483d86fa20f27d5c55f11c615627d2c30102ee05d41498e8e9f37205460e4beb8b4a21b2046c08d1ed11ae63b3875917d5081e18f8329040d1a0e2a683a1074a3f1427785cf02321ae434184d69f330b0c7c1c24d1f06093a222cf650d160df428d844489ff043408282df21d103de2f985610c520cd400b80a1168a031417080f709fd3e4632790129bf307146fc4f8f87a639e27c1c291022a41348828e72847308d411c8fa88aab15542a881bb037205dc87282211df1111600b83531d4e0fdc22242f986ca0d9c1fb82f89f0313f405f467f897a19fc2a484050b9d3d660408ee3011132be657836d1f8132be7ac8cae9eeb041485a810a9ed70db41b989ea89cf153c26684e708413c5e7ed8f169ecf12ec7cb4f63a01a02fa499c1fb126642827b0c5ad017d139e2a7854d099a013c273841e8e5b132c20f46878a9e153411a86868d670294126916d1ce51a3e2fe804d1d76039422841e98d661cb40f44489857a1a3c186824e87d7150c244836707d5083618f832904193d462b085f11f1d3d2e18886be9e7b0c8c35f4f3786a20d3c001854f083d3cd61ce839f0a9a00041ab4f2787a63da4219842f0a92119c2744e4f8aba393c8b282a11ec23d92790c387069d39d673a81269e3f0c0474742fb85f6347a78dc2dd06660afc0ed4ea98be210f47544231845e160c87042238462088a24bc17d0b150a8e15184971d013c4e14081189e0f13d41ff854880c7100c0314cf799ee358477dc1c515293be616d830306653bd60bb8175048e12ae2558e8e97ab00640c0818315fa2f54778c30908593bb621785489dcf15347b142a79cbe28241534ee387fa3212770c6d9033111ae23580f89dbf11646114edd805a308a76dc4670a91333e010898a99831c9438180f0997b2e8c3858bc096ef10945bb4c95961a321e00e89bc8e9b1d346434a69997a33042568cce8e9b29a40e28c948def1d3438b87471c4a071437b4ed98a2a03e273ac0091ce93b5e28c851f03413b562d385a30d811c36160824e856b0ad43864ecb855a0c5a1c1c3f707060d4a0acc41d02b21082761c327053202f275fc4ad1c6d3ad62d2814e93b7276c20e42c987f210141644eb3897a152247ec24f049615ac16d833285f723f417d4b8b91fa2e2a4edc8fd13b510b647e842c939723f44e5444591fa1112641c8fd1905139e47e84e6909723f44254afb91fa2bea072c8fd01c9282647e8a088af323f42bc4cbb91fa32ea471c8fd11c5219647e886481a323f4068448391fa120a429c8fd10a5112e47e844a87bf23f41ef478391fa1e0a0e3c8fd038d11d647e847492cf23f44b3412791fa049a752c8fd22f90bfe47e82fe85b323f416c41d591fa07520eec8fd03b93a8647e91149d3f23f48b74e9d91fa3bea749c8fd22850be647e82f89d2323f485c4e8f91fa42c217bc8fd05ed0bd647e82f49d1b23f48754e7b91fa3a4a179c8fd05e539e647e90f285a323f416842f191fa0bc2739c8fd1fa5396e47e8f989cb323f47d544c391fa130a3a0c8fd0e81152647e8548866723f419944a1884a128272bc599095a015203bc04b00ed018e031917e9ca7011c0a18ff49c9b1594837434d80060d32488c5ff087a09a431448fd91fa2442105c20b0309391e02591268e230714388918c9c3b166470e4e3f83f643b2375c18706d61baa71cd039038a1c42716c0a51d6938ae2fe82c3049d38a616180ee9c2b109c89a4dfb838a39121a6c34d083d23f600f88fc9bf316740d44ddb866e1ce20f3c59703cd1ff60028558844b17d4112403d807a1ff2222c441088a15226e6c5f90495362611381a29a6f0c1c1634d1f8be63eea68dc1930305198e28d846e827b04f433140b1888e15840584ccd84ce158c0584acf875238d2182c5ff01520c145674cbb80322bf48588176996f145c0d046a7850232aa351c6a30d4e12e427b8af4995b198c7f3848f083932ae0c182210309327e0f8818099370b8464bc6a322322e5c3524c898d861b3428e81a08b6317e4322864b091216c2293c5f90a4d3216116809c9907121427b85488eeb0acc84c47278eea32ac3938dc28eeb1dd46eb84b319591dd625784ad196d12d63bc87750969088e11185d497e30c041424be39d422f6e0c0828497ab15940b94bc78086073c0da42fb8be6099c17d4bad844e401205dc2350152068457a80bb020e042c02390b697330b948734b97886a289a245c295091515e61488578971717cc0059140970b07c47a54b75885242ac72640e58522185c0728e76817b02f406184f9025d1e9602487a500192d162f9824c966b280c378c01f18a906260c486f095e32bc459a84b316892d9e2d3868e96a72d4c5b384af096236aa5b3cdb1096636825a9cca9194212b464f4b438b4643242e84b0b9616322464284ad19052c2e74e84b3096233fa583c27f028d2c167a3845919f52c0e2d483391cfa1a4c78d4b018b52014415c81f703792bf600c911c95f701442d4911495f3000c0bb4af58bfe02a420f44e78a0a139a579c3fb0b8e) (ReplayFast.packedGroup 6 0x139a292c48d1e0d0c4e29283128c8f191c28e864483cf066436c81e695fb428c0c04af9866a3952342c5fd09121a12578c00307050d4e00180070112020c57883531fe52bc600383f91fe92b0e2018ff294d3001c4294a098b3a34ca4eec2c91559272e28d851d0b9d0fee1fd83e887c7121c2038548879f020c1f183ce9323109c821473d8e7a2e524aac02d17f5225619482088e7b2dfc0e28a4286a7100c1a946b389863e32230c4610e790f3e1e78548898b145425e83c70a910bde33184c50a910bd673d83ad07620bdc17a87be850738a407284e28377013416081550d6606ea13ec28304fa0cca426cf610839187e12e8263066509e62678ff71c820b1475d861f1f8e1a24186859f04f23222425c5a509960e72417c00313960d9a40fc04b024d20363a5876b075d1ff64d182ad19810afe15f833280c707fc02481b900c602123aac5370b421d523dcc2c1048d13e60318c85080e0d4a242c5fd058639dc003824c884313340279051073e154c1e883c7083e10847ba848509f215223d1c2f306ad1e860dd868909f63cba1c1c37d07050a1e041828701091e563ca8b6b1866109c62e47958f2a2d942158c2a8f2b10a42128b5e8eab0f5c87d425593ba00c4502403d86160cca01dc2550e7d00de01b803d101900de01d8037103d19f633e911880cb0b940324735814a0bea377c01909051b861e6837906c51b361d685488d8740241328fa520c51ad61ce8a0901f11a0e1e38f688cf3092c077852785b615ac65585268ceb09843ba4665823a4202331c421083e177623384330a91172e8208f568a4f454c199447785023aea1ccc0070a9e1074233841f02920e6425b83790a910fe61fc840701050ff64aa802512f90f061e483a0870715741b38365070615744e5434d86ce198c1b241098a4601fc08443178ac210e42f8834f069a3a9a188c5991d7d0c3e163824680fb0ff403e42e984d2455a092c125077108f64fd859d139d074e11e8d1b04ca093412583b906020b7c7578107059e05bc0c081d31d5909064278cab066508fe13d83b8847b099429341a38b3a27ea0cdc3010616040a0b6cef9061e040a0b5c2031e8a0c340c24141832609f40bf412b807e3e2a08cc0a905f504360cd8172820f0a140c8833281d30c8c13f81a2815f1aa468d81e1062203a415280af03f6173410285cb03e60ccc77c82b105660b740868241050208fc789817d211e3eac35f842115de39340b780f90a6614d400080151096041a086c0af01d20c4468d81f306660b7477c82b3056217340fd82a503c21aa42858fe1021a05dc2a785650496001c30a80330d062d4c453811901f211546dd80330fa617743c0411996a6358464e8ecb1b3d043668d80e9015e07cc77c831106660b745618fe10a16172c10282b1056617340fd82a503c21aa40008003000a005400c816b1a3e39a435f81190a6e0e948948107820e229c0958141021a36446c08d831b1e1ee422b90348283050433a87d10ed605b46a88d5718261bbc5c8416d8ed61b942c786e12289050637284b1096635aa095c1ad0e4a1d2c0868af1062d04363b5874b025629a40868bcc825732a459583c11b5504368b4858e820f229c7138d60815f3f5c1888abd1a3602bc360887d0d7a14d414084771fc219942b1826715f2347a057c0e9015e3f5c1888fd30d0219e411081070d4e060c8818239074a00040b74107820e03a416183111fa63f5c34086790d2a08847268aef03e20b1435381830d86440c64482390a3a05bc07c801102d9041e07482c306223f4c0f882c5054a078435481070d4e3222083c23d005215b40838e271629041e5a383bf0b7a1e843d18e3d0db21e540d68b1681d30c4468d80e9157a3f5c083825f04ce0ccc11081f11c9a04ac12782810d861b3435e910319123f140a0851d0dea05cc07c800100221ff4086859102da0ba459386b50dd32f5c00f89908d6b0f0428bc02518510f0601283c1186a433461542e99c9a3f140b980110ffa16440b68fc502e61ff42c88011047a00b462c8c4d095e225401484a115c508f601686e882db2c9442688331872310c44a8735187504ae11b8caa820f0924126817d1f8503a61888d1b03e60ccc12f86b50622346c0f9833304be08142e680e9049209340be908f1f8603e40b640e98622346c0f9833304be03ac2e582050b9a07ec0f086a90a9e17cc2fc886502961afc29985370a6a147428b80f9020e05f40ca8247000e028411e80a50e2604ac22681bf1de6229c79080e91c3e3582074c8a7014a028407481a90e4a1dac174882f16a63b2c6d58c370eaa36c2417c0310b1d0ba63b580a501420ba40188029105d0ba65b98ca1194a466465340e99af200c40748c8e820f346c0f9833301f2097c43280eb040a07ec0f0817115fa05d40df82e90776112400a8107073a229c70f8d611af21b94074c0e916222dde0128c1281d31b8407484571dbd2bc65a98a6994d22bc425884af00522cfa578c02915e129a65348caf068642b45bb484d909a2f620b6cafd02da093486d86151fb51ad610285cd01d61ad42fe8f550d6e09240058615155a05f439c80f915fa3f6e0198b25984e00945924fd78622346c10f833305d607547758e73157a05b4124828102fa1b3435e90db0a9a1a327e9c2b305860ccc1048d1b84f6346a7e2c54d02ad)) (q (ReplayFast.packedGroup 6 0x3d8a061c77501850d1e1b2834707c9030e09780c307a616841b287d90d060d1c35a47d9825e030c1e98ffb038e13a41b285a107ca212c1ce86b5098e27721f2c36507fe0f9227ec3d30b4223947cf86b507cb13d41dd412f8002049a061c3d3092a168406180c507ca071c097918709fa0e7237cc5a1139613a2029cdd700a61f6469c405398c2014c458881f0df23842115cead03b608ac2e948e587a61a2a3ecc021141d077e184830106460c7c0ef81b48e8f06440c983328df3165c55884e58332111e0e287170db23ca2151c7d901ef0df479840b181ee111c05880a104d20a8c272413b82760a5c37c83668cbb3e447d68f028a8b17cc1338ccd1a3e09342a2865d17e10b862ad85f31d263df413d827f0666187c12682e10c511a7e1a28ec50e8e09447128f4f01d51a1e1348b448b6f058c7628715084638f47e48af483d316dc0f445058bde1a7c311430d803a27fa077c54d0bfa0af407780eb061a1a1c7e641b38bfe02a419b86a1030a093c0d9855883fb1414246854883db07b40fe8e731df22392656ced70e393226083816e973307ac157833283a700540e9477f803e24fa248c77f1c920dcc0c5849122611e5e32787970ae50a46126824f15d60a445bdc31f04e91e6626084b71dda04da094c261086e04a231cc4250c711e5e019854f0f321e5c3a587b71e2e0d0a534ca5f004a28d2522ca61133b007c4a748fd94b6007c4a448e788ce10d42a448db8066153c20f855b049a19f431246a38c3e1a4a346c5fd049e1a34344859f22651346054831f06520acc17f86890b3e322218ec0a90d460b9c3ba40f784d203da032c00300020b14720831d09a2019408548d988ae3c4234dd08f0d35217e14090a08d3743fc07c460b84c2464205dcaf5014e03bc075810b01762e62103c2071d591826212835a85a7182c30482d30d351b1e36386c90c1120ee7928df890730ea42ce84a300de061c392818103c237e2251c59d0752128c8c6463d8066153c2a6804d0bbe06ea312c0a90bfe10742858625052e18f4656481d88b62222293c52704950bae17591949023011c044429985260a6428545af864616ba3f5c0330a9e0a5414d824a8fb7158c76047c3808226723c1c3391d8d1dce019854f0a9a0a0452281b70e820932360c2810d4332ac019854f11fa454c12546938eea418c1cdc27b06650bfe2fe824f0d1a0934173829106650a9e0198003000e0ecc72f8515054e3bbc89f837907aa0f4442f8548854f00cc17f839b054d194e01980071cbe14548238505091a179e1ec854888d711940198003000e0d9423582f30a923a1c1cf450786f6141a067c8ab01c100ce2f380330aca033c00f89a88bcf00cc2b280cf17e90bf60128bf48347009461d40cf819e19a20adc01f1415033e05080cf0fd620ea067c0a5019e26640678987019e056c3ed881082b7056c06782fd139e27ec0d18fb885fb2074067c0a9019e007c62c40cf80661584067801f18d9033e019855d019e007c63140cf84ae179c0ad800703160bf432a80cf0e2e12bc60e8c4d0332049c63545e781520294019855d1992330c3bd8653197d038e45580e28b5f08b4395415b82b629a4001800b0f4a17aa0adcedf0bce16bc0ad80330ac202846a08c09170e363c06745e782b63c1a2d7c0a902b634d40548fd088cb0dec232415b8d2602a40ad8b410477009462c415b8066001c2b0854d0a9e159411d82f103d607dc35080a90006028404686930f86157474e815b0bce0f443c186c10ee63f7c0198561107216bc72647738066157474e8561168e2d2456285af84ae10a43b988d90b5e236a0adce5302b6239a3e2c7c515b922ae14f91168d43185c161824904f60a047d483330d423cba3e1c0a501422dec05480a50f86332465f877b0ca626623e1c0330aba22ac34980a50f8533260198561014a33224cdc01f13350836106866c9e273b7c6c14f07806615747918d3a9dbf00ac01089869d9b18545978ebf804a30fa757c01d12e13a7684f912106c939560128c148ee700cc2a680070ee63dcc24c845507460d241b34e539fbe2d1a726c02518d938a60128c209b6318546f04d8f831626f26c1c80f181124be4918bfe88030d9407c8487125e2ab416484009aaf00946174cc1804a309a65dc4af0fd932be4eb801f184d32a6618801f13c1329e61b8f0d1b81195632a8772991f3dc43b9465184ae023a019cc8f006630ba067d03b0e2a1dac21480cf0ca1255e00f89569943007c4ef49c7803e271a647c01f0066277a360d1090d81179e1b2854d000e03e41d28e9d0741161e2f38586909b2134062448f896e152218dc6230c52123c18d45278a4e093a615c30b028d124e2778ef309b109f60f8827d04810bf60c5816083d30bf40f4416d864605b2031c5a300c51086053842087d7124c1f541078526041a5e6c1cd1f6d00e62cc8038972314dc72945b1850216c2074c32101d115560048554891317f424440f7888e03da421c33910852b4615d8ad096ff159465d4b738b323b32332c09f0cc92dae1ff904a8f7302943dc4b4388723d42396c5fb0e5911162ae84448e1b029438643dd8b3e0f724d2c1eb168502c613480b08a2b004c4d243958a2a0e52564c2af15911ca62af87288a8b156c2a24b2585263c7a33ac0a10ce919f6170867c962f13bc7dd44e7814e) (ReplayFast.packedGroup 6 0xc0c44a82c686f30c242ea41498792179a05fc3e3002e052421d80a308ce0d441ab837906c2153c331854909e602fa1f1c0170876028c1ab854f083908ae02784cd04560e7a1e9c5ff01523efa1e2c48d090e04da1e0c5330a6a11320acc4330bba1acc17b815906c50526217837b024e05241a7439d98a6312c3278c50873308b4201904a869317fc0548f82822f045c35282e70f950d1e08887fc868310e42f8841a85e70bcc2338463018a0f1c1b085dd08023cda179cf6908ce118c06285dd08023cd216bcaa9038a341a153c2a700261e0a164c04b080215241cf847520fa029c065422b87aa1082112c04b050e0f8c1b2420796020cca0c6c5610be2085c27d84f1168505ee75590f7218d04e61bc834f07ee3da2097c37d0aba161a093c00300663a9a06ec37d062d016e39286e300b5032e143809d1fe60c8c7ea40c587621b32061d0d9098a032a05ac09d190a04e41968f6e815b012c1e04053855a04ba013c027103e3e3c477402792ce014c05683d30b42207c01380b50e26013c274845501ba049c0bd80c3018905ee0128b2a825f166c25887d2824f30dc0618bd681bb0f4c27483650b420b241ce40b5816a13a2062cbd7004a2bb205ac0b500a6102c28983d3155a009c40f85eb018a0bcc61740c5815a014c2058513025e1b0456c40bf818a0f9405f4027804e02d60278126804f02b440f80b5004e215c5f240278b420f4c029840b09d202d41b2836b08aa207c19c859b02f6103c06e8415073a1db42898aad004e44344004027804e2b345748a2b088e200a013c025004e29245e8844717a505ee1e985a109320e7406ec3d306ca0e9c2cd902e818712c40bd40b580a60f4c05685a1067a13a422a83ed025e207c06e818d093212c41ce83a71112081c05a83d30b42014c20584e906ca12641ce83ff090e0ce4886846f0a66030a0c6c0dd07a602b42d0805309d20d941b5845507da04bc40f817b031a103c103c2fb16a90636029833d081602b41e985a10672081c1ce836509d20dac1ff840f077614cc0c68aac840f014c20580ad040e135c28984e8840f014c20580ad07a6168419c853306ca13a41b58aad081e063688680b481bb014c05683d3103e037427485a1073a126422a817b082a1db40c68b4d004a009c5fe8a63088e30420c6c1a7040e0f120bdc59b055a45443e987670d5238942eb81e10db50376029840b015a0f4c2d0881f06720e9c06e85330a7e0d94274836b08aa2ab40bd8ee9031a14b42cd82ad22a229a416b86d6831b0634103c025111d06363b28ae682f7115419e85a1067243ec27e908f10860d043a4876922a231c4012802b0d422c3a06ec3d301ba0d9424384e881bb0cf41e985a106ca13a41ff80c280a7037402983470319014e1e9805306ca13a424385a1073a0ffc112833d07120f4c029871306ca0dac2d0839d074e01143df8225068e02b4097881f09060e640bd83410dee2aa206ec3d300a61efc1a3881f01b9063640f818c80a7014c0568127009e0d1c274851309ae14fc1e9836500a2011409785a10692081c1ac822b0abe1ab479e912a86b3160c49a422b82e6436c11542078692014c0568127009e08941a384e90a26135c29f83d306ca0144022812f0b42207c19c83590ab218fc2eb90fb0b06120c103817286b30d94243833d06b10d2602980ad024e013c112834709d2144c26b853f07a60d94243833d0b420ce42e783490c7e15641acc55f0711014e0568127009e0d1c274851309ae13b42798051008a0fb40978359091e341c6bc83991552014c0e28cbf1c160ab44d18e390e3e2f047248707018913f62b390fb0c7e156225ec27504950b6e12782db0495123e40f80ad068e049c0228051091e13a41e9804f0a26135c29f85a121f6423c1cc8b411552341c6bc8027038a3cac69a448f868e13a428983d306ca121c2d083391dd211ba208c8b518b10e66707859b1af10d2605683d30b42174c2e786f91e950d1e1a383d301f20d94231841108022bd2112c22507320d2461744118a6e02b41e985a1080a174c2e780f908d23d2a200c4c1091d0e661128c58868f0f4c2d0836509d2119c20b852507390896112834706933c9c09783d306ca049c274839905920d5a1a3c81f05e7009459342c991ca0bcc28e8754844b207c45b40ad815a0ce42d085ef0ab208941e98f89080108964b383ed07a61cb41a3884a815b16841e983ed12ce13a405688e509fa1cb41b284871f3e030c25e839d09f614cc112846e818715241dd8513073902b61e9836509d2121c2d080ad01861a0c1a490fb073a1adc75940c387a60d94274848707da030c164872d1d06212a164c3d306ca02b42f084e908aa0dac1f680c30b420b2424a8411068216b43a48e0d10ea385a208c4951b5e36dc6d98db90ae210422d6c3410e8a1f047058e070ae31ecc3c7857085930f4c1b284e9090e16841d382c90739125665e84951b5e10a46db4495884e186a164c4c7097a0b242a440ad87a60d942d08e75092a0e741ff80ad21f61adc179449587a60d9427484870b42131c33f42d7838a343a056c96707a60d941ff83bb015a0ce416b84e9090e14cc23743ed800e049a061c3d3018616841b2839d097a131c27484870a92212c164c2c908dd030e097878301850f9614d83ec8187030c1e98495025e13a41a385ad1f02))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a17cc28105f1123668d86a085270a4c2464489866e18ea0f4c50d03d10bfe24482fe8a57095c2954221844216ba1a9c03306a5074e05081d282db0c840b64533853e3b0a278c53309e104e6578813880273ad40094611813e1842488c1f71731177621785dc822f13ec08b46939d2a1a4a1f5c53507d5239e2898ed884f3029413c47db86763b4a3e1c33b0fb5155604f87c2800b00142aa48e58e8a24422efc0330bbd0ba605082e88d0f0284343487b8a9e3f123d0c5a70f411a863508ef4909b028c42642f7814e0bda439c5f110ea3efc1bfc46306fd017e2d1805e8fd33d0403c463da1421a6c10a43fb87f61a2a097ce4f025e3e1419686608b8f16642ca8d468b8300744f345bf93ce15de00f8c3688bf009422f451d938e304a0ddc70d03760c240aa4417831a2dec57542119632040e0128c1a81bf31944308c66817317fc054833b05820134228863d0fd20844081841701be0b9405c821704e90b86054851d0702135c1e985ff05c221ec2bb4583896621ca278c4f119062bd22bbc58306c215dc2e38fa68aef0d840c085c10aee16fc77245c19dce17422c1c36511ca15d42c18ee50b820602472d12d0b9e05f42a685888e431c840e288fc876b2dbc61b83b518f523764ab8ad491b72fec45bc01f135922c650988b110c231a400f8a1891632374633489587a6118c2ff80a91ed20bde17b84bb0cc522262b385ab1dc921ee3308fa11ffd21e67bc897e90eb029c25d8b968f4b108c76841ff9e0633b202fc3370f4a0f84798804903fe462404281b9080a017c8bf4857879a3da2313c65b0c4d1e9e02487a68fe31fc4233828690972edc36b8aa2908700cc0018394907b12bc1cac3951ca120d601089388fb31e2c3c38e251c921f62417cfb90719200e7588c4290030ea42ca88048faf165450d437f88ce0dfa3aec01f1845016e0e2805b1bf11d262478e5b0a491a7e14e86850a9a161a1c8c69f0cf20e42329c4570fad178e22b845918690e462ce83910eae1d7472486d90fb1133e02480e4863b003c75e418f9c66063a13ccfd9099e09e4162831d0d1910e6019887882b316740d641398bf63d7c2ae883d06fa167c09c8439085e393c0ac85e31f0a1a2a220c5fb0e910dee29e834c869f167c7af421d884e2eca0e3c55d069d03962fe80e48187109c2128bb880c745ac061404f809e0294031412d806620ba04dc68f162501963478c1480c70ce4032800c808b0f6c0318e4680270ecc00980450d0604b4194809b043904b6022812d038d030e40180c5018508ce04981cb04650d460f08084805f00bc2d28ff1029e2002096c5430a7a004c1d9837b06a241ec220812c815b0ecc05686528f07003c3c1481f8dea00cc7cc480387a2131c3df480182f217aa3f7c1870dbd0e5621183948d471a8c0af47d9838a06ac0b182a504a2426226ec3bd09b91a7e2ce81c507521a7a389d18b03f20124389429d8cc23e8414e824a8fa7462c78e83cd190a054c10d46398c722bc42f340dd81ba06321afc59506bd1f0601f8ec8881b07c47bd435f877e0d7c1ad840d1c6d1dd61e183108ecb3c543c382a51c9221ea1acc4ad1e190a2e798828b06b23cca3adc75b0b46015c85081fb06ce0d6434d85d08d5f086c0fc86af23151d6e2d189328eab09ec1e980a91d2a17ec33a8333012e1d2625c8f968e8b09a421e88da812f119c2318549083607c404b90108e5b1d040db471f812a0a1a389c5af0cd91c1e64e802d17ad16de0cc8e270e2e0a940b08251048d131602f82af03690b867cf84c5070202a41e988e705c113162f884c48a130ea40e28e21035614242db438d871a2f7a37cc5990eb6140a37bc27710c10dfe2a4837f0a4903960728e2a8dcb0efc18846219d4a1882371c3bd06211b5e007897a8cff19fc71543959c860d5a06ec37d0aba10e406e868b072a0d3a366c3bf16e50b363728c90827304e472c418d831a0b32352c5990d491ad618082c7064e0a12359c3a900dd1ab622a901a8d4b115c80c46a3837e06da26ec4dd06c51a061d48e3b1fc63b4233fc67f00161bca33dc67b0635142612885088cff17f407280090de519f601f8e6681cb0b0c072824c8cf3108c24c8af48a4b14941b346479c56002c31fce2b00661bca31dc6a11d090be60c285f9015e44e2076c2f901d918e614085f9066a1b040c186a71cd20694193915305420c1c124461b9d2a1a8a2fbc6c11cd1179e2fc82810a4d178621290428b7706040c181e104ee01e473588608b5b187c5a24571830e06040c181e104ee16ea183c647060d15ae1b786388a7317fc2b182671a3e03ac33e831a89fb0654133811915de03ac0088eeb1f7911a6384863a8683005413284fc860f191418386811daa34da166c341059a141c58b80f8831b11a423384630ac210e40c681390a9114b67aa83328a4b106c1b2451d8bfe19e2229c4532015142e00c83828243164c03c81210f2113f62858fa501d513a613f856b0431135e2fb8fc0898b156c772448f89722e5a246c333032e0a1223ad18d1c9214e2226c7ef1ad110ce4a489df075227ea210c01d161910764de802b130d0dc663383711889106e23183de8817148435d4403996a37942588dd4880314941b243ff8e4a1aa43b588350c950fde73f90ee87db3d943458455077a38721f2c86b07aa012c20b839e87c7) (q (ReplayFast.packedGroup 6 0x4dc24c90970846204406c83bd0a0634aa036c0f50a961d2c03684bb15ea108c06c8924879f1e1c05485ff136e26ec4e086810a5624fc733896483eb136407ac59b1411025621e83970f2e203c06f80a90bfe14e426c80471d6e21d400d80f508c6119c20d85490f4a025479883cf010a1014182814b03ea0de42e7861f056215341258c9706351e9643a806c81eb14e40d0813711ce10c42a483df012a020c182909715d501b629c804708c6119c20d8549012a0214041830515d6082408080f5043e2bd43d2806c89bb068426e813689b314e41c6889107c23cc41b4836b078a0e24203840508ce14fc1bc84d9054a32b457a8087084607841a1903703592246448801f1822300c2c18c0a912326dc4e28583137d037e05485ff0a720f4c4a9852708aa2d0c13b8891124225fc06f8c689243224429c89531686025c27d88ff926a1e42448c5ff0a72254c5a1833715b2025c00f8890812f02a42ff85390a4e09fc13d83d310ea025c0ee861f0499224605485ff0a72149c13b895307a6115427d8f3f110b252c430895089f702a42ff85390a4e09fc1e9803f0e3e228429f84f109f5203e3cb89b3015217fc29c83d312a6149c22a827712ce02a42ff85390a4e0f4c4a98ca904ee11544308a188f2f0e5c13c8797181202a42ff853907a6254c40a85250a4e1154448803f04ee24843efca591e06297a3cbc397110a09e43cb880e8e3f14e401f846308ce106c38f85488f2f16442cb859d0fbe17fc29c8953102a3b9424489fd1be637f413b837303161e5a407c8ff101d1fc63f8853891ff02a42ff853907a62054293845504ee149401f8921003e23fa490c0a90fb123fe4a68f03128d149605485ff0a72149c13d83d308ce3a540a3846311421a4c199823505ce1a3425c84c307f21492450c1f104420602442c0a90bfe10246508c2d18020f4c40a852708aa09dc4424815815217fc29c852711420f4a204c59d1b450e5e05485ff0a720e5c6688cdd07a6254c112852708aa337c66c82770b2a3c0c4308ce11142338a1cbc815044b14e420483d507a60e5c894853f0449205605485ff0a7220545ff8c1b182e25f41e989530316149c22a88ff04ee197442e88a1184117262e4895315d1228624780970c3521064508027115d023e4308f2d011d19e62ce85c787523b4433c8e3a89f7187c21a862488331a0453b43178022210209ccd2d0b2a34fa06ec13901b90c5656a8314814f029c27d412f8b8e34bc2c98d328147028c57c40dd8a720e0442b837d1eca04bc06e82f708320c5a48bc921181d037606e812f8a720e0442b812f0d1517c669786ab1a65102e48b840b01f1132e0518e62845714e402583d509961bea053c875014e14e4266822b0a4a3a2451344fb8be214e402583d5029e21ac2a68467044a12dc21a839f09f6085a3f8c4630fe12d0e2ce85fa96570e0429c83d5029e21ac1e3855308ce0b224eac80514c121ce05388730a7122b600f8a289157007c4d74397814e14e40a78553072d128e00f89d480b70ea42518f2500b521765348c228e03009442e802518de1004447407b9c4e392c380807b01e51f0e4558e808f33346c4e585ab0f8517ee2fd88ad0b2e3802179c68305e61e640d043c7878e3e7258bd03706851aee48b8cb70d751e961d387a492cf30c44308c3692af37d47818e0289cf39bc4ab441f804e305a200c2d11cf207841de8078872f139c11584cd1f7e3b9420f8467072e100235ac59b1e7d17ee2cd88ac89c7139462744bd8b2613921bcc0a90bfe093c575908f06f106762ff81d303390bbe29f83f509b22bd2077c0a91eaa17fc1a0826501de092c2718b1705de041c7568bda86430a1425e42758d6a09d2148c0a90bfe0a4213ac24b05b609d419082c688a7068422981368877141c2fd80a30876259c72c4b198b3a354a58bc265002a322412549e3815217fc68f82670ac603ac1808285064e325c4f1463b8bfe02a431d4b0f82ea36240bb419d815217fc1a08265033a00542a6824b06020a1419382990fd605bc58b801504ca06ec587463b8c76347c13385630636326c0754b17858e19941774b0f839e02f2576c175175a05da4d6d16d04e9105e4d6841695d316742ca85991b192b662b385ab0ab12b361c58acc95ab16542cc8d10959b16644244a69984a218460f4a4992ea21844b84a2b803e274443089d49433007c4f3423984f609fc349833305ce08e2499c5ff0152149c13b89331e062fec53083911845284e1138180941f007c4f249dd803e288a4e5c2cf0666097c15780ea92ff3c0c639886118f50836194820c8a5b3d342964885986a3c0c61947458666097c126443d887a3aa423185ff0e8a0ba4134888489bb108c24c84dd1c6d105e2ff82c108a21c340988aeb22da0c245e38416826317fc1608451009a25fc57580bb04be04c456849c7838a3d0a4d6c2c1135a2bac1828554935b013416c897f8bfe0b0438681df15d5259e05f8e71162e3da2402c3a91009255e0c2818104ee061c32e493597ea296c2238c1c92672fe4610844714bd17262ce85991a2d15c62ca8b468a43159c77243e98a4217241f443198f161ed432786ab063215c422a8fe91f95204e4ae801f15bd1a8600e8025130d18ee05485ff0a8a10d42188fbf1f3e3b6a2d7c01105f514e640988368a1b02a429c43078aa6) (ReplayFast.packedGroup 6 0x17fc453802b021b171c52c8a3b14be1f7c2158f2d0b9502d61b4853901520cdc01a8fb1016a012402f806107a6132c23380bb0219063e2af837f0a7e0ed40acc2090195043605484cf025e04c402489e305de032c1de8d2d0a9638f41e78e23191902ee233853901520cdc7d885ff03f206cc1c487d3160e3c6205ac3690a7202a419b80351f6217fc0d083811656157c7df855906fe164429f8289076a02d4191810d008e12ec57a80bb08460a940c78a4d17fe0ea40ac418f8a721dfc1d4801f13620566710818f02b20ef41a8410d8a7202a419b8fb11656157c1a085ff1f7e0e042ac837f0a7e0a241da83230b2204341f18c1117a629345ad83c518190f8e3bf8697003e27144c789c1078b12cc2158ace876b02a421a8544834314e40548337006a17fc1da8047117e0e241f182c90342300a164c3c50a71068616481a1099a24c2164c2c912610f8e01a8539076a17fc0548389066e3ec413c83690b920f8c2e38a4c876b14e40548337006a3ec41fa819d076a0f944f183bb06460a1e29c804b07aa0a1a1f2c53907a6254c11284550bf610121dac0350a7202a419b8fb107ea06741b4838b0b920ed422a83e5080b00d429c80a90bfe254c293827704fe1e641fcc8b11e0625fc4ee8861113d0fd61b4853901520cdc01a8fb104560d2419183e587c6293433c8bfe87c7248c2ce85c70efd046629c80a90692143408c81a0879f171c53c420986c20a742c3410d8a7217fc0548fbf06fe14fc27884670abe0e0419b8fb11eaa1d246ed84b9016a1a3434f82bd195a0d84065808700020824756810c878b0f543c982c988ce118c2ff853907aa029c16484cd07ea2bd21ddc539034204dc22984b707ca0fd41dd4363826e068429c8267086203ac1ef8549212e0fe41b143b58342143422943699ff20da208cc539015209e4267811904ce347c77e848f000203ac180815308360a14044832d041103be00a80ee86d314e405480350bfe0da41c0855f1f7e3b941bf853f13660a262af8d1b032a3ef45c284fd0cc21624100833304be0a221b4c369044a0e766148397803e27621b4c03506d226cc0d98d1b04fe272a1b4c539015200d42ff836913660e2668d8527170a077413f874486d31ba401a8369185e14e41c489531f250e266a98dbb0b0636d21b4c539015226cc1a4cf551a363a54184cb85066500d676f803481eb26a400f8bf4806b00d41e980f50a720dfc182853f08ce0c22191c9b7003e300a184c2db1b050c162ff8539058211444398f67024626b216dc53900921f6c0fc81b323162c1c040827f0526131464240f59dbe03d2131c8ab17f906ee010898c81eb00d40fa80f50a7200d4024806104c602a426781f501720b6c0cf805f0d7606ec69585f1136e062c46242db86c21fc20ddc03500c214e405484cf03ea02e41c6805f025e01240dd84b31c6e0ef4143c7f106c906ee4808c1080c314e402487db0bfe0f542d490d90f7e0d240dd84c1195a0a1c82a80611585098e1318539006a02a4267805f0bfe3efc0bc80a90bfe115405c82db071902e62ff82c115d645b418280b885b700ac6148c371862224c25986ab10c23d6c3e64263815217fc7df8035136607d629c81f90366462c357866d02a6089c52b40359dbe00d46c141018a7e02a42ff85390dae3d9c21b8f97019613cc000884c81bf14fc05485ff0a721b5c7b384371f2e13cc426800100da0b6c1278cad07c60b1c0408323013901b624581530182096c142832306120274040403580da025429c85ff01523efc1bf853f09e2119c22a8b2b0702149c3e1827704fe1a6c03882e10252037c0fa8123071a2c1c1318b4306d217fc0548fbf08aa0a6401a810085331bc44308257803e313a01ac5390bfe02a47df84550a1200d443082ad09660a6400f803f14b900d601a801f18ed00d68b8801f00de0ed463d8b6f067e095c01a43698a7217fc0548fbf06fe048c1c682e10a4e09dc22a837906d226ac43089ae86f3280c43089fc86d302a42ff85390a4e09dc1708fbf08aa29241bf812308ce2c1c02d8885007e2884158c2ad09660a667138e3703c21d7a131ca2b14d1048e054804709760ac4091810a83ff35d44308d6e83eb32a40fa88610aed07d643089e681bf17fc2ad843504c618a204ac5390bfe02a47df837f0a7e13c42338b2b07020cdc3a484b90882396414e868d09a2108c15282bd00e20c841968299136624bc04a83e11e621ce42cf836b0aea174c0f08b1702b234b204ac6850a9a1632038c52704f60a4c64f833280db01b407a809500da0e5c2ff8539066e254c1128b4315b202a42ff85390a4e09dc1e98455044a254c04b84fb00e2037c080ce4b003e1edc5fe805917ed0256036809501eb268400f8be6812b08ac1cb806d015217fc29c83d312a62054293845504ee025407a85970b3a340207ac53904f2149401f83d308aa205411580df015217fc29382770f2218d400f839d12662fca06fc9a7100a24f204acce9081207fa036c225072e14e43cb880f01be03d404a81f5008e01b41f08f3106d20dac1e28389080a0fe41bc810120422bd2036c539008e03d419b87910f0e1c5c1e7852b09b201b46038491181914ae0e285091e8634aa26cca75092229c2036c0f50a9638f43a58539008e02a42ff83371cce0a4415d82b106420cb4104806d0342))) (q (q (ReplayFast.packedGroup 6 0x174082421783f2085c2a9815484bb14dc0a3424f95fa08bc2f4423380fe13fa115c36510b644a2112c7bd0bd5085e0fc870d08a2295c13f874123150826259870e83eb3ff42c541bba20606820d9c033000620f20d0c7a10bde2d9a0cec5610bda1964310413799ce33c40ce8cef026e31fa0c7c6ab0966063a0cfc2a50d0d0676673845719dd063e15686f8831b10fc2218ea50292131c37d418988ae0162097c12f1101056619c8776826f1aac0294131814a179a097c2771d2504a60948d110b2e338a094c59b0b26337a091c02d17f904360128878820f0bb418986888203267c4a8877712e903de6c880a7150103be2cc8a2081d7026454740df895a1aac8298e6b0df1037600e85708197169c12c40bf813e2be205dc9cd003e306205cce9f0f4d029e25683a91c623eb472b40a3884e2e1a04cc7910dbe1b6441d4083808e006c07c8083012f050c55640958fde0602038c59d1a29016e00d805a80db006c70340618b321654708405b904e01ba01ac8f51899006e00d80a909ad006e29c801b05e6018402d80490fb60064036811300360bcc29c805b00921f6c00c806100da105c2ff80a9006a133c0c68291055e0ae4190832d195a017c03888930a72053428388570cc6027424c8e65010501c600d82f30a72016c02487db0032018448e806d83ea0f4a02dc5ff00360bcc030805b0152159400c89db0a72215c2ee8fbe80c314e407b80dc80b7006c179805b023214e400d85ff00da018400d838d00b602a429c814d006a17fc1518507031a215c3318a4511b6130c57488d718462db463e8c79055a38e2036c06d08c60bdc1e6889480b7016c00d82f3022602a429c801b05e617fc1e982a30a4e141c42b845504ee198c261829906f1016e02d806080db17fc29c81370dc210bc17b4061806a006c05485ff0a72141c0c6885705220bdc33184c304e9016e0548539003617fc1e982a30a4e141c0c6885708aa119c13b86630a9212e457483f8806b02a429c801b029a0bcc2ff80a3017e39c4023843b0925006e05485ff0a720cdc03083811f7e119c1bf853f0036012402f84cf00b600d47d880bb0abe278c0988158806b018429c85ff01523efc1bf853f08ce006c18282db006a041a02dc3370bfe018400d853900be01240548fbf06fe14fc278846707020a3447284371f2e3d9c14e84f301960b6c03683610496093c2c3825b057215340f680990e55006e030801b0a7217fc05480351f7e0dfc29f83810abe3b9414481068037006c01a8ccf0056006e0308b2b006a046401a89170a72025c038801b00c23adc1c685ff015200d47df810d012a119c29390fd148a236c17088a5014e016c61140a78a122352038c539006a00fc48b85390bfe02a401a806116563efc04a837f08ce149c13f90fd00e20b84091838d02a6046445280a718460ac463e40a791aa007c1588a28812f018429c85ff01523efc1bf84670702110408083e101be149c13f87c3025201c2030c061006a23e2030c0b9014e01841e98097006a03ac05d891681d70f4c0548539099e017c0fa8cd3025e2e346908d3d09d6352205cc0350a72029c02f80a9099e01840248337051a132c1e981f50bfe23e40978d3108323482053c03511f202e4077853901520cdc7d8809701d6029c16482870775029e07580a7017200d429c80a9066e3ec4453811911ae2752075c0b90a7202a401a8349122d02e601a88f9044a029c01a80a90a7203ac48b89530312063c00d88db1d6e0e345228119072202e20c7c5ff0a72254c04b803f111209e429241898eba274a075c03501d6350a08cca01003e314a05cc0b90b3a275408c88b681d703ac2ff853912a6025c44440eb815217fc29c87550a4d02e654088011b15029e01a810c812f02a42ff8539087a025c024805f099e0f4c3ed80a703ea006c0cf80b90e3e14fc21a84f1042e18942a685df04ba187c2f281ed0465029e0548539012e133c05380eb13c5025e0538035012e03ac083c8f9122d03ae13380eb0152347c180853912a620543cc4097806a025c48b8ccf006a247c04bc0a7087a00d404b8107071a236c08681891846314c530805b80b62db20c4c8d510b2205408cc8ad055a12cc3b8899c821b283c61a4107812e13ea05ac2ad0e2100d605485ff0a720cdc01a8fb1016a05e4083804900be0f4c265846308ce04c40c783370a7200d40838049099602a47d880b502f201841e98455099e017c1b489e3114606740868c4c820f02d41b48035020e14e4054855f066e2cac7d888990bfe15642c8802b0311041e05a83690a720cdc01a8119008e22fc13c82c9020e06cc45387871c5e00ac4c18c4b16c620ac62841898b8e20d2083c119006a14e40238337117e0b2405a8899006a14e408c804710ea02a419b8fb11a3e02d40bc826701d60c041428297199a10c41ef8b9106c6115413c863b0bfe46440838aef037e0a9413b88bf0592229c015885d03561b6448281ba823302d40bc83690a7202a419b80351f620464077818907761154143889902f204640d0418986d200d407780b502f2046411581b30056260c6258b63031231420d9c03501de02d40bc811906d214e405483371f620674476810d08aa1372086c0a90bfe04320cec02b016903be29c80a9066e3ec4077819c823304644f141a18a7202a419b8fb1033a) (ReplayFast.packedGroup 6 0x20c23e809914a1024e2f3847d1869020e25685e701be11f475882a518662d142f991530a4e09fc0fa80930dc6020a0f5c4ad10ce05341f68287077a140c3ab8e3d1c921cdc6328a5d138e26220ecc867012a07640f581d90bce007c514888313cd07ae0a68095003e02644a841d98132298c0a684db186d06262728aa4812b017404a85e70312007c500888313b1062602e8095166a053400f85e713fa250c500845b0ca20b244ff4095989e025452a814d09b630a204ac65118a217cc293827b04fe07d40f8809482672ba47dc408f92d2007c5b1405d80ba09d201dc5e7007501fe00f8940807718546e886151ac2185401d87e7065a01fc047838d040a1f9c6f08641187e04cc22d857e82670ab479c8e99077a04cc044803f0311023e03f803b0c2a1f9c196857b17523ccc0c38641095a1954047857f1889023e86f827f008e081406a808f08b638741de8811010a052c11181f51bb9023e86f827f008e081406a8f33188607d411681ea80ff00ec30a87e7065a36c4047838d0e4e0ab42be82ad00fe04bc156847d02923c5454b814d1b31052654d814d1b3904be6e38f151b95023e6d8803b0c2a1f9c196808f175e2e9c1ac8b60811f1f9c04784ad025e3c342bf412f895a04bc23e8569184e05340a440cf8d56116c47080cd04ee033a097cc3d025e0762047cdc71b9630e422d8913084e10a46c98dc9029a17cc0478a9086833c34623432d99f633f46798f4720310c9e5b2801f12d50c8e71e876b06ba388a190c74f03490c4e0c2818303c2061c2db430f877e063a182c02313a10bde0168c7c85e71c3c70d42ef80462802067c0cf030a149c410820115790bb660b8c23184a1b3460f412f881a04bc17b8b8a83c72a944308aa2834b008c501403b8bce00ea03fc1c5068d00ee03f803b03de374446782db0fba078c6f18d63175632cc25881a51ca2109c6cc41e3919e0b6c3ee81e31ad232446b384b105c33c3460a41e3919e0b6c3ee81e308062ebc0d28e51084e36720f1cde110ee32c20d2c14d03133bec088403b8076163a0b1cf3f14cd035e5468dc1038a268a01dc189119e0b6c03f803b0466384c06b9043084e36fc46c8ca281af2f3c46c8b7c8077062401d82ee80b3060c0c28cab034a08041939153061d00ee06b81ef02c6374446782db00960bb401d857f0fba0ce402c803a82c7035c32180d700fe053467b81119752358454a8cb11bc204440f140d78b1e01fc06b88cf05b6058c17040d78b1e233c16d80c51dee0bcc0a688cf12f2115c01687871c9639243b484150932035c0c3815f0e9a236463842f38046287a15acccb156e361c5e58e19022207140f1c4b10ff9035e2ae8183030209dc15a8af31eda18d203fc8cf05b6012c2f3807f03de035c0f186050bce15fc46782db0fba244c5d484271b2d078e01d8c4082931f7460a8c3d14a626040c586de825f220417b8e92824309ec0ee40599c961da43c487b308b6244c0908b9f176201641f94121884e3dcc6cf8d9b00b304bc02c403b8fba311c60a8b611876243c4868c27188a109c0a486ab1da2407c3c488470932140424d83a707de11e43cd839f077a16f409081e303ca094c01d40d780fe035c32142ed9882007c4f841d990062d8206bc5e700fe033c0a6847103b233dc61f8ddf13de2ea422d80d6859317cc047407f8b1e233c16d82ed00fe08cc2f382c880ff01fc17682f285ef09fc13d81f485e7179c177c02d1dee0ddc2a5874b05de410c2138c2e85df30d44c583710c5d0bb62c78189919e0b6c062814d0bce25e40168ef71c961edc52d8c7105da09dc0c48c6e85db3bdc0c181870dbe307203fc07f0b1d07d60ee85ac80ff179c03f88cf05b607d4170c233059300b463a8c3113222da2119c8af1b0907d603f81639dee0cac19c802d0bce1e1c7178163186a262c1b7862e82c7115c82184270f2a30dc44086f71d2501fe46782db00fe031206bc0d7103503160168023131101fe2c78ef70aba053446782db12f21e4438b807f0e7a058c0af8251030e060c0c0827f04f607c419991910aa603142a1838503e901fe77b854b0ed6179c03f8499082a115c22c82c880ff3bdc0a685e7009601fc1708527030a154c1d2823307450b8677b87890f6609dc0168c250312308a03fc7910e2e053402582e10aa617cc1d283a309fe01fc0c0818720760d52170c14d0bce00b4011898b131a24e422b808e856b157416d804b073e0d2c15a9123092d0b6e02583db040a0ad472341499c961da4786916916c1031602582db07b2052406284be85b7012c5c880c507410b26011898a856b02141cc81808563029441742a38a6e150c23786e0853b0df47af8f650d160d3428d83fb20050a6623b8638852f0cdc2fb410588b604148a841d1809207e4450918b1e3a3cec06a827f06661cac157840703a232120f5c6e30109042605282d10b522c048ba8e7903d610b408487b9056a0e6a148c4b105110a3622d8e1c85130ab440c428781f22e44556413f87aa0d940a7855310d618e4140884f030621f4322822b0cae04fa142c3d5054e0d4a13cc5e704ea341466c8d03071a2c2c156881917dd09d62f388cf029e21ac1ea804b0aa60d94293848702a611bc45082ab0a262dac1cf41058f8e016202ec0a50bce011c19b8e2d10d60f541b28083090e11bc26481431722)) (q (ReplayFast.packedGroup 6 0x4ac3f38d690dbe2a72095c12b034a00b43f1412b834a194c17b4121818e01e42f380bb02962d4c0cf81211b2635346cc85831b39048603c85e70256048433e818e824304846a7412b88e204ac22c87f6833f367c6d58dbf0f3a37020a5c0790176179c0a6814b096204bc0cf82e11acd067e46c8d730dca362a097c4b10bce0ab40c7812f033e37ec54d419f833e160c54b419f855a12c478787250e461c0c3b587cf01e6454447b80d31881063e2f3818f01ee23643728ab8831f0ab446c8dfb1549052e05d80e30f7604de1a08de481c70694257865305e501fe03c85e700aa00ec19c88cf0096399c00b82db025201fc38380e30962166c15681371b322a146ce81439e1e40b447b4137826e2a2c41f8a8c826f166c787872300461f3c4f088f713c901fe01d88cf002e01fc66a41219aaa1b346ac40f7855a3c3c191872481c71b546a6407f80aa00ec467801705b6339409b8cea80ab00ec10b85e7023e0154433805d050e02ec1de807f01c603dc090814314fa409c6b5414380ba050c41c894482872a7c25e8dea8243360455888391be103de10b8867017629b48138cfe81c701fc10b805500ba219c05d803b023e011c05f8d5119ce2a2404c8da080ff179c01d811f00aa0a1c1de821700ba219c05d807f0242038c0a1814b031e03dc6b9418f8176116c1ac8d6f0fd207fa0a5cc1f149e305c35990328287050c0a5899d107221620a5c45b0296387455187e903c5052e41c8447033217120a1c143062229520a1c83909c5038e05d80e31506409c6ba40e38286038c00f895082873154612883914c5048603f821710ce02ec0908262819b116c0664121842e179c08f8867024222dc08f82170bce219c090845b1c3a137a090cbe917de292c5fb8bfb075212b435584a10df2067c5fc407f808e02fc03f81210bce011c05f814308b6283a0a1ce1d072d04861888c2880ff011c05f85be80ab00ec08f821700aa01fc060858f1abe3cfc54940c1917622e4041c2db119d01fe67a80558076047c10b80550242020c3f380950fe63cfc03f40838076047c2f382170da2063c1028f330106050c0a580c10cda08bc2e88591005a23fa0c7c02d0176179c1768f3f14aa1b9452e412b985230c43668c348243015401d88cf05b6047c2f38217031e04ac0f881210382070c3ee81d914a62a6c3d88a9883b307740ec8d670f6235920eec6b51829070e0e1802d127229842b58a5e838700b435a8c2312fa15ac61041c1919e0b6c0e0412b919e0b6c08f85e7042e06040c2818704ee070409587dd03862a5c529853b1535070e0e181d91ac614ec6b341d9888e007c0cc89f083871b7c60a412b838600b452e812b14c1070e23a802d183e04ac61141c18da21f746b48de309ca2a720c7c047023e02fc0c781e1025232bc0e0871882431a1c09082e88383233c16d82170daa166c0e281a90db200b40cc8c30831f011c05f8129195e047c0238181030e02fc10b86d508ea1c62095c45710c104a63688d9e80ab00ec02a811f808e1ddc007811d0aae2b44293860b04f60ccc0f88a13025501560c785e70076085c02380bf00aa081479980830286052c09180c10cda08bc2ea83bd12f22fb46798b051c39030686f827f040a035479985e7008e103414981dd04c2047c060810a8247048c67e4055825225e467e8ce517da29ac67984ad160a0ea402a418f807602ac467897912522fb2030c0611be2164c6f5415f8cd6357a082c5811bad040616b8f2a81cf35ec78a8d7e81c720e459a40cf817635d455384e51c0103361d48e568183081406a83b905b6134c29e84ed0f86030205dcae90bf502563c88c15088e294a041c047102202047718180807700ec03cc217009207e478e918b01aa09fc1108e910666154c157824d05c606d201dc083064e020c05d803b10ce020c03c88cb18b501e601d8867010622ec03c80f4811f12cc15686ab031e242c1de85b503c20d944798231030101e62f3808f012a01e404bc90318bd01e635581990b760c4c725878b0e2e061c13b87b70f6a057c0b088610c66070c0e0825308aa1b2423d80f9077a38dc78480790b72127c25383f103ca24b439f4095917a3182049c0991561023e02e8de8810700ec433805d01060e34047809302662e4a049c5e716863ee45dd8bb7177a12c41448b62811f00ec02e8083071a219c04781330bce17ec6b78d731aea12c47588d710be6149c13b8105182d023e1c6886716863ee42f38b3509620ab4047885905121712047cc531e2a313a041c03b00ba179c07a88670106023c5cd8b93173a2d745748358811f01742f38b43011e024c04a801f12e603344b84095895a0cdc71685e716d22db42dd8f1506220264189817d054a0ef451d882d012e03e2049c0e7066e2dbc0498ba51072007c0804093829a026452340838076179c4338083012a2ba406784ad0126038c78685e708fa3562071c5e7029a0a1c1de828d11a9024e23e80931825033e2518c24812b017442a8c16810700ec02e80f510ce2d0c43380950bce0764041801f0126033c071845508b603e46de83bd112d038e256901b0d720dac70a89e0819f179c04a801f012603342f3847d13c9033625685e70816116c35580cf11c2387407180cd077a208c4738aac8127053437182868107179c43381eb010611f461840838126) (ReplayFast.packedGroup 6 0xc400383d510d60d9422a8487027e11bc28f808903c216fc37491510eda1b6436d851c80bb029400b405580a6005c0038af100aa07e48c587130cda08b4113821b01fa06d202ac01700a601545788867000e02ec02e80a5071a18e4450866d03c223ec258812b00e6095c4fe4073855a242c08c405d802e014c02a8867017600cc00180a5071a20f459a405590ae0f54435828506ca11ac7da4053802e00c40298caf002e014c02a40598062304c0398c2880a7014c00b80a50066000c02c854100ba01d43938077072a3c346e540778066000c1ca8c3880eb005c029805900ba1504052838d00ea12c4421814a80eb014c00b80a500b20e3402e81b30349017614788a280b3005c052805300b2017439387e7108501ce36d8ecb0e4a1aa43b586ad0c950176029864100b3016402e8599095a210c00b405d805a014c6264059802e014c0d280a50066000c1c684af114e0e52029cb03002e00c40298d9700ab00c41984053802e00ec0198db100aa014c02e80ad0766397c28a855300b2108c03984b1228a1d9c37f8e2500c230544898d6680e722a4035405d80a6005c67b80a501420442029c017007636c402a803300a602b472f85150aa6016402e40618006001c15689a3021e03c202ec423005a12a4821886280a703140f786dd014a028402984b1055a20fc15a8281030a078436d83ff1d95016635382810ade060c15090d080ab164c1194053805a1dea01dc20521be01dc1ed85a120aa03fc8598c2a802f00ec02a805300b21b5c433801700ba01cc030838d0bce01d46c08d7b1ad629f46bf84b300fe35f434382a501cd01fe7828e4b0f120ea43db878f1aa20c642228d7680eb179c2058061018e01fc156807501322aac0478aae80eb018403a407f80c2024c6f8405d80aa014c00b838d018e01644338d0d1a1233fc2f380790816342c0478cda802f016401d86d700a601540a788cf0f7a012c1ea886b0b22005c1b2822b10b6103404e82ab02a6341c0808d7880b301e4029815f00a6016402a838d00ba00ec03f820521be3ccc0c380d504fe038c08280c1010a02d4549408580aa014c02c838d00ba00ec03f820521be3ccc0c380d504fe038c08280c1016a1cba03fc10500fe357c6bd82091ad501fe08285e70182031c03f87c10aae149c238827b04fe1af404a80851b8502563e0800f055a12cc3fa8235058e0b7c1dc40859bd637bc62486ab08ba1fea03fc2ad0bce01fc6e98a930e4e050c6ea407f855a179c03a808500fe3c3a042caab061e2aba03fc6d9120901d66fd8a9e80bb014c67a405980a6015401d8cf500f2233c16d83390f820304082805d02be0ab403a8dd300b22a4a03acf3f0e5d01760b18c9280a7015401d805d0dae219c029838d00ea01e405d807f1f7212c403c85e70dae02ac09582ad010a06246ff40859e2a3cfc425407f8266033a03ac05500ba00ec36b807500e7012478e8073231501d602e886700a60c5402a838d1f72015402e886700fe014e02e803b0dae014c19e805500960f5443583650456216c206809d05560214100918280bb014c02a803b00ba031c2f3807900ea081486f8f3301aa0e3413f818708e2037c07180d70fce378404a80eb1aba359c0668a7a81d7061c15687111536116c0cf40d781d600b406b8c230d4a305a06bc59b01ae236407b8a6081d70c8436740e3807e003c110833304c2049206fc471071a031c585812301be335c67d8f47033e1fdc3e040df8c6e1a944aa407580f2179c02a805d018e014c01d80750176038c1c684b101d6037c2588079055a048400787c10aae1fd4293823506020b1c16f823e824301e405d812e81d701e405d88d90bce00b463a86e518a5038e02a85e700f2017405d838d01c61c9c09b40e380f202ec2f380e281af166c15688d90e222a92039c1df009207e43958ee3190a097434e405d80a6015401d88cf001e0b6c2f3807900ea36c406b84b100ba01cc3ee80df9ace358c78a8e61054a1a1c6b2407380e6063a02ec4b10bce0ab402e86b5152e3c5454d405d855a166c02e40d7859a166c06b8f3f14c9035e2cd8f3f004624ea03ac97919f6320467c8cfd19ae12c41448bec80e7164c182405d91b237ec011894e80b33b84787405380aa00ec2f3807900a61b5c433805d071a02ec063812100b22d4c0398fb900e902c615680d701be3c3c54540759a9e36a46d28a87055a050a039c0bb1b5603ac6ad405980f21b5c2f380b110ae111402c827f025223ec1c684b110ce02ec205812b055a39bc433824f00e606043368c850652089c16380748257305c7868d7280eb0ab447888cd118e202c47581c50b6601d2094c277088a219c05d838d0266381462a845b12ad048602a805300ba048403c8867017620ba090c05300ba219c03c805500ff09e4680405380f2179c02a803b00fe031c0f7838d0242437c799847100a62d4c094812b1a9a3674613845b0fee19f40cf412b80f2179c2f187f70cfa04ac2cc876e82571dbc09580f70da904ae46c8a8c80a73ccc0c390df040a01e42f38179029a04ac02987e710620534799818721be0ab43888c3f033e116c0a4419f855a12c44748b2519ee2322029c0530b361664398405380e6052c029818f91b23b72029c4b1055a03dc46c8a6108b2387402988d311d207a459282131191052e46c82ee8257)))) (q (q (q (ReplayFast.packedGroup 6 0x33c22d80b116a200c442386b5084e28cc3c18ac68163116c01881991226220c8158447016217cc293827710c22b2c3c18a38816303ec3c18a348133004c05d809915c22b9c2008ad2813300c422d80df16a22c7408480991cf22bdc2f983d109622d3c72e80b1081d037e22d803101be17cc04c85270dee2c8a06fc45b01be033c8158b1e81bf116c73c840107a22d54212881d016244d205dcb4b15be037c5a3859711063cfc19e801f0175037e0188f991635032e00e8a2281630dac1d3837b0212183a04cc52704f60b444888f8280df0ab4037408f83f6168c0aa40138d96004a03dc02d131501be22d81348027004c409406588b6392c3b4801f082a2584256895880b31bcc01980e480273afc0328013004e01bc03d8281011e179c0c280a503c20e345a9805880f708ec032807b1aae0df41a6838306fa3e7c013853d227e41cc0e3407b813223ec04c806f00ca009c28b8027004a107c058807b108902c62cd80270f0e392403d838d1e1602c203dc59b055a12c403d40b1989629540e28f43130502660378065002602c42e08025184a1f8c7dc8099071a21447858a628163009c43f406f80ca004c42f885300021d6c1c1810c80cb019475f4059804a1e0402c8c3680cb08ec0328013114601bc0128c771136313a037c02518e21dd4626406580ca355c1e3855d0d160df4047834d07d6161a032c0131aae019415388af004a01bc3c881e70e2e26247a18c6480cb019422f408f826218e2032c1090c721c02009c01300ca3afc03f8e950b3e0f9c2fe8337091209ec049808f069e3e247be80cb0d260ccc12882351f9a19d417f86b709323f3c1de85cd0302061c0b087151c7a0e4c6d08da70caa2e82047c08f1aad024e03f8e950b3e07ec16180570e5a1212047c59f091209dc1f38f7f011e0094626859d18da318c63780b1130d023e1e5817b07ba167c03f8e951bb6122422f81fb00ae1dcc7a24065802601946ab8ebf0bfa0a6414e4065802601946ab406b866e037a032c09300ca37443f28025011e0e3403587d91e16294a032c1a3004a023c032838c811f023c61c4093812608ec0d38695004a038c1c680a51e161f6452d40e3834e1a547dc8c4c8127038c43685a70125038e14c833501be35e419a829901be084419a829901be1a54071838d1d7609dc0128c23184202c44be40e3804a3ee460b40df8bfa0b0c37985a70c7e3ea4019827f22360b9c84c40138026013e0138ebe802716942fe80131ebe330437a80331d2a0ce42d285fd1ebe207c3628881052e122411c8329032e055c0c082a503c2389c5bb401381c6013c06f85a50bfa004c2908d948027207c08180131bb1013e02780e397d60432027c0e301be16942fe804f0ace3b946cb404f9d7e004e0d385a5009e17f40098095052e122474a820d02ae0a9439081871cde0602071c0e3103e2fac5bb40e381be207c72a85a5052e122413b80e3003a274a071ce2901623c0c4e6845b12f9037e06f85971fbd037e40f88ee81af3aac16540d3959a21242c98b38819f033c58e859b16a1033e2cb8593164503362b88b3681972c646d140c792562c6a062c3350eed02ee4ef896f01762522060c04310a502fe4198ad6817700c43c140b5803a2892058c18b0cb902b62cb8a1a812b00cc00180070b4a1a0c22583d1025a07f43d14093803a0ff2047ccbb1881020e00e89f880e7006c61f406f838a296a01dc03b0105017677b823280b7007c62e40559ad637ac6f78ded1bce165c32e40358e12438a00bc0170cd2032c4338eb50d2a00d402a85f5109e017407a85e708ee0a5c3538281000e000c03981830492061c12891530b860584199871505ca37a46d7805b20b201ba02ec03500ba00c46178031194101762f3805580a6005c3348eb510ce032c34a8055056219a401a8055002e3ad443380cb0d2a01746c38d53183a152c44186b3172a1b5c53f405d8cd203d401a8055002e219c030808f0dae017404a8093143e007c63740959436007c63540938cd2005c75a886701961a540cc8fb90e2e0e34720825102c2061c0c081f10c361c2c489901f130e0dcc631405d8bfa149c206805d0d26186c2a6825102761c2c4e1858d0dd6161a047c66900aa03d400b88671d6a032c34a809280ab03d401a80170cd23ad443380cb0d2a35b46fb8da3033200c42a5844715421b5c3d68bb4806b014c334886700aa005c0658eb50d2a02941c68fb90069015600b86690532005c33480cb10ce3ad434a80f5029a023c0498fb9071a0b1402380bf00aa126460e8f0d11a9024e04c88fc811f1a546b687d9154102163eb89fa80ff00cc005873880ef3d14354901c80eb37742148ba880e70a040c2818305660c1c150827c80c33284617405d8bce17f420682390a4d0156023810b020e3ae200bc01700a71f2462c4017802e001c018805310ce015402e81f904b21ef48c58591030e02942a080f5071a2d4c65381d11b4a1d946d4405d80a6219c039805d0b560a5a02ec0170062014c433805500ba01cc1c680bb00c23ee46a74061802e00c4029805500e6219c05d805d071a2d4c653800711420ab401880a101ea00cc03a8f3b122a227438286d90fa203cc05886db00c219cc0f083a70d2206040c2866d028a13542c28243046e034c311879480eb00c41ce407380ba01540298867002e) (ReplayFast.packedGroup 6 0x15e014802300ae00742874057805e01242c8814f01f9014616780511592346c10340458222014471f80451a362f3201dc02701ad00be014802300ae01240148591005e017c445402f80ae012401380ff005e349c01d80ad165d015e02480290b22015c02e853100bf053c00e80c680bb012402b805d005e00a40138d1300760074589405d80920174013844c809300a4024869500be02b4239828b0046038a02fc049004201c40108d2c80b3080c7de816a809300a400e80cd009200840148059161a017c067405980b203ec08380cd804204e4014859104b20074066404981f6016401480ef020e045402480dc822b016430b805901f603bc08380290b22045473e80dc822b03bc2c881af05e1041e2c8885303f60b3c0d880d502d6048419981cd036d03ee08880ef804204e401480ad161a017c06bc0231a4d033e0118d24815b00740144021804200a202cc0291146229c02b80cf00be007423f4057804600a601480ee808b044471f81fb037a44444ad82148053016476f802900ae2304013804480b30164014805100ae164400b82cf01f638fc0fd80ad022a14dc1eb911101ad016676f85910052015c07d8059015a006c022c045020d02b602880ad1c7e07ec08a9111022e44245e681410d7d03ee02b80fa81df015c07789fa801700cc0058151048a1562088c0170222004a02bc029023e015c08c801280af00a402b811f1a360b3c0908afa823f015c01789bc822f01444ad85d680af015c08f85ea810b0484750405780ae00a4429808480af00a408b81230326015c04241238052045c0d88591059e048409181b7039a02140b58332824700a40fd808482430adc15f411f805210741478084822f00a408b8edf023e004c09c411f827204660248283002d045e76f8029137a02b6147801280533b7c11e80ad022e009c4f7802912b9045e05680c7004a1a62056c23d022e00ec05689ce822f34542ce8d2d022e009c78041179a2a165c69f4111815201e2087c0191ea6159417d826722c21ca40878e970e8e2dfc2828219050204f2087c2670f96006417d87290be61cd47a98065027a024a032c2810432061416e80648127159404940c19e5e3e8c3e5409381921f2a045c115043e1efc02885a507660ec48b381a1011617348818f2f05d6083c0608092821b172c7ae8f90820f041c2368b08820f00a47d940df844a3c0205cc6fd147d02c62568106812717b42d48f5f012617b473d83ad0032158c05880b904da189a049ce7b075a045c0498e8d039a072417a80190b5201442b180df070e09b47538bcd06661864882864881bf17b42b18177161e196c06440b9809202e40e48faf02e502e602485a701be073405c40df81be05da02cc4c100b103fe42080fe820b0414502410b84be07348c740e580220392082ce09020a2efa01ec2c10e1a45b401e410985820294026810a820f12c465c41059b9e11a46d6410387823bcc1ab410184be464207fc59b1bc102ee1d4842707ee02ea07ec0cf008a151c6f040fb9442164c50d40eb862e073c021854d0a9e157c0b781b92296092a05ec0eb017903de00a826b0a6605d2079c2650066005408e86650fd60ee2075c9190771039e00a80a10d8503960ea817281733c6c05c40e392be3582067c0cf1b89037e0f681b881a7261401689ea819f16646f040c1900e119442b8548817f147c07c40bb895a3bfa058c04b0319029e68d82f8811b006c046409b814a047a04cc01b0545024e29a819c811f003c3084017802e004a03bc56310f501ce04f800f023a199414a83b880d70284123405987ae1efa009c05900262bfa02cc2fd0027004c02c8ade802700b4009805900cf006c597405980520162032c30312220b1a02cc013004a01ca009c0131682004c11d404f866e0164003806a8027019402786a100ce004c05380990d4a2b9a027c067014e0194350804f002601dc04783e715c9023e1af8ae080ef01dc049852f0e761784438838d15c63d2455d40778ea22b82033c02d00cb20dc35080130062179c5a5808f009e1a840d3806709020192033c6a101360f9c5a5808f014e026c35080130062116c597859d0b3e0cdc41c8ddb091223f413b80670c363e240f98076814f1a840278b368137004c01885e70d42013c59b8b4b0d422cbc04781a7009e1a842b6808f002620e435088831e1a3ee424c8ac514623e1c1c6408f802600c42f380b10d42013c009809b017611fc0478b3316422d5c05380c1146d023e009804f0d4202c404d80bb08fe023c1ac8b22811f116c23f808f071a3ce40a283bd075218f40608a2e81771a84434804f0d42026c069845b01621a8400988831e1a40ac25784ad16aa0e345918acb0be609a4228409b8d42004c01880bf013602ec0498b1a817f2ccc0358b2081772c740358b30813702c435080130b2a220c786854b093212bc1c6809b0d1e0b143598abf0f3e28b2058c6a1002600c40278b15165a179c59e845b00d62cfc05881fb0b46023c02b90a101aa0e340c3827f0d3645444d287630666392415786a281632cfc22d8b3901a6220c430902b158209dc1748b3a80d7179c2fe8e2b0586024c2d3867f21323ea430e806a809f013c5a08025009e316204cc0310bce2b92027c0990d96009c02780be81331b2c00980310bce1a8405f8b4b002602ec04c8adf034e)) (q (ReplayFast.packedGroup 6 0xcc001804f016e05ca027cf130152005c1338251005e009c05280330006061c086899a805f009c78980a9002e013c05288d110c5009e78980a9002e013c0138c6f01523c4c00b8d1b00de00bc11b825f00ad00be01781e11f3602a47898017000600cc0bb81bf01b900be037802f004e029c7cd80a91e26005c00180a50066001c0c2823702ee05d443281bf09f21cac02280930db2268c447406f9e2609fc0c28027005e3e6c0f08121055a31c202bc03300061d1c1998173043e05fa017c0a7000600cc02d8135005e009c01986f51306008c61c402f81523c4c00b80030906009c019805b014e2f540178065012a061c1b580c7026a1e3c6288fcb1895009e05380a91e26005c032807517aa00bc0c3836b018a007c01381231439009e0548f13002e009c00f805b018a116c03280030906285402b805a804f016c0628f13014e01d4017836b0152005c5ea818700ca3e6c0018483014200cc013806f17860a445e28095026a2232037c1231791009e02d80c500ea029c7cd80a91e26000c05080a5006601fc3d58027008a01bc09a8bbc818b3c4c0548017009e235a03ac06500b6031422d802d00b603cc02d80a100e9031678980a9002e013c0168dde814f019402d8031014200cc0538b5f186603fc25784b1073a1bd461b40a7814e3c4c0548017009e016c0188a0e814f016c22d80ef01e61da48a886e700b600c40508033073a029c37a8ba4814f007c316406581523c4c00b84e900c9025e76f8d1c80b7016c054841080db02a469a405b8152005c02780970152005c0018483104a016c8b0806501d20312032c0a9002e000c8b081910066099c0bb85f3009e346c241886506663a3c33b831b2111016e05480170006120c03280a1014e061c02d8109030a09dc08280a9002e000c241806d0256056c62e4109806602a400b8003021205dc0df806a821302a400b80a7046e097c3a380c5818a0612082c1051ed6180a062c20104760112053c0a9002e00cc001871a80b702a402d80a6816f06fc06240a7814e0952032c0a9002e000c241810f00ca04240c380b6821302a400b8003006605cc0ba81bf046e0316035817e816f016c50280a78246282a02dc0a900b6048c04fc01f18ad0196054801706d603b43ff404f80ca0a04027409b86e61254096408f895e04ca039c58f011a0d52035c0eb03c23894064406987522502020c3371cd100160028172807b11640794013807a004c0ac8112807b029c039811d0082096c13080a715a20ccc034838b013e00f429e85431e160eda01ec03d016e047404f809a807b0c74047838b018a00f4130806b09ea0aa403481d6818b023c1c580c504d2098412d811d0082029c2248ad10a860ccc1db80688137003c8004069823a0104007806904520aa2039c09f00e6092a01ec11d0082027c34782c10212155428c84d309da13bc047905705520a6c13081cb007a0ccc2a9816d02a9004e035809b002504e621280fc804300844c8410d8042043209bc0211c8904160108104806b008401a4135804220f2099c021159d04c60108804825f0084438412d8042407a095c0210cb904a601085ca824b0084647412380423e42090c0211c4d047e010835a823300847dc41178042135208ac0211cc1041e0108e3481ff008475840fd80423b4207dc0211ca103e60108e3681e7008442340ef8042392a075c0210f15038e010838e81af008433940cd804206aa064c02103510306050826501d502be0108752814f155c3bb409380421e42046c0210c11015e02b8f7280d702940088041023a099407981750cca05dc14f81d50576066c03540778042244a032cd1b0bf20a046e681830492000c01984ab02ed013e7f082670b6202bc0c240458a52011400985630aca00845a48e4b0a961da43a588dd075e2d02022c021002601dc5ea818701da0dac2858045009e2d24032808d01263e444344093802601dc28587c4811b00845728f9115b901de0098045009e2d2403288dd16822b7c5a580210f61013e0328d1b0be6099c0278077012633340648623227e13dc13940779fce3a6c1b340659a36179c36080a700060294032404f84ce06543948fbd20fe16bc7758b44808b2d040108077009e12247108044809f004c2a680e71589011601080131a3609fc0608045014e013c2fe8ee500663d543a3815703020a940e981e1035a2afa03bc021008a2d2400980a7009e17f404685a5004e1bd47d584890066159413f854b1eaa01dc40682a50f8a03342738b10808b013c19b801304ce3bf43d78e9701ae0114140820a808b158c1338e9710ca17f4071800322c205dc022867706360862071c2670ac617f45a2867b1a3d035e2b182671d2e21940ca87291f7a41fc7aa8eac818301fc296408d8042004c3008429015617f419b80d7003215945ea808d0e7215640228eb1108e126422a80f9226e0fa4060868881af0084214854b108e1d2c22a836706d642b459340a781ae029a032c26700ca05da06ec0211c3d035e1408fe0819f00843a140cd8026029c59440c780421e22056c021208501c6010878680cf109c02fc60700bb00842a5405780421e32024c0210649011615e82b30e8d00ee2888066806f0104767402f803603b400b4029806e202446140218042012440f802e804300842c88049005e015c022803b0051) (ReplayFast.packedGroup 6 0x1b1c3bc84610faa193c169400381ea004c01c8edf1a8a000c00a900900ee0b140268d408007006c01c8edf1a8a013c2ec8d4115b600f4333800311be04e2001c337000500f6097803d16b5013e76f804d1a82029c05188df020e12bc646404d8166323201cc039009e019400d8edf1a5a04c40268a6e80cb006c76f89b8809f006c027403980363b7c6a28039009f3e54333403980363b7c4dc85a51dbe0074586912f074e013a009c0130071015e133807e802703d4009811300ae3b7c00a80631929015e02b806480eb0dbc3334057884e3b7c5c340139dbe004c054803980361042009c01b082202ac76f803901d601741d486ff1cda1dac0098c8d00e612b4156873300ad004e01c80ab1dbe004a039c00d1f3501a602f866680cb017c08f866680b7109c057805f06da199a02ac05b170a346c02a833280b303bc3b4804b07aa22cc1b580cf074e21bc435405781e2046c06b40478046199a01bc5510aae004413f808a8023346c432825f006d002e12f8084800b006c76f8005002e26d400d8edf00ae001676f80050cde3b7c4da800582ba0014023800b0c2627a402c8019124e275c21380fd002201a202ccd1b13ea15a403b89f30cbe193c02e876b003627d4238898108b61b9c3fc8e2d1325001600d8edf000a005c4da801b00af005c33740059dbe26f40238edf000a002c0ae8d1b0c2627244f489ed11c61bbc2418fbd00da275c493802b128202ec02d89f6808f006c06940218036005c00c80628017107400d804b002e018c0238a070036005c00a89ef00f60cbc010800a809b004403284208093006c039404395da01d201fc087011200fc64240378e8e0392016c36f06da251a015c1f104020cca013cba30752290a00dc6150036199a007c4270091003676f8004801700b44b1400988263f9405888ac800b02f405f8077000a01e46c1400580ae00dc004800b001a001448480270106015c02c84b301f20f0c4834005801a002c0048059006e001443f80b5003a32ec4cf4005801a002c01b8005061a00dc00680b1000a002c02c87ed0195003605f804d001a0cdc7664005817e02f46c180a1000a05dc0ba81cd0e8e09fc04240058016025405f8005001a010c12880370162016400781250786331c5ba8ab4800b02fc05080bd1b0600ac002400f801e01643ba8eae812b00dc058800f01fe2ed2005c03b1b05002602c80a10012221c04a4009817e028405e8d830012002c0c9915302e902562d38d83017a0b3c04a864680b302fc0508d83017a0b3c2d181fb214201640bb8579036d01666c181fb01aa02f416781cd00b1015e05f833b00ae006c76640bf8002360c05e82cf1a362b2419981f705720b540b381b4814b008c4b640a1814a360c0fb854f0a9a360c05e82cf1a360282052c54f0a9a02f46c182cf01aa06140c08169036e0c04050c10b0665003e05e800f017e02f400a8d831a360b6405280a1055e0142050c0bd002a153c050826f014902fe13280bc80b30ccc05e8d830b46016205ec1111b0502de00c80768027237c0098b86816712bc08a40a988fa2e1a023c3350032003201bc04701bd000e0018036814f000c2d740a5800602f2050c00301ed027600181f480f3000c03c4095800608e2049c0030bcd022e0018526810b000c246407f80062d1203bc00305f501d600183b880df000c5f1406d80063ec2032c00312f5018e00188ce80b7000c7aa405780061ea202ac0031d290036001800c80a3000c126404f819e00741b588b31619011e0288110808b0f2404e4041884a04b2007c00f018100ee01d80448067000c123403180360152017c003008e3a8a015c16503063bc40c04027803a2652005c2cf0b4e0212003c523017d000e76f8003009e3022001c04f005601b4015804f014a001c696800302320e32003c0070be6009c01980da800700b4015804f0062029401980031a3204d41c640078056013c0138d41000e00c40508b81014a322c0548adb01fe03cc258845b1a4610e46904007809e001c0158d3b0056000c1c1804f0bb5001e01780570056013c01380070b46002c4144007808200cc001802d009e009c050800701de04d43db8d2d00b62e245c6807708b6193c3188423171e2e0c019800300c5016e2d480ef0ed210a407f8fe5228a12646a586fb074639dc16181ba808300cc001802d009e009c01580410b5204d46964041804e00cc02780a10006001c0208b8301de04d421480ff0ed234b48a284991a520e8c30b82c30115015e3b0804f804e02a40038017059e346c0688ac906660ae413f81f705aa09240b281b4805f02941c64027814a02a40018f13002e120c01380570c1a00bc02d805708b6000c0548f13002e00cc0278175030e009c01880a1014a019403780750846049c1b58123133501d602d802f00ee015a037cf7701e5015e00180a91e26005c019804f02ea061c01780270906016c01880a50d622f744bb805700ca2f8202bc12300460dac0768bd8809f00bc01380a91e26005c001848300b60284052825104ce013c5ac8bdd00ae2f82027c0a91e26005c1338251005e009c001848300b60284052845b009e33145bc84291ee61d8c37680b3132d013e0548f13002e099c128802f004e016c01880a1014a01bc0278ca51eee04a2037cc9916e2015e2148128809f3c4c0548017046e))) (q (q (ReplayFast.packedGroup 5 0x184003800f000200141b98013002a016409880af176900560098001000a0dcc019800f00b200d405780271479004e0028001001e006c5e0801f0079001600d8a070066003c02f8059084e25a409889368003006c0008fe1000a2814007806712d900160008fe10066003c009801500023f84009800f0262016410e8004802b019c5204013803600047f0809e800f001c0098666800f018407a8003001e00047f080070cce00541b680af065500563338015084e029200ac12d015a0dbc50b40078002060c0c38d1b0482199c7f080490ac609c42f68023018e1e3c508836d0ae6193409640018002346c13f825f061100060008195005a41fa002c12d00be01d2000c02504ee00cc68d800f00620c2c003817102ee061c0c8817d0e8e000401c8093013a04042a980410066003c02e8005029e00a400a40418036026c00f801b18ce1e5462b80ad00d100f600d805b18b100e60a3872b0a6e3212003c0310616346c2a78b850666024c02881010e3a001c01bc0390ccd00c601282770066003c01b854f0ac62e140498051054a017400a8073024201240f08667006206040c38028806f05c40bb817d00023d62018c04b20aa0114040401580361d2c00a804d0cce20345544029801a0a2c09880310186017a012c03d006e0b74012866700ae006c0078d1b01c206fc019802902ce018c47e80530e16010400f8bdf011e3132020c70b133227ec21981168053013c039801b0302078406487250e96113c020836b11660d941de807d00520cfc3ca87e1102d013e00d80730302078422780c90e4a1d2c020836b11660d941de807d00520cfc3f080c280530d140148432809b006c05c894d01b22aca012c1bf004a00dc16e831f1a3601bc0b3807700910106039801b01921c9424a9044807b00dc16e81bf00a2155c7168167030200960f080248073008c0024037801a00cc5c281da806700dc036402d837e01cc0358fbc804b03740394015803602e40168342801f003403980151a3609940e9854f02ee010c07581bf03aa389413f800f0199004e00d858e801f0a940194003812e03d400980031dbe351408985a5007200940008015001e2e1a012c11300723b7c012803d084a01dc6a0403d80ee3b7c6a080710f0a1b1c07d80f30a02010409c847907de138448d84b4804b3b7c01c80250ac63504212808d00d1009600d8edf1a8a00e407380771a822b6c09c8edf007203ec24c8d450b4a0e9c048803d01e601743a5802508f2417201ec3ab14e5009601c8edf01f612646a283a721262c3400e84a5093a03cc012808d1dbe246c03887850d8e1df4315805d0e9600f41ba905c807b) (ReplayFast.packedGroup 3 0xc602801b0002000c45a4005800203d40018edf0032018c5868edf0002321c001c005030a006c00b8019000a001c68d802b0005001e00d800b002d00160018093006e006c039801700320cd40018e2d0aca01b4002802104fe02dc0818b0701262f5404c805502fa1d1c01f825f077a1f2c0df800718b204dc63882ad062232e2003c01b0006024c00b833500da00642b28005016e01545ea8e2d0042040c583817d013200fc1de81870dde09dc07580ef0eb21da400f8007141628340958a04800f00242118e8b074e038c4fd40058036003400b86d304ca09fc00880428003000429c40038d4200ea000c00301ea)) (q (ReplayFast.packedGroup 1 0x26f400380f50002000c00281130032159476f801d003e2c3409a8009000203d400c802f00063b7c5e940098cce011c00080030ce1001e00d80011dbe) (ReplayFast.packedGroup 0 0xedf1b06000400d80168003057400080031dbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25735 : (runProg 6 (evenMask 217) (s25735,get4 s25735 0) p25735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h75 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25735 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4757,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1191,(R Z6861 u68 68),Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R Z7322 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7814,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u67 67),Z5186,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1401 89),Z6980,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2260 48),Z7402,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3146⟩,⟨⟨Z660,(R Z6026 u68 68),Z660,Z660⟩,⟨(R u96 Z1599 96),Z7091,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z7542,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3446⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6770 u68 68) u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1852,Z7217,Z1852,Z1852⟩,⟨Z2672,Z7672,Z2672,Z2672⟩,Z3762⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5046,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1232 96),(R (R (R Z6877 u54 54) u68 68) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,(R Z7340 u75 75),Z2135,Z2135⟩,Z2993⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5262,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1457 96),(R (R Z7011 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2304,Z7446,Z2304,Z2304⟩,Z3194⟩,⟨⟨Z706,(R (R Z6474 u54 54) u118 118),Z706,Z706⟩,⟨(R u96 Z1644 96),Z7116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z7595,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3521⟩,⟨⟨(R Z1039 u68 68),(R Z6793 u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1920,Z7249,Z1920,Z1920⟩,⟨(R u113 Z2719 113),Z7741,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5072,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1293 89),Z6911,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2177,(R Z7366 u75 75),Z2177,Z2177⟩,Z3044⟩,⟨⟨Z508,Z5368,Z508,Z508⟩,⟨(R u89 Z1509 89),Z7045,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2332,Z7471,Z2332,Z2332⟩,Z3261⟩,⟨⟨Z749,(R Z6722 u68 68),Z749,Z749⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7153 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7624 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨Z1096,(R Z6815 u68 68),Z1096,Z1096⟩,⟨Z1990,(R (R Z7273 u54 54) u118 118),Z1990,Z1990⟩,⟨Z2817,Z7768,Z2817,Z2817⟩,Z3861⟩⟩,⟨⟨⟨Z286,Z5141,Z286,Z286⟩,⟨(R u89 Z1339 89),(R Z6930 u75 75),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2214,(R Z7382 u75 75),Z2214,Z2214⟩,Z3101⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5720,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1549 96),(R Z7064 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z7509,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3339⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6747 u68 68),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R Z7179 u75 75),Z1796,Z1796⟩,⟨(R u113 Z2556 113),(R (R Z7655 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3688⟩,⟨⟨Z1148,(R Z6844 u68 68),Z1148,Z1148⟩,⟨Z2022,(R Z7304 u75 75),Z2022,Z2022⟩,⟨Z2876,(R (R Z7790 u54 54) u118 118),Z2876,Z2876⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4792,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,(R Z6865 u68 68),Z1196,Z1196⟩,⟨(R u112 Z2076 112),(R (R (R Z7327 u54 54) u75 75) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7820,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z5217,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z6994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z7410,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3154⟩,⟨⟨Z668,(R (R Z6214 u54 54) u118 118),Z668,Z668⟩,⟨(R u96 Z1603 96),Z7098,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z7548,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3456⟩,⟨⟨Z999,(R (R Z6775 u68 68) u75 75),Z999,Z999⟩,⟨(R Z1870 u68 68),Z7223,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2676 u115 115),(R (R Z7681 u54 54) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3767⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5059,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1241 96),(R Z6883 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,(R Z7354 u75 75),Z2146,Z2146⟩,Z2997⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5266,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1476,(R (R Z7017 u54 54) u118 118),Z1476,Z1476⟩,⟨Z2310,Z7452,Z2310,Z2310⟩,Z3211⟩,⟨⟨Z716,Z6606,Z716,Z716⟩,⟨(R u96 Z1649 96),Z7135,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z7604,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z6801 u54 54) u68 68) u118 118),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,(R (R Z7260 u54 54) u118 118),Z1931,Z1931⟩,⟨(R u113 Z2726 113),Z7746,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5097,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z6917 u75 75),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2183,(R Z7370 u75 75),Z2183,Z2183⟩,(R Z3050 u115 115)⟩,⟨⟨(R u3 Z517 3),Z5494,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1520 32),Z7050,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,(R (R Z7480 u54 54) u118 118),Z2336,Z2336⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z775 u75 75),(R (R (R Z6726 u54 54) u68 68) u118 118),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1750,(R (R Z7164 u54 54) u118 118),Z1750,Z1750⟩,⟨(R u112 Z2487 112),Z7630,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3637⟩,⟨⟨Z1122,(R Z6820 u68 68),Z1122,Z1122⟩,⟨Z2007,(R (R Z7284 u54 54) u118 118),Z2007,Z2007⟩,⟨Z2827,Z7773,Z2827,Z2827⟩,Z3866⟩⟩,⟨⟨⟨Z295,Z5145,Z295,Z295⟩,⟨(R u89 Z1343 89),(R (R Z6941 u54 54) u118 118),(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2229,(R Z7387 u75 75),Z2229,Z2229⟩,Z3107⟩,⟨⟨Z621,Z5738,Z621,Z621⟩,⟨(R u96 Z1559 96),Z7068,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z7525,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397⟩,⟨⟨Z922,(R Z6756 u68 68),Z922,Z922⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7184 u75 75),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2628,Z7659,Z2628,Z2628⟩,Z3703⟩,⟨⟨Z1173,(R Z6848 u68 68),Z1173,Z1173⟩,⟨Z2027,(R Z7308 u75 75),Z2027,Z2027⟩,⟨Z2891,(R (R Z7798 u54 54) u118 118),Z2891,Z2891⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4910,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R (R (R Z6869 u54 54) u68 68) u118 118),Z1200,Z1200⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7331 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z7829,Z2979,Z2979⟩⟩,⟨⟨Z379,Z5240,Z379,Z379⟩,⟨(R u96 Z1440 96),Z7001,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z7425,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3158⟩,⟨⟨Z676,(R (R (R Z6274 u54 54) u75 75) u118 118),Z676,Z676⟩,⟨(R u96 Z1607 96),Z7108,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z7563,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3491⟩,⟨⟨Z1016,(R Z6783 u68 68),Z1016,Z1016⟩,⟨(R (R Z1896 u5 5) u33 33),Z7228,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2681,Z7687,Z2681,Z2681⟩,Z3774⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5064,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1247 96),(R (R Z6896 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2165,(R Z7358 u75 75),Z2165,Z2165⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z475,Z5287,Z475,Z475⟩,⟨(R u89 Z1498 89),Z7021,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2314,(R (R Z7456 u54 54) u118 118),Z2314,Z2314⟩,Z3235⟩,⟨⟨Z723,(R (R Z6682 u54 54) u118 118),Z723,Z723⟩,⟨(R u96 Z1655 96),Z7141,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z7610,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩,⟨⟨Z1071,(R Z6806 u68 68),Z1071,Z1071⟩,⟨Z1955,Z7264,Z1955,Z1955⟩,⟨Z2795,Z7753,Z2795,Z2795⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5110,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z6922 u75 75),Z1307,Z1307⟩,⟨Z2187,(R Z7374 u75 75),Z2187,Z2187⟩,Z3075⟩,⟨⟨Z522,Z5541,Z522,Z522⟩,⟨(R u32 Z1531 32),(R Z7055 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,Z7489,Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6730 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1760,Z7169,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z7645,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩,⟨⟨Z1129,(R Z6825 u68 68),Z1129,Z1129⟩,⟨Z2014,(R Z7293 u75 75),Z2014,Z2014⟩,⟨(R Z2835 u115 115),(R (R Z7777 u54 54) u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3871⟩⟩,⟨⟨⟨Z299,Z5160,Z299,Z299⟩,⟨Z1351,Z6965,Z1351,Z1351⟩,⟨(R Z2239 u75 75),(R (R (R Z7391 u54 54) u75 75) u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3121⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5746,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z7075,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z7530,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3418⟩,⟨⟨(R Z931 u81 81),(R Z6760 u68 68),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,Z7190,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),Z7664,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3716⟩,⟨⟨Z1180,(R Z6852 u68 68),Z1180,Z1180⟩,⟨(R u48 Z2044 48),(R Z7313 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),Z7802,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4945,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1215 32),(R Z6873 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,(R Z7336 u75 75),Z2121,Z2121⟩,⟨Z2988,(R (R Z7848 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z401 u68 68),Z5258,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1450 96),Z7006,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z7431,Z2295,Z2295⟩,Z3181⟩,⟨⟨Z680,Z6386,Z680,Z680⟩,⟨(R u32 Z1631 32),Z7112,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z7588,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨Z1024,(R (R (R Z6788 u54 54) u68 68) u118 118),Z1024,Z1024⟩,⟨Z1901,Z7235,Z1901,Z1901⟩,⟨(R u49 Z2698 49),Z7737,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3799⟩⟩,⟨⟨⟨Z159,Z5068,Z159,Z159⟩,⟨(R u89 Z1284 89),Z6900,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2170,(R Z7362 u75 75),Z2170,Z2170⟩,Z3031⟩,⟨⟨Z502,Z5303,Z502,Z502⟩,⟨(R u89 Z1503 89),Z7032,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2327,(R (R Z7463 u54 54) u118 118),Z2327,Z2327⟩,Z3254⟩,⟨⟨Z737,(R (R Z6715 u68 68) u75 75),Z737,Z737⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),Z7617,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R Z1091 u81 81),(R Z6811 u68 68),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1974 u118 118),Z7269,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2808 u51 51),(R (R Z7761 u54 54) u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3856⟩⟩,⟨⟨⟨Z263,Z5133,Z263,Z263⟩,⟨Z1333,(R Z6926 u75 75),Z1333,Z1333⟩,⟨Z2204,(R (R (R Z7378 u54 54) u75 75) u118 118),Z2204,Z2204⟩,Z3081⟩,⟨⟨Z573,Z5634,Z573,Z573⟩,⟨(R u32 Z1535 32),(R Z7060 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,Z7504,Z2345,Z2345⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6740 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R Z7173 u75 75),Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7650,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3665⟩,⟨⟨(R Z1144 u118 118),(R Z6840 u68 68),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2018,(R Z7298 u75 75),Z2018,Z2018⟩,⟨Z2840,(R (R Z7782 u54 54) u118 118),Z2840,Z2840⟩,Z3877⟩⟩,⟨⟨⟨Z310,Z5178,Z310,Z310⟩,⟨(R Z1383 u25 25),Z6970,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2247 48),(R Z7395 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3135⟩,⟨⟨Z652,Z5951,Z652,Z652⟩,⟨(R u32 Z1579 32),Z7079,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z7535,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436⟩,⟨⟨Z936,(R (R Z6765 u68 68) u75 75),Z936,Z936⟩,⟨Z1845,Z7196,Z1845,Z1845⟩,⟨Z2668,(R (R Z7668 u54 54) u118 118),Z2668,Z2668⟩,Z3758⟩,⟨⟨Z1186,(R Z6856 u68 68),Z1186,Z1186⟩,⟨(R u112 Z2061 112),(R Z7317 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7810 u54 54) u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1192,(R Z6862 u68 68),Z1192,Z1192⟩,⟨(R u112 Z2071 112),(R Z7324 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7816,Z2958,Z2958⟩⟩,⟨⟨(R Z348 u67 67),Z5197,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1404,Z6981,Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z7403,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3147⟩,⟨⟨Z665,(R Z6106 u75 75),Z665,Z665⟩,⟨(R u96 Z1600 96),Z7092,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z7544,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3447⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6771 u68 68) u75 75),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1856,Z7218,Z1856,Z1856⟩,⟨Z2673,Z7677,Z2673,Z2673⟩,Z3763⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5050,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1235 96),(R Z6878 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z7341 u75 75),Z2136,Z2136⟩,Z2994⟩,⟨⟨(R u65 Z441 65),Z5263,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1458 96),Z7012,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,Z7449,Z2305,Z2305⟩,(R Z3206 u118 118)⟩,⟨⟨Z707,(R (R Z6582 u54 54) u118 118),Z707,Z707⟩,⟨(R u96 Z1645 96),Z7117,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z7596,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3522⟩,⟨⟨(R Z1040 u68 68),(R Z6796 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1922,(R (R Z7252 u54 54) u118 118),Z1922,Z1922⟩,⟨(R u113 Z2720 113),(R (R Z7743 u54 54) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5077,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1296 89),(R (R Z6912 u54 54) u118 118),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2179,(R Z7367 u75 75),Z2179,Z2179⟩,(R Z3046 u115 115)⟩,⟨⟨Z509,Z5375,Z509,Z509⟩,⟨(R u89 Z1510 89),Z7046,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2333,(R (R Z7474 u54 54) u118 118),Z2333,Z2333⟩,Z3262⟩,⟨⟨Z765,(R Z6723 u68 68),Z765,Z765⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7155,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7625 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩,⟨⟨Z1100,(R Z6816 u68 68),Z1100,Z1100⟩,⟨Z1993,Z7279,Z1993,Z1993⟩,⟨Z2821,Z7769,Z2821,Z2821⟩,Z3862⟩⟩,⟨⟨⟨Z289,Z5142,Z289,Z289⟩,⟨(R u89 Z1340 89),(R Z6931 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2217,(R (R (R Z7383 u54 54) u75 75) u118 118),Z2217,Z2217⟩,Z3103⟩,⟨⟨(R Z614 u75 75),Z5727,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1556 96),(R Z7065 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7511,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3378⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6748 u68 68) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),(R Z7180 u75 75),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2557 113),Z7656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3697⟩,⟨⟨Z1152,(R Z6845 u68 68),Z1152,Z1152⟩,⟨Z2023,(R Z7305 u75 75),Z2023,Z2023⟩,⟨Z2885,Z7793,Z2885,Z2885⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,(R Z6866 u68 68),Z1197,Z1197⟩,⟨Z2083,(R Z7328 u75 75),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7824 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z375,Z5224,Z375,Z375⟩,⟨(R u32 Z1430 32),Z6997,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z7413,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3155⟩,⟨⟨Z669,Z6230,Z669,Z669⟩,⟨(R u96 Z1604 96),Z7100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z7550,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3460⟩,⟨⟨Z1005,(R (R Z6777 u68 68) u75 75),Z1005,Z1005⟩,⟨Z1871,Z7224,Z1871,Z1871⟩,⟨(R Z2677 u115 115),Z7683,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3769⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5060,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),Z6886,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R Z7355 u75 75),Z2156,Z2156⟩,Z2998⟩,⟨⟨Z459,Z5267,Z459,Z459⟩,⟨Z1482,Z7018,Z1482,Z1482⟩,⟨Z2311,Z7453,Z2311,Z2311⟩,Z3222⟩,⟨⟨Z719,(R (R Z6610 u54 54) u118 118),Z719,Z719⟩,⟨(R u96 Z1650 96),Z7136,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z7606,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3536⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6802 u68 68),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1937,Z7261,Z1937,Z1937⟩,⟨(R Z2731 u118 118),Z7747,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z6918 u75 75),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2184,(R Z7371 u75 75),Z2184,Z2184⟩,(R Z3051 u115 115)⟩,⟨⟨Z518,Z5501,Z518,Z518⟩,⟨(R u32 Z1521 32),Z7052,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R (R Z7481 u54 54) u118 118),Z2338,Z2338⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z777,(R Z6727 u68 68),Z777,Z777⟩,⟨Z1751,(R (R Z7165 u54 54) u118 118),Z1751,Z1751⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7632,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3639⟩,⟨⟨Z1124,(R Z6821 u68 68),Z1124,Z1124⟩,⟨Z2009,(R (R Z7285 u54 54) u118 118),Z2009,Z2009⟩,⟨Z2828,Z7774,Z2828,Z2828⟩,Z3868⟩⟩,⟨⟨⟨Z296,Z5146,Z296,Z296⟩,⟨Z1347,Z6950,Z1347,Z1347⟩,⟨Z2232,(R (R (R Z7388 u54 54) u75 75) u118 118),Z2232,Z2232⟩,Z3108⟩,⟨⟨Z622,Z5743,Z622,Z622⟩,⟨(R u96 Z1560 96),Z7069,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z7527,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩,⟨⟨Z925,(R Z6757 u68 68),Z925,Z925⟩,⟨Z1818,(R Z7185 u75 75),Z1818,Z1818⟩,⟨Z2645,Z7660,Z2645,Z2645⟩,Z3704⟩,⟨⟨Z1175,(R Z6849 u68 68),Z1175,Z1175⟩,⟨Z2028,(R Z7310 u75 75),Z2028,Z2028⟩,⟨(R Z2892 u118 118),Z7799,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4916,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1203 32),(R Z6870 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7333 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R Z7844 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z382,Z5242,Z382,Z382⟩,⟨(R u96 Z1444 96),Z7002,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z7427,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3164⟩,⟨⟨Z677,(R (R (R Z6276 u54 54) u75 75) u118 118),Z677,Z677⟩,⟨(R u96 Z1608 96),Z7109,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z7569,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3493⟩,⟨⟨Z1017,(R Z6784 u68 68),Z1017,Z1017⟩,⟨(R (R Z1897 u5 5) u33 33),Z7230,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),Z7733,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5065,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1250,Z6897,Z1250,Z1250⟩,⟨Z2167,(R Z7359 u75 75),Z2167,Z2167⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5292,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1499 89),Z7024,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2315,Z7457,Z2315,Z2315⟩,Z3236⟩,⟨⟨Z724,(R (R Z6686 u54 54) u118 118),Z724,Z724⟩,⟨(R u96 Z1658 96),Z7143,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7611,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨Z1083,(R Z6808 u68 68),Z1083,Z1083⟩,⟨Z1957,Z7266,Z1957,Z1957⟩,⟨Z2796,(R (R Z7754 u54 54) u118 118),Z2796,Z2796⟩,Z3852⟩⟩,⟨⟨⟨Z247,Z5116,Z247,Z247⟩,⟨Z1321,(R Z6923 u75 75),Z1321,Z1321⟩,⟨Z2188,(R Z7375 u75 75),Z2188,Z2188⟩,Z3077⟩,⟨⟨(R u3 Z530 3),Z5572,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1532 32),(R Z7056 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z7499,Z2342,Z2342⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6734 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1761,Z7170,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R (R Z7647 u54 54) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩,⟨⟨Z1133,(R Z6827 u68 68),Z1133,Z1133⟩,⟨Z2015,(R Z7294 u75 75),Z2015,Z2015⟩,⟨(R Z2836 u115 115),Z7778,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3872⟩⟩,⟨⟨⟨Z300,Z5167,Z300,Z300⟩,⟨Z1353,(R (R Z6966 u54 54) u118 118),Z1353,Z1353⟩,⟨(R Z2240 u75 75),(R Z7392 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5865,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z7076,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7531,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3420⟩,⟨⟨(R Z932 u81 81),(R Z6762 u68 68),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,Z7192,Z1834,Z1834⟩,⟨(R (R Z2652 u50 50) u51 51),Z7665,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3719⟩,⟨⟨Z1181,(R Z6853 u68 68),Z1181,Z1181⟩,⟨(R u48 Z2048 48),(R Z7314 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7804,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z4960,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u32 Z1218 32),(R (R (R Z6874 u54 54) u68 68) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,(R Z7337 u75 75),Z2130,Z2130⟩,⟨Z2989,Z7851,Z2989,Z2989⟩⟩,⟨⟨(R Z404 u68 68),Z5259,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1451 96),Z7007,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2301,Z7433,Z2301,Z2301⟩,(R Z3182 u54 54)⟩,⟨⟨Z697,(R (R Z6429 u54 54) u118 118),Z697,Z697⟩,⟨(R u32 Z1636 32),(R (R Z7113 u54 54) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z7590,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩,⟨⟨Z1028,(R Z6790 u68 68),Z1028,Z1028⟩,⟨Z1911,Z7236,Z1911,Z1911⟩,⟨(R u49 Z2699 49),Z7738,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3820⟩⟩,⟨⟨⟨Z160,Z5069,Z160,Z160⟩,⟨(R u89 Z1286 89),(R Z6901 u75 75),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2171,(R Z7363 u75 75),Z2171,Z2171⟩,Z3032⟩,⟨⟨Z504,Z5304,Z504,Z504⟩,⟨(R u89 Z1504 89),(R Z7037 u75 75),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2328,Z7464,Z2328,Z2328⟩,Z3258⟩,⟨⟨Z738,(R Z6716 u68 68),Z738,Z738⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7149,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2476 112),(R (R Z7618 u54 54) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨(R Z1093 u81 81),(R Z6812 u68 68),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1976 u118 118),Z7270,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2809 u51 51),(R (R Z7762 u54 54) u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5138,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1336 89),(R (R (R Z6927 u54 54) u75 75) u118 118),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2205,(R Z7379 u75 75),Z2205,Z2205⟩,Z3082⟩,⟨⟨Z588,Z5637,Z588,Z588⟩,⟨(R u96 Z1546 96),(R Z7061 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2346,Z7505,Z2346,Z2346⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6742 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u3 Z1774 3),(R Z7175 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2550 113),Z7651,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3668⟩,⟨⟨(R Z1145 u118 118),(R Z6841 u68 68),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2019,(R Z7299 u75 75),Z2019,Z2019⟩,⟨(R Z2864 u54 54),(R (R Z7787 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5183,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1388 89),Z6973,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2248 48),(R Z7396 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3140⟩,⟨⟨Z654,(R Z5958 u68 68),Z654,Z654⟩,⟨(R u32 Z1580 32),Z7081,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z7537,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3437⟩,⟨⟨(R u3 Z942 3),(R (R Z6766 u68 68) u75 75),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1846,(R (R Z7197 u54 54) u118 118),Z1846,Z1846⟩,⟨Z2669,Z7669,Z2669,Z2669⟩,Z3759⟩,⟨⟨Z1187,(R (R (R Z6858 u54 54) u68 68) u118 118),Z1187,Z1187⟩,⟨(R u112 Z2064 112),(R Z7318 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),(R (R Z7811 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R Z6863 u68 68),Z1193,Z1193⟩,⟨(R u112 Z2073 112),(R Z7325 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7817,Z2959,Z2959⟩⟩,⟨⟨(R Z349 u67 67),Z5203,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1411 u75 75),Z6992,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2269 112),Z7404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3152⟩,⟨⟨Z666,(R (R Z6150 u54 54) u118 118),Z666,Z666⟩,⟨(R u96 Z1601 96),Z7093,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z7545,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3449⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6772 u68 68) u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1858,Z7220,Z1858,Z1858⟩,⟨Z2674,(R (R Z7678 u54 54) u118 118),Z2674,Z2674⟩,Z3764⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5057,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1236 96),(R Z6880 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z7342 u75 75),Z2144,Z2144⟩,Z2995⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5264,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1466,Z7014,Z1466,Z1466⟩,⟨Z2308,Z7450,Z2308,Z2308⟩,(R Z3208 u118 118)⟩,⟨⟨Z714,Z6598,Z714,Z714⟩,⟨(R u96 Z1646 96),Z7128,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z7597,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3524⟩,⟨⟨(R Z1041 u68 68),(R Z6797 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1923,Z7256,Z1923,Z1923⟩,⟨(R u113 Z2724 113),Z7744,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5083,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1299 89),Z6914,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2180,(R Z7368 u75 75),Z2180,Z2180⟩,(R Z3047 u115 115)⟩,⟨⟨Z510,Z5381,Z510,Z510⟩,⟨(R u89 Z1511 89),(R (R Z7048 u54 54) u118 118),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2334,Z7476,Z2334,Z2334⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z771 u75 75),(R Z6724 u68 68),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7157,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z7626 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3633⟩,⟨⟨Z1101,(R Z6817 u68 68),Z1101,Z1101⟩,⟨Z2002,Z7282,Z2002,Z2002⟩,⟨Z2822,(R (R Z7771 u54 54) u118 118),Z2822,Z2822⟩,Z3863⟩⟩,⟨⟨⟨Z291,Z5143,Z291,Z291⟩,⟨(R u89 Z1341 89),Z6937,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2223,(R Z7384 u75 75),Z2223,Z2223⟩,Z3104⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5732,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1557 96),(R Z7066 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z7522,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨Z920,(R Z6751 u68 68),Z920,Z920⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7181 u75 75),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2558 113),Z7657,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3699⟩,⟨⟨Z1163,(R Z6846 u68 68),Z1163,Z1163⟩,⟨Z2024,(R Z7306 u75 75),Z2024,Z2024⟩,⟨(R Z2887 u118 118),Z7796,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4861,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1198,(R Z6867 u68 68),Z1198,Z1198⟩,⟨Z2084,(R Z7329 u75 75),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7825 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z5230,Z377,Z377⟩,⟨(R u32 Z1431 32),Z6999,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),(R (R Z7418 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3156⟩,⟨⟨Z670,(R Z6257 u75 75),Z670,Z670⟩,⟨(R u96 Z1605 96),(R (R Z7102 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),Z7551,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3465⟩,⟨⟨Z1014,(R (R Z6778 u68 68) u75 75),Z1014,Z1014⟩,⟨(R (R Z1893 u5 5) u33 33),Z7225,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2678 u115 115),Z7684,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3771⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5062,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1244 96),Z6889,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,(R Z7356 u75 75),Z2159,Z2159⟩,Z2999⟩,⟨⟨Z471,Z5272,Z471,Z471⟩,⟨Z1486,Z7019,Z1486,Z1486⟩,⟨Z2312,Z7454,Z2312,Z2312⟩,Z3228⟩,⟨⟨Z720,(R (R Z6633 u54 54) u118 118),Z720,Z720⟩,⟨(R u96 Z1652 96),Z7137,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R (R Z7607 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3543⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6804 u68 68),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1951,Z7262,Z1951,Z1951⟩,⟨Z2787,Z7748,Z2787,Z2787⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5103,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6919 u75 75),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2185,(R (R (R Z7372 u54 54) u75 75) u118 118),Z2185,Z2185⟩,Z3052⟩,⟨⟨(R u3 Z520 3),Z5537,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1522 32),(R Z7053 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R (R Z7482 u54 54) u118 118),Z2339,Z2339⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6728 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,(R (R Z7166 u54 54) u118 118),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z7643,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z1126,(R Z6822 u68 68),Z1126,Z1126⟩,⟨Z2010,(R (R Z7286 u54 54) u118 118),Z2010,Z2010⟩,⟨Z2833,Z7775,Z2833,Z2833⟩,Z3869⟩⟩,⟨⟨⟨Z297,Z5147,Z297,Z297⟩,⟨Z1348,Z6952,Z1348,Z1348⟩,⟨(R Z2237 u75 75),(R (R (R Z7389 u54 54) u75 75) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3109⟩,⟨⟨Z628,Z5744,Z628,Z628⟩,⟨(R u96 Z1561 96),Z7072,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z7528,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3412⟩,⟨⟨Z926,(R Z6758 u68 68),Z926,Z926⟩,⟨Z1821,(R Z7186 u75 75),Z1821,Z1821⟩,⟨Z2646,(R (R Z7662 u54 54) u118 118),Z2646,Z2646⟩,Z3706⟩,⟨⟨Z1177,(R Z6850 u68 68),Z1177,Z1177⟩,⟨(R u48 Z2039 48),(R Z7311 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),Z7800,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4926,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1209 32),(R Z6871 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7334 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R (R Z7845 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z383,Z5247,Z383,Z383⟩,⟨(R u96 Z1445 96),(R (R Z7004 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R (R Z7429 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3165⟩,⟨⟨Z678,(R Z6290 u75 75),Z678,Z678⟩,⟨(R u32 Z1628 32),Z7110,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z7573 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3495⟩,⟨⟨Z1019,(R Z6786 u68 68),Z1019,Z1019⟩,⟨Z1899,(R (R Z7233 u54 54) u118 118),Z1899,Z1899⟩,⟨(R u49 Z2693 49),Z7735,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5066,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u89 Z1281 89),Z6898,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2168,(R Z7360 u75 75),Z2168,Z2168⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5293,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1500,(R (R Z7027 u54 54) u118 118),Z1500,Z1500⟩,⟨Z2319,Z7459,Z2319,Z2319⟩,Z3248⟩,⟨⟨Z735,Z6710,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7145,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z7613 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨(R Z1089 u81 81),(R Z6809 u68 68),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1959,(R (R Z7267 u54 54) u118 118),Z1959,Z1959⟩,⟨Z2797,(R (R Z7759 u54 54) u118 118),Z2797,Z2797⟩,Z3854⟩⟩,⟨⟨⟨Z261,Z5122,Z261,Z261⟩,⟨Z1324,(R Z6924 u75 75),Z1324,Z1324⟩,⟨Z2189,(R Z7376 u75 75),Z2189,Z2189⟩,Z3078⟩,⟨⟨Z531,Z5591,Z531,Z531⟩,⟨(R u32 Z1533 32),(R Z7058 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,Z7502,Z2343,Z2343⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6736 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1762,Z7171,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z7648,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩,⟨⟨Z1138,(R Z6828 u68 68),Z1138,Z1138⟩,⟨Z2016,(R Z7295 u75 75),Z2016,Z2016⟩,⟨(R Z2838 u115 115),Z7780,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3874⟩⟩,⟨⟨⟨Z308,Z5172,Z308,Z308⟩,⟨Z1359,Z6968,Z1359,Z1359⟩,⟨(R Z2241 u75 75),(R Z7393 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3131 u57 57)⟩,⟨⟨Z647,Z5883,Z647,Z647⟩,⟨(R u32 Z1576 32),(R (R Z7077 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z7532,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨(R Z933 u81 81),(R Z6763 u68 68),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,Z7194,Z1843,Z1843⟩,⟨Z2666,Z7666,Z2666,Z2666⟩,Z3735⟩,⟨⟨Z1184,(R Z6854 u68 68),Z1184,Z1184⟩,⟨(R u48 Z2050 48),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z7807,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5007,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1221 32),(R (R (R Z6875 u54 54) u68 68) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R (R (R Z7338 u54 54) u75 75) u118 118),Z2133,Z2133⟩,Z2990⟩,⟨⟨(R Z405 u68 68),Z5260,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1452 96),Z7008,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,Z7444,Z2302,Z2302⟩,(R Z3184 u54 54)⟩,⟨⟨Z702,(R (R Z6430 u54 54) u118 118),Z702,Z702⟩,⟨(R u32 Z1642 32),Z7114,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z7592 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3514⟩,⟨⟨Z1037,(R Z6791 u68 68),Z1037,Z1037⟩,⟨Z1918,Z7237,Z1918,Z1918⟩,⟨(R u49 Z2700 49),Z7739,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3821⟩⟩,⟨⟨⟨Z161,Z5070,Z161,Z161⟩,⟨(R u89 Z1290 89),Z6909,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2172,(R Z7364 u75 75),Z2172,Z2172⟩,Z3035⟩,⟨⟨Z506,Z5305,Z506,Z506⟩,⟨(R u89 Z1505 89),Z7039,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2329,Z7465,Z2329,Z2329⟩,Z3259⟩,⟨⟨Z739,(R Z6717 u68 68),Z739,Z739⟩,⟨Z1712,Z7150,Z1712,Z1712⟩,⟨(R u112 Z2477 112),Z7621,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨(R Z1094 u81 81),(R (R (R Z6813 u54 54) u68 68) u118 118),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1977,Z7271,Z1977,Z1977⟩,⟨(R Z2813 u51 51),Z7764,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3859⟩⟩,⟨⟨⟨Z284,Z5139,Z284,Z284⟩,⟨(R u89 Z1337 89),(R Z6928 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2209,(R Z7380 u75 75),Z2209,Z2209⟩,Z3093⟩,⟨⟨Z590,Z5658,Z590,Z590⟩,⟨(R u96 Z1547 96),(R Z7062 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2347,Z7506,Z2347,Z2347⟩,Z3335⟩,⟨⟨Z883,(R (R (R Z6743 u54 54) u68 68) u118 118),Z883,Z883⟩,⟨(R u3 Z1783 3),(R Z7176 u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2551 113),Z7652,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3670⟩,⟨⟨(R Z1146 u118 118),(R Z6842 u68 68),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2020,(R Z7301 u75 75),Z2020,Z2020⟩,⟨Z2865,(R (R Z7788 u54 54) u118 118),Z2865,Z2865⟩,Z3879⟩⟩,⟨⟨⟨Z336,Z5184,Z336,Z336⟩,⟨Z1395,Z6975,Z1395,Z1395⟩,⟨(R u48 Z2249 48),(R Z7397 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3141⟩,⟨⟨Z656,(R (R (R Z6010 u54 54) u68 68) u118 118),Z656,Z656⟩,⟨(R u32 Z1581 32),Z7088,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z7538,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3439⟩,⟨⟨Z967,(R (R Z6767 u68 68) u75 75),Z967,Z967⟩,⟨Z1847,Z7198,Z1847,Z1847⟩,⟨Z2670,Z7670,Z2670,Z2670⟩,Z3760⟩,⟨⟨Z1188,(R Z6859 u68 68),Z1188,Z1188⟩,⟨(R u112 Z2065 112),(R Z7319 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7812,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4779,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R (R (R Z6864 u54 54) u68 68) u118 118),Z1195,Z1195⟩,⟨(R u112 Z2074 112),(R Z7326 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R (R Z7818 u54 54) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z351 u67 67),Z5211,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z6993,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R (R Z7406 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3153⟩,⟨⟨Z667,Z6202,Z667,Z667⟩,⟨(R u96 Z1602 96),Z7094,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R (R Z7547 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨Z989,(R (R (R (R Z6774 u54 54) u68 68) u75 75) u118 118),Z989,Z989⟩,⟨(R Z1869 u68 68),(R (R Z7222 u54 54) u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2675 u115 115),(R (R Z7680 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3765⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5058,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1238 96),(R Z6882 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,(R Z7353 u75 75),Z2145,Z2145⟩,Z2996⟩,⟨⟨(R u65 Z450 65),Z5265,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1474,Z7015,Z1474,Z1474⟩,⟨Z2309,Z7451,Z2309,Z2309⟩,(R Z3210 u118 118)⟩,⟨⟨Z715,Z6602,Z715,Z715⟩,⟨(R u96 Z1648 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z7600 u54 54) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3525⟩,⟨⟨Z1042,(R Z6798 u68 68),Z1042,Z1042⟩,⟨Z1924,Z7257,Z1924,Z1924⟩,⟨(R u113 Z2725 113),Z7745,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5091,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6916,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2182,(R Z7369 u75 75),Z2182,Z2182⟩,(R Z3049 u115 115)⟩,⟨⟨Z511,Z5459,Z511,Z511⟩,⟨Z1516,Z7049,Z1516,Z1516⟩,⟨Z2335,(R (R Z7479 u54 54) u118 118),Z2335,Z2335⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z773 u75 75),(R Z6725 u68 68),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1749,(R (R Z7163 u54 54) u118 118),Z1749,Z1749⟩,⟨(R u112 Z2485 112),Z7629,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨(R Z1119 u54 54),(R Z6819 u68 68),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2004,(R (R Z7283 u54 54) u118 118),Z2004,Z2004⟩,⟨Z2823,Z7772,Z2823,Z2823⟩,Z3864⟩⟩,⟨⟨⟨Z294,Z5144,Z294,Z294⟩,⟨(R u89 Z1342 89),Z6939,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2226,(R Z7386 u75 75),Z2226,Z2226⟩,Z3105⟩,⟨⟨Z618,Z5733,Z618,Z618⟩,⟨(R u96 Z1558 96),(R Z7067 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z7524,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨Z921,(R Z6755 u68 68),Z921,Z921⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7183 u54 54) u75 75) u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2574 u118 118),Z7658,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3701⟩,⟨⟨Z1164,(R Z6847 u68 68),Z1164,Z1164⟩,⟨Z2025,(R Z7307 u75 75),Z2025,Z2025⟩,⟨(R Z2890 u118 118),Z7797,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4904,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R Z6868 u68 68),Z1199,Z1199⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7330 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,(R (R Z7826 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z378,Z5236,Z378,Z378⟩,⟨(R u32 Z1432 32),Z7000,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z7424,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3157⟩,⟨⟨Z671,(R Z6259 u75 75),Z671,Z671⟩,⟨(R u96 Z1606 96),Z7106,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R (R Z7558 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨Z1015,(R Z6780 u68 68),Z1015,Z1015⟩,⟨(R (R Z1894 u5 5) u33 33),Z7226,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2679 u115 115),Z7686,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3773⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5063,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1245 96),Z6892,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2164,(R (R (R Z7357 u54 54) u75 75) u118 118),Z2164,Z2164⟩,Z3005⟩,⟨⟨Z472,Z5280,Z472,Z472⟩,⟨(R u89 Z1497 89),Z7020,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2313,Z7455,Z2313,Z2313⟩,Z3234⟩,⟨⟨Z721,(R (R Z6678 u54 54) u118 118),Z721,Z721⟩,⟨(R u96 Z1653 96),(R (R Z7140 u54 54) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z7608,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3566⟩,⟨⟨Z1070,(R Z6805 u68 68),Z1070,Z1070⟩,⟨Z1954,Z7263,Z1954,Z1954⟩,⟨Z2789,(R (R Z7749 u54 54) u118 118),Z2789,Z2789⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5104,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z6920 u75 75),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2186,(R Z7373 u75 75),Z2186,Z2186⟩,Z3054⟩,⟨⟨(R u3 Z521 3),Z5540,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1523 32),(R Z7054 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z7487,Z2340,Z2340⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6729 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,Z7167,Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z7644,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩,⟨⟨Z1127,(R (R (R Z6824 u54 54) u68 68) u118 118),Z1127,Z1127⟩,⟨Z2013,Z7289,Z2013,Z2013⟩,⟨(R Z2834 u115 115),Z7776,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3870⟩⟩,⟨⟨⟨Z298,Z5152,Z298,Z298⟩,⟨Z1350,Z6964,Z1350,Z1350⟩,⟨(R Z2238 u75 75),(R (R (R Z7390 u54 54) u75 75) u118 118),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3115⟩,⟨⟨Z634,Z5745,Z634,Z634⟩,⟨(R u32 Z1573 32),Z7074,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z7529,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3417⟩,⟨⟨(R Z930 u81 81),(R (R (R Z6759 u54 54) u68 68) u118 118),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,(R Z7187 u75 75),Z1822,Z1822⟩,⟨Z2648,Z7663,Z2648,Z2648⟩,Z3708⟩,⟨⟨Z1178,(R (R (R Z6851 u54 54) u68 68) u118 118),Z1178,Z1178⟩,⟨(R u48 Z2041 48),(R Z7312 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),Z7801,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1212 32),(R Z6872 u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R Z7335 u75 75),Z2110,Z2110⟩,⟨Z2987,(R (R Z7846 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z389,Z5253,Z389,Z389⟩,⟨(R u96 Z1446 96),Z7005,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z7430,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3180 u54 54)⟩,⟨⟨Z679,(R (R Z6330 u54 54) u118 118),Z679,Z679⟩,⟨(R u32 Z1629 32),Z7111,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z7577,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3496⟩,⟨⟨Z1022,(R Z6787 u68 68),Z1022,Z1022⟩,⟨Z1900,Z7234,Z1900,Z1900⟩,⟨(R u49 Z2694 49),(R (R Z7736 u54 54) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3797⟩⟩,⟨⟨⟨Z158,Z5067,Z158,Z158⟩,⟨(R u89 Z1283 89),Z6899,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2169,(R Z7361 u75 75),Z2169,Z2169⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z501,Z5298,Z501,Z501⟩,⟨Z1501,(R (R Z7029 u54 54) u118 118),Z1501,Z1501⟩,⟨Z2326,Z7460,Z2326,Z2326⟩,Z3251⟩,⟨⟨Z736,(R Z6714 u68 68),Z736,Z736⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7147 u54 54) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),Z7615,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨(R Z1090 u81 81),(R Z6810 u68 68),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1971 u118 118),Z7268,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2807,(R (R Z7760 u54 54) u118 118),Z2807,Z2807⟩,Z3855⟩⟩,⟨⟨⟨Z262,Z5127,Z262,Z262⟩,⟨Z1327,(R Z6925 u75 75),Z1327,Z1327⟩,⟨Z2203,(R Z7377 u75 75),Z2203,Z2203⟩,Z3080⟩,⟨⟨Z567,Z5603,Z567,Z567⟩,⟨(R u32 Z1534 32),(R Z7059 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,Z7503,Z2344,Z2344⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6738 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1763,Z7172,Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z7649,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3661⟩,⟨⟨(R Z1143 u118 118),(R Z6839 u68 68),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2017,(R Z7297 u75 75),Z2017,Z2017⟩,⟨(R Z2839 u115 115),Z7781,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3875⟩⟩,⟨⟨⟨Z309,Z5173,Z309,Z309⟩,⟨Z1360,Z6969,Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z7394 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3133⟩,⟨⟨Z650,Z5887,Z650,Z650⟩,⟨(R u32 Z1578 32),Z7078,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨(R Z934 u81 81),(R (R Z6764 u68 68) u75 75),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,Z7195,Z1844,Z1844⟩,⟨Z2667,Z7667,Z2667,Z2667⟩,Z3756⟩,⟨⟨Z1185,(R Z6855 u68 68),Z1185,Z1185⟩,⟨(R u112 Z2058 112),(R Z7316 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R (R Z7808 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5014,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1229 96),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R Z7339 u75 75),Z2134,Z2134⟩,Z2991⟩,⟨⟨(R u65 Z437 65),Z5261,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1456 96),Z7009,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2303,Z7445,Z2303,Z2303⟩,Z3191⟩,⟨⟨Z703,Z6446,Z703,Z703⟩,⟨(R u96 Z1643 96),Z7115,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z7594,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3517⟩,⟨⟨(R Z1038 u68 68),(R Z6792 u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1919,Z7248,Z1919,Z1919⟩,⟨(R u113 Z2718 113),Z7740,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5071,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1292 89),Z6910,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2176,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2176,Z2176⟩,Z3037⟩,⟨⟨Z507,Z5306,Z507,Z507⟩,⟨Z1507,Z7041,Z1507,Z1507⟩,⟨Z2330,(R (R Z7469 u54 54) u118 118),Z2330,Z2330⟩,Z3260⟩,⟨⟨Z740,(R Z6718 u68 68),Z740,Z740⟩,⟨Z1723,Z7151,Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R Z7623 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨Z1095,(R Z6814 u68 68),Z1095,Z1095⟩,⟨Z1989,Z7272,Z1989,Z1989⟩,⟨Z2816,Z7765,Z2816,Z2816⟩,Z3860⟩⟩,⟨⟨⟨Z285,Z5140,Z285,Z285⟩,⟨(R u89 Z1338 89),(R Z6929 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2212,(R Z7381 u75 75),Z2212,Z2212⟩,Z3100⟩,⟨⟨Z591,Z5712,Z591,Z591⟩,⟨(R u96 Z1548 96),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z7508,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6746 u68 68),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7178 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z7653,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨(R Z1147 u118 118),(R (R (R Z6843 u54 54) u68 68) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,(R (R (R Z7302 u54 54) u75 75) u118 118),Z2021,Z2021⟩,⟨Z2872,(R (R Z7789 u54 54) u118 118),Z2872,Z2872⟩,Z3880⟩⟩,⟨⟨⟨Z346,Z5185,Z346,Z346⟩,⟨(R u89 Z1397 89),(R (R Z6977 u54 54) u118 118),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2255 48),Z7401,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3143⟩,⟨⟨Z657,(R (R (R Z6012 u54 54) u68 68) u118 118),Z657,Z657⟩,⟨(R u32 Z1582 32),(R (R Z7090 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z7539,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3445⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6769 u68 68) u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1850,(R (R Z7210 u54 54) u118 118),Z1850,Z1850⟩,⟨Z2671,Z7671,Z2671,Z2671⟩,Z3761⟩,⟨⟨Z1190,(R Z6860 u68 68),Z1190,Z1190⟩,⟨(R u112 Z2067 112),(R Z7320 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7813,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4751⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25735 ok25735)
