import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 9371729701549977747484) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9224011622776840503304) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 882787995840184342) (lf 1827033) (lf 1827033))) (node (node (lf 11611021453) (lf 3375445) (lf 11611021453) (lf 11611021453)) (node (lf 97318524510375) (lf 7822230229749414133804) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 639588120685297676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 765703201621360678) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830433718279) (lf 6420151563962208682000) (lf 47830433718279) (lf 47830433718279)) (node (lf 93696104730989123407855638) (lf 9298276008120105762874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 1125976880844521484) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 1044943972181000242) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 9298275985030361579536) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 91268122558502) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 7231799298206673846292) (lf 67626072694811) (lf 67626072694811)) (node (lf 3318163) (lf 1071965570347974726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 32438747504683) (lf 7379454321087469649950) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 738665111182671880) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 747682208323780634) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593105863934074886) (lf 3514795) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450033) (lf 9298276000423524368428) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 8559964867118130970636) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374734) (lf 93463991697450) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13745439023113) (lf 7895909104260166680592) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 76971317141516) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 7231799294908138962958) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 135247849734194) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 6420178589958019465240) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 10805477426) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 909808493555761172) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 9076843030437243453514) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 6641611579735509680158) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 1071931485487251464) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449384) (lf 1107970178647998490) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879653521) (lf 8855364995867386429492) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 8781415867995595816972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107210014928) (lf 891806192492920874) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50029859676187) (lf 8043492064049366286352) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 738671705165406228) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962077846) (lf 909805195020877838) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067049149) (lf 1126035154961088562) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125905692598437) (lf 6198817663272125448220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 129749620506657) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 891794097865015316) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 129750157590610) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1400975) (lf 3162443) (lf 1400975) (lf 1400975)) (node (lf 8707709976289488486540) (lf 9297978755151535980574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 9076707886164538376200) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1125990074983792676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29138736029701) (lf 3375485) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337380) (lf 9298113876334496874550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 882782500563746828) (lf 14027448521) (lf 14027448521)) (node (lf 7852433461) (lf 8781713122063677227050) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944730714125) (lf 9150395787665754980368) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 738675003700289562) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 8707754993589701623822) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 1107993268392181828) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12215189671) (lf 7379454319987958022172) (lf 12215189671) (lf 12215189671)) (node (lf 1026937276964864197) (lf 6272523563778688778248) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967038159) (lf 738672805616582678) (lf 14967038159) (lf 14967038159)) (lf 3195173)))) (node (node (node (node (lf 2483101701) (lf 3260715) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 9297969746852769595420) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 666607517144612872) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 8707773012386257649686) (lf 1777873) (lf 1777873))) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 9150404810258172526636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 666609714020384780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 1071947978161668134) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84023517546408279848181766) (lf 7822104113566684741648) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 9298276019115222040654) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 8781713105571002810380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139654554370230) (lf 1107994367903711282) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86441664369572614550798358) (lf 6420169582758764707864) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 1062940778772611105) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 8707556838504631844884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 1062958371496099910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 163831125229611) (lf 9297915704756752678942) (lf 163831125229611) (lf 163831125229611)) (node (lf 119310502125705) (lf 7231889363602151653384) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 909811792090644506) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 13892722831) (lf 3228009) (lf 13892722831) (lf 13892722831)) (node (lf 3288703017) (lf 9298086850338686091310) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 693631313932140556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696787118) (lf 93466273398826) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84628054252200188107210760) (lf 9371648630159615164432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 1125976880844120076) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 693632413443768334) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 127551134302258) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319069) (lf 7526983234382605828120) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 1062957271447273505) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1071938082557018132) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 9224434997425697816650) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 6862999530218191224862) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459003467) (lf 882780299258789896) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040960235) (lf 747687701452734500) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 3482023) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 9298113875234985246772) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 909804095509250060) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 8781559999676346351658) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064574955225115) (lf 6641584550441164013584) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 32439015923739) (lf 81369363652628) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 1071934784022134798) (lf 1777753) (lf 1777753)) (node (lf 69827243728959) (lf 891820486144081988) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 125356406538405) (lf 7379409283991684235292) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 10805477458) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1044916484390404116) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 1108016358136594514) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1663147) (lf 3293515) (lf 1663147) (lf 1663147)) (node (lf 26941189349391) (lf 8855274911780210950174) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114897932) (lf 74774575988744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441399271468) (lf 891802891676336164) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10182981059645553156100) (lf 3473789) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973625493) (lf 8855355991966666555450) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 891789699818504204) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 1107978974741299242) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230805) (lf 7600896307069098344464) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074925) (lf 909811792090505242) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 909805197839646734) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 1062957271984472132) (lf 1056889) (lf 1056889))) (node (node (lf 31338833174565) (lf 6715389547731715719196) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554316997) (lf 630578720125583368) (lf 125358554316997) (lf 125358554316997)) (node (lf 14966972575) (lf 765694405528338454) (lf 14966972575) (lf 14966972575)) (lf 3326245)))) (node (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 8855274910680699322396) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 675614716399370248) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1071939182068908054) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453732493) (lf 3391835) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015105872015) (lf 7527172396562072010796) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139599) (lf 8707529812508821061644) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648386740367253582) (lf 1062940778772971558) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118209782161559) (lf 6198808649475800924176) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 639588115115261964) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1125976880844800012) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 1071967769371164722) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 105014032031895) (lf 7600761203478323494936) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341879) (lf 93466273333281) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 738671710534139924) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211529) (lf 1062960569982271562) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 40133315338247) (lf 40133315338247)) (node (lf 1053944579064430763) (lf 7527046288075924013086) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119310502109321) (lf 8781415865796572561416) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 1125984577425653786) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 7583703057) (lf 8855274923874838855732) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 7231862344203410636812) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 882798990956462122) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119307280507029) (lf 6641539514444890226704) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639145) (lf 78068681285646) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 747675608972312590) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045110511911098) (lf 129750157590578) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 29140078370853) (lf 9150296712871999160344) (lf 29140078370853) (lf 29140078370853)) (node (lf 499745) (lf 1062958370958917665) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 7305793440084505690132) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1126010965705261130) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438246537) (lf 3227975) (lf 109962438246537) (lf 109962438246537)) (node (lf 130304007577765) (lf 7822230222052832739358) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 7453376393276635529224) (lf 14698520779) (lf 14698520779)) (node (lf 16846282987) (lf 765702102109732900) (lf 16846282987) (lf 16846282987))) (node (node (lf 6493974569610265067656) (lf 3408249) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 9298276004821570879540) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1071933684510507020) (lf 5436465169) (lf 5436465169)) (node (lf 958515) (lf 1062942977796227114) (lf 958515) (lf 958515))) (node (node (lf 102815008792731) (lf 6715389541134645952528) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393259) (lf 738672804677034006) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401625) (lf 7453367389375915655182) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889967) (lf 8781560013969997512772) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 25841275035655) (lf 7895918118056491204636) (lf 25841275035655) (lf 25841275035655)) (node (lf 1459212463857270853) (lf 1071984262045827105) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 1107966880113115156) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 1126035154961088594) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 7600977379558972555294) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 9076870015751124008968) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 1044925280483426340) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217803412) (lf 8855392020763685584954) (lf 101167217803412) (lf 101167217803412)) (node (lf 16174948497) (lf 8781559983183671934988) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 1044942872669356082) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572181645) (lf 9297996761853464100880) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 891802890870751265) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 78073110872078) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 909835981883523142) (lf 2105593) (lf 2105593))) (node (node (lf 57727112241161) (lf 7600833263271384809500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468216364308684806) (lf 630578722407284744) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778321) (lf 909809593067388950) (lf 778321) (lf 778321)) (lf 3260711)))) (node (node (node (node (lf 1006706695) (lf 3277107) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 6346436652957855711262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 693629114908885000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 9224443976037650251798) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 7822347323339725979692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 675616913275142156) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735759) (lf 1062940779310055462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959230615) (lf 7379400270195359711248) (lf 117659959230615) (lf 117659959230615)) (node (lf 1107986675685179542) (lf 738667307118895116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 118761551593620) (lf 666610815679496206) (lf 118761551593620) (lf 118761551593620)) (node (lf 9445854497302006923448) (lf 127550328815666) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 8855139800492854706200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 10805198898) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051418) (lf 765693306016710676) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3244301) (lf 1126010965704982602) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 8043555122140730982430) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 909801896485994504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 1044919782925287450) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354318991) (lf 3244399) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686383) (lf 8855355988668131672116) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 765688905822715916) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107217) (lf 9076680883258471776298) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822190145161576584) (lf 7526983229984559317008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 909805195020738574) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 8560054940210190172174) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 1108016358136594482) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1315075283132653572) (lf 9297969744653746339864) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1564861) (lf 1062960569982205985) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 8707745989688981749780) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 127551134302290) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1269901) (lf 3424585) (lf 1269901) (lf 1269901)) (node (lf 130303739076749) (lf 9297969747952281223198) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 8560199052099731406856) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 1062939679261081636) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325255864357) (lf 8855364996966898057270) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 7305793435686459179020) (lf 7583965257) (lf 7583965257)) (node (lf 1007699) (lf 1125993373518938154) (lf 1007699) (lf 1007699))) (node (node (lf 12550660251) (lf 8043555114444149587984) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844155546) (lf 82472029798422) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901705) (lf 882783600075374606) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388959) (lf 1044942872669470788) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1324087980348203014) (lf 9371657643955939688476) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 117111747322053) (lf 137447141703713) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1071938082960162836) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 1108015258625015916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797112474236461060) (lf 3539279) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34637770711055) (lf 7822338313941447966760) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 7231763265011608305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 1125990074984054820) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313417877) (lf 3539327) (lf 116560313417877) (lf 116560313417877)) (node (lf 30239992635415) (lf 8855419042361449857082) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 1062926485121810444) (lf 6107603027) (lf 6107603027)) (node (lf 69826975031351) (lf 1107993268392067122) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117288054694580748428) (lf 8855391997673941401616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 1062939679260966945) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 1062927585170522126) (lf 67626341195859) (lf 67626341195859)) (node (lf 3227907) (lf 909835984165224518) (lf 3227907) (lf 3227907))) (node (node (lf 89464347826477860678565896) (lf 7379481341585722294300) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117661570236615) (lf 7453124191697502322696) (lf 117661570236615) (lf 117661570236615)) (node (lf 729121) (lf 1071939182068645910) (lf 729121) (lf 729121)) (lf 3408169))))) (node (node (node (node (node (lf 17314136068) (lf 3162411) (lf 17314136068) (lf 17314136068)) (node (lf 97318121824393) (lf 6862999529118679597084) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 6051198663690790535176) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 882787998121885718) (lf 1827025) (lf 1827025))) (node (node (lf 13758505101) (lf 3391829) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221931) (lf 9150395803058917769260) (lf 131403519221931) (lf 131403519221931)) (node (lf 8117504253868195217548) (lf 5682263784414951669772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 765703203903062054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 6862873421732043227152) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 9298113888429124780108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 8781695091172493295628) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654621749462) (lf 1062958370958917682) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 17044242358287) (lf 9372080975723843518480) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 882796790993436705) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 675621313469136916) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326211) (lf 108859436449862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577880981547) (lf 7600815249972386922526) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 110514274869385) (lf 8707601867903835865096) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 765696604551594010) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105864873598982) (lf 3539297) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288719405) (lf 8855274920576303972398) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 8707538819708075819020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374702) (lf 1044928579018047530) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 48929945329673) (lf 8043483056850111528976) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639543) (lf 1062926485121409036) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 7305586271203111387150) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243499579) (lf 137447141425202) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 6641539518842936737816) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 17247928370) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 81369363791892) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 8781713139655863271498) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421238059478307651620) (lf 7379481342685233922078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1486237360290627659) (lf 74774575726600) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1080992018976014504) (lf 1125984577425915930) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849072136) (lf 3408241) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686377) (lf 9150512901047276126260) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 765688910251900940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014896) (lf 909820588720734250) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738724379) (lf 8855148803294062952464) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 882786895388745748) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101206) (lf 78070828908558) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153060609606779068) (lf 7453376426261984362564) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 98967590600869) (lf 6346391615862070296604) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548449) (lf 130849266352161) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 909808494092828692) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 1108015258624950354) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1663119) (lf 3195211) (lf 1663119) (lf 1663119)) (node (lf 8707709974640019669132) (lf 7379535385880762466334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1044909887320637448) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 7453367401470543560740) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 9150666024534118629430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 7453376395475658784780) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 1062942978333311018) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280084) (lf 9297969740255699828752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 84671052791834) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 8781541969884674048014) (lf 16711885015) (lf 16711885015)) (node (lf 9445881518900173848766) (lf 1126007667170099268) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12215238823) (lf 7600815248872875294748) (lf 12215238823) (lf 12215238823)) (node (lf 116561924391109) (lf 630578717978099720) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 738672807764066326) (lf 17114587351) (lf 17114587351)) (lf 3227941)))) (node (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 7379535384781250838556) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874311) (lf 666607519426314248) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 9224281846451064619030) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015105904807) (lf 7527109346167288709164) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 7231790286609372577804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 91267250143270) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965446) (lf 8043465042451602014224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 9150666041026793046100) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 9224434963340837355532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 111056177938482) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 6862891440528599253016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 1125991174495322145) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 738671706104954900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 9076870049835984470086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 6641602572536254922782) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 7453250292487068925960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 84667898675226) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 9297978767246163886132) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 8559982881516640485388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1107978974740758570) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 6198817656675055681552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 675618011645919246) (lf 8120639529) (lf 8120639529)) (node (lf 103366625961301253300994070) (lf 738668407570071566) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052860663447770) (lf 1108013059601662002) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1319065) (lf 7600770210677578252312) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 107759924707361) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 81371645493268) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 1071967769774112842) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 7379508364282998194206) (lf 103915460059301) (lf 103915460059301)) (node (lf 181425459019851) (lf 8707745983091911983112) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846266603) (lf 747687703600218148) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 3506545) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959857203) (lf 9298122882434240004148) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 76971317280780) (lf 5436465229) (lf 5436465229)) (node (lf 974965) (lf 909820591002435626) (lf 974965) (lf 974965))) (node (node (lf 1270064576834273307) (lf 7527028265980833103888) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67623924949035) (lf 1044916484390002708) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 78073110609934) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 909834882371895364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125356406571173) (lf 7526983236581629083676) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 8657993810) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 1062930883168321556) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 1126030756914511954) (lf 3522841) (lf 3522841)))) (node (node (node (lf 909820593553129612) (lf 3342667) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 26941189316623) (lf 9150422816960100646942) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 1107960283043348488) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 909817290185850916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 9150503897146556252218) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 909804096046317580) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 891820483057057842) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 7822257235954015617040) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 1062934181702803482) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 1044913185855520782) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 1071964471239229508) (lf 1056881) (lf 1056881))) (node (node (lf 22542605918217) (lf 6862963500321660567580) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 765694407810039830) (lf 17114587295) (lf 17114587295)) (lf 3162407)))) (node (node (node (node (lf 2483200005) (lf 3506477) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 7822338307344378200092) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 675614718681071624) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 82471157383190) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 8855355984270085161004) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 666609718449569804) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648379043718479918) (lf 1071947978161930278) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118209782210711) (lf 6346382602065745772560) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552431766) (lf 666609712879534092) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120960776315076) (lf 666610813532012558) (lf 120960776315076) (lf 120960776315076)) (node (lf 113643749955257345633878072) (lf 111058459639858) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7010483411371519295630) (lf 7822122132363240767512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 108856349179937) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 765693303869227028) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326217) (lf 1071967769371230282) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541129293829) (lf 3375425) (lf 22541129293829) (lf 22541129293829)) (node (lf 1417261) (lf 7600833264370896437278) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 765686711228645384) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 882790194863439898) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892837519) (lf 3309933) (lf 13892837519) (lf 13892837519)) (node (lf 11879702701) (lf 9297996781644673400884) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 738667310205927436) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 8560172049193664806954) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094446217) (lf 6715326490739862650896) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 78073983025166) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 765690005334343694) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052309766652090) (lf 1108015258624950322) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 24741763391493) (lf 9297870665461944008728) (lf 24741763391493) (lf 24741763391493)) (node (lf 466977) (lf 1071965570347876385) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 7453367392674450538516) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 9224480033421971603530) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438312073) (lf 3293511) (lf 109962438312073) (lf 109962438312073)) (node (lf 130304007577741) (lf 7896017198347805163550) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 891787498513547272) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 882795691481907236) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674566190327676371080) (lf 3424633) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 8855274924974350483510) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 76973598982156) (lf 5436448841) (lf 5436448841)) (node (lf 1007735) (lf 1071950177185185834) (lf 1007735) (lf 1007735))) (node (node (lf 120407194837147) (lf 6862963493724590800912) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 882787994900373526) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 882783597793673230) (lf 5973385289) (lf 5973385289)) (node (lf 140204578889919) (lf 909834884653596740) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30239724199943) (lf 8855148809891132719132) (lf 30239724199943) (lf 30239724199943)) (node (lf 1459208065542299652) (lf 1071986461069115425) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604047) (lf 1125981278891032596) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 1062977063193772136) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 7527082322370501181480) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 1107960283043627016) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 1062939679261343780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 98966516727957) (lf 3441023) (lf 98966516727957) (lf 98966516727957)) (node (lf 103366241058964) (lf 9150539925943575281722) (lf 103366241058964) (lf 103366241058964)) (node (lf 8855378520966094717072) (lf 909804098328018956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 1062957271447273522) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121508719730837) (lf 9371783738148436525072) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685107373) (lf 909817289648668705) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1107963581578231822) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 8560199086184591867974) (lf 2105585) (lf 2105585))) (node (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762355195910) (lf 639585917232857096) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778273) (lf 82468875419670) (lf 778273) (lf 778273)) (lf 3309863)))) (node (node (node (node (lf 1543577607) (lf 3309875) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034123400) (lf 6420223629252828135454) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 8559982879317617229832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 7453223280784909303834) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3440993) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 8855392013067104190508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534031) (lf 7231799293808627335180) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735727) (lf 882798990016790570) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419859607) (lf 7526974222785304559632) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 882782497342234636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960574849172) (lf 8707529813608332689422) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153058409375531192) (lf 129749620506674) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8191210140627843072142) (lf 9371648634557661675544) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 8657715250) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820175514) (lf 765693308298412052) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260685) (lf 8707908148962381332554) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 8855211861385427648542) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 74772294025224) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 1062934181703204890) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 9150503893848021368884) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 7231889365801174908940) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 7453376411968333201450) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161560200) (lf 7600770206279531741200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 1044913185855119374) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 765690009763528718) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792886373586534460) (lf 1126030756914511922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681179164676) (lf 8855274908481676066840) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564857) (lf 1071967769371164705) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 882786898610257940) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 1108013059601662034) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1400973) (lf 3457353) (lf 1400973) (lf 1400973)) (node (lf 130304812884109) (lf 7527091324072197799966) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 8707773004689676255240) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1071946878650040356) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 9150512902146787754038) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 882782498282045452) (lf 5436416017) (lf 5436416017)) (node (lf 1007667) (lf 8707908131370195288106) (lf 1007667) (lf 1007667))) (node (node (lf 14698143899) (lf 9150359758868735950864) (lf 14698143899) (lf 14698143899)) (node (lf 1126004373065261210) (lf 1062931982679547926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 9076680867865308987406) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388927) (lf 1062957271447388228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 5460866824533992112136) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 1107966880113393684) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 1126030756914561134) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9887797121270329483268) (lf 3227987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61027123585063) (lf 7527055302971760164908) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629957) (lf 7305550241306580729868) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1062939679798427684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519273109) (lf 5756068777307456864272) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 65424633258023) (lf 9150666026733141884986) (lf 65424633258023) (lf 65424633258023)) (node (lf 6107619411) (lf 1071933684510769164) (lf 6107619411) (lf 6107619411)) (node (lf 140204444672215) (lf 1126007667169984562) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939732) (lf 9150539902853831098384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 1071946878649925665) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 1071934784425279502) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 9076707920249398837318) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 7600842270470639566876) (lf 97318121824421) (lf 97318121824421)) (node (lf 13826064583) (lf 639585919380340744) (lf 13826064583) (lf 13826064583)) (node (lf 663585) (lf 82471157121046) (lf 663585) (lf 663585)) (lf 3424553))))) (node (node (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 7822230220953321111580) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 666607514997129224) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 891795195094941718) (lf 1810649) (lf 1810649))) (node (node (lf 11611119757) (lf 3424597) (lf 11611119757) (lf 11611119757)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 6051198665889813790732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 882796790993535014) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256632915856673923078) (lf 7526956208386795044880) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107859607) (lf 9150539936938691559502) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 1044912087149379596) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654621749430) (lf 1071965570347876402) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 34636696870927) (lf 5829873772398985314328) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 891803990382395425) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961290) (lf 675621315750838292) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3350935) (lf 1126008766681727046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 4764852231) (lf 4764852231)) (node (lf 163830319906859) (lf 7895963155152276619294) (lf 163830319906859) (lf 163830319906859)) (node (lf 128107132035271) (lf 738665113464373256) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 765696606833295386) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671497359) (lf 3178857) (lf 10671497359) (lf 10671497359)) (node (lf 3288719401) (lf 8855364992568851546158) (lf 3288719401) (lf 3288719401)) (node (lf 100948774286038799349235726) (lf 8781325796003048243212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913600174) (lf 1062942977795964970) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84628054144109948558278664) (lf 8855139796094808195088) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825639465) (lf 1071933684510367756) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 675618014934253582) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140443) (lf 1062977062656868402) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270353) (lf 6862900447727854010392) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 909834881834975265) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1044916484390141972) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1062960570519355466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651596) (lf 7527055295275178770462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486237360290627659) (lf 1107960283043086344) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117020815994978472) (lf 1062934182240288794) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686353) (lf 9298086853637220974644) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 882782497342373900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107209818288) (lf 8560199070791429079082) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738740763) (lf 9150296708473952649232) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064487979) (lf 891794094777704468) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004270018969750) (lf 1044913185855258638) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060608667254972) (lf 891820483862380612) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1026919682631073957) (lf 6420178592157042720796) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515697) (lf 130850541650002) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 8781559987581718446100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 1126029657402867794) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1400987) (lf 3244363) (lf 1400987) (lf 1400987)) (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1062924286098554888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639371844329504812) (lf 882795692421578788) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93091568025196665124454420) (lf 9298276005921082507318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448465) (lf 891789697536802828) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 1071950177588068394) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86322065875085) (lf 7600878292670588829712) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 882790193923629082) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 891790799330131982) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 1044942873474957380) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 125358017413317) (lf 7231754255613330292744) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967038111) (lf 747680007018823702) (lf 14967038111) (lf 14967038111)) (lf 3260709)))) (node (node (node (node (lf 1409392645) (lf 3326251) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 7600896313666168111132) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453641) (lf 9224038644374604775432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 1044917583902031894) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971431) (lf 8855274919476792344620) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 1125991174495420454) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615985504407) (lf 9297843639466133225488) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 9298239993616737894484) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 1071933684913651724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 1044946171204288562) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550765582) (lf 7379400274593406222360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 93461844148257) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 7231862348601457147924) (lf 138003542139083) (lf 138003542139083)) (node (lf 3547567) (lf 1126008766682005574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 6862963501421172195358) (lf 12550791339) (lf 12550791339)) (node (lf 128107132035269) (lf 765686708946944008) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 1071941381091901466) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703085) (lf 7527109350565335220276) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 693631316213841932) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 1125993373518676010) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122774184073) (lf 6346391609265000529936) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 693632410155433998) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 738668409717555214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663447738) (lf 1126027458379579442) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319057) (lf 8043492068447412797464) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 909835981346619425) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1107966880112853012) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 9224444004624952574026) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92369178460297) (lf 3162439) (lf 92369178460297) (lf 92369178460297)) (node (lf 130303739125925) (lf 7527082316872943042590) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416455883) (lf 8781532959386884407304) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726091) (lf 765702099962249252) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 3539313) (lf 97316510998665) (lf 97316510998665)) (node (lf 3959873587) (lf 9150666023434607001652) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 1044912086343630860) (lf 5436465225) (lf 5436465225)) (node (lf 1007733) (lf 9076707904856236048426) (lf 1007733) (lf 1007733))) (node (node (lf 1270064576834289691) (lf 7822176171160722800656) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67623924883483) (lf 1062930883167920148) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 1107963581577969678) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186097745982) (lf 8560199085085080240196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1368103) (lf 7600770212876601507868) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 17247928402) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 1071938082557280276) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 135247850012754) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 9297996769550045495326) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 8781713103371979554824) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 8707773020082839044132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 103366442524836) (lf 8855364999165921312826) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948553) (lf 8560199054298754662412) (lf 16174948553) (lf 16174948553)) (node (lf 8523817079) (lf 909834881834975282) (lf 8523817079) (lf 8523817079))) (node (node (lf 121508719730843) (lf 8855274904083629555728) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107757) (lf 90163309215777) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 1062927584633438222) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 9076870048736472842308) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241189) (lf 7379472334386467536924) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 8707493781512778776584) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 882787994900512790) (lf 778333) (lf 778333)) (lf 3211559)))) (node (node (node (node (lf 4630683653) (lf 3522861) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 9298077833243826683932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 693629112761401352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1107967979624742934) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 9150503889449974857772) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534087) (lf 9224038646573628030988) (lf 52232104534087) (lf 52232104534087)) (node (lf 13503584177088541343790) (lf 91267250405414) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 100066162573463) (lf 6420169578360718196752) (lf 100066162573463) (lf 100066162573463)) (node (lf 1107989974287311014) (lf 675616912134291468) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573102740) (lf 7231790287708884205582) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153058410315186392) (lf 1107996566926999602) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8191075032088930599054) (lf 7895909108658213191704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 111055640870945) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051466) (lf 7231889370199221420052) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178765) (lf 111058459705418) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133315338245) (lf 3408193) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538124898341) (lf 7822194193255813709854) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 882780298319118344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 8560181047596826542106) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892968591) (lf 3342701) (lf 13892968591) (lf 13892968591)) (node (lf 11879702697) (lf 9298059832039456702516) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 747674507313201164) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 8781532978078582079530) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6789122479188201341064) (lf 6862900443329807499280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 882783596853862414) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 7231889366900686536718) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 1126029657402867762) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139809902597) (lf 9371657641756916432920) (lf 29139809902597) (lf 29139809902597)) (node (lf 401441) (lf 1107994367903711265) (lf 401441) (lf 401441)) (node (lf 16980353243) (lf 882786896328556564) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 1062977062656868434) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900812294652559497) (lf 3342663) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915460010125) (lf 8043591150937750011934) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 8781541966586139164680) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943787) (lf 891802890870865956) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 8043699250522946633782) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 1107962482066341900) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 93466273660970) (lf 974931) (lf 974931))) (node (node (lf 12550643867) (lf 7527046280379342618640) (lf 12550643867) (lf 12550643867)) (node (lf 138001528610987) (lf 891795194289332246) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 8560172033800502018062) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824415) (lf 9076707919149887209540) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324083581899038726) (lf 9150296715071022415900) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1459212463588810756) (lf 129750157590561) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6375989279) (lf 1044916485195890708) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9076870068527682142312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 3440975) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743823) (lf 8855274917277769089064) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849485) (lf 6272532573176966791180) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 1071946878650302500) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116558702772373) (lf 3473791) (lf 116558702772373) (lf 116558702772373)) (node (lf 1499191) (lf 9298113878533520130106) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9076707888363561631756) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800663) (lf 1071964470836232242) (lf 8523800663) (lf 8523800663))) (node (node (lf 121508719730829) (lf 7822320286348798918672) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107357) (lf 90165456699425) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 1125977980356149262) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 8707773038774536716358) (lf 3162371) (lf 3162371))) (node (node (lf 89462576903014139050622984) (lf 8855211860285916020764) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762757849094) (lf 7231763262812585050120) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761889) (lf 1044917583901769750) (lf 761889) (lf 761889)) (lf 3326247)))) (node (node (node (node (lf 2617319431) (lf 3326259) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 6641584558137745408030) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 738665109035188232) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070777794724) (lf 738675006787321882) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9961448981879765196806) (lf 3473761) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715651726) (lf 9150539918246993887276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556239) (lf 7453160222693544607756) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 891806189405749290) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117659959279767) (lf 7600761199080276983824) (lf 117659959279767) (lf 117659959279767)) (node (lf 1107989974220062870) (lf 891789696731193356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573102740) (lf 666610817961197582) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056315) (lf 130849266352178) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 6198817661073102192664) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 17247649842) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331803290) (lf 882786895388885012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293453) (lf 8781695125257353756746) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 9150359766565317345310) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1044909887320375304) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 1071941381092163610) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 3309935) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 9298077846437966217268) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 7453250294686092181516) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191877809) (lf 891806190211219498) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 7822131135164449013776) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 1062927584633036814) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 882783596854001678) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067180253) (lf 135247850012722) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315079681447600132) (lf 7822320290746845429784) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564849) (lf 1107996566926999585) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 9076680871163843870740) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 1126027458379579474) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1663117) (lf 3490121) (lf 1663117) (lf 1663117)) (node (lf 6936768500368374268044) (lf 7822239229252087496734) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 8781559980984648679432) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 90167738515492) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 9298086854736732602422) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 8560172032700990390284) (lf 7583965201) (lf 7583965201)) (node (lf 679987) (lf 1044928579823796266) (lf 679987) (lf 679987))) (node (node (lf 981886983952629915) (lf 9297933711458680799248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126003273486385306) (lf 82471156981782) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8120901657) (lf 7453376396575170412558) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106302) (lf 1071964470836346948) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100067236446375) (lf 6420223628153316507676) (lf 100067236446375) (lf 100067236446375)) (node (lf 125908377215173) (lf 5682227753418909384712) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 1125981278891311124) (lf 17114587355) (lf 17114587355)) (node (lf 3522847) (lf 9224480053213180903534) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797121271134789636) (lf 3277139) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 639588118403596300) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9224434976534976888868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 9298239979323086733370) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 76973599244300) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672183) (lf 909835981346619442) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117414157133615939724) (lf 9298113855443775946768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091061) (lf 90167738400801) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 1107963581578510350) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260675) (lf 1044943972181098566) (lf 3260675) (lf 3260675))) (node (node (lf 101716168335525) (lf 7895990175650529263644) (lf 101716168335525) (lf 101716168335525)) (node (lf 14362935495) (lf 8559928836122088685576) (lf 14362935495) (lf 14362935495)) (node (lf 106390194915959185433296928) (lf 1125982378402398230) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457321))))) (node (node (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 8043591149838238384156) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 7231790284410349322248) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 909809593604456470) (lf 1810641) (lf 1810641))) (node (node (lf 13758603405) (lf 3473749) (lf 13758603405) (lf 13758603405)) (node (lf 131403519221927) (lf 7600878308063751618604) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 6272559594774731063308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 91264968441894) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291973655) (lf 7600743184681767469072) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 135802102669479) (lf 9298113889528636407886) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 9076842996352382992396) (lf 64327135043605) (lf 64327135043605)) (node (lf 136356019486902) (lf 108859436351538) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 86441664234464075638292494) (lf 6346382606463792283672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228341815) (lf 909818389160312865) (lf 4228341815) (lf 4228341815)) (node (lf 104575551798932480008470554) (lf 693635709831168020) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3449251) (lf 8781713137456840015942) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 2617434119) (lf 2617434119)) (node (lf 163831125213227) (lf 8043537107742221467678) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912455614601) (lf 765686706799460360) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 882790193923768346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 7583703087) (lf 9150512897748741242926) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 675616917704327180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788145326) (lf 1071950177184923690) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107210772) (lf 9150287701274697891856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 76973598842892) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 675618017215954958) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578791643) (lf 1071984262045827122) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319071) (lf 7379409281792660979736) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 107757643005985) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1062930883168059412) (lf 8389369941) (lf 8389369941)) (node (lf 3260687) (lf 9076861044835752968266) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7822203200455068467230) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 7453367386077380771848) (lf 181424653697099) (lf 181424653697099)) (node (lf 1117024664621220008) (lf 1107970178648277018) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 8855392017465150701620) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 891789696731332620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464106941382832) (lf 8707773023381373927466) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270046982769180699) (lf 9297870661063897497616) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 34638576115755) (lf 909808493555621908) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568553853078) (lf 1062927584633176078) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 8781541999571487998020) (lf 2089087) (lf 2089087))) (node (node (lf 125355869667493) (lf 6641539521041959993372) (lf 125355869667493) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 7785300001) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 909808496374530068) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 130849669234770) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1663131) (lf 3260747) (lf 1663131) (lf 1663131)) (node (lf 26941189349415) (lf 7822257243650597011486) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 1071931485487513608) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314162220) (lf 882795694703280164) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 10182981059645284720644) (lf 3441021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593222676) (lf 8855337977568157040698) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 8560181039900245147660) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 9076870034442821681194) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386186389) (lf 9150404794865009737744) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 891797393312587802) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 909805195557945358) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 8781713136357328388164) (lf 1056893) (lf 1056893))) (node (node (lf 26940786663461) (lf 7895963154052764991516) (lf 26940786663461) (lf 26940786663461)) (node (lf 125358554284229) (lf 7453115184498247565320) (lf 125358554284229) (lf 125358554284229)) (node (lf 17114587343) (lf 765694403380854806) (lf 17114587343) (lf 17114587343)) (lf 3309861)))) (node (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 7896044218846057807900) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 675614714251886600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1917156) (lf 1062931982679949334) (lf 1917156) (lf 1917156))) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458746027) (lf 9150422824656682041388) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523139655) (lf 666609716167868428) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 882796791933206566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171548823) (lf 5829873768000938803216) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 9298276037806919712880) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307415701) (lf 1107962482066882572) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950812216) (lf 1062960569982206002) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421577519247) (lf 7526974227183351070744) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309023) (lf 93467145814058) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 738671708252438548) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178761) (lf 1044946171204354122) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 7379472335485979164702) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 8560054936911655288840) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 84670180376602) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 8043618184630142189620) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 738667308058443788) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 7453367404769078444074) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 101715094462613) (lf 6420178585559972954128) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 738668406630522894) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 747675606824828942) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663316666) (lf 1071986461069115442) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1351717) (lf 8855148807692109463576) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 1044943972181000225) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 1125981278890770452) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 1107996566927343690) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109961364504713) (lf 3211591) (lf 109961364504713) (lf 109961364504713)) (node (lf 97318390243469) (lf 7600869293167915466782) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 882780301540491272) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 7231889378995314442276) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 1378133375436881971) (lf 9298239976024551850036) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 1062926485121548300) (lf 7583965263) (lf 7583965263)) (node (lf 958547) (lf 1044928579018309674) (lf 958547) (lf 958547))) (node (node (lf 10671595675) (lf 6641602564839673528336) (lf 10671595675) (lf 10671595675)) (node (lf 94905178124558541550665754) (lf 81371645354004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 1125977980355887118) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711701987074490430) (lf 8707773037675025088580) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 30239724216359) (lf 7822131141761518780444) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412128261) (lf 137447141425185) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054863) (lf 81371645755412) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 137447141703762) (lf 3244315) (lf 3244315)))) (node (node (node (lf 24740152582149) (lf 3457357) (lf 24740152582149) (lf 24740152582149)) (node (lf 34637770743847) (lf 8043681222930297585694) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 1062924286635638792) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 9224281854147646013476) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 103366442524820) (lf 9150512904345811009594) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027399313) (lf 8707773006888699510796) (lf 14027399313) (lf 14027399313)) (node (lf 8121147479) (lf 107757643006002) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 9150422809263519252496) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 882795691481792545) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 1071934784022396942) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 1107993268392460356) (lf 2105597) (lf 2105597))) (node (node (lf 31338833174537) (lf 7527046286976412385308) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435608825863) (lf 8781280757807751200776) (lf 43435608825863) (lf 43435608825863)) (node (lf 778329) (lf 891795194289471510) (lf 778329) (lf 778329)) (lf 3227943)))) (node (node (node (node (lf 4630814725) (lf 3522863) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9298113862040845713436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 7305604282303086018568) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1125982378402660374) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 9298077842039919706156) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 5682272791614206427148) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740299874350) (lf 1125991174495682598) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117658348617879) (lf 6862891436130552741904) (lf 117658348617879) (lf 117658348617879)) (node (lf 1107989974287310998) (lf 693631310643806220) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120960776315028) (lf 7305577264003856629774) (lf 120960776315028) (lf 120960776315028)) (node (lf 1153058410315055288) (lf 1126010965704917042) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8191210140627843104918) (lf 8043483061248158040088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 5503336481) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253801626) (lf 7453250299084138692628) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 1107996566927065162) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 7895981169550786134046) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 891787497708077064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 909811794909413402) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198828687) (lf 3211631) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 7822338320538517733428) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 747674509460684812) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107241) (lf 882798993238163498) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161576596) (lf 7379409277394614468624) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 891790796242821134) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 765690007481827342) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 130849669234738) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078338053) (lf 7822176175558769311768) (lf 29140078338053) (lf 29140078338053)) (node (lf 96718788214909369626001440) (lf 111056177938465) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 8560172037099036901396) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 1071984262045827154) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171597) (lf 3408201) (lf 1171597) (lf 1171597)) (node (lf 130304812884133) (lf 9150395795362336374814) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 909801897023062024) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 90165456814116) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 9150503894947532996662) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 1125976880844259340) (lf 5436448785) (lf 5436448785)) (node (lf 974899) (lf 1107978974741020714) (lf 974899) (lf 974899))) (node (node (lf 14698127515) (lf 7822194185559232315408) (lf 14698127515) (lf 14698127515)) (node (lf 138001528610971) (lf 909809593067249686) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 8707745986390446866446) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 9224281871739832057924) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1324087979945549830) (lf 9297870667660967264284) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1459212463857246212) (lf 1126029657402867745) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523603999) (lf 1062930883705405460) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 1071986461471785068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887652997286160605188) (lf 3457359) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 61026049810447) (lf 7822320299542938452008) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323589) (lf 639588116256112652) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 90167738777636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313385109) (lf 3506559) (lf 116560313385109) (lf 116560313385109)) (node (lf 31339772796967) (lf 8855401027962940342330) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 1044912086343893004) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 107759924707378) (lf 7986667575) (lf 7986667575))) (node (node (lf 6936696433977169445004) (lf 7822338300747308433424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091067) (lf 1044925280483049505) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 1044913186661007374) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139))) (node (node (lf 89464347826477860678582280) (lf 9297933718055750565916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 7305550239107557474312) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 1062931982679687190) (lf 729169) (lf 729169)) (lf 3375401)))) (node (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 6862945487022662680606) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7231862342004387381256) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 9224110711864247484442) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067841052678) (lf 3490145) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8781505959233624260750) (lf 9298113870836938735660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 675616915422625804) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773255855) (lf 909820588183666730) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 7822122127965194256400) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 909804095509110796) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 675618012786769934) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 7785300018) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 6346391613663047041048) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 127550328553505) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 891794094777843732) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 1044946172009840714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723173) (lf 9297933719155262193694) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 1062924286098292744) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 84670180638746) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686381) (lf 7822347327737772490804) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 765688907970199564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856689) (lf 8781541985277836836906) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 7895918111459421437968) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1071934784021995534) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 891790796242960398) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067180221) (lf 137447141703730) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 7822338305145354944536) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 1126010965704917025) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 891794095583313940) (lf 16980353229) (lf 16980353229)) (node (lf 3227927) (lf 1071986461069115474) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1269903) (lf 3539273) (lf 1269903) (lf 1269903)) (node (lf 8707655931444491223180) (lf 9150404802561591132190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59929625469003) (lf 909801899304763400) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930605) (lf 1107975676205875236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 9150539923744552026166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027448525) (lf 8707745985290935238668) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 9076843012845057409066) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 7822230214356251344912) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 1125982378402258966) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564384981) (lf 891790797048430606) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 107759924822084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11678318759) (lf 6641584557038233780252) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 8707556839604143472662) (lf 14967070879) (lf 14967070879)) (lf 3178789))) (node (node (node (lf 10537279629) (lf 3342675) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 7600869300864496861228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 8707502790911056789516) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 765703199473877030) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 9372026955618059157562) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1107962482066604044) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 108857154650162) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615890572) (lf 9150666003643397701648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 91262820859937) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 1125977980356427790) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 1062958370959016006) (lf 3293443) (lf 3293443))) (node (node (lf 92919941079177) (lf 8855220867485170778140) (lf 92919941079177) (lf 92919941079177)) (node (lf 14362984647) (lf 639585921662042120) (lf 14362984647) (lf 14362984647)) (node (lf 1827037) (lf 7453367393773962166294) (lf 1827037) (lf 1827037)) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p30504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c563b88714832b069c0ca4199834e06623b0c76d0ec11d7e3b6875e8ebb1db43ae47438ede1d0a843c1ab21c941fe1bf907e8ff723543fd483d876e17f4843883c90670edc1a7882f1065449641983b6a2470edc41f883c9e8312ec1ff44c7800206e2260c4c1098e3d0436e8fd0898f1b6436d8f2089831b5436b86d31e450a7e263860309810a6e14d83bd053d1fd601587f4a00300948004fff9ffe112a3bec77d0005448600b83d4a23f41340ec47a9912a1ea252fca5f012e259a88ec1f103ad446e00b83d6a2330fd488bcfe91009445645c8850a22700ac81d8fe09173233c45c51118b06112a887c1d90eff000c3bf87f2a21b003c0dc510180564402885c5230052441a884c18f0239441e1fa884f8006213c46f8776a20b218c34b88b791be22da881c48d0895440681581d8a1ff147c1fa50fd951627ac0388952a07f118411d903ea1f7101c1e9503fa07e089a87cc1830042404605187a5800640443d250f78ed60abc31286b4a1eb0af406a50f38d26111c878c869117910e62ee8762826704cc07b4437886e182421c50ef89ce16cc30546b38ed61aca876c1ab021e066a875c4ef01a943a62dd874282ff06a40bf50e7857a0982461c61311854396088833321b1438e30b83e4a1c317fc3018486a1bf15842f084e10c15437632486a88f630f2c2698468831b17f43d8818c87870f0c1e084eb0116036286dc7670b4e1ba439d50d98aca04da3fac7f503ad435e1f183e70c2e121a463c8c707a9435646587b391421eca85fc4d90c42156485f47dd88460f923ebc8eb11421f5a3c6c78d0fb90cae311832b21a720e435a50d188460142867c34d044d4336211804e8f0f1e1c36e88850a15432e30d83e6a0f71b9419482e68ffb23243fe47c791aa1f1a41bc837076d222683d83b6901f203c47287ac905b068c09580c50f8e23543d7478b8f162222181c8db06061e34416482991e220a2864c65b09151f2645087c8a18f044482b50b38dca42ca862c5fd01821e2444e47b18fb2225a3c4c7890f611f6647887d8a15742ac44250c38c2e0fa2860c12d0231230e21983e486db0ab432f836d048e1ad4461880ea15b0f4c463d0ad03711f563ea88e50f891a163c488c68d031a143068680a17f1c4c20d90bd91ae216e464885aa177216446a88c490031e3440050b99082213285bc0db0a3942d615884dd0d6942ce1b5873aa1632344471c8e511c542be40681d6a15b1f9c424c895109142ae46a88e68f971e343e550298006010c3ba878f91ba1e3a3fac7f520520fca854c76d0bce182a853c5b702ae05f21cec39d02b2066283dc8d3106d0d961b2907aa14b17f43a588ef112d426e0d485b7213541de3b89076a14706a41ba8399078d42161d09084a14318540e4509f877e0eec1ac509d8566098284dc5db0c1542662b38516a11313842ed90912112182c22690978ace0fa2364c77309da1b2284ac3d90b72120a849c7730d9142462d885b307d120d641a83b6a11f16e4289508d8d5a1a4a844c4e12112182a845c44d090d422620f84bea10f1e34451508583b60c4a469c78711a5420e472880e85bf0e1c16f50818ca6183a83fc1a90b82023c0be488391ca220a44fc78b113e17f283dc5a50cc241ea83ec601097d41ee1238469102621c6450887091df23c447747bd91be1ef2737ce790afe39ba16fc363063e0b1c1db907b05bd20864728820a0f7208447288348f9f233c3e750798c260f9a83bc63d0e3541d6325867ea0e7159c838c3d90a25208e46a8822a0df192c30b860ea0db192c835c6110c1d04d60d581348327069c0c950698ace419e27383d90879419624c83f0a0c71d5c351506187320d6282fc2e903fa072282dc0f320b603e282ec76f0b7e1d12404c7d11176202282dc56b20ad41662239005044d04e60d5856f0271415e0d58138a0ab12647a247a38f46237c43150538146412c42850518cb2183a827c7ed10c5413605187ef2097233c3d250498ea21c22417c8f1105d411e328860e8e9f1d943a750458ed61acc41cc3b7118e232441c48c391ca230a445c8f11115410e460887391e221ca820c803115f2374457503fa00a112281ed00f10091f0645d87c0a07740941f84853912a214a81cd01308951de63bc8002a06f09c4114480d8fbe1faa3c2c785101940d6405878180061dfe3c0877ea067112c818d005045140be7ff83f0a05b1e143fa502b8fea0fd4814c78510a9409e46f87a2a04b214c44a87f2a047060408e4865919e2192403c01703791dee40381b90ef61f8a3f4c7850fd140860de901f8fbe200a7f9c0031fe606f23dac8dd0f6921f645d887ca03b00ac0eb501b84e6089280cc02304fa076280bc40707e103a60b0800d01d11f7e46e87de8f2b23743ca48199176206280ac4492027000c4329011919e1de2807c7ed03a9403600b81b8a01721a4225500988b6005c22490079ff60f4a802c80b10d32254434500388b61122800c44b07ea3ffe7f488629ffb11241eb8ffb90c2210646e88409ff300541eb4ff783763fd60018ff38fbe23743ba4ff1802609042308fef82c201f27f6c45b07ad3fae0ec8ba304513fa646f884e9fcf233c4034fe584e63f8c5e6c1d9174720143f6c8df0fd92e765ce86dd0d9e2e8a5cecbcd0da22e727f1c27304513f8601581d89fbf136415786250d65) (ReplayFast.packedGroup 6 0xf1a179c35d07720d7a178c2f3077e0bc2923c6f90d2d491601283f0a4871f7c0dc52418c56453c332523f83fe0782852c5d7072e4292545c5d7072e20f24f7ca8b13de04fc518523d84764162918c0c7009d2b1e9188ac6a4770d3411452398012436a91bc84907a948d605d90d0a467160c1a69032a463197c540522f8a2e0f8a916c23b22e148ae00b83d2a45314041ea522791461992912d17b014520b601c882ca4471264012902fa05e111a552c2771549488644f839511ee1d2a90fc1ff00a548760c4878d0bf940c68188446a43707b40ea521983fe071a90bc3d3242b210440150ad802e42b2909d02d11594846324860ea2e345c4223520f8c9e183a906c1830145482e0f691b2a41309f401181d4a40f238c41d500ba016202a902c77f03ad480e0028780a4031a1447a51ff83fe077a8fec01f23b547ee30c860ea3f3192435051f78d3e1d8a8fac3350e3147ce15b805901a947c606a80d30582014a8f7c17902fa0dec07b51ed8c0a18042cb51eb8b7a0dd40be40b7816e47828f4c0630331479e1bf8260a3cb0ae436251e385360a7415a81e0a3c30e9c0cc51df80960cf409d51dd8ace157c1fc51db909e0fc28ecc4010c85475e21e86030a85475624b8446a3a7159409d436786ce1cdc8e8c8e31069473e45c88651fce127413b91a10449473681a8226a29f08cc8a751cb86e20d628e4c48d0d51471e010919aa38b0de415983c6a387323c2838cfca3231ccc39685b52321410e25490430d65418e328829320c547062b98448a37f40d411251bd89d2424a8ddc00310823fb28dcc56b026d46de2b2853ea36b34f42048bf2919f009446751b3804e075a60dc409183546c627183faa35f08040ef5131882644c28d6c865089146ae21190e4a35313ac85a51a7802a141c7f651a5847601ea8d1c615042610ac3215171a2e221aa8d0c4470cc21a4a8cfc785117d467621090e4a3371de48c1886511a94666256916ea32f3fd40dc51958e621cb41d28438a3271ccc39583770e8946461be8744a31f0cd438b518d895a10941fd48cf8932233a18ec7e31fce089a18cc31d07760c62467c8cf07e1462e0a280a2a313184c21083e4a30f45541eb48d5880223528c2ce8f04e2354a8c1d15507a5460600d80070ef945fe27186c4a2fb1ab43154205840a077a8bdc7a9101541e62199078a2f30f4c03d91778f3e212a8bac3ff07fa12342009173a00e111a0ecc2fd004e07628b8c785044945be20e83faa2db10841fd510383d6440a8b5c277044945a600490f4a2cf09c401181d8979b2f34112516580560fca8b1c42107f94586309907907ca157c2dc860aa2bf0cfc8aec5630e2d456e309860ea2b304b402951579ff6111a8aac8410005454e0068780a2a309c4112505d86fa41728a7c1e5038d305e2098c16a29b07fc0e1514b901608928a4c7c10ef9451e096804ca28b00643c0514386620c5a1abc35306ad450630d81ca86af0d5c1e3513f85d6072a89ec5c3070605fa89dc7550d4144e6143913783f6077a89ac61b226711f41f4513188b6002c1e9512f817a01ea896c239224d44ae01483f2a253138c89448d591aa0fea894c2c321253fe622d85031ff1449e0f99103801206e287bc51f091a0ffa87ac01b0f0143b63ce880aa1d70a540ef50db83c6078413281e521b543a61328224a1cb12341fd50db8ef6089285fc2650d561a92859c019017a00143bc879900f5421642288a30cd141ee11288f183ca09940ef48e5825a03d246fc61b07d1237611d84610cd123562468446919f111c464c40108ae0f9245dc7771fd20fca452c025114922c62308446914f1aa42b99102914b12641fa432b8d0a2262157c2af06550d96156836491430cc484248958ed242fa1b6c76706d9224e1b5907a8f6316943d8483f8ed242ca389c7690e251c463b4871082c706840b1474b8eca1d2a3a6c7650e991c3e3b4870e8e6b1d9c39a40c5834a0312060c1a501811abe3b586ae8d6b1dac35a412b834604aa092c1a30249049e0d181268253068c09447378ece1cda39dc7670e751ce63b387388d631dac3584817907e205a40ac83f1029217645088929063228442e47db91421f6a3c1c8310f052076418881c8f7720c43dd479f90621e7a3c9c8310f251f4e44a87d28f7322543dc479d912a1e7243bc8c910ed21be464886e90232324408488d91aa2232442c8d51109216646a885890572354415489191ca2242436c8e510d9223e478888e8fa322ec3e847b791761eda451c8cf11611e664678798913b237c453479191be1e4244dc8dd114917f645185fc913322742fe4897913617f241dc8990bf91dd644b85fc876f20ec1db40038eea000a3c1c78300051dde3bb8002830f067c0c34189833e06220c5c19f0315030e0d280c2a1b3136487b476d8bca43b221cc76d08711dbe3b790e8a16b06b487a50a7835a43aa84ac1ab21b13f7e1b590da873b1dac85a41a98352429a0d3c1a707391dce273909481b306b406c40d3835a034a068c1ad01a1035e0d680d682f706a40bd40d5835a03520bcc1a902f105de0d4817682fb06a40be419b834e066a0cbc1a7032d1b1e3b986c68d8b1dcc36246c38ee61b0a360c7730d811dc63b58fde827706ac09d4137835604da3a2c76f0e891c6e3b8871a8ec71db43b147198ee21c6238bc7710e2d)) (q (ReplayFast.packedGroup 6 0x4d76007935ca6270cc49894547804a151a897c005225d4dee1409136940f193c50353258c2e4dea10cc5af2649085e10c83c5042d4cae32a932aa65b1944996432d8aba0cb2924c6492491499e1999266a70f08ec1125385805607528fbc3a923ed4dbe30c936e82270e8c089408f86fe023a98ec56926994c3e30c931c87570eac98752f383564bca83bc56d20ed493e1a0924ea4d7158c935525989e24962925c61724954b561cf92d4a3bf15bc8ef53838c360f929c0c00b08260f5296fc1e103c607f40fd92dea6ff0cf409b537d89ca03529bdc4710fb9190635b8640a45f101c91551018c0e1824270922ea1ab128413e91008d630ef41e283128b3b137406090d50d61166e2ce85ff0b354de645c87eea6ef0c440f153758ab21884388537385660a629b8c1a3064e20d29b7c259038d4db615386b2a6d71a343595369856a0e840ed8298848b01cc122536791061f129b2c53d07f9434e0089186a0d70ac426e90d286571374195839c940f093411849df81d21ed4001413f827e281a4a4c94900e2277a4c1c6490d6e1a8a4b9c64920d51ac615886b08cd719ac307497192e21c8438f897292e325c439189828b17168c390858aa6c7084c0e35361893a09dc8b8535f8df61c5a8c7c6fd231d399e32c8730912f195c307430190520c02446c897111a14b26c8d35f1b22140c733535f8a0214146c6535d846e06e2973d34725cd4d6e0d081a5033e243c02389c8a6b317642a053578342069403b5355867203bc9a9c56b02754d4613b8692a69f16dc0be4113822617940cb408f811e4afa9a6c33b0e354d2e0158782a6930c4495647a3893a09f43d1534787fa13841ff5021a042089a9a2c001030604129a1d0b509ca13c4353534187020acc12e533f8c961cca912d22504511db63b68565021e0eec09b533d913a1f8293fc2590c324c7423f867f24fe1a0a99dc42307f94ce600c849d20714cde435844aa66b13fc07c525da4ba0392965c5b32196139c9655333883e0f9a998c2010c854cbe120910c936f253401c89b6a65b1d44350532b851a1a925d0c6cf17414ca642983f0a64f20340dc50ad83d642b2992c36f0e6d4c8e3c78002a643081c9748054a5af139496b531f866e0cbc0f0531d84b2072a98dc5b10bb2165a98cc5b702fd4c5e21583fa84c7013402984ef2169097e12f83c104c54c560128499220d45e622e9178a6270f141df832f0392070c30c8260a623014c026856109de0d7a2a3c4a1202d15162a386010a890cb6196870ea61f17ac0cd530d8ace157c1fe530b8bfe181c261425184ae09441ae5309849e09541ae5307874a178c3808762a60b0df43b753038c9a47ea84dc3f721360f942dc90caa6030ffc35286a70ca2497a8d8d2b323621b1a97fc6c92362424a97ec3fb07fe158421e52fb91c61fe293ec2b924fa4acc1fd52f988c2112238ac5630e294bde18581e2a5eb1eec42546c189c61b02979c1ff0c2a46bc0e4921925e307841d0832f17394bbe30d81c8a5db21441f852eba43e4ba619981e0a43f0134853921ea5cf10f41fe52dda5ba4b96972849d09423bf2972cf1109323c12971c3ab0bd60662970d14d065e48fa96fc28b06b94b766a48d3f092e350296dc24d0c3219fa96cc61520a14b5e15b80af01a94b562ee87290ebd4b4e2b6856921954a7e1d4929ea5a31a84967c6a9259b0ae484952cb8bb20d7c2b0855f2195426e84d85e12196157c1af52c987f60ffc851c5d921454b1e3568664a58b11741e952c38bca4782903d2070e6d4b0622e915707ad4afe2e0817ea57b16f40bf52bb83960cdc0e352b9841e072295bc41307a54ad605e8040a56713b436352b183fe4a9a957c56d0e354ab614a81e2a5573c042048ef0a55316e41af525385d6494a953c1c706f20722952c53d02314a8e10081e08913137c26144858912181c24252a18e0a1c242b1871a906f179c3b047938f26212a3d0c78f0f4120ae4158836a53f179c8fb529d867a045294dc20703b9010e0908042a4f749ec3165299880e0f5294bc281252b0b0c0ef52938412077a948c4f1058a016c06a528fa0961efa851c56121454a3624e844aa5170cd438d52898b66120a237c46f083e0d7a943c3a3022617940cd5285874617a414f84c30336138408983fc8f47112c3d180a2a5070aec1b9835ca503141c1ea41ad87ee12fa0d5c1ad035607fc026527f86fa19c43b788de8e8719f433f837d0b7e1d0a93ec4e30d3a0ae4363527b90a622aa93cc4e90d8d49de14681e2a4eb13b436052738bca0652938c7510e0544a635186a92252077a937c07b00821e443cb526d88b6111a463c017118d481617c9204a4d71bfc8c7465f8cbe498a934c5630e3141de19f9076a4cf043409b526586521b943875263855a1ac292fc5e324bd498605c85e502260e8c02f8196a4bf0e94380875ea4bb00bc03c525b8ae20d0409d5259858a036292bc01d03e218b490981d6a4ab15842b78118a4a705bc07952518a7a0ffa3eac7d5024d43b611d91a521da0892927c5710e35493630a81c4a49711fc1f252498d6e1a928e2c0f901ea0ce482b51618d6e19fa87bc021204e1ef405190f7021543be18381e0973b2e748e250df973a45821abcb9d06ad428e5ce90eea1372e7486f5089973a4222305cb9d21350f1e5ce90a286bf2e74305435d973a) (ReplayFast.packedGroup 6 0x1241fd55098fa20532a83c3491fc510a6298842907f954161d08298aa0708e4a164837874a20daa80c53107f953fe12090b2a9fb07c40ea50038afe400aa7dc6cf1e6153e63658fc2a9ef1b3ca5754f59e1e184478654f388c2146aa76d4ed1cad53c616282c300a153be00a8507230d53b63678e5ca66f1264a1b9336a9d71b3c78954e98d9e3e7aa73c70925161c0aa72d4e51e25465e0f69196a9cb1b3c78553db833e227a7ffcfff27b5400624c9000a6f31ab49bc52218da252d2205c6ad10aa22fc1f8908d0d22102c91054e38d9e3da2731ce630c36185c73646c9a65a4b3c35e86c89cc73d3c30c8e62894f1dd443984a6a9c31f1c09554df893243e2a6ec6dd1e95536e7cf86131ea553663688e12a7a7101c9e954d78da23e52a6ac6dd28b9534e76786111da1534636e9470a99f0094a66c7830932532e4358446a99321ac8ea52f581d24bd41eb54c78f3a1f9a71bc6d11c6d531600884072305530e36e8cfca9831b747ca54bf8da21b7471f54bd847601f2a5dc8451fce4e1aa5cc23b044d52de73b86191f8152d673b861b1ebd52ce73b86151f7145de8bb807ca9630d2471f543d802650f2a57cf310c223ca2a56c00f046e3fcaa54d4a91fe552ae7e086171ebd52a640594a78596089a87fc48d21fd529667b861319b5528e7af86131f7152862008052a93f3ee43088fc0a92b1b74a4a549d8ea21ccaa4dc6dd29331b3c77b549783da4d72a4ac6cf27f2186c77b4fef84763fba6c6c00f001a3632993c1ed264e486aa49c265270d524616e8f30a91f0c4486d548d88c6461aa45c1b103e9277e16e89dea9131b3c66954878d9e3412a42d3bb28930d24a24548385824df2a40c295225151fe02690a700a5366e2818d9aa8fb140c2808dd690bb2174475547b8a061404649507ba0f64d72a3cc751051a44a2a3bc1f710022332a3ac46321f54a6628092989b3714046cd5473851a4ddaa38c6d11da951be3658f20a0a7009482983f09827007c0148c12a8db09f487c546b8da23d7a9ffd3ff1ebd083e107914d05d60d72a34c6d11c55519e7e094658da23c6aa31cfcf28c33c7ca2fc6cd1e453f3e36886db1f9d51763688dcea8b73a54a2cc6d11d0d515e00982d303754f8600493e0a82f007ca0b5455803e460aa29ce570db639e2a28c1e501760142a27c6db1ec53ef678c86db1f79513611c87e71016512e83d900ca893202c113544790164542a22c23922a1510e1329376a8831c2c316543f804a1e02a1ec2dd1fe5482e17c920aa877078c19881dea8730b04a0e5437804a1e0aa1ac1ff21d5083e10782e9038550ce36e94318d9e3ca2a17c6cf1bf550b61a48226a8571b3c36e8e2ea8531834968542783da4072a12c6dd1879508e3678c42a8431b3c36e8c42a83f14841f9541d83be078c198821ca8371b4461d54198da23c62a0bc029181d50563688e94a82730eca08c6d118d1503e36e940d8daa3be2a05c6d51cbd4fb600f93eca8131b7469f48a391461992a03c31103c1501636c86dd1a9d500e7c186d11dfd500636e8f06a7ff1b4477753fd9cae4fee3688e76a7f31b3c36e8e5ca7ef4fc49facd4327e71b446b853f18d9e1b746a553ef8d9e3de29f6c40907e14fae2838fc0a7d31b3c60553e78afe40e29f2c6cf18bd4dfe9bf8050a717148c9c553cda79a0132913d2271089304600f802918214de6349937924354f8e3668fc6a7c3006c9efcff522594f7615b835ca7b3009c9ec52cf8c1a1d44967932ca7b7148c01483f4a7b309cc8df4f498d9e3d22456c8ad22f94f5e9c0801b22a946b68d68844a7ab15fc27e878310fd4f4e291912aa7a335643678d52a79f14841fa53cd826a04dc2b78050a79717fc3028540a73b4c5c10481df03c249ac9ce4bfd83da07ac5fe53c988b6466a9e3c01d23754f162b2856101ea01fc02753c384723fca9e0c3390aca415a9dfc28703b94ef62af851ca77700a43c053b386e20bb2545c19f1515228e45187e28d73183425686b90d421c94340538b805222ea1bbc60d0e021ccc395837720c149be1d4870488eb0e641ae446d88da11d28a1c1e32286077a557c20903c12956937938a9407109c027414187324eca09fc141027e271c0a18a54827f051409f414194062abc0a08a48a7730d6483093b2a76f181c98592fc825f04b4097811103c24ed60f182b504394a76182929d03c14ece1cd81e2a75b4eb41ae53b18c0e182428e53af8ea21caa9d6c3072757081c0f053a98c1a1a84336872aa74f212c1ea53a5866604da9d0c4ad0d724c029cec3f7273a4e829d1c2b701ad344e6898d1d05a6352a9d0c3f70c8e138c34e86c4a73f0d24114539d8572191a8f6d1ed026d4e6e12d825306b9344e16a82dd1a254e662bf84488c6f0a340ef453586221d4482481e10e0a14d431b833f867e1c6a9cbc27324354e561398d368887116c2215393823e03da9c8c40722c94e3e3859270a02b10ac1fe451b8afe405228cc51b0c0a14629c6c2d51a7511d623a835ea71734642838d70a713415c09c936b8aca0fe2937c5010a06347292ec00d24b92a2e3b28a8aa43f07fc90f5205800a49ba195c76b065541ae0d2906aa14b009c90244d5833e4292157c769055d0d9626a8364848b0aac12252eb83fe4baa84dc61b213511be20e846ea203137c880459d85621672153c2a726d5))) (q (q (ReplayFast.packedGroup 6 0x58d615d91e6ac670af40e356318b7a145ab17c2bd0582070a0a8c1512c5b0dd483051b3857a01328a4d14902091fc601381050f821fc48d94b9186fe02140bb4b8d971a1b445c8562b825a03cab14c37b02fd39be1998e6eac4f0e4c0c54475865e11d2ae8c0232ba1075613981d4a26f0a1489b562585264bda820d0410449431e09682629f6303cc07b85bd02f93d5e3678fb09cdf1594863428f901a4e12141c28f0505387e70f857f0b023d5a70fcf630b063d2a70ec655252e1a8a70dce6f1c3e38742be8e1a9cdf39bc2c185811cd54a1694285e923c2078a8f2c4e30d3a47922a2c5450a8615841fd56238a3e4002b10c5c302f9587e2e0817c858b0b1406a513b87420ae41ae4121896e44ea073c121000e039ab0ec53302760452b0dc6110d6e1dbe33f867b07021dbab0cd271208e412419a86130e354ebe32893aea3fb103c8fe56178b62157c2ec835eac2b117422452a987ce0f942af92a8ac2709c413b8e92a67b140499e4fd58daa3f52b08c27104fa3a9aa3ac237288d083e0c080a2835706ac10753c5802251d28bcc55f27890cae0d2832aa0d71dac8354765802245e226ac76509a9010e0038042a5d70f1497552cba596237a6c6c0111b190a9e26782a68c831844320560f818e01429b5c56f26d50a0e141835caa6354c439653a1ab2643ac9d0960d85864bfaa3cc65928f1497e92f9128ac170dcc1ac553d880254f2b04c41303e64ad2b03c785285942be0f690aeac0b12cc1ff464588561912978c61525e1580e7fa9102ac03415c302817cabff084c0e455e3a62e10ac10495e2896b12d41ff55fd896a0fea765c2d51d955766aec91d8abf70df41775115a11a44541f855f9892e4f9a9eac6cf1bd547660158fe90fda0fc48ec9384a71700a4291851b27aa0f2c9c555f78d9e3b72072c1a103460392afac1c9039607f498450bb861a0a440f14105833e068c08246af89b2106485d86ae8d8b191416186c4abe745549c055e98db21b74af455f180221e0aaf7c2f503ca07729d3d34b274d3ffe2bf84971ffd57b63f99208a01f403c3bb55eb8db257a63678f3eabcf579c325864d1e2d579e79a86571e1d57962bf844aabc7077caf0d2d700a1203e4078246abbf0b0406b53a189763d0495682952a160fec2b093a1087957760e381e52411576e35b8642a3b307948ec55d98d561a4aa1cd4392baf1adcac955d5846619faae9c77f203157463bf9166ab9f0bec80c55cd80461e0a87bc18321ed447600e911cab9708040e350f5801643d2ae4c18302993f3e36e8fceab8f1b447e041d383a608a2ae2c45d194542be85781b8ab871b74ab248a3914606e2444c8890e1d57060dc81d1044956fe3678ecaab7b551476955bb8fe6075aadcc2732a852356425886b11a956de29e8e16ab6756cc3be55098042060ca84877cab6b1b5479c55b38f82042aad8c24b227d556629e9558ab5f1b3cad6c6dd1d1548660d59218a4831ab492055ab8dba1b6473055a98dba3cee36c8f3aab4f1b64756559f84e61e043f9880b2b3d56962469250ab471b3c64055a184e6567e112914f03a956762c18448ab37414461655998046466aacbd4d71e15486695891ff03fe48640f081c905660e8498f835cab2b12ec98b48d588b62352978d1af0402072497881c6906f4c7c5ce47638e0e1c0c41b83fe873f0e7c3b140438036010aac9c4bb052a4c049565591867649a2ac7c0190f05563623183d6ab17006c09084132051235646a83d2ab1355ccac14fe5804e3f92ac3ced70d963b52ac2c6cb19f94f8e9f18fca9db33b643668ed4ab073c843658f1eab031b447e34fe586920be47f2557f8d963f1aabecf970d963e52abdcf990d9a3e52abccf170d9a3c4aabbc273221f009c17c910eaaeb127487c55738dae55c63688fcc9fc709cc7f1919f0d2555be011948caadb543477f556b8afe116c7fe55698dba551aab3c6cf1a95559636a86cf1e79558e36a8f14aac31b3c745555f8a7a3d02aaec5c30d0154e60f680232a71511e0119446a2eb116c8ba555b8a7a1c1aaacd2e30e11555e1a48023206a40daaaac6d12981554e0088cb2aa9f002caa75551a73a1872aa7c4130036460a85ed0bd083150a6a1492cf0bc6150a820d0410cc955360c1834924495526aa48ed4aa97117467c55498da23a82aa3c6d11f054bd600b92f4aa8b54fca2652f585ba141c97a55438472089297ac45d25e93fee9368ffb1fd95506665907b846e1174a9987e7101641ea99ec5071b3143e613b90f8a4574cf48be5157a2ae48aaa9fc45b2a6554f622b922aaa7709dc11455398efe482225cc4b9095e0d7aa9bc53709720ffaa9ac7e72a67212443488d5245554c62da8596aa5f09c490d552d8a6e12dc1ff552b8c1a1d449d4872b096e12b439e835ea75b0a049d655298a02140c6e346958e8e1a5207dc15f01f5549e36e94eaa9ef1b74a7b54018d9e5002a92c6dd1e0552be36e94aeaa471b3c75455218472512aa8fc6cf1ad154761209176a75b0a2c9d65177802a118c0b0917707ad511e3c09446aa37009c8c35227a44e0f5aa8cc3810e5934763678d1caa2f12748795197804e465aa8ac02104ee46faa89c7610e0954463678e2ea73b4e7480a550f8042460aa86c6cf1e0d50e67a084bb052a4ab4875950b28724982a85cf4109760a5495690eb24c2) (ReplayFast.packedGroup 6 0xf3e1e58b3504e22e0a1b2c90700da06940cf892d102a0ccc0d5821f033a0bd4110892f26d224ac482812d01d603b40b78931038624f489d81b112862cbc5a88365079e273a482c19f034a087c4968221125e4da44958333210e24341bd893103862412486c19f034a24fc22b892d033a44ec0bd89430b7a16dc2e18661127a2504485c68109ea2f02483c815035606940cf823306fe41fc4838939010a162a3b2cb8904e22cf22c5c21f034a067c0bb934f02fa036c07580ed1282170c498893d128e0b8c830893485c71ba42fc85f507660ec42f981a50e421cdc47088e7111e208c44282e30a1a0d241e58b170eca162a40ac1a3034a067c47e8815120f0dfc04487730c0e05f240ac1a5033e068c47e81ab043e17ec1da83b3075e17cc0ce802d133e20544d2822113424da41d082b7053a0a644ce8687039a241c1ae838306f626cc4d181b103ea1fec8a68b6111e623141a6874d0cbe26d434d89ae920f067c0d1899f03560cbc97089a3120b06c45b0834916d920560d5821f2c591dce04490b484c706ac0d1819f04c61ac611089a08d3b05dc8f580f689e3022cb0f4263835613c40d2819f034623f415b92d700da022c13189a889e306940cf81a311fa139410f83b907820dfc1ba838306f603544cf89a51366268c0458221135226843319369053a1a744ce81c30d0213c2131c1ab043e17ec1da83b1034606740cf936907420a7414c869d133a0d74343931f135e268c33092630362233440a82468357068c0d2819f171a06ac034806500b601844e4877311fa098c272937d25ae47c41e082c102fa17fc25f83f7022e077c3584263833e068c0d288fd058a26bc4d5826323e2181c275817d13520dfc1c1899f0d02198459e8bb909320fec5d84263833e068c0d288fd058a26bc02490a704c60f044cf934f02fa26b42e085c313521a04220866117711dce4e48b8d00c2016c03280690356068c0d283a325c606642ff86030bbe17a48f7817d23d60f041c180d5121a1cbc027890b120e240c3908773177e110448249c9971a018402d806500d206ac0d181a1034a067c4c288fb07464b8c0cc82c5133617fc30185df0bd2266406a91f1132e264434482b70d4e2cfc5dd849908822ecc4c78423090525c62208bbe8f9b013419891b28d5f2ddc5a582d3173d1a2e858871289e306c45bc448789d6022c2e08486845f170c3a241ab971a13c43e681ab07720ef403483a107320e942fc81a1033e00b4032805b00c208bc02282c526fa0354353860709d605f49ad89c113a627344e589c513b218943458bbb164a2cfc23084990d5d08be06d85f90bea0ec40d081a5033e243c07580ed035205f4498893d128217042e189711272251c3978bbf0dd22ca422e850d21561cda0d5c19d171a13c43e6812d066606840d2819f0356243c117822b06fe0d7415d8894845f13c40d287cd033e06840d5890f01d6018402d806500d204b4199822f1392453418949c9834a067c27887cd125a068448780eb126204b419982f5112a012c4e481b713ae29c44e78b3d04822c42538cb1504822d6a4ebc64f04620dd41e3817d05861704aae49cf804245224e4c1a5033e2d445978b73004204143df904b013e123424c83fb16e1271e2bf8148845f06940cf892d1262018417a8265114224ac0e181b116a22cbc010809d251e04120d5c06100b60194034819d09e21f3409683330342067c0228047058a0c4c18b889505020a34132822f04564eb496b80d503560fec27589cf138e270c5188a3b07061a0451f865d13ad271e0d0819f14e2275c34089c707062722538c19f14e2090458e8b17163e2c445928b1529be125c0d98a2294e3067c5978b1916e62dec230849d14e1271e0d0819f0cfe1a0430883831382274c4e3862503622dda4ebcb2316d62ee459e8b5b17622de400794de939f06840cf80ef01d60df44e783e326b6270c4e589d70d020f2c3318ba894df292c5178a211c3629ba44ac1df06251f3609683a300c201940c944f189e20e8c933810d0c0201840cd44f1a10e06840cf802d112a13fc2b58069174e01140238b4f13a24d6c4e0806100ca016c5ec929117560d0c11682c507fa2d143e685ff0c0e0fb425f89cc858b13c41624b45833e06840ce87cd07da273427290a90d460a7a3e6c1a1033e2d145b38b1d028e0034072c7cd0f6a0392948c1a1033e27044e8860d0caa0ff4948829f13a6190c4e6862507da2eba5ecc05b0342067c4e885f904560af485a89c526fa13ac27883f9139a272c4e983ed0d1a18945d68b1d08c21aba5d5c1a1033e27442fc89c304620adc96b80d507f2273427584f107da272c4e98b37175a1894330849d0d5d2e9e0d081a5033e243c5a7c5bd00ca016c0bc4b49879613d45d34895834a067c030806900ca016c44a8401008e4d6c49e817702f20dec1ba83830b6e24c449a8e67128e2504374872117b122560d081a5033e22543038179121e273c27583e3168522561d981a1033e00b4b1d8b43079241e41f190d7249e58e42e085bf058a4d6c4ea89d713a61b8c44a4b4396862e9c5a48507178d2d0e5a78b430a0a2eaa5a7c5010a062d3ab1dc1a1034a067c49e89cf01aa0f040bb4e1b8362386a124c2490416071ab1cc1a1034a067c48785c100ca05e2addc0232b7658de0118780a3670dfc1ae82bb2365)) (q (ReplayFast.packedGroup 6 0x4b4082816702d205940d5821f0bf617e401689370d5e432c33b82bb03fe479c02f88a10cf224bc1e789388cef072433b87448d5f097412f82bf0576196c33c89431256436449c862511960f2c418841a8d3b05fc0828155069708cc0d2808f01da067c49e80eb126204b408281ab03460bd449a8221125e228449581c303622d440ab805f12822cbc010809d0f4e1f0408484f516e905fe04780ed01d604140b3816902ca0ccc0d5821f033a067c022804702fe070c0db865d02aa06d6486819f02aa019c1a58905036a1e5a32ec3a127b90d2e1f184eb21ad06de023804501da03ac0b4816501b617ec2fc85f5033e00b4033805f058a28645178a35145628ec31281b70836215c44186e10a1906de1e483cb146206d6275848282ff439c15e867702920972047c1b5227a06dc0238045036a04140d5821f06961dcc0bf808f2c5e070c0e4861923cd05fe843819f0b7a05fc1e0837f146e28fc517805f01aa0b149be84eb14761a0451983f9146219741f68bb0811f1dcc1a581b7008e01140da81050356087c0cf869d07c641e40478a19145e28ac92786af0c4e28f234ec19f102a05fc1bf869c902b421c2e085b702da2054485c2bd04b920560cf8a37145e28c451c8b4914691dce1a581b7008e06d4082837b2c524afc30385bd07c6205402f8772902b067c34ecb4314690d2e0db8047036a04140d5819f06960decb1492bf0c0e16f41f1805f02aa2d0c8f98814869708cc0db8047008a06d484381050356067c0e1890b06ea0d2c5258a531492088452092d7149e0fe434e490b836e011411981c3008e06d408281ab033e05fc95f86070b7a0f8c482815500be47cc48687978f2e0f2c40a434b8466070c0cf834b120e28a21a5c3750466070c0cf834b143e241e0d88b4112162db21a5c2330386162c09e85f507620ebc110834b0e722384417834f120e06c45a0890b85ae2df2483c19f1442286c51292d707f2288c34ec3ed163a08dc5b8434b8466070c0cf834b0e422db40d88157144d06de0da9087066604140d581a5033e00b40db892f0d3a0f041bf837507060dec49a8947033e0694498892d0742087c2fa83b507660ec40ab805f12824da414c87211256070c0e681b10b1607d497d87388d3b0e840cf81a5127e06740bf92bf263244ec1ae85bd0b8624e44a08943056624f44a3865d121506de0da81050356067c0d29087127e04f42fa83b10be6055449a8221125a019c0ab837f011e25040bf89390b7a170c49e894709ea1c845908bb70b12118444788e10e7106d602c8105836e06ac0d1819d034a067c02b8105036a23f406480a7134208844d2837508ea1a720dac105046606dc03180570356067c19981b50192032c0538045008e0f1c0838797120e05dc0bc837b0b7a070c1f18815120a0f2c486ca630442290a483c19f035604140db81b5014e0ccc06483c700ae018c0658047020e1e5c0228233025a03ac07681c307c622541dc83a5035205f42e1872f102a24141e58a6e920b2c6c11b8b6e902b299c1108a468f2f29141108a648b1708e411d8b18836b041411981b700ae06ac0d2819f036a0dd41c1837b126a251c110892f0f2e24e42e08179025a162c45082390476070c58c4797833e06940db81050356015c0da8375126a088449780b512760e0c4a3837b00c6198c2c5908702f224fc2de85b7127a250427a8441176d162e0cf81a5035624d4110892f12620ecc1d880db025a03b4450893d12561ba47ef81b106cb239c41182e6836b17e42fa83b3076206940cf817702fa036c07580ed0b82170c498893d1272251c33186e91fbe239c411888505ce14340d883cb1256012c49b4105836e015c0d581a3034a067c08288fd125a0dfc83f858b127104160db806300ae06ac10f81a3033a067c06480a9020a0dfc83f8b9123ce09740d4817d262618642e183c706ba0e943978149135626a44d689b3134a1c844b84149808a03ac0e44105836e02a406580c900c6015c0d1819f133e0ccc0228047078e0414083c5c102f2120c07690d6820b067c5168a2f1466068c4cf81b700c6015c0d582f514621e5c1a4810506ca044451b83f907da2e4a082c19f145e286451981a1020e00041e681b5020a1efc3e7814908822dcc5d2879b8c36071a3cbcb1716d211742308b6521c62daa1b2cb1516ae11742308b5321c62d6a0dac19f0346267c0da800f002628ac0758b12820f4524014810726ae0fec58e4107834606840cf87970f361ef43e881070292147c22083f9175906de0d5819f05ea20544838365008a011c482812d01d603b40e1807f036e28bc51a84f107c628c41e58b1b166a2d4c5b7800f139d13c627584f1078203520dbc19f121a08dc5888b15036e28740d989ce836f06dc4e7490d834206940cf8b61165e2d44010890d020924161b2807f02ee05e41e0860701a90d9640a81a5033e0d94482908702ee05e449f838306f616f42db8947126224f44a086e909ea2f1a482c365034a067c483892d102a0ccc0d5821f05ea04b407580ed13924da44978221126a0dd41e3817d120a170449c49c9833e0694498892d0346068449581c303622d845978b510042273c9a2890d8f7e412c3e7809d0442051a1b2c1a5033e0d94043893886cb06940cf81ab043e0d94b168934920b06940cf893d08ae012c101893707c6) (ReplayFast.packedGroup 6 0x67c4e083af0be61a1c3b880cf93a61a644ec86f50e9d031e04e848d011e0ccc04481ab0bf617e41da83b3034206940cf802d029e011402380cf019a031c9ad89c113a2059408885650bc203ac0fb87ff106210641f5854081d706840cf89d1043e068c0ce82f5039a54144e281d104e22cac59d810921be45243df8b35079a219402e8447167102760478089034206940cf80eb029e031c023935b07f603ac04e81a1033e022404781a5029e031c4e689d1022201144e080cd066606ac10f83b507660ebc2f9802d02ca0fbc0a881cd03be07dc1d081550539059630f862713aa1bfc93441558d0e0e843fb87fb11de23143b889d30d3627643a786eb062d05460cf81a100b2087c0d182f52a0a27140a88b2d165604243df87cf028e0d245984151893209c402e8b86813b0684044808f033e06940a780c7019a01140d5821f0139053e4879287124103ae28f83ff011e02240d5821f034206940cf80eb121e4d6c4e68045019a0fb404ecb37020e2714a82809d00422d541888b930dae2ed204ec1ab011e0694044819f0342243c0228107013a1e9c3e8805916ce2e4c1a48146820f099413881df170903ae04780c78746043402c8192811f068c04481a1033e261404783a3018e064c0d583ab0336180c2f4805901d504161388b8481d706840d189911336069447d82c501aa42d44cc82c1056e261c34486a7164a08dc11d8b7b17a6032630c81c6818f022404781a10346067c4c29287132a0e8c0d288fb018e261c15e808101aa4df4853860309d626441fc898d0332263c1f6806702b62eb42208996818f068c0d08089033e26140d5808f034a23ec10f80c709de032406a83c1056e2624110898b02b24182064c1a10346069404488fb018e01240cf89850356023c1d1821f019a0164041805d0332263c2ef85e9132e26442208b390192262414c8311172a1b5c5de40c984ca09c40ef8b86818f068c0d08089033e26140d5808f250e26540d288fb043e263402982c126d22624110898b034e180c2ef85e901aa265c4c883f9010601741f6898f08822eb2047c1a1034602240d288fb033e02944c2408981120e8c04780eb06f60674197835d018e03240a781990bfe05f2063c1ab043e02240a883a306f60674197835d018e068c0d291b3009a0ad408240eb818e02240d581a3034a03ac083837502aa05dc0b28155820e0dd41e080eb018e023c04483a30356087c0d181a502fe4da40aa417f818e023ca3f4177816204120b2c0a50111055608280d50c0605260a78198820f0224063808f029e3ec40bb4105920223fc110890281d7031c0478089074606ac10f819d06fe46cc1e2931304b9031e044814f01120e8c0868193016202241d18333021a023c0cb85ff02f203ac0be837506260e0c1bf83c101da036c2f485eb0bbe180c0c9819d018e06ac44a804b00c6041c10481ff0292041434090dd0d8d05260d2894f12b2255c4aa895305c62572082c58b16f208dc59140c7821a0ccc1d18045018e064c0558894818f011408683330746031c32e8894818f043419983a30782059c44a92670156182406a408f8112023c08683a3018e015c0cd40c78112023c08683a30c024e940b280570325023e02b807f01120e8c0d5821f034606740d287cd009a23fc9b489010442054448140898346023c0cf81a511fa052404589a90112267c06680c7020a05940b581ab043e06740ab8155135a26941108263134226ac02e83a10cba0a64220832f25c22d1c5ca89a305a62dca0a4c1a5033e068c04788fd020a05fc4cf82bd036a068c0cf808f029206ac10f9313034a23f40bf899f057a06741bf835d074a26d41e389a50cba2684873810503ca01240ff821302ae269c4d68723036e017c1878117058a4df49a19269135e26ac4d8868d0c422f420dbc2f5267e2e2c3f88b5e82ff067c0d1808f020a06ac10f817f02aa26941a586b082ff08cc0a481ab043e4c4c0d2819f0346023c47e8105033a070c1bd865d134208840aa89a48293067c0d1808f020a06ac10f814902fe267c0db816706ea0dec4d289a3044226841a5890713390d2e02f9368836f04140aa81ab020a023c0cf81a3043e05240bf899f034a23f40ce89a50442268432e8331036b52844d3805f214d05fe1bf825c829306940cf81a3011e23f40d582bd056e267c4d08221134a0554082408f820a0674199808f02ce04b40bf80450cba19e40d58105011e05fc10f816502ce052448581b7033a0ccc32e804701da05a40cf83c70369052602280eb0292070c30c90e682ff05fc04780ed01d604b4082816501b617e42fa83b507660ec40d2819f05ea00b4498893d128e1ba41b281af05ce209441387fd0f1614341a5892b03ea2c9c5ae8027002245221a5c3b10bea023c075819f034a24c40bf894701da24f437483b301b60d940d782e71046239c39d865b020a05940d5821f041605548f3834b12590d9604780eb033e0694498817f128e03b449e86e9025a04140b3816501b606ac10f836502aa0d2c49682bb04b90d960d585f507660ec40d2819f12560ef4496858b03620d9439d43bd866606ac10f825d077a0acc44a417f811e03ac096810502ce05a40b283330356087c0d2819f02fe1a7449683cf009619dc9a0825d0cf30ef444a43cf834a067c0bf869d125a023c076893d01d6)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c96f47bf86064c22128c30304a11e9e18193108f4b0c0c851479786064b2a3b9c30321351dc6181928288df0c0c237476586062e721abc30306ad1d3e18190888e470c0c854435f86060d7a1aec30306b916ee18184b109660d7c2dd87228e9b11c486147238cf61a0c15f92b28e2322e47f384a104ee4d4411286ab2ba9098e01282628667045c199813a8deb531c89746b38c96183a358c499088d1abe14e81e28d4f21a48ea469d901e031234cc4570a350c7611b831d26b91a3e13b8689a06a08a233cc237044919de3568a928ceb3f9c11246478f4a0282313c00f1fe5188e20090ca8beb0d2411140c9849a03222c5c46121e512a622b938280834c8c02043ef80561dfc9c243cf893a57921e3c503230d0ef60028782876300543c1427f84fe40da1d7c01703750d9630b868286070c0c5d08b9886971854ae5431b88e2438a18cc00903d63fda187c497205d0c0e36886dd17910b8e22e94ee857b1184138922c85731c3492b42a7a2a209fe5d1916684c7213c92242218c9247ea105c64b23f507e6805822483ef00647fa912683a309c499341b7804a41920dac01d2c0500f601e8908835709c49c241a7a026111a0cec19322664ccc1af41938a1e14441af417f86061c420bbc6152bfd0596969907708424d3497741598bc2150a083c615020d054608281e3074e0d720a7c61b041658cc02a411b88ba3ff2089c56b0235041e08390a082134bbc083d283039504160f082b503c503ae101828503bd033e10090a0819b0b0406c40c78c2a4d8a058c55f0b760d7a047c3a302320652044c08f0666031c1d1810d01120c4a04ecb43123d02260e6808f018e04341d1809d01260ccc04485fb076a0ebc2f981a1034a02c4059805f014a245444a891d0226065c490804b0bd6246449483ed0d1e12a413f881710f1031e04e8089034206940cf890f014e0684044819f011e06944878045138202749ad81ab0bf617e41da83b30be600b44e2810510ea033407586eb020e077c06780c6820f024c20c885f100207dc13984a9018d03ae0cf81a1011202740d2890f018e041443a88f3011206840cf89c5011e06944878045138202749ad8093035617ec2fc83b507660ebc2f9802d03be041c46b871113aa03ac42f880103ee09cc3a784a913b21bf406740eb883203ac1f686ff13a1041e3fe885b03ee1064075827307da1d3c4e8870113b104160cf81a1011200b4047809d26b606944878045138217ec2fc83b311a6216408389cd03be041407589d90dd61bf44ea86270e21041e0d0819f034a02a4487410590b2234c04481a1033e271404781a5121e01144e0809d26b6024c19985fb0bf20ecc1d785f3005a077c34780eb0dd61d3c47a887709520fb44e881650dfe1c444ea40eb819e106430f862713aa15c48fa40cf87da27440888318818f02a44e6409d811e02240d585fb076a06840d2819f005a0274063890f26b6011416289c113a6189406789cd26fa4b5c15e89c5138603ac3fd88c50ee21ad413b823b162103ae1da83b303ee07e413882371621033e31281a5033e0684487821f0bf617e41da83b3019e27641d280eb054e1dc44e28687056e0a72075c3a50666232c4668831100210640fb83ed039a274408887010635033e31285fb076a0ebc2f98689020a1acc46088ef0da61d3a063c09d011e02240d5821f076a0ecc1d785f30342069401683a3021a066c1d581930c06177c2f480cf01d6053c48c891d1252248c025891102b2245c3918151020a031c15c829d2a0a1a1c0e6874d03ee200447c41058bf60ed41d785f30d121acc900874c81d7023c08683a30326066c94385e907fe180c1d5809d011206ac0d081a501d6011416280d5216a031c15b86a7020e04144fd89f104420564506410587da0412083c9f313fa08840ac8a0e820b068459b8bb3020e1a2450040eb8802033c047810d0746066c94385e907fe02240d081a5124224741f68baf00a22cdc04481ab043e06840d293690412041448a40cf811e04341d1819b250e17a41ff85df0c06064c1d580890356087c0d081a50c3e033c022804b26d2248448e89291246246448a83ed0d1e05640338bb3175a245c353844104420b0c48d89130cea424a067c61f011e04341d181930336180494385e907fe180c04e8089035606840d280eb0212053c48c843502a2033c06382b9259a1b1c0aac6172421033e30f8623019d05461998894829f011c06a90b5056e27b44fc822102b2282a084c911008e2782075d287011e04341d1819b0bd20ffc301809d011206ac0d081a501d624444f389e301aa0fb415b8b37020e2772075c61f011e04341d181930336180c04e8089035606840d286250c4e031c16280cfa49e249a063c92501aa42d415b89f502b227fc1108a10813b023c04e80c7074604342f4819a818f023c04481a1034a067c487935b008a270406380cd8c3e189c4ea85712515031e0d08089033e023c0d2890f008a2704066804726b6031c04e81ab043e00b407581cd2a0a2714138827316762cfc08486b70eca06840cf81a5121e0ed41d980cf0ff607e411c80811385042632186470c1a15c48c786a2819f2cfc0d0819f0bf60ebc2f988f3118a4db406740eb8342067c4e085fb0bf20ed41d981f70fee1ffc3fd88ef1062231420c83eb01d6017414f40eb8342) (ReplayFast.packedGroup 6 0x17942f18a6915fe067c1cb871f20ee1cdc53a81f511d90b86081837507062bf43ae85fb15f2168c30085c704861d9c1bf8a8d06f62ac41df83610bf2129c57b85e50bc629a457f83970e3e1cdc47088ed11de1d2c37587190c7a29d40fac3250552448a081c5c106ea2bec08185550a9e15745788af713760f6407693bc82070dd41bd8ab115f60e0c57e875d0bf62be42d1860109ce17040fa8af107b2040c30f868b0cb6122c0b7851c82070dd40fa8af107b20e0c57e875d0bf62be42d18601048617041b09067005a267c4dd82e111ce040c39d42e186ea0dec55883290c021f1c85b812a83eb0dd41bd8ab106520e0c57e875d0bf62be42d186010486139c1bf8a8d077e0d841dc877511a21f143fc870f0e261bac30f87590f4a26ec42e88e71046224c17080db23be04ec53a802d055207d40e682fb062a2b4a42ec37507062bf42d1837b15620d847ef81038e6e196c08147a581c604ac173802d104e10f43c583c90a191d6619488d10e26187c1df83c1035e06c453a821d009626ec07187588eeb168c30085c70b821d9c47188831fbe1cdc32d871f15fe1c8c2f585e315da29a457b89a109ea122c1e485088ebb090c27385c106fe0dd4546838315fa0dec558836106be15242b7856d0ace15844dd8afb15e22bdc19380e30b4e149444981af036229d43ac88e311063f7c39b850d0a16196c38e83c909ea122c57c816b0b311d661df83c111a21f14389812b0c3e00b410e4525904e20843e4878b11a2049c2858525065917ee1ba87a515ee129c121838315fa1d9c1bf8a8d06f62ac41b085c70c0217742ef85db15fe29a4576819f072e267457885a70bf62bec83b8a75064a0aa40d88a8b106a1344410896d05ce0f0c02380e3137517ee253837507062bf43b3837f151a0dec558836106521bc493288d911b6227c89184d1055225b453a8049078515462d1873710ba1612137c5c120e5090e2e0837507062bf41bd8ab10dca1ba457d8af10ad241c2070c37514ea00b41bf8a8d07062bf41bd8ab106c2115c26b86810a5a26ec26485fb0bee132c57681c301c21b943748afb15e215a42de87230c161cbc57f8af90e3e39f2070c5ab05520c943b3873b11ce23a447687c70ff6208c4089123025604a40fa82e104860384137910e8a5b0dd41bd8ab106c20dfc5468ae907062bf4331802d0d020efc296896d0092070c53a81b10aa11a7602f81788aa339ec37286e915f62bc42b4871b0b7a10cc289452d8cc616ac1558073018a1eb44719083107e091c57d84f1836241dc53a44d7805a012c0238a7512da0aa40d884d709e1129e1bf8375151a0e0c57e837b15620efc1b085490bee152c2a6855115e22b9c4dd80ed0276012c023802d14ea25b415481b1094e2ba433184f180e61a72253c54b15e215444dd80ed0b7a1524278851482070dd438f8aff0e3a0dfc54685c10b461d9c1df83b90b8e18042f185eb0bce129c57b8a6915da1d7408189a10a9615442788af1133e26ea081c3750e3e2bfc2f38aed0bd629a42f18af70b8e180c1bd8ab10b820f04870848b09e2040c26884cd12da2b9c03190a682071bac0cf871f15fe168c3b3889f0eea23643ec888b24ca2bec37e8ad3071e040c0c485810a5913c62a5854d15e20f6457344a78bd629a40cf85e715da178c57b86010b8e1a1c3ac871915f6153c4d090e1087e018c03384f112da025c26884a69343067c036808b12da0aac04b84d12189267e076851c933b1704838499b89be182a4cccd312c263a024cbc37107360d724cac00f0482118435688a2932312ec9308f40931f4c040f1498d83be0784977879b13170e8418149898d6e47e246ed15f0c851c8611d88dd0e42089a4c3c1f3245644b24c2c4e1087525c6005801117bd256630895da92ab0e3c0c449539bde14846f9494f988a1b5461d4947928630d461b84071879250e955840f08263baa4a0c5e50a7d24fe43788e8927308e48b849378dba35ca497c6d11dd124ae2038ede895b12b41af4929846e003c8df492589ae16ac060873911c61eb2047c08f0331248e6c88e651cee141c6c747d78fae058a490c6cf1b45247e00b8fec923b1b3c750491b9d4a0b547714919a67a3ac42828d94922f366c75b49159b8e0b4c789491392260b4c16e8f289227375416a8da49223038c095468b865220fc372868a921f36e4a3e8dca921b24341699490921b369c16a8dd6921736bc16a8ddc92133bdc483c5031e3d241636e8ea4920733843678cda920333ac47fc6dd199123f636e8cb891f733e447cc6dd199d23ce30491f70d3e14c426248d787820f1417741d9804607640c1904c919b04b408b45c38406081c1ae417b8b860e0c0bd48cb87ba307461282d71805231662f86d118710f761ee8c4305ba30121eec2d505a6302a058c3dd01620ff2460c651293921e626f842d07c91dee3bd82268103031c109808110ef10ac0284875877e0cdc7d8485f8abe14fa42bc02304e24892427d02b270920de27084ed265920c62c6835e86070c0c41b465d86061972141c3030505205e18192a883270c0c0c940b1860602c240ac30322750676181819c901f0c0cb0b4475860611d2084c3030211041e181810682a30c0c0a84801860657d23ffc30325e112e618184b88ffb0c0ca95446d860611b23fbc30327351fc618192c88f9b)) (q (ReplayFast.packedGroup 6 0x131404a87af0f8e1eb484188e30f120dd40708ae707062bf41bd8ab106fe0d84086816b0a5a168c57c815314d2062c2b5855f13762bdc1938039062703fc094418b86ea04341c18afd06c20dfc1bd8ab101c22b9c04a87af0f121eb44719083098a05ac29685a315f2054c53485ab15d217b409e87fb0f561f6454682ab077e0ee4122899b15da025c0c581872c4e0eb41c780fd15462b4c450831314ea0734a45452d8b7a136c54682ab034a2bf43b388990b8e13c4576852706be137c57486810cc614b464845278f8e234c2b585690abe26ec57d8af700721b9419683270a4e04a2278c5d50b96135e534815315f104362de84c5012a1eb484188e306ea0dfc54682ab07062bf41bd8ab106c205e408684f10a5a198c26b452d8e760b74123452595ee4c6c57c44f18b7a13140bc837507062bf42d584d7810e2ba2122c02d007204ec4dd410d8b7a13140bc80950f121ecc1ba80e115ce136c1bf8a8d055606941c18afd0ece0dec55883bf06c210b44dd856b026e09141db831f15a604348438a6915ee1744043889908db16ac5744245812a1e241ba80e115ce136c0d2838315fa1d9c12285c71132168c57c85dd0bbe2bfc1cb8a68848b0dd41bd8ab101c22b9c1bf8a8d055610b44dd84c50ad616f40bc838315fa0d7c12285a30b562be4574846d0b2d09161ba80e115ce0dfc54684c502f202543d6886d2106238c26d80bb07062bf41b0808715d21a0402b84f30cc60914233848d1b12346c39c8275246510b626d842c898b02541ba80e115ce136c1bf8a8d05560e0c57e837b15620d8406d816702e6090c57880ed1376156c216c3271059090e3d6888311c61e2426d81a50ece154c2d386e90a162264081c7370b8e1c742bc80c18b322be204ac37501c22b9c26d837f151a0aac1c18afd018a00e44dd809502de03b41218af102062ba204ac37506f62ac41c18afd085a2bec372832901c22b9c2ac84db06fe2a3415580c5007226ec01680c101260efc1b083b9027604d430486010aca15ac57b8af10b4e0254534819902d6054c57c84f519f902560498ae709b6025c04a8a8b15da2a8c57f91f70d3e4d9426242438b820dd41bd8ab107062bf42168afb0dca0ca40708ae70ab2136c1bf8a8d0556031401c89bb018206943b383b901b6059c0b780ed15e2169c12184d70b8e227c41d88d911061c4c209850c89af32b4049835f033204c45348183194d090e0498242885b0dd40708ae709b60dfc54682ab018a00e44dd802d0182024c0d2838315fa1d9c1bd8ab1077215c492d80db02ce05bc0b980ed15e2154c2d386e902062ba40fa889f107623ac4418fdf0a1a196c1e4848b0487180c26f819915da025c53441f58b8e0d7c0cc84df14d21754576410388ae198c1e5868107c6337a070c37f06ea2a341c18afd06f62ac41df83610772040c57486810cc603842fb852d03ea180c27084ef15da25b41558073085a2bec26b87ad0182024c04b84cb14d22be40cc816b0485135e84184f1048d132e049809714d2054c0cc44a7877e4d7a216c5490aaa157457889bb01da04ea121caed15d215cc2208cef08aa195c3298d0b0ec21c7c57f41f586ea03842538af7020617dc296854907062bf41bf8a8d15d2198c34083c1048617842ec85e315da2be457f872f08821c7c7d4805d01b2342c039896c81c30dd41c18afd06fe2a340818ae90cc616ac1bd8ab106c203840fa8aed09c210b41af82430b7a00b426b8af113763f7c19380e329c2239a216c3610ade15b42b3856113762bec5788af7064e038c372883f0a4a238c3ac82e684870dd41c18afd06fe2a3457486630d020dec55883bf07820d7c0ba81730b7a036409d8af112da26ec03980e3192107d6070837507062bf41bf8a8d02062ba433185ab0d021d9c1bd8ab1077e132c29681f504863f7c41f8af115f616f42b390770e360d7c53a924d085a13bc0d88c23276225b401b848181da26ea121c4cb11d223ac3c4889f0b9e17542e985cb15ee29a457f8af90ac216dc0a9835f25c613bc049896d055601cc06041f586ea0efc1e081a5034625b44dd84ef01b215bc0b7813a81c30dd41c18afd02062ba42d5837f0d021d9c1bd85c701c223ac1218af70bc217940fa40e18c02171c301837507062bf41bf8a8d02062ba433185ab0d021d9c1bd8ab1077e0d841e08739107e2bec83b871b14ea493415481b116f203841708aed09962264408824700da01cc06c896c85c3180430185ff0e46182c57f826f8e3e2be2121c5c715fa16ac3b388e304862be42ef85db14d22bb40cf84cb1075090e57e87670b5623ac1218aff11c223bc47186010b8e2a343318ab10ae61cbc38f8bd71076132c57685e914d20e5c3a586eb0df21bc45698afb23ea18f49268a75036239f2121c6010b8e180c2ff87230bd607d65768a6909964f6a081c37507062bf43b3837f151a0dec55883610b82139c121875d0b8e18042fd8af90b46040c1378af105c21dd43e281f515ee13d4240871f15fe1c8c2f58aed14d2067c41d907709a229d44b68325078600b40238911137512062d184e70b821cdc2a888e111ce23a421f888f110a20442c4850b0a1204f406d80e3079205e44dd848100da022c8ef865b12da29d415581b1048d07d6081837507062bf43ae85fb15f2168c121876706fe2a341bd8ab106c2) (ReplayFast.packedGroup 6 0xe44b6837f151a0e0c57e837b06c201b40b5808b02de2ba4340866301fe21c4233843f019629a42e885cd0a49032e0b585c70772015c0cc407f80de13fc1ba803912da0384573838315fa1d9c1bf8a8d06f62ac40af836100fe01b40b5808b02de2ba434085ab0cc6134c06580ff10e2227c2348b4d16d60f34072814681ff2ba43318ab11026243412340cb8cc616ac3b3819f113e23ac04ac6df0e7501fe03785bd06ea00e44b680e115ce0e0c57e837b156204044dd807f14d2040c04a407f87820dd401c896d06f62ac41c18afd01c22b9c2de806f020226ec03f80a501a901fe19381a30ece0d841e083b9099213ac061807f15d202542d58a690bfa1f2c06580d101562a8c1c6839515a603fc57f40cb8c0600b4065812901fa066a080c5bd06ea00e44b6837f151a0e0c57e837b15620efc1e080ed0ad604ec0bc8101008a055c9be80d514ea070c0338af915da13ac0d88ae90d02198c2208e6c812b067c3b3836107820c9c1db8397071e0e4c57f8ad315464b5c57684cd01fe0364016809481ff0efc301860909d62ba42d5824315f61bf438b409586c2025457b831301fe0fb43e1888b0a561b542974103833e01bc2de8375007225b40708ae707062bf41bd8ab106c20f043e480c301aa0364016810113760c9c189809515ed04062de80ed0d39030e3b384c909d611b444f40958abe0d7c40785e10bc62be45768aff0b461334545407f8ece1324275846d107901be2de8375007225b40708ae707062bf43b3837f151a0dec55883bf0a9217bc2fc854d0ab62bdc4dd80ed212a044409d80fd021e2b4c0228a69071e29d4154807f075a05e43ed813d031100e61ba80e115ce0e0c57e876706fe2a341bd8ab1077e0694155809500da01cc57485c1007217bc2a9854d0ab62bc457b89bb01da425408883ad02f203f40878ad30fb604f44aa8a6880730dd41bf8a8d012a01cc57485c100de01b40708ae709b60aac0d2838315fa1d9c1bd8ab1077e0d841dc810315e2061c01c81010c0204942d1889f113223ac3c4885b0186062c57685e905c2179c534873715fe135437286eb0e2e2bea0c5c5a30c06136c04b8a690bca17ac57b8aff07da1c7c20b873907924322092c60115d2136c57c85d91336177c57b8aed14d20fb404b80c30f561ebc439885905c904061df837501c22b9c0818af100720ee41bd8ab107062bf404a806d06fe2a340398ae9030e170403782ab06c2062c0928aed15f6040457c84cb065900e601c82450ad626ea196caf109b6030c3d587af10e6234c42c92650dd61bbc57b885f07d60b92092c3b906ea0d841bf838306f62ac40708ae7012a01b4546806f00e62ba42e0810315e22bf40c3818b15da0aac0808af90996136c1df8569048a030c3d587af10e621640928af707da0b962528ffd082d04961dc837506c20dfc1c1837b15620384573809500da2a34037807315d217040818af115fa061c0c58aed0556040457c84cb09b60efc2b4824501861ebc42c87c70f6606943b384a715fe049430f92690dfe2b4c18f8391076d049620c841b07d60f249ac851501fa036c07681251375091601c84810489040626d81a50ece0efc2d1889f113217f447b885b0f9604041218afb05ca2bdc2538aff0e3e1c5c93586eb15a60e443a542e58ece069426d85a31132216c1df83ed0e36187c20c84150062461a121c767113e23ac46c836107720ca43729265107a1cdc37587490e3a1d7c57f410195e2136c2b5855f13762bdc193803902520fb40809187082d062e26d81a515fa1d9c26f835f0ad615a44dd8afb0dca062c57c85a3113e2364475832d0da61cda0c5c4df021a113424183df0cfa192c2ca41878b82171c2f6812b15da137c1af85690abe149c57d8af711ce20fc2e4865b021a2be2095c5c70b9e17542e584f115ee29a457c91e92635040e1ba837f151a02540398ae90b82038457384db055606941c18afd0ece0dec55883610772169c09589bb030e036c0b3824302063f7c475889f0b8e062c0988565032e07d657b85d114d1062e2e383bf077207d41af809309be030c576802d0b9e175482b8af7021e29a2081c36106ea0e0c57e81a501c22b9c26d837f151a02540398ae90b820dec55886e9025626ec0c380db02ce040c2d3824105ca1b6c39b878711cd040e2d38767104e208c3c5889f11ce040c285412b8dd20c9c01c80e302561f1447188211fbe0904173418786ea0dfc546809500e62ba42e0806d02f20e0c57e85a701c22b9c26d81a50ece061c44f85c709e203045768af709be15941af418786ea0e0c57e837b15621ba42d3837f151a02540398ae900da038457384db055606943b383bf06c223ac7ef865b030e2bdc843818b2129061e2e08179027a0694060883b113217f444188910f121e340c38af909ea161c284843f079212120c3c5c102f204f40a98a69021a2bb404b80c3030e00b407e8134821b137c84540c18ba2172426b409586ea038457384db06fe2a3415581a507062bf43b3837b15620d8404a87ad0f5e1ecc3c488e311a613141d6810d15e2169c3748fdf11321cdc33185c70e3a2ba42e080c115da137c1af842d137615942b88af715f61bbc932442d81c610b2060c5c70b9613c406043ad877e0d842a4854d0ab62bdc4dd8137210e062e0878ad314d20c7c1c783b6821b))) (q (q (ReplayFast.packedGroup 6 0x1423080bd10c21e548d24623805617e2305c64f0192032c96d45fd84e24544011903c8bf7007c90145f983aa2e8c80d45f79a661b7469b45f185f6075a2f7c52905fa4352237c4a1241209f43f788b90d250eb625884ab03260eb423783e88adb10842b645ed89420094326831b08e2100438892ec8953100425445eb8db2335a2f3c12d009d14d629a90468bbf09dc8b5919f2119174e00491448b5b1e54420807d07ae057c99a45ab8482118489742d79cee0b5c72b4127824e361470185031c25049e0938d830a0e3802193c1f31225049e28285011b01038e07183270a164d9c09341a18dba36b204ec1a5034202722d4c5ab0b5a169c2d48a148b5b16ac50985af160516ae2d285ab0b5a285a1a9c3530e59174615f8673212500f62e8803d12e9174601d80371379173e0f581ed185d172e3678f1c8157246448b8ed4812b02541e083c50e36181405587448b8f368c6d585011b3916de6c78dcf05aa368a1cbc3970e95168e30186090a81162687d90b90b11166622a880f07fd1656255916e8b13101c895457986e2050408285788b0f118c120908507ad15e698f835c8aef0044a4645718afe4cda2b7c0270f0515b630983fd07f621e4309846a82b30ff40ac83fa8ad304b408a455d8342067c4e3455ba8821c1a256c4b709590f9699d83e507f502be27280ae8aa316f4289454f80020be41a48fea8a931d6c18692a08a5f508461d452d929e14ae36b86d118e5149e29386cf0a4e002ca0d43a5852644a41d281e28a4f002ca108c688a4b0bac1ae451d8dba2fca28ac6dd17c5143625091148a13101ca0f417b81221a0c02c817a89eb00540058c05001600543688c0a89e313c400a801100162f6a278c4f1180e001464544f1801a001c5f244eb89d631240038db489d700540058c08848b09147dc44d78d9e3eaa268ceb70d9e3ac2267d10525191336304907c8997214c43488ce887b082421e425d8566017412e44c58bbe4782253c1810a3e0472252c3e3089e0fea243c40928a9120e1698908890315bc2b586090c0a435c24144758e6e42ac285446d86e211d2023c4ef008d11ae2f0881688d3184c80a90790fba4c5c2af85b90bc221e41af44658732072c0e483310ee1113630d9218887b077c21988c300a213ac0538083020110d622e9156885b21ec43290e50895106e1dc83c10531105e00a9280882b186c0e581c705a20794073804309fe188a1f3d16322da10841f2c5e107590f368b584a1222e4912057c0af2745086e15a82990776086a1e1c4bb1322496498043b7893a117422342ed865e0c541dc82ec876b0c1c18687be87671d44328932d25a21af48de43af8f5202821d6c3e507ce137c0c9439d87f60ff426f8772872b170407a439387fa233408b813108790e4692a92e6871b4bdc18583a702290d9e1b3840718350d9e60b8e34865b04bc07b80f5263e0cb21a0c053009a13bc21a432d86f60bb2189c45b2b890ae617d82b885cb0f041e282ec85c3116c91142a98a7a0c4408c924f0e0d0a8e0f683ae84df3f1c16a8e74848f39a416a8f82848b3f0467e93c51f05090e8f780f483eb0a3492f9276831b41546a9418b87fe4d1c391416385860cc41ae40df81be16a43ea816283131d4432886a2830f1d9c1c5836682d701640cc41578ac20fdc4c2412ba8ee0e72094c4cf208504961dc83c10539043e84e82b307720a72081c42307f5040615b80d481ff1274010903881cb19ec9a0867e81c307b47fb40d989661154823847308d619bc1ff83fb024215841af40d78db21b7471840cb858618ec95940c38c4242f49ba40c18c12181c28b40ad9a0a1b3c67b40ab8cda19aa04ac0950d8e484484940958c5e19b484940478782011c06c805701ad02260cf84d1012e0222045c4f50b922232044c5d5031901fe273835e80df15c41a08716808b1bec8ae403987060dec1bf837507822ac457e8a8d01c22b9c01c896d00de2bc403f80450cb6198c57484eb090e018c06a404586ea0dec558838315fa0dfc54680e115ce00e44b6806f15e201fc2d385530ece0d841e08fdf11ce23ac47688e30ff6022c27583c301aa02240228aed099a227c2ea80a514d1011696b80ad154629a41c982a322464dc419289bb008a29d2044c02d033e068c1d983b5011229a44dd8ad3015601145518a75039e522a045cafd15e23f7c474886f11ce22144758a8d15ce01fc37485a70aa61d9c574868109a60f2c232850d0a12036c07189bb01162f5444f408b8aee2be42db817909e203045768af709ca1594305407f80da022c57486630f6224fc7ef406f86ea00e44b680e115ce0dfc546838315fa0dec55885bd00de01fc1da82a315460254036808b02de2ba433184d3018629a406585c70baa17442eb8aed15ee2bfc27280af11e61c8a065c5ab0ece227c41d88eb10da20fc2348afb079215a428e40c386ea0384573803912da02540458ae909a60e0c57e837f151a198c2d5816b00fe0a8c55183b500de1d9c1b083b9019602ac44f819925c623ac2ef8aff04de1ce204ac3b906ea00e44b6837f151a01fc1518aa325ae2bb409583b500de0e0c57e837b15620f0404a80a701a902561b084eb01862ba447585ab0cc6025203fc5bd06ea00e44b683c1077201fc2e380e502562bb4272937d06be02b42af81f481cb01fc2f885ed06ea) (ReplayFast.packedGroup 6 0x2b344b0878b1575037e5288ac712be2adc04b82aa81130ea421c869b0e4a1dac5648ad103b60ad41d4835d06c21c9421c829515560c8c06f872915660e1c2aa869b159e177407e929f02fe04c40a9811d142a296429f87f1008e2af44b185a50111054e0ad84c481bf03f408a89b9098a054c504813d01bd05fe55580fd039a477c1fd8ab5142a18843b6817f0de62b2a2b1c7270c1d01be38b806f0ac6046250ac115236e04720b3c0f902e6059c2cb476b8ed61d9c3b48b0e8227157c0894a1194222afc56186e31589284650a8a111609285637386e9161128463728b06941f02f400c9204885b15fc21684fc8a43148445246358c6a4aba506cf5d0daa3db2505c6cb0daa3d7a39ec73d0c39280625089748627326c1898c9c93ff062c4feccd50d96334a4fdd15907f6179c054948293f300843c049f5831627ce66989f1831627b63678cca91f7334c3668cd68e73062c47d86171989156e28f855a866f1b5c687418b8da2530a0a4c0250e7103ce0c58702814b04b42f380530582029410a83bb066e052407949e7825a278e8ff81ff13a9154607b80f3261a15424efc2fb13bd278613e869693bf0d2413f49dd868657224ecd2a5249e556a4ebc2c903ad2756029804d014e0adc85349d3804a128488c953a8217060c291810a93a31024914417f864605fa4e7c40923b527360c08568939702ec04849c98fce202c9ae88f10cf1271e22e953526b92716a57949e9383427c8dc453f87f614fa4dec337132d023604691a88f771eec0b0925d076126ee23182410dea4cba4dac6490c2245824d9c5c303bd26c620992b4935f09c480749ad847641024d5c60d232526a630992cf0c125862235c3e508d5269e39f867c934b11840b0800d29790fe6200848d07f1268e0f881d493431b3c772499f8d9e31ba4ced17b0141266e4cd899d153a1ba4550499d8dce1b9454f499b950a2a0c3718a80932318142b2923121ad247648e8ea8930b217478e4975804248324b8c6cf1e3525b6a188f18924324846d549558012003c5f14953aac23a1a49fc41f2a01065693981950bd20ffa492c33d25d12466a7d8f1a8b03160479185831e1516062bf85811e2d245e9f88d42922757aca304911824a5072449c2771125242636e95c68f1b1b443c648f787760872479c7311f9d08be1c1822e91df49d436083fa91db1cb47e748eb9fe61de47f394a691c70794b0748db8dba505246ccf5300d23ada469c1ed002623467fa945691431b3c7b7489f8dae3d82449c0212a991ff61fd83ff0ac2224c2a288370ffa50a2449c6030bc617649d4942891231d1c950488b893a0f3c442d0f12119220e308939c8b1f54dc3ed88371182163c1af487b868620ca43cc237232d21c6230800d0a3521b63678f5290bf1b3ca6d485d8472177a42cc49d0bbd213ea4c8eee9067183441946278482189a41fc6dd28d520ee1a185731181039e8c087b701cd20cea9687512a622302362c67f0f9918fe362863e905b118c8c148278a7a4944466812d0bd2023a40ac27d2a2d204eb0e811c85570aac0398924835b17840d6481198fa08dc696446ba676108c3fd846b07f51fee880916e8ff31174aa74187833e061a045c54b0115161e00c960885ff0e1c17f4557801e161a071c55701c51436012850c890f002c24340df8aae037a267c49d099d036632b80d883a3008c0e847c58c92586a2d7c7c522810e662d8909886df0dbc2d7432f865e0e621f2c42307c91f2e00892c08213186c08447a380461e8a2ebc61b0f950e5e2eb839687cf184c1f347dd802e25c2086c5b302190486328812085030a0470e47db89760fea3ecc00d13bd1f5e11c92388fab002c9eb47078e0e178c38247cba49611fc12c936f261e032c83a87c489df0d24167404989de0124aef47c9a4fa077a3e3c27109324e1482784468f8b1e6c30d90c327064c1434086830c92032a305c60b27050e26031804f00ba47c2152c01704721f9c405900d037a089c1128325054a0b5416d838910651f0e36e8e9a81a713bc06947b38dba3c9a3d8c01d29f91ebe1209102842f087410b833103c51eb66218d4b017a334a17fc2c705fd0e9e1d383a102291e9e2f085e30d511e961a486888f1b1b5c6ed474b8e96013a3c5c0970b391e1e05e80050eeb118c876477189c61aa23b2c7512541120e3688bfe85bb0b7424147618ac213bc1af475f98ee1b44640475d8056213a2e5c5cb1e6d1d6e00b94468187156406145318a620d7a1d5c5e50a8a0eac382474b86be15943a547598b8e14142838eee8e97035406982c10f4d167e39f872c8117167c045474981aa013a39dc6cf1a1d1ce624c91da8c4708dc311459d80e619842ce45af843216bc3eb47238dba35ba38fc2fb05fa254a38cce1505f637ca389c70f0e2337ec3678df28e1f1b74a6c46fd8dba55ca1acc39b08360d6237dd38d1a65164e2c9835e8df31b7477a46f187520e6c396439f8bc60e7a377c7310bba1cb2369c39b0ec91b1ea128c628d7b1b74662439986e20e6440a816311291ad62d985d906bd1a7e36b8efe88eb169c23a44d9855a136435a469d886641e40bb821301de0152345c57f267118f69b28311280e18f4aad467f861a0c1c1ae467b84fa0762339c4710c2e425c18d466f893a462c946466d803e102424b91da8cd70d541ae46639162)) (q (ReplayFast.packedGroup 6 0x1c44e281790252211442587990d9e319471d87bb1b9505e630f94f71eb502761af848b0bb2115201bc4b307f658142b08653208e00dc2ca83db0c2e4b4422a8755106100de25983fb208e00dc10586c900d2017401c806702f202741fd840102fe1b5410d417f830e1cec45081a10a061b3c723817f1dd1061e76b8cff1ec2374472081871f99097628391768437561410d800d002236d210dc21b0d963d7a10dc3d3108a1e643658ed51b9e3fbc71f41878a0e05fe11d917682f300dc10584b307f658142b0806900ba00e4033865300c6115c22a85910b1a1d840bc835f09da109c41b86a50e2a09944ff809d08c605fc0c386cf189d061e23186d51d72356c6de93870032454c405417f98923d7c7198f611aa63d646da81610e1a02f4493409d813a0366a7c8fc0813b1b3c36a8fd880e3243c0388f5b0a0a3da2038c50327d500de82384b307f658142b0851f080201a402e803900ce194c031861d0cb603644fa85730b2211441cc858d0ec205e41af809d099213b421388370d721a9435087150466097413292c305664b541b083bf06f204ec10e8187006e02ac0bf40379b1a00dc4a488cb0436248c4f280711299086e9ae87e10f22344c00c92b4806f02746c6861d0cb600dc49181a9037a19d43f14037843601c401b88cb1409086e4b58979127a086c4bd403780e200dc4c94187830e0a6446581a9124626fc01b897685332ae45268abb155a086e1c582ae83530c9c1ee418794f229cc4a5892307ba02f4689415b9d623b447288e232a3a3662090d217270d00e6259812100d2018c32983fb08aa16342c896050ac20d7c27686a10eae1a9401c841d084a20dc2a1806725861ca4307872506061a0421c8299078a0a8402e841b0352109c10d95910ec2100406d871d087e0c5408a80ef0b52061c190815b05710dbe00880191059056e367815b0d963f0c6b98c6b066f08ec23190b285731b3c7408c2d1dae3a8415c8ece86431bf44f6418787f610040c3833719a5061e0c3832106de3a647988ee31fb2277c6bc436f847623647418d3b0022008c41643219c4a08ec7224187864243f40c3807113de0dbc54b418792b624b44a8895d0646061a190c9eb13d2270c4fb89db0642061a239c473001e001460f4473996200245f24439850e4a741ae82eb0c390c0e18193728243017409043b38d9e1b5477443958d9e34ea1c3c6dd1d510bfe00b800b18410b9e74d8d3d04e23a1216fc1f10c55056e7778f5f18923d8474782b91eb104be19c9388824304bc09080390966019cb02815b27820e54121412f807212cc033865307fe14cc03f80690fe216fc395812f0e610b1e7278cbb1a6a53fc61442ad803240a2097c757239504a63ee83d2812f28d44ab8a9b1532175404b8128824300e425980670ca64c5c02e83fb2c0a1fc42b084e70846056c090835f08e617041d980f5025a150a090c5ff02421e9c2f1824309161aec338872f0672265a01cc4b3025e0ee41e083bf055a03dc07c936b06ea0e0c0b9806900720fec3f884e70e5e1d541af407f87f60ffc29c807e807312cc9b5865300c611542c883fb2c0a0d7c2768427106e1a9435090571cde0a6401c81e0855b12cc32991dd07f6056c22a85990b62107428942ab8556503477742ab8dba227a0bfc06309a2149c1ea884b108e21f42fb817f09fa3a820adc3fb07b2056a097c12f0966194c1fd82ab0b2a0f642cc42ab825e12cc8ee865302b611542d8851282ff1b74ac78c2c82cf08ec11c8cb082b7477484741538966194c0898973231a16642dc848a825f12cc033865301f201740be934f0b821152089c4b322d9037e00493de811307ec0fe835c80e708dc3f48785289501be21087da808f116c3344045846e1bea01cc3a908720a540a9817f00de011c2b183a908721a6c14a86870e52177439281db0e3a03f415a835d06c24a7c0e68115023a285402283eb07f61fc431c91df0096036c09781af0f2e03e40e092fd02ce05bc264843f007201cc06f80891589037e06f87370e6a169c56340df91c223a44398685055629fc32f8ac080e724c45268a2b00e627d201cc76b06c2037c19482e7103e2094410882310e620a434288e70226056c01c82ad05fe298452d8a5d0b4a1cda156ca6d14d2197c516403986c20aac15682ff071e00e41588834855b2a1c56e865f15b1056e0ad82ab12ca0bfc4b442ab8baa128a0adc93505fe24ca089c19f034a17cc251893a81bf044c4a2819f01bd044e3d68113058e2b6c5448ad714be1674571411394d600e45778aeb0f162a3a06fc95b12ce25bc4bf82ad05bd01be1d48439052a17740ed806e808f0ea421c82950bba076c023806f82a616c408e8113142a203c8cc8512808f076c03783a908721a6c14a87290bba1c9407e82b506ba0d8494f81cd008e056c06f417f83b6177494f83a908720a540adc04902b5037e3b5817f05561ba45798adf1616037c4bd42ab8ed62b945878b011302037e18f80de82ff1b9c372832912fa2bd45708b0d01bf0bfc0d282b1070e20aa023d29f03b60ea421c82950bba011c06f91df02b70fec0a98a1481bf0ea421c829503b6054c08a404781ee076c037929f0e4a28440448563075210e434d82950d0e177438e82b506ba0d84098812d02a6047450a853f0fe218e4023821d0382266c06f86e314ae) (q (ReplayFast.packedGroup 6 0x21068b5822306923c9a41dc1ed05bd20e616a8726906f1b3c7c48ec104723b04a238d64906b07b44d74143828601f2418c6dd198d20b611b901a905750041534829801e51d2412c023135d208e00b8eee90433c646658d430fe23a82408ccfb1da61fc46b747d98dae35ca3adc023230d1d0e7828f8b1ac6277c75f42a78cae0a9c307442f8a0e1f6214cc2992b710a9e3ad842f2806017415343dd83d6174caf642a780c60a9c03483dc8dc71b4467e46a585aa189a1eec6110c26187c34381cd07ba3ac4a69829b197e097c231811314f6113c1fd9317080242b461642a78c22184c30f805d054d155e78d86e318750a9e10f83270d4a1d0c15382c919963c7c78d85571ddd1d0e6b88d6d1aa631f42abc6e10dbe155a352d01b10061f7c3528807294910be3ad940300c620449fa805d04fa008c217921b0fe61d0c0348cbe885f09f4031813d19ee003c78c910f0bba383417a82fb1f765564217481180c620846b584c700ba2042410c27300ba008c494881f19ed1a9600786a4903f1fc44fa46a5846e1a940de480f802e003c65d47bb846e131a3adc7bb280600dc407803700c635bc44b86130c223d743ad8fbe901308e4a23475b84721d6a3ddc7bb280600dc0318809101f01a476948099ade1fc402e8cfa8fe3003c11b81d08f773df401b8fb68f63125c88384fb20711eb60f9899486b70d6c11841f588d64cec30b81f48ceb035c33a479d924a08723cbc40f02911e2e11c94a8816f4ddc1889251085e17a405b432d88460fec99d83e7025a013c196853909ca064a0c3c45b030d1dfe4359614840b0a14102476f8c2241420a9c7db2b26054c875476d846643a23b1c2b30ec51dae22d94cc8c6718cc0c4476188ba54ca0fac65503e9191610486448d470a3431b86550d4618cc3074755801207cc00c8ff68e87003cb1b46fba8561bea39dc7ed1fd21d44328802b203a4e1417a8265209243fc35440df803a037a39bc47f21851cd63688e3e8e5f09040bc47298472131a393c01d063118d611b8178811f14f4aaf8635268e54b4098808f07251c969a594c8898f07b4139901b100a200c3f687df098e486a27bc4f7117518d629e955f104e4b9a184c53d26ca276493883090c690a9648f884905491c5e13984970429197e22d865e8e2b07b4386c7811fee1fcc4eb46fba8d238fa379c6110ea21adc4c48983091a09948ec880510c608a441d844a8ddb09c481946e585aa3fda371c23904e2550c80f91028d9b1ddc10ac8b72bb1029610a85692182179405246b9846e17e2352d01f20351a6e3bf81d48d0b2564a9e89b48d03116c35846759c861b6c7154671882600748c1466988ba531232fd34b030d18fe22e90d28c771b4471042178502085a31cc11525860462318c61b04a21d0c8a0453b8bae192493f439d873a4e0a0b5c12d2182015c1c681150a7605aa30ec67f06ba49bc0f1453788460ff43fd8537102d0b0621182c08bff020c2f345f7894209f43ae42c59072498a040c213262e02048d1887701520b1210ac5e7042a4562160c5e722b217dc10ac2c1066208522fbd0c10ad214e405245f3802a4e9a2f1c4092241177601195d28bb338dc71444179096105a059c53d24a2209c05988cc8bab0ba495c45b18c2e26a22d4c011105916461af84ad084e0fea2c6c40705c1114634886ed0c510276246809c8863108c252424d8b221634126845107c50936218824c8b4f00744d143d18b4e459427b84fb235a0f422d3c84d10a2210443283d109f211222ced37f009d158e2b58567009d05f62e0808702f9157e20381488aab2fb4625845d18b514fe11b800f239914ce2f0835e8a6300ac815901c8a0b08e411b8cce89db1b346d54117811e045a26fd5e91e451316015840f20761ec2259c4610476443400787e70ef61e74434807d02861122255cd9900263942251c025279d122e30b90750b5d11e6aa1901f22590d96326836487070e0cb1044558f42028221cc10308464cec1f084ab210e0e22217c53d02391096276831a883719343b743f7a706237c22687ff0ace10ea1f0c103267612c425583f703260f8a1eec687133209f49ca43db8bfe180428b4333866604721ccc27313590d8646b837904c10c9e1938cf9046e39ca193c23b022632ca190c5610abe264218ac47927050c0e84992cd25290ae6303860905710b7e11c85fc8573145c15c40978472025a15cc41d05720f82163c41d07c60ae626f916e856714dc29842af9f863f243568fba85431084309863e85332e8c0ea424d885e0d7a10dc34d24762024ae441b588ee10bc87141a1849a45020c3c86b1096112427c8fec82ff148c8004179801206d20b3c6d91df504be006800f000a300a069c0f9025e03d201bc0d3006e57a20adc011002a323a0a9c63b2c1904860088463024104a600b95528227090411c8cbe81a700dca31409d8f6242fc16f409783e61dea01cc019125100de03186530966019c01c805d2c0a01a401b811312e6054c1fd8561231a02742c6845508ae16fc82393af262e13c41fd80d30c3e100434383eb0c62185439587310d4a097c971834304ca05e40bf815b02520b1c1148167012e202c40189230f3a1f7c45781bd0cd21ba46708d59225e313a04bc167012e4104158895682b721147f3822901561b540ad8cbe82f3185430f840113ea) (ReplayFast.packedGroup 6 0x23c2f88f6e8547008c83682a30d9e3d944698ef6854736746db8dbb03da1b92135d4dd1dd903de2c38793256d01e64fa8079083204f416e845d01ee09ac16c8d431ada09040bc8bfb05b6009c15142db873e000a16cc26b08ba036c38e80232c6e1d6c45982d928ca090402386e90c4d0b667e0845d2306154c12080471fe60b161b5847484d7117409e851b0046007401386d50dba353468f882717e503de22e80f704d64fd2151cd2501661f62135c45d01ee196c01196370eb6000c3c191830fce1fcc455878f10d610041db906d05da50640f6921b08220a8c806827904d60b5416c82db0dce2e6c5cb82c50c510bb6b1b87f3039a3ee478f920b0c5a384c0528c6882fb1b4478e40f7827a07342bf86cf0632146c00e80271ffa13fc6a58bff1a4e02cc09688e51afa03dc1218173269e05f417d82ed15a90c66011851a85bb0114acb81a5808a549a0b0c6cf1f4901e602280790046058468c8c7d1ace4bd46b84161804627d40b0857f08ba21cc68e4161808a547a03cc7b513ea0114217878310d65854022842f08ba461c8c180030f2a1e043f3857b0aea227c0b092f500f2069426d855317960b7444c885b0631227ea2e8da2885f370c2178f948f6b011446587b50efe27d23dac8ff00061ed4a94889e8eff1e0c3bf48cb808a15fc47f857f00061ed427c889f8d9e371c48a80e88833106401194091abd1066022878310d6227c4658ce52c2a3dc218cc31905461062465c8310f0621acb0a93ee913f0114a01857f27dd21ce2818ffc8beb117428190d2808b17d402293fb008a17d472b48578046001405e840f03e20102423c2d51da920464048f1a901b411c76946f584821bd43d7404580ce17d40228735008a17d4715438f9e0630dc7828239003a07ac881880d03a908d61398023288e1d7cae689af0eee54e42ee8235071e22fc0f4902726a241ac05047f18476406a3e1c6d51d550e1e36783868beb1b7403385f52a211d7e0118271202117d636e85f4894f12844e984a710ad1ce6250827d2226414c17a89cc8c5b008c0f889b08beb0114a764531825e2f7c0038c848a530bf429485308bdb004c6d144d1a71e18b2147c1eb051e440a258d21b2a863c92218c0172931011602e804487c3141466684c719a10a9e3718cca808b018c03482a7005610c4022875f07c2003c3c087e7292e35143688d7687c334cc63a8d39001e07b49c68ff6815b525c0078ff4808b10c4153802b008a0f841388829015a486c3f78fe710420d2481b43e1997e003c1f0881083771c54759404588620114153802b0bea06ec13884d1290e486c3f78fe72a861ce482386dd199e17b466841bb854e011421885f511fa003cb1b87e70f8607b499781bb0962185c48d47c380563a8c25886171dba1a9476d45f58f861af4138800f0fe208dcb1b8ef1101617d2420c1ed265d12c60079047096110c632b80450862456c9e8482d97e61ebc6a344318cae456c218482b8daa3352218c04512060a9c21884d184e200ac4944431808a13441f7c65722b50eb636a8ee6872b30b463395b918c9088e3688fb8808b01a402283951056088c00b82a70056208436887810fce1fcc405882d0862541c1d690471f6d088e4158395008a0a9c00b8223104209c44ef83ef03da3eea416cd6b292e31f2415c395008a005c15383e1002e20467508ed71a6e3b3c17d81ed2b750f8669b8ecf075b07b401587772a721cec4084395808a0a9c01586570c1e41b4aa4801727ea1e0440587f304e210c4aa1946484471f646a14045802e0a9c015878126961f9c42583ad044601141ca949725323202022c0170f021f9c63a8d3903da0a8c022910c84470eb4153801700561e0440587f3044606ac0f683e10d9e10c482343e184e2210411b8d032a0e3332111c223075a0a9c00b934b109600ac3bb83e10dba4a6475143e19dba0f8428ac1ed0e7512c636783e1913e3b72111c3ad054e005c9a583e1002e00ac3c0880b0fe606ac13881ed0daa3cac6838349046e088a1f0c84b054e0f84280838687c31b544959120875b4fc430f82a7002e00ac3c0880b0fe6195c1d6860e87bf1b5479943ad8d9e005c00189c50862330cab784630482366c1cfcff305a216b2153c069054d0e5636e8d44871308e40bc42a780ba20ac153813d00c60e541cf8017001e00241d683df071214521efc847103e31e21d6c0090026003c1ef84690c262f6c1d6916c87bf003c00b86bc873f018c153839f07be0074011851c873f0e544158063006e0a9c1ef8023073e1b3c6bd8c810f7635da1cfc42b0d9e008c0138d2726ca1b546be4389806e195c235859508d2108c99d83fb071212c42278453094a493c1f0843901621cac39889c12ab60e7a1efc3df054e20ac031878110161fcc1ca80370d9e20b46bd93971aed20b644b843184e2550c90d89c487bf0a9c4158781072a202c03180370d9e0f7c6bd882d19010f7e32b861f101609c4aa183b3938a183a1cac82b072a003c0098009101e321c5f0846b08620f7c1f04395854e20ac0318395006e1b3c6198d3b07ba3b921cac063054e0e54153882b0766018c01b878103da1f9c0dc8ff70d9e21cc44fd5391dc921ce0228c74872b008c1ca43b3abee4c5c246842b00c600dc1d993650d9e34ec772946d1bd5213636a8c70908f337475988291aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3734052920b1c210c8e7db827d251a1a4c050857b0aea0caa18ccf1d2a723c6211ec02b0eee1bac38e8ecf0a2a0c62045d597262a147c01587770fda126416e95490cb2022c824927105ea3f8413281890c5e183a045c02b09320b74aa4865922b6187c98a851f269622fc191808b047a17740bec17d1f8d08f617a82f90e1238443a389e081170524015849905ba552430f865922b60c8c11e93150a3e4d2c425886b0dd604f407e839f05ea17745e28bc31eba3efc201844301163fb21cfc70925c6047211ec611047a5602191c149262a15340158777204e4d2c45f886b09323bbc78e827d0e4a4a3434980a108b2116c2bd832a8633052498a854d00561ddc813934b117e12647699337299e09f418c430988023c6420780a518750bb603a8045048e565c24c802b0eee4c540a487ed08020c2417683230dae3c6437b9426864700ac3bb87ed039a3eec79091fd284e482c4698c6b0e3202946e842eda6960bb432c886b22b625cc1918fc30d023d82191c86b0d621b5c78d845b1ddd0c2601587770fda409c98a84990e3a0c8c184827d2afd0c8e98a81490a9a00ac3bb9027269622fc43584991f9209f4392928d0633028c34b84d30aea1352184c51f00560fac7f080a305ea408c38f42ed80561264ac382dd84e240e43af81450d110b6e0f6802b243613143ae87f3185a147c3d4820f11990a8e328915a853309f424c8fe90fda22dc45292472031091e12393f084f33c3428a8f10848f011403a85712a4d08f6a1f88bd00561ddc250827d0bba441c8ec82f50a3e1aac34a870882971b5436e8f1481c31264af2407580ea03849fa407581c201d40a5823c847f09c401187f3101612c211ec05b0046552413887a5102106ee3c288d4834b372c14c8dcc8297038403a906d00b6008c0a582710f4a20d478c414b80463a8476781ed108e3fda081c6d11ad103869f8807501c2052c0d2805b00461e0c435877d0fa21e04455880b0fe61f9c02282470aba06ec15194452bca1234248849b0a36117c08185cf037208f411f86612bee486c38a86290c56075c13c8b8f0ab20c8c41e42a380460a8a0ddc045048e008c3c1886b0f02202c16d9003288a06ec74d42db80461e043f982a3854609c490d87a51e490a8e76d87151d49091e011878110161fcc12394451d8a07b47fb8ecb1d3d091e0118ec72a5e3e6a0d2c05b106d052e011878310d6011430f814b034a0f3c12382a32006526a151c6cf1fae271482342478d3246220a6c6d51d99052e011878310d61e040a58613029a0f3c828861300461e0440590471f0e511475f414d90163dd4a2290511d75052e011878310d64fbc36e8eeb20063c0a070c07520da038402d838681c3008c3c087f304e21e9490d943080f31b447d74075808a01e416d807501c2357c6b38d6d18fa052c5fd842308d235ac0f6932f0fce0fec434848d1161052e3978c7c81c301d416d8079008a008c070814b029a091c665871519ed091e011824708c21bd41518c630e2a30ea151c2410f02000c3f38795265e01ec0f29234848f3e3c0f68ff5265d05360118f1b1f6a07b47fb82d51f81052e3098469029605346658be90e4e0b5467e414d8482053423086f528ea566a0a6c17918ad052e67c947520a23b42070cce51efe09040118eff048e3fca03ac2db00f2011403a80e10296547c151814d2b450a8e36e8d46829b0904230939910c21e543ef807b037202ec0f290d117f9052e234814b003a14720a5c7811016052c63b8c7f22b6540c32c8c7482971e043f384690dba20b2070cd5d18f63584230824129e605e4013939917ee348c43087950fbe3fc403d932f1a2e02ec0f2914680eb0b6c03c804500461e043c187f310d60b74176807501c25794246810302961c54a44414b9a0a333441c8bea81c3008c6768cc9054607b490585f119e232741848cf480eb008c3c1886b0efa1f443c087f30fce03842bf882929e60c64328839f03da486c0dc8ff704ca08cc48d82310686052c0a68075013611121cfcf250da23f4a184c309208d0c6601194f30f0621ac1e782fb8dba3cba070c02305460bec0708241265e3fcc0f68f9f05aa3c32070c0e11e1e3e6c823830924163822151c3c92a72217c15142fb9f4621047ce42ed80461e0440587e708d20bb417d915b0cb219446608d092a06334217dc4690c26008c17d915b105253cc32c86511dc10bee8238fa30f5e3172176c0230f0621ac1e783dd27c90b7601182db00f2011416e82ed198e1c5467342ed80461e043f382ed29e65492176cf7510823dca16ec0230f0621ac30982ed079e20c482382dc85db338c7ba8efd0d4a3de216ecf7729e63e1a16dd06f00f10386b1b87f3004653ac16d86d705aa03847d042db9f3e3ebc0f685f0854754e41ee82a318b20b661f28536854754e478695cf1f41023e61c86d718c101e60228079011e0a8c7a28cdb1e96354c7ad84610dea312412080232c6e000c3f38795265e01ec0f281ed017621dc7ac42a38d7a0a8c6a88d5708c20904a79939902f2009c4308bf51a421e543ef8ff100fa06f468a815f05a258aa151c023054653cca7142a380463d3c1208ff31ea60b54776408f80f24ffc03c93d100f2011401196370f061fcc4358f4904d60f3c151906d011e1b3c7b28ef72416380a047c13d0d9e3d9477b8f6b03da) (ReplayFast.packedGroup 6 0x332a052c65922b5023e03c807500120294a0880a500f201d40098017000201140a2818d011e12640a6827113be0d240f38229206215ec2ba88051016115c3f6819f1186486c6e4414d80f251c4052408f808a01d40098079014a005c0a2818d0002023ca388271069208a440287ed24361b44a519046811f005c0098145000205340c2808f04e20d2411488050fda486c3688fb9034b11a47c1408f827a3af476b8ed3104e023a0c6c13d1b863b0c11f834907d609fc17a82f91c0e09ac2538f92828b000409e81cd1e963ac48c28db513be0d242a78f6104fe08a470082f5100a209c2b49027031a083a052c07900ea002461d804500ea01e40f4801300023c2c0528ea104e2079c2bd85750532368a052c07903d2011403a88231e160694151813d014a09c40f381d904e2126400088530f52229405181450dee09fa052c49907d601140e684ab1d9e07b42948de904d6029417a8401203a40940db41a5808a01d403c81e910463c2c00081a504f209c40f3857b0aea17b414cc19f03b31fcc40581d90355067e24c88530f5221a445281b712ea028c358851f09a615340c0819f111a23345ac427980f23a820ecc1b3044906960228f0b0932073413c81a5053209c40ec8f1d1be60c2439c42999da63b3c13e85ef05b637a20d2c013000212ac6e481ed20de069213cc4991186115c223886305323c720f4c07900ea002409e882303d230ec009804504f2368c164842323320fec035933b096e45e41af819306310b2675e8f7d03da0b7c8378f7e84f311a477f423f9ee23b0c23483dd1f1e20ec7c841e9808a01d403c8823001230ec09e81cd029a08fc0478f811da611a41ee8fb710763efa047c13d0012023c000827d093a07a44ba904b204e1fbc40288632412486c22381b308ae45ac4618ece847f01ac11f82c11dfd061609e818504f238447c08ed305fa0f741388bcd04723efa13cc13d093a19ec0f4ce051bd211a41ee8e0d0e52383a0c2c1cd00d608fc160869e829b004c000813d095636fc23483dd1b9207b40d2408f9ee2315c7c98ec308d20f747c787291f2101e603a800f00f21b740a640798dba01d403c81e90afe079c0bf86d5030a01140478009002604f413c82c927aa0b74613427984f230c20f3c49904e2079a16ec49907d601140e6826b00d60bd411f80a5080206dc889885504e240b4a138ea285930fac6d69623048d09e62bf817f008a07346d48df9093204f4035823f014a10040db885110ca57920f4c6dd03d2011403a800f00b633220f4c6dd03d109ae32890c10ad201ac8bc92e30bca06644a083bb22b64a820f4c04500ea01e404781e90daa3a7c32886871e2a456c83782791e1e2014a224247a08e586426685b0847f230c21985fe83d3011403a8079001230e40228e9f03d2135c00084a10bee0fd40d988511fce45aa0f4c0451e22148c28f82710026000402284a11b4237c446690c103020bd488f41e783f2112c0d988630fda06aa03cc07500f21b74007814d8d9e016c66940958ea21944460808b8e5a16d43a2407980f2022c03a8045012a0534ae186dd208e41bc3a88651027a0734a91823f10d24e64af28457091a1aa436485b106b20f8c98d88c0829b50042bf80090026005c000839f0dba411c09e81cd186a3bc46ce82e7104e486c4198ded0fe60d0c3e995c8812b022c328807522b6023e36e843080f301d4007804500f2016c4804079811601d40048017027a01140e6808f012a21b403c906f208e2314211883306b20624a7892fe80f3022c0228075011e005c0098009001e0734164956313be01e204ac0171e860c0430b9046811f002400b8045011e091c00b826a811f19448ad8f42811701d4045808f030a003c02d8cd10da23432047c04500b6003c47f408b80ea005c022808f011605340c289a10df241bc04a87b2829b0024009801703ce053483783e502c1079e00b8eaf1d7641bc176408b8012005c022808b030a079c16e906d03d1022e0048013002e022c0a693ef048f11a4462414d827a3bb47a88f43188e36cc7f288271bfd023e03a8009002e04f40228247011e06143a183ad141a21341ee8fd5012b07b416f82fa811f091c00b813d008a053419183b7011e02541f2c2df03da53a2047c009011e0f76211924b00d50ede7bd89df1df9091e004800f002e01140a5857f073e06143a181e7048e462423481e908fe2fba0c2c6dd03090e7e00b940e86473bb44ef8f54863311f41f143019ee63aec41d8f7485db00240008ec51d9230ac763827d23564de216ec57f0012005c13894450472202c0fc8869091a4e6422b82dd262e462462642dd9e8e230c62a42c99d7630ac7578cbd1b2e108c160933b22f20562123c271047207e424686d51f164c5c63841e99ece31b42348f8683cf3afc75a8469186106162bf8009001e00041e7827d093a1e8c4318183030a409c3f688b70142482480c869309ba07a40f380c50daa0c043d5423d808a052a04ac6d51f4d022e75d8c2b08d23aba03ac24727ea0bb403a8045048e565c24c802b07d61ddc98a82dd0fda147c045823d0cb20b243a8904924e20bd47f0826503121aa42718095097e176c9d742c98292100498a854d00561ddc813934b117e21ac24c8319073e3edc191827d0bba46841648ff2873f00ac3bb87ed039a47f4a9c88d318ce)) (q (ReplayFast.packedGroup 6 0x11e03a805f008d0b16aaa94e4846b0e1caa441b188ba00ac9a5918710d6069627c9614830b015c662414da30e446c1ac884a8287015c65f406f80ae323a023c047046a01d40078057054d011e03a806100de00ac0238235008a1bec03a81430f021fcc405814d058a06c41518f1c829b3a840a68c2c828700ac461805708ae4d2c3c0800310d6202c3ca81850e4a06942248143054d0696309880c830b3b0c67583091e15050e11b8143044d01be37d8075046a011c0d2818506460c7c00e8c5300de319a18fc36b0f02202ca81906d1efe01bc18f436b9dfe01bc78e43239d7a01bc7694185830a0074a0941858f021fcc40582c51d42061461642c583aa541c0f58c3a834b11a477f86d10349011e02381cf80c201d20bcc0571995011e0bc82350df6011c75881b11ddd011e02286fb046a05e4acb802b0e3a1e0445982c52a9206c478d823927860c8c36f8046836300ac3c0881b10161e94386942d039e06c427743238f0621ac3c088b31016116ca818239278649b48c1844917362e5c023836b092a123c2028575240d0c7e78e95031f7d0b1601587770c225524ac487170de605f20ddca0b1ec105e603a806106460b1418f823527fe01d411a86fb0376504c00e87db08021e0c0bc918311aa08cc22b845d136a015c67c41bb8376007483687810f06202c46a8ed11f7e541c78d41bba0da31940dd8394858b08d49ff807500c20b12191c23528050b1603a86fb063e08d41628323262e10ac02b848d071e0d24836832720b2116caa5438f997e11748cd80270dae37a49b28ed6864708d4aa342c5863e0c8c98b848d00ea015caca86fb046a0b141c4cf1d199609cc22e823722e10b1638e8cbf20da117421a8ed12a66235408987e711661f2c3cf8807008e1b842a98ff105890d663f487852b810c8e11a8efe863f0c7c022823529ad0c7e11a80451e1508d636e8234861308dca16423580ea08d4176c00f05bf015ca444235808a1bec1768235269621ac16f861329d64e640db84571186411c620906f07123cba16fd4eb00561e04405934b10d615fc81c9399036e1b54147848d08ae3bd477c831f0ca21d4477986a9047243a211ac0450df60bb403a823506460f241f3830906b2194416f4323808a01d437d82ed29d60e3c1cf950d00ae1f6c2008323198a18d461a43238afe402436794231e620074191439f80ea5654a86438f808a01d437d82ed29d60e3c02b831919a218d462043198afe0c6461a836917c50e3e176804500ea1bec11a94eb0afe543498b842b091a02a436790390bce009c6fd4235846a184c184904706b315fc1ac838f003a0c6481c919d1e090e3e2b68c3686b311a446180571e0a115c6639399046e0d62184cefd08d2108461c87db06323c4211ad4eb293208d42bf838f2ad63ff422e8309073e0074393832312190e7e8368c3e8613015c184438f8a06171a11ac235071e30d418c8ef4871f083c18c8c050a0641b4ab58c3e846b15fc1c78eeb1dea4c5c02b8273091a08d4662438f8afe015c184845d06d23ff42818da886133224663850306110da611b961506b3401480d43238afe1e0481c851b1016123422b831e851f15fc147431fa4921db44da4319803a07ac34d43098856405428f842c851f00ac147851b079613da180c05719910bee02b8cb885f3015c64442ed80ea0b96030952285bf456c775428f80564d2c81c887f109613f41f6912084ff0114a7541b3802e003c66d407584fe06cc03a86fb051e016400786e285bb1bec16dc06528e10b2602c880e857b0f9c6e7427f8366076413f81b329a201d4152c0650df50a3e36e81b284ff06cc13dc27100461a2416695d083d34c5c21585e72906456207dc2d1023e03ea0d9c917008a01d437d81e904f6003c13f828f00b206ca14cd047188106ce00781b3103e33320d9c95504e2003c461846908ae331c3e38499036645c2147c059199109fe02c800f00ca32e213dc00f002e016466242798d9e3f4a136c6510ea2229c460426b80ca548a0f4c91703d201d437d826b00ca0164410426b80ea1bec135806503da008c4d7952284d707a4a19423f8daa3caa11ac23703f107a603a86fb00ca07a204ac6510ea2546404a41e9846a194483681e900ea1c7411f8b31166634cc6a38d4b22b6350c1358d3c847f41b413c906d047d08d683681e9008a01d437d826d07d64b7403282351a9234cc6a38273047224e4147845708b62fcc4618d3c846b08d413cc8111d4108d613c8809046a3cba13cd61100563a9c752865f1d36184c366426d80ea1bec032906d03d209b46a48d3f1a66351c13982392a86202c40187df22062fcc234953f1a7909b60f4906d008a01d437d9611047e09e478d8ea10aae11a413642799e064b7474e8939071e115c22d88c31dd509b6a22880b262e0164246953f057a331211fc23f2a4509ae28082a4847f2024a7d422980ca3a82107c6cf1e6d07a602294e483cf48041cb41d98dba4fca0ebc1ed0afe1e043bc8ff720721f9c3f988ab0f9e1b5436781b92436075c2ae836904f609b4346831f0c5218ac3b48559111106de24b95e4833f411c77a418d893a111a0c2c1eb003a1c320a6c1eb0e19023e32887510ee2062203cc3c105ca3ec203ac07527ea4fc403ac14d011e01e403a800f00b61b8a0a6c075001e01e4047814580b6) (ReplayFast.packedGroup 6 0x124400b845f08ea04f405b8429092a411ca96859110661cf41a193af0ae606b43688d432a1237ca0d6c1ad1ae1125600b813d016e12546a18df31e3a008424e90f923363a8422e8144892b005c09e80b70da235c47e38e13093a43e40108ed52336016c22e8cfc8923526c9ff4475a0da4e720d6d5091c25013e93b863700b64cac0889483035a013a239c45d0a35117eae1958888b3384c4fc8d708867004421944158466105208dc01102351116441864488871b5c497443388ba401cb0a4431924a415a1a6c34d2a7510be74d8929198910b61a4868e88331b6c36b8fb2882304140f088f723c5100e4929094862b107418a43f987f2001c0068be287f330140028c88825f14c4097800900262f6a1f6c4f5186a001c6ce43e587ca005c0058c1c87cb394c0048c3487c330f40028ccc8437160c10d43dd8fe6202cad043d3a88e453c41243b7839258d40e543ad85d242821d5c45b22e50e7e11c885887270f04488438786ba0a1c4d94365847621621acc29301110c9e29281ca813322c4230938701324692190c6d7126d0c7e435884b088e0fe41e9431984721f9c40581b911e2550a184c011136104ae158812a86030f241cf40f7802203da17ec00b0ce105ae188816a85f3087c19342a98c7a0aa2176c33d10e90b060088586856b0044ab7428f8c120c8213fc47106c909b63ee8472835b13840d642418c2a4cc211ec2b5137901160d78044844700442d641eb89c216ea0ebd2870755074e1dd8548839f002c336416d82da05720d8c6db031f1b446bf40fd85a6242a074c0e917e6008460740e98032006c68f40df88ba0f42023c0470dba01d206dc4af22dd011e023804527f102ae0ea921322f901d602293fc808f395c022c047001e011406f80750da201be02b8cfc808f01bc02280df008e088a037c0450dae01bc06f807501b6017c05540db80c23b5a055c06f01b60074015807501d202ac06f80611b323af40598c2c80df036c00e802b01d202ac0f6804501be01d436b831d027a0d24368877b046e01bc07e805719fd03f67c1805701662fa2074c0fd03da011406f807500ae327c030805f1bd21bec11b83490ef5036e38a80448157011407e80df00ea0c740f694570fca20643f18fe70fce1ee436b82d311a61c9c015818f00c2036c6f48ebd185a3b5c0a1936501d2108c055418f8692074c27740fd808a07b4852404581be01d4022800f02f1011602380df1e32011478580fd00ea073c750817903da009ca4b82370d721f9c85793270ef63c7443482fd04ca0d0c1368f2081fb03f406f8075039e3a840bc80df008e3c640f694970c461f8478e873b2b05061622e922e81fb03f406f80751dfe37cc78e955f2b05053602b8cfa81fb03f406f8075029a131c11b8178829b037c03a80611d4103f60238f1901bf1b74056c07500c201d417680df015a011c03a814d01fa21e416f40fd815a011403a8047030a03f4780818f00ae33320c7c047031e01d207ec0270ef221943c0880b01fa015c666823712524f6411382651e4e0d0c3288f41097609b43d38544830b3c3443c8300829b3a8c02b8cb9232e09048378ea481bf10c406f814d015a1b3c43c807500ae334a0a6c27f015a01d474d82fb08ba546c2808ea881bf011ca1940ad80ea018405682df00e902b60c2814d01be00ac0564185829a037c0c2807500ae32e4007831d03da00ac0eb86d506121dda0a6c0df029a061402380751d46015c666818f863a003c01594f312523c94139861724223c9a0c2c0df0056011c03a80451d3e3c3402b80ad1991053606f807504fe06c40a6818501be063c13f414d83da05341c38e9a836309fc06f80471de2063e00b828f06b21bea0a6c0170361037e03a8061008e01d40e680df001e004c004814d031e015c64c8c8905822f8a0c7c0df001e01d402b8830829b037c0078017030a01d206fc04700ea01140a69565031e07aca86906f00ae141449f80df1bea32646fb81ed098e12cc3bd8df90df60d0c2c740df8a0a14f4928955f267612341f0823d098e3cbc06f8c40847b3c9c792827308c224e20f5cdf11dfa3c3429e93652abe41bc99d84011e223c3c4c38c38831f55940a6804700ea011474f8de71d3a3a8c02b955f20de07b465c8ea7132a3a920a6c04700ea053411e940f029b063c0238075008a140c0f582f906320534a86831f00ae326218fd36524a2100424683d5108a2194af2831d80be1bea18ccdf11dfa3c349b281ed0802231c11b830085f30c7c74f41eb831e140c03a80450f86558c0a680571055053622e82370299063e0238075031e07ac11ecef11d363bac6f680572abe33143dd8ef483d7503c0c7c23d008e01d4ab282f9063e0eb401681eb063a015c4e38c990a7a557c9a38cd107260c640c786fa863b3c0418e8057198d0eb603a831f008e543402b83b703da271c64c83ad17c50ede61e8df5075b017c059431d83da117411b9497063a131c3f383431e0a21a48e088c0863f379c74e936524a2015c200848d086a32e217ccda51b3e364c0f689c705f108f611e8075008a0c7c74f423d80ea011411e8da100be37c477e80b318710e7e2e38759120d0e568378f1a871f1b74a0843878c464d7477a86d50fc21cec77c436b80ae271c665435980be01d2191c45d23350c7e02b863519910c26755873b1d4d))) (q (q (ReplayFast.packedGroup 6 0x332c261899509ca079486840eb9cae11ac2348f190846185c1fd8f1b091a1ca442e8e871a8602b60bc8083939221a4458404d809a009c30d82d90df90136013813d009a03fc211846b07fa0fec06d8061051e12e405a80a903c6433484381110a2205641f186b506ee3f3a026c027009a03fc2348423027a11ac1fe83fb0c2e123494285e12616130c02d85970c12440416384e5140627ec07790d12642493c0768159040618747e789ab06a21d1c380813f03c609941378697117a1b443d48d7112ea384a026c0ff004e11a4211813d08d60ff41fd860d0bc24c2c26184890b2e182488082c709ca280c035832d01da4344990924f02b20244101861d06e60e04479402781060134013950b015a03ac02b857f063e1f6a0a6c0450bd503ae3438e85016606bc25340b3829a394a056c083004e1f6c200950b009a3bbc743817900220314425856f08be557c6f94027809a020c07580ad00c208843678f3700c215fc1b486cf027a0bec16f801108ba585408d851b0db221ac28186d50f0a3a2c1398027270e02cc1058f3e8167369c79980b31bed0bee2bf813d05f639fc008845d0236146c28180271b261f0c0598de686d3015c2bf91ff03fe029c028831f88021b3c2198cd284430134750808301d602b41108e8702f2004418f9615086621ac200856f1be64d94ac4431f809a3c7405680811e3203ac750808304423a1c139817908ba0abc78d820b0b010abe35689ac844348648ff81ff0c32099405381791e3601440a1c401024102b604180610286013411080ad1cb63a240228f3a815b020c02680eb0286088415780570afe1b3c36c80ad1c920ac60238e60815b02b4746836919ad02b60568e8a855f393473f80452b4d088602680eb0286548c041805727f2086e83d89f4828701340a18ea100c2020a0a1c04d1e3a395c041821b262e12340a18e87008a09cc9198f228437013472b80eb01063c640ba8e8703da0daa0bac0572a81059e44295e4829b01140b3414388560824b0795e281d7213c026c6dd0099031600892c4809b013406282210106013406280610c32486407580570db6082c74b8fcb1db2130468095071fca004422e87852b6e0c7a075c20b289d0316041946b00ae01843688ed513ea39dc22e82372a665122026c083018a06bc040804d01d601840a680570db61b440ba82b12b12050c10d8cfc82eb3f14a5b9046829b018425d8f5b1d620d2436b8f612abe015c66d903f0ae6387c3fe904681d7020c062804d010203ac02b80610dae05d422d82b1055e050c10d8349029a33dc3568fe51fc6569464f41438286004446a856f22ea14f46f442af9f923b5c157839919fd0ac665b8e810437004411d960711a905d67488fbf01b233e4768845d069209cc7f290312b4a383a075c083018a013404081af1d1e3d6c7ae8f590d5a1b6c15586d11ec652d48288eb106923f9424a8fe2809b50d4075921923fe07fc30680610522029c0f08057016a013498983ff06ba421c98382eb229a0dcc1c088ec818b031407fc6d11f9e3a540228e76818b020ca85939d11de031402b80610252121407f817504360be4a16880b0f0a2354739876119f1086e12f8e511da2116c3568113152505d67388fb52a8a3b3a07fce752b7a3efa062d39d2a1639947ac8f5b1eba1ab40308eb12a0608e440188af0cca118402b8cda810703fc23a821b0106082caf54083843611d407f813d08920314ab280832ace10a4a9685910c0e15fc040813d2ac2008c23986cf2bd2334c8238833259e016c1a1848d0dda3aa2041c4292a5a164490c91ff03fe02dc89c828d03c219fc0358307076a05d48a6899705d60df44198519279a166c04185c4818b00b422f86eb09561b3c36c8d4b0d9e3a2c01184731e6e008c2bf83cf093a09f43d184cf10c60e5c81388b711ea0284349878909ba0ac406244ab827a47fc0ff80b704ca078417a820f2ace0f3c43190f7285d112607f8475043606bc69e8ef30892129ea4a819f02cd126ea4a92188893020477881af1116525413e92191d09086e23a80ff1dde350c10d861924323a1c1058f230892088478e4449893a09f4919920f1d41086e0408f19027a3c6c22d845f0852112474380230936466c78e8015002254b46d18ccb0b2202cc02d86071be63a84138821b1e46411c41992cf068612348184449810204f490c91ff03fe02dc13281e11be60bd487b88632b3a11240c684471e4615cc78e848d0ff911d636e847488e70044239447588ea03fca3584a704163f3a253c6d11ae256243688e95094e3f3c214952d0b22181c0118081035e04f42559047259e20cca5b8ed5091a0d0c22d82712061129e01186d10db602040d784af094e016c2558d011f963f147de845d093512be1a496132aae40dc2a7880b10d23f0422d926d031a12349288e10894f129c76744ab80b6414467e94b7002257c446a44a79da23b4c22d849b8d5a205224ac48d24a2380223ac6dd1f9e03fc0d78081243247fc0ff922103c20bd4132813d08be1b4421480b7060e384ca5b8d710e36116c87b8863089206342b98fc7051a0ddc93840ff81fe244c7e780ff81fe06b402295af008a516a07fc0ff035b4fe49fe40ff88be04f405b8491002e06b436e857f01fe411c4198343285e54249f840ff8afe1b3c36e801727e237ec07f8f36835b) (ReplayFast.packedGroup 6 0x50cc9f886cf08ba02a4af4820b1e6103ae0598e2700be34f40408ef1035e1b64a4a8efb033e082c0888ef28187009c101804f0106050c05940b5804e50aa059c0811c563bbc78c805900ca017c6658ea11a8611740548f1b0c3248440758f1c815309c411d8121208218942fe4083804e080c37d804f00b202a40948083016602d4061801108ba4c5c2469015026e362c0f4805f0a7a075a061d317091a117422388610f2a00442158237138e514403d40b3a62e123410f81cd1ca6331402282371df615f40fc82e704e6565477a4083815202cc06180830db20ac2041c04501061b6479641298406013c01381290df504de28187ca821b1b64086412981521b64032810d9c9a011475640c380b202d60a68cae815301647778e57199611740328ea1046e020c78c93172a661234405838922a256546a1408383da271a027c0a908460e7401386fb0152080c4a9805f00ca01642348423040611ac1fe83fb0c1a185c2f0848d04be020ca9180b523320e94027810d025204f422f40b58c2e11a42118203005a0faca4484c30d821224264860922020b1c272819921a24334375833f01de53ec230823b152229f45498a950652030a041ce5719963a840418f1a815302d409b8203004e086c110942b00b25584101921923fe02a430c82650802522409094fa844306bc24d8e84843704dc1018143804e09aca1540b5804e1bec02f8143004e1bec02c8137040602d47428b8116fe34bc7248cb5046e271c22e95330fce202c4038679044e0c94134827506c6449441786d9069d02d602c80b52b8604f4a44845d002241ec0ebc1d71a5502d67298cc51a7a003c155813d016a37b20ebd1c71bc1050e09b820305ca009c37d8065004e1bec02c81370406393474d8e7f059234cc65c845d028604f48e38de68287080c3e141378406009c7158e871dde04dc90c91ff0c32099402c8f1b00ca332c05481431d4104de10180271c5604dc02c8cca826f080c72b813720f63a8209bc203004e0194715410d88460ff41fd85e108d6016402f804f06be185c196819302d2066c1f18137021a075a0ccc42313f60662101c6dd29ae03f636e80fc83af057498f93b28333108c99d81d707f504a621183fd0ff6167420191f081fb03f4211839d0252009c07e86fb033211ac36883c9296a03fc37e800f1392017c09e84588333009c37d86d100b233f2094c02705b903f636e8129107e03f401381990dc600443688e3f00be09ec6b841f5859a1a220ccc0590e690656008877e825304a409fc6dd05b504a641f80fd004e1b74711805b00c232a4694801108ba5662088c859239e08cc3f795dc81fb03f40888129032a066436e813f00b232dc22e90471d26183c3258e9104764d8402f8d3083d3017c80a842b262e07a40ebc5e102b2182402741998222009c31d4195822203f436e8e8120a204fe36d8e968253044436e8e8e82231b7401380fd24321beca35805908be04fc36d860f022232cc7388e7908ba4144823864b1ca239d473988ef05f2121412f86768223009c37d946b00b2086ca35813d004e486437d86db00b204a40ca845d2336017c08890511c2e00846ba4195997e4144680413fa02a2abc37f844481fb1b7407e413782d203e207ec0270dfa0c7407e8735282a019402c8619010210a430691ff03fe0aa44f192eb03c2493c09b82f50152100421383030dc604fc062843308ba2114425857310ca2074223848d07fe075c159870102d21a840ae810f0686453416882ce827f06bc91040a981520fea07ec6fb00b203f46968e651c9632cc094845d233600846f1813d827e4d9207ec05901fa3a3c6988cb7002e11748cd80211bca4d949288401091a10d207ec059027a03f409fd4070622012c952413d80b24d9407ec06513ea003c07e845d20f6466c088cd37004237a207ec00f1aa63ac470080b593f22722054d1ff03fe5782027c5650c0a1d2a026c42307fa0fec2f0828f0a8602d405481e302224332013c04f004e53ac026404f8dba0136acb8027804e108c026804f01fa11ac1fd848d0fb615fc09e95e50d9e117c9f895e910ce4d9441987d113ba37ea07ec04f009a009c235857f08d2108c306861707f60ff4246851f2bca1b3caf4943308be218c4338f371e6222dc43e86ad09fa1a4427f8747058e0f8c15985bf0b661caa027c6dd009b009c211804d23320fec1fe877301fa3c7c09f804f1d0e01d4a2f413f804e0134235861701fa3c6c21183fb23320ff43b98e570fb6350c2348f191d4204fc41d8e86827f009c211804d07f646641fe877301fa395c23586171e363a8411c87db027a01ac78f8d430bc2562405b82b31be611f401083e3287a064c6d140fd804e013421183fb23320ff43b980fd01fe013e23586170c1a108c8cc83fd0fb611a40fa92770c6e0e9418194790662013c18b40fd804e108c02683fb23320ff43b985e10fb604f403580fd00ea166c17986d72ae24d94159819508fa0f8c0c985bd05e204fc2db82d305ad03f6a0a8027084601341fd91990fb604f4035846b0c2e18341fe87730bc211a436d83a503321bf4159847d07c6064c98d80b10b7a0bc49d78e7905e603f409f404d804e0134076c61b08d503ae0c6802310d20f72026c027009a3c7472b80eb1d4211ac78e84691e32108c30b83fb07fa016c0308f1b0bc2)) (q (ReplayFast.packedGroup 6 0x2a4026804f05b63c6c61d80090fae0c6418891691be50136037808302f2058c0db80a9040a3c6c03780830152018c026805704b73c7461d8ccb0f5a3c620dbc20502f201bc031808300c23b0c7c8825b127e013c62b81b71f1e03f408893e11c0d096e0318f911f260184761804d1f2e315c0b18f8f0d5a261c0f9912d08021f841fd889d116e1234228420582f207e6037806304d105e60378061035a020c03180570dba05e449f804f036e03f408881f9040a3a8c7538cb91d4a1eb4613420580de018c030804f03f2255428282051e4a37dc61f912700363fd2102c06f00c6013c1028ccd17c64f8464c420585e20c720fcce9f1e1e30e40ebcf0d27c237c20dbc56d00dd05e636e805700de06b40418063009a058c03780832b6a018cab186d51e66335462287ad1e55058e06d82050842458c8b682a10c2645fc46e406f80c201ba056c00f00122fa2049c49703ad01be0378295057a1944875845f0ea2024c16e9128812701bc0318163057901ce0aa832880df06dc03182bd035a01bc7508f1d1dfe3c2c056849720de3bbc039817880df06dcaa381b728e206dc0d6809303f21b447af8fc7092e01bc039c07308ba532a129c23304a6096c33f90da83f3018c0db94d6821b005c11c944d21b64eec1888e068127117c15e81b7035a018c049805720de04340fc86d119fa3f047e3800f08c21a9c18c41f999d6003c86d83111c0e521418e40ad9d423c7477f8f0b1e36125c05641b780c60af40fc81b708be058e87592ad052a192c85d934903121d4417386b702c6437439f84bd0e56165c30293cb29cd06de36e950d0dba0c0c196845f00be1bec1078497036e218c3678fff1fd222dc77b8dfb27da4ddc188942104ca4eac55788910d2d0cb60fc831fa0de0af2181c6dd00c653aa0fcc6dd00c60af40fc829521d60794a7583031d3a395478186d504723c2419681891dd61aac00b845b11450c0ea75952321d60a5418f94fb21d6079432882950daa0cb418193490ea244a410483e5282e0bca196d0eb03ca0a5402b832919aa12cc18e43298ca21d448ad9128863f194472c940b1cba1d4489486a9054608242468e530a4e14047fd43038daa08e477c900d002e1fa40c341f98dba018ca7581ad2a1a548c02f86fb00ae07e47978cd105e3003c23082f1063107e628286d50afe125c7ff81b703f221a413283031e664ddc6fb430386064ddc18c800f19310c0e66a800f06310bfe28290da85f749b4434944c85e71e0418c42f190d24e62173c295287643ac956864b217606243a886bb02c60d5c2cf42e58e7e0d4a16fd2790d050b7632886330c1d06a60dc81a903790b6e75080a91d850b5e81a942c84d309a472b42079ca637b461a801b085d04ce36c8dfc80a7249498f820700a604cc2b383408593007cafc42c7839e3bba161d0f52899043608681131da10af6af494628577101c2048c588573001c99c42b180321a3a058c59500c6108c32b846b07fa0fec2f0844f094a10e405881e30de2478a147c7c9058646c213ac1f1104909b600c87a484d700642164269815239aa0f6c01903d9097e30085e10bd20cca10dc65922b6019410d407580ea392a110c6dd0da252d444b421b86224ddca0381050f3a18e2101c05704d904de0128136806b09dc250842d069254ec4028fe9204e00d20bfc57f02fd00d61f88035014107b600280bd0c8d07a6825902710a2218c46741d7834e23248ed41d1a972001481a41ab862244220cfc6ad028d057e006815e833356aca29418384e63f820afd035270d053625084a2828f12849a8409d8056103c04e83f0828740dc5d181aa826f12848ed4129894209f4262411186224a9207ec431124a0c449da940681ef09dc49440eda6ca14f41888390807309dc01c40b38dba02a605980a90792025c36d86d11cf252d482840c38bc20ae426140b38186025c36880b28187030c07680970da2006400480f720a23f3a07bc61f29464f244e240ed81fe1bf404b843f01fa03b40328655051a18dc93b941d061a0f0494b82bb03120d6a076c0c30152025c36883c901da3ef4a51905081db1b440f98fcf07924144a558fc7132a016c67e40a9812e087c21f80a881d7117407b4097a7f603fc04b9471018604a4075805905f2002486d86d702220024076805f063235cc8b483111a4904a6368805913ea41ec7af4111801200642e994a881db017c6b640c3887e03f4a08409781fe1b4473b80c328e2025c075d06f1f9d025e37d83490dae1b441e480eb001203b4086942d0ef6408440581f305a645a415e8097016e3832086c23905f2015c6b6409780123f0c04b8fba81db002436886db0ba6006418c842d29563f148238fbe81d710fc07e8c6881871b4473b86d1087e1bec054834901fa51ac17f907b18d21bf405b89f51c2645a400d880b233650b411980b500ae35c205ac4570ef21f3c82581832a12051c220815f1396027a054c04f0da251ac76a82ff0da231a405480b380c235c2054c0192336117402d89f4810750e40a9408188c602a2027c20329ca009e04080ed004e080c37d808108d2013c02c806500be020c05986d9016a030c0228237001e353c0e88f2c81871b541e48e5f292a0b6205accaf008a335a059c8211cad020e0868ea08103020c0278203004e02cc06180eb016a016402f80812912) (ReplayFast.packedGroup 6 0xd601080250eee1e44a1f881b10161e0c4258855006a10fc041838f0dba51c421686d10692540c09784090bc6121c9f688bb0b4a127c249854b00e60b4c2858881110e223c4378467017a1b6c01f85852a12038a039c07304ca1e92097c80b2a0652ac8408f5c806b0084041838f006a52fa039c4ef2bde3fda01ac035004a1b7436894d11f9e1bf43d28fc704ca01ca01ac025006a5342085c009071d040e36e86d11f9e1bf47e3815503f102b663484091ebd020e041805b0dba02b2041c6fb0db604bc0c7812f00d2020c010814b02061c8c31b805b05da042c19041038206120c00f81cf2bf2354a0a5c14b0e460a3403983208297040c3688bff059235c2097c0691f9e008402d86d1004a000c3ca94c109321b746348cfd23fa16ac7dc876f1f81020e36d808281fb1264888408381fa04bc0098082825f03f409786d11bb904be01080fd029604bc31b81e511a1052e012801f180104be07e81b101fa0084012878310d61ddc813943f10361f9c03486fb004a0b4ca2b81e503be078413282f5059e04bc188814b29be19bc70c414b9f5a2804705412f8dae10643378fdc81fb03f402d812e81fb0764010802501fa18dc02d806903ca50fc3bb87e71fd21b44a2b86dd1812370c6478499265e41449f694aa82170a343a882dd0502087207ed4bf29aa0b4c01086dd00d250fc40d80251fee079436881df03c2099417a82cf004a1ddc813943710d63e543378fc681d7009408540c3a6ee0c4431c40b5809205ea04bc00f02c1008601094630db2008404b84de816700640d540979f9e0086010809729d9008601080972ad901e623181b68043025c48b8021087e02cc04b80791e3e030c0bc95451e3602d48368f18816b10fc0bc907b1996551478d804f1876006400484130d963c8407686b304a637cc02c86fb2a1e55d405a887b1e39030e21f80eb01863c62075c43f009e30ec22f906f1e3608e423c885904ca0ca478e4079804210fc02780970166117c03c83e501da03a43c080eb063241b4a7d40eb887e013c1f286cf2866508477b81f30eaa104c0d982d1055a13fc9c9830080f3008421f80c308be00840598097087e013c49f80fd022241bc367943328423cc49f08dfa8043025c05980791e16117c1548df3006e350c0108f1d04ee24a4058c05d199501e604b80b300f200dc0278d411e2630e400c80b11e1e03ac83786b30a6a3bb4a7a8df10a021f52075c0372ac502c601b804f187219440588eed0daa3c5429a915b03ad02c60278c39001201ba03cd3f1012e01e4a7580b3012e02c422f82a92932005c02e89f5046e083c36795151bf502c6325859507de185c238874d21c64c340ba40798166025c03c804f1e2230e40a58f0e80f3025c059845f112e0aa403c955107ca03a402e85050162080c037880b22d63cba058c21f1dea09dc10340798552087c058805d07de019c49f839301fa255407580e90a0a19fc00180790fbe06a2101c6cf0ba6310a0fcc7510ca20a8c29a82470c1e4f2c2d189ab259e13349ac41eba0c6582a0ddc75103a606ec2e190ef070d06ee32582e4836f09dc15741b3803257ca04bc6dd012e551a0d5c0bd0081052e2e982770472452a061c2a30185025e0ec80b3029606ac36e821f012e535a0d5c1ad0dba00dcac086dd00ba06cc02e86d119fa08dc37e82a92a2a384a0c6c6bf0539052e059821f0dba025ca6b821f01620f2401b805d00ce0884056941100321b4471f842d1f8d03ae20881e2816702cc0758eff01665434075c0b30356247448b8069009e03ac0a58eef04d23c2c61d818d1e3a18dc3b7805b03ca3c6c4dd8cca831b30ec777906d1e36116c0c6805b10c2332c3ca85aa81d701a4027814b1dde09a478c8f0b187603ac0a2414b80d2013c1f2845f02960a9436794211e261a2c79b41ab816606ac48e40c387ce184c8b180c322d9039622b80e4835753b448b8069009e06ac78f8f0b036e052ca3741b780b615b412d8394835701a402781ab0296117a0d5c069009e06ac22f821b01d20a943bc886529d60f3c10741ab80b62552059c0b329a105d60f58598816701a4ab486d101665302058c04f006e02c20b1c4632a9d058600c9323058103b631e80ec82971d4414686370d46085a054c7810f15020e0048c0c80df1e04a26404d810601bc15e804d00c2018c16d826920de05e4acb80a902e9020e037806127f2020c36e952300c6549c83d805713e9020e15e806f009a020c83780b32931020e15e8063009a41bc436404d82c201bc031816300de018c026816102f2020c134804f00c20b6c0a5954518ae0b0c70341799e9602a4777416182f2018448281ab00de018c0bc81ad02c241ec02b88f883570134a718179835a01bc041814b009a018c030804f040605e40d5954508b61b746f38c270036466a0d5c06100c656fc031804f02961b7461c82c31be105e60bc81ab00de018402680b31d3506ae0bc804d00de018c041804f040606b40a58319035630d48b48dec835702cc0374179809a018c436414b816e14f40d5408380de018c041814b02c73e440598f1a8297020c037806300c20b6c0a58083009a01bc031957d2a8a06ea0a5c1f90107052c037808301660f7a0a5c06f010602cc03087c300de06b402680830daa5514450408380c6052a026c06f00c2018c0bc8205036e)))) (q (q (q (ReplayFast.packedGroup 6 0x53447e38277028e0cac05040a9812e026c01080390c9e1b6c36886dd0cb600943c18855015202b60a48407076502a67c98f990a8e41b47c7409b80d2008401280670dba1b4471f8ed500ba0d2429f8cfc812f00d441f4073846e45ac0d883cd100a200c20388b70fbe051c403900d064a04aa037cea70a8e3a8a01cc035004200e4039806f012e3bbc78d8ea11e16126417d4097807201cc010803500de025c012943f0f061f9c405809b1e1e126481c84fb2629026e0c395211d3d025e01c8073004200d40378eed05563bcc04b8499025e1bea037c09b1dde3c6c750802500dd026e04d805d0daa1b3c012943f0fce02a47528f33199e1414494935d291e436c13281e5061a0c1c44a40a9804a01bc754409b804a3a6c1558ef30472523c86d8ded05ea0174291910b2b66026c2174073806a00e4010802500d201cc7778f1b0ed63c2a039c02129321b3c01287831e621b3c0c38f128073008401a80ad01aa1b4436e8025287e1e0c054886b007201cc761810d1f210356033943f10161b4436e810a81531b7422180a901b102b601a802100d21b4436e80250f0621ac41f8f9500e71ac422d8fc080733d6c18c8eb0806b00e448b831f001200841f58035015a044a01ac0d50072002401083eb00ce4b7402c8067087a00943bc8065006a01cc48e86cf00ed035601080d5007203ac30b943710aa21ac46786b32af103ae30b864d0c1d035601080d501d6044e1f580fb81f60af2075c0d5007200841f592dd0df60094004843d01d6016c03993e71e323c6c4c28ea081d7008401c80d5286e00841f592dd0df6009443594e527ce044c35840d5801200841f580eb015b420402e843d057a117c19480ad0ea20a1c302860901aa26ac2b1824c81d7008401c80ea806b3c6478d8ea1006a3c7425085de81d701740348025287e1ddc40587bd08be247428282ff22d6523c17a8e2d1e3a03ac6fc41139e36118466540739e1a3c3c788885d1d3d00e60ec802100721b740398499004a0f243c186d110aa21ac46794ab00b222c467e40738dba1bec24c80250f0621ac88893150292153442a843f07920faca67844b119e16842bd86d70da2528ca55810317962f1c205403983b200e402c8039004201cc02e924b080204dc36e81551f2501ce01c80210dba017437d8f91287e202ca81805b1d8500e601c807300ce185c36e86db0d663e62039c0390042009403286dd006a019c4758ec2807300e40aa802100721b74a6b943f1036009418d80690802098c2508e3d1da609bc039410b9f823b54a818e3e815b14d482396190b4615042f094288073008436e943f0fce202c01c8035037a0b5416582271da900e636880691f2900d608982f91da1002601a80090a5e042c01ac039006a350c9f88035806a00840568499004a00e44e7852e806b00d401c884e825f019474d8239291e442c6f640e380ce4b9203bcf31239e3cda01ac03528c657a401ad06f015a10fc01c803501c630ec78d80770451038e01c8021015a10fc1f580e301f707e422f40e3804a1b3c3d88f368163019c78540ad807200d403394e4807300e40ec403f815a052201cc021007e052c36880b1004200fc01a805907d61b740818c69007233f2058c13f0069029625084991f5500fe0338035806a00fc004852e807f00fc37d40979dda15c4777403f806a00fc48b4083893210241d5403f806a02c401f80a50042009410f943710aa21ac425852f0356025c0718499031e4cdc0a2844723fa05842b9845701061adc4da858103d62302071cf131e16038c77640b1807e029401a80b1004101de78f802107d6196c03b86cb1e3a07e479040b18162160499b94e4816306ac83780979e1e15c478d40839e1a15c478c4077847245ac1e681b1100600ec921403f806a00840d4803f17e6352c6a191b51a7a007c0ba403f806a06a4052802101063bbc61d812f08120094a1b884b0bc613fc05880030f2a1e3c05e8237295a01dc07d803e810750dc4259421035606e402e8025029a06cc4b9802507d6250c04b8175198a020c77840979e523bdc04b8cd283733bcc0718f3083673cdc77a840902e906ae01282f2835300d448b80a5006a06a40d58c3a836300942508277133a45aa0d5c021287e1f9c40581ab1e3a194c0d88f1b00ba332c11b8083219e3c648368f22836344b48ad8f18835700e405841a9804250840a683eb0352017410786530356185c238831b218619cc359841b0f8a109421d41ab8a0a07dc8ad8f2483530534012877d0f821e0440587e70472550c89681b9219e09940f2845f26ee077417a80eb1bf237f41518df4829b00943bb9027286e21543c088bd1016128413b8137069a45ac0a3814d23fa550c34b80a303ce1362052c6fb014a00d448b418f89324fb40bdceef0a423be20b0c9cf1de9051601295f9058d029601a8161014a008475085711d3d029601a8021014a50dc425852f02f23bbc7858409018a0512052c035004250dc435852f02f63c2c24c80fd23fa3c8c0528f1882f7008401a81798d9e50dc43580e11e2505d68aa922882c301a401a891c825f04bca1b884a825f0c042f14083881e04ba01ac10b03b2008401a80830792052e36886dd015a05247ca4083804200d437d802501060faca68842d0da21b740818f5e825f07cc0594035806a52fa071c5010bc5) (ReplayFast.packedGroup 6 0x3be9b4876481c700741de40d9880e1d4406c82f520921c1428f870b24f64e4206cd01d0fea1fac28f889b09a1034e008934a81771d4404786a9099a12fc2f094e68117022c39940ab8c2a01dc39d834303ca071c119822680db1854823403980721854036875704a2071c0e5820d0a4901b6036898280ef1d443289191012a072a03ac0390c2a0e6c03a823d0da6071a036c0390c2a0a5c1448251064d011e00e800b2b3d005e15e8047002e0af430d845f208e02cc05d8897009e41bc8288235015625b42e594e50a5e00742d383dd0fde21a403b93f701c2144446f84570b8201b422340778b9601dc8e7897081570af430d845f002e02cc828823520de225c02780bb208e1b74368838f1f2a3ee47e08fc7003a07c42d380ab0fde10048e790cb27ee144407040bb802e0f9c059d5692ad9028613883dd093a0eba046c50f266501b6246925101a5005e15e8045039a005c04b94ec80ab1b743688fc700963e5200bc01700aa018411a4055857a186c82380550b96012c44b94e480ab186c82386dd0da23f1c02588971f29012e30d802b092e0f74429886907e212a48ea401780964fdc02c82bd07d6012c02280170c36411c033802b00da038c2e5827d29ca27cc0f480a1017a14bc03282bd008a005c0e6808d12da186c22f90470b96247414d805480db011400b861b208e00ac36e86d11f8e01b41ee8065046901b64298869119e019c7ca404b857a011400b861b07d60734025805b00da117c11a80bb208e225c96e85cb12da0a6c13984c5016614ba05dc045002e186c02d9047112e02ea036c2bd008a005c30d804b00b601b401583eb039a187c046805d05460a7c2eb829b046a02ec29792dd0b9609cc1ee821510a620141f8901b2b42100420682330fde4e0c8a088b920ba1a4c1b68aa881771b4436e861b005608d40ec8fc701763e52064c0f10092024205dc4cb07b9012e15e8045002e186c05d86592b6203242ea824908be0d7482383550ea61ccc396909100961d12064c0c9057a011400b861b208e036429785cb01ee25b206cc18b03b21b741c786d110ae3ee205dc0c9057a011400b861b039a036422f8235208e0a6c07d85cb12da02ce48b805580560af402280170c360f7443487a910a609cc82385d507d61c7405984a1119e0bac1f880a1080202ec865931d01de01540a781e506ba050c237875306861ab431095e7154e1ccc229829e81f7076436e86d104f609c47dc8fc71c7e153c25083491fc6384c0a186250e71036606482bd008a005c30d8235208e03b406c852f0b9603de094891681b30364751404b81ee012c86540f78c3609240d0860b036a03bc1ec874881db062c0ec838f000a09ea064c0ed019201aa076c2bd008a005c30d889681930af402292d9002d012e06480650096090a075cdf90a463c12072d57b0db23d5a070d537127e036c1af40d9987a0f84793801d2b3d0356969871a811b230c063808d0d3902ce30d81cb25de08cc0f285fc816300541e340ad80320c22054c0050165026e09e80ec812f1b7407f40758072041a039d21f001101369758008804f10fc013403984220eb201ac04d0011008630b8020805b1bbc2cb8e66804311ec28883e8802f066400493f900e9004e230923c801300240d6400f8932198a004c009122e0764004c02d002e00d44278009087a00d40168013001e00841f58039087e27cc49080590df60af422f816b00b641bc07d806f1e323a8478d839f1e3901be367817f1bf500e601a802d001e27cc02e94e4806b00b401a8017107d00d601c802107d600d43438102806b01bc0398009007200b4010831f087a004c1f586fd0dba1b4401a8499012e01640b586fb020653444498e12812f36646e58dcd10ba372201acec31f223e4c01a8f8e80e7016c037c02d001e062a01cc02d001e01740c5403589422172016c02d122e0764016c02d001201bc0328039012e0084012803500e63bbc0548f19080e05240584073805a00240378065012e00e40108025006a019c3c18855109602b405480730db255e42af8f2c80e701cc04d40ad804a1e0c43588551dda05ec24c844b0afa3bec039c973037501be01680970072008401a800900de1bec012878310aa21ac425807302f23c2c24c80fd1e4602b405490171e3102b602d876f1996061478c40a98f06212c3248209155e4a4c30886b712b2190434283a108020cd48c187f701c901ce4358eed01c23bba037c097005a01a401c8021004a1e0c42a884b00de25cc15e845f00ba14d44fa80731d423c6478f94ad080e1b841ea407380e637ec94c8df4813708fc94c85091e7901ce9e9943080df025c01a884e805b025c010802d00de00e401a8009013601941f592dd00e6098c1048aaf2526184420083a1031a190a04dc0251dda3bbc3d88ef480df025c0108035001200b437d83eb25ba00943bb902700de01cc104929304ca028405d826308020142039c02504c6101c7868f190f623c9a037ceed1dde57e477a402d812e00e432d8021004a00d4004802d039a0af4034878310aa213c836805d00de01cc4fa80f7041d01ce78e8ea100e6332a04bc09b007200d401080970dba1b4441f86490cb602b47ca4097813600e432d8021004a025c36e86d1015250fc3c18777117a21ac8138f95093240e43589315029216842e48405080e)) (q (ReplayFast.packedGroup 6 0x4c674800d1b8101f667990470096343202ac6db0dba01546728d01015a02c202ac03b00fa02cc823805480fb09ec36d86dd00263e646ba8f851ba601f401592110ef23f143cc89a500be19d201dc6dd002600ec06980df816609ec05686dd01be411c0318d6e81bf420406f40d781ae323400a8cd881af00440068db080771b74009803b01a7056c6da800d19b500ee00186dd0da2004c0c582c5092202cc069845d015a212c87d8fc700763ee2063c0b1001a411c6e640b1a08e33ea01dc213018e05dc953836105de0cec3204003800614bc1c780038076000c055c61b0921000e11a801300060fe4055801d0f020f7403b40ab8006004c1fc83d3003a004c47d87830f0221ac45a880b07ba02ac36c95a9280a36bc84092111e2e3cd4438805f01ad02ae7918f1d210248440728f1b0e424be2001c0b10006004c36e80ed0da202ac76a40ed800e001464740ab857a411c36e801d0f021fcc1ee8cfb0ada41bc0558fb680071b4436e8ed50da2004c00180ed000e001464940ab9f7e02ac88e40ed8da21b7400e80d98f020f7402340038db61b44009800301b23f6c0568f8c81bf1b6c36e8f85015a3f2a06cc007000a325203ecf851f96012c7cc4003a1021b6c36e8d01000a00743c087f300061e543c188b510d61a1c36d86d10dba3e147cc8d01179e374c908807d1f8902c601d849080fb08ec0e8815f059a0d1c1a28267223a01f2055c2cd03a1027624e81ec80fb01f417b81ef203901f623088b100fa123c82286670ece474410c403b807601e6a10941280770af403c86150c32004c27a809d01620fac0558235123227cc01b803b0b9502c64f9891d0166117c48c896d007607c406c85ca813b01e430a8619079202741f5808f046a018c076409d8da21b7430a86190316038c425824480f3004c03c82bd013a0e3c6138be3180a30dc61d8299112e082c1398107187e52ec7fc409d857a004c27a801d01be02c47508897013902c644b801d002602c46448ccb1992140c8dd820b199d00ee139801d007502c600e80e30f0221ac40580130416411c07b810b1b4202c4787410b834a18fa07bcf1b0fe23c7206fd4d1057a225c06f86d10dba0af467e801309ea1b7400e80130416411c1918dc31f223e4c139815e81bf01e405940b188c602c201dc23b02421dd401d85f8815b00ac3c087f304e607d40c1407980260af4056807928260a9c243845d058901e600982bd015a13d403c806307a64fda03ccd99185a102403c40ad805613d436e8897015a10245f18c050bea30e2056c0ad0a064e9a056c6dd1b42037c644409d9b2632e42fa8e9e80f317cc2838ed480db1b0c14f84f2807301b47d8401380260af200bc2eb04aa072a009c03900d200e400986150c32005a036d60120b5005e00b82350922027405680b3006e018c9fb806d12da14bc48c85cb020601e44f9406d802e1244036827b020600440c540ad802e1244056896d080e018c9fb82711232048402e89f2815b00ac00b849100ba01d204ec0170922002c03193f704f609d44b640758dba1b440c58fc11f72118ca624039813a01d401c80130c2a005c24880b312da0b1402780610a5e4fdc0f880ad00b627ca056c413015a1e4c062409d813a01d401c80130c2a03dc07ec91d016625b402780570a5e03f49fb40f7813a01d401c80130c2a02ae059896d058a013c07f82fd0a5d01d601c80130c32027403a82c50156101c798845b01ed02ae055801281ef0f4478f40ab8c2a25b203ac2c50d9e027401c80130c3202ac78d80130c2a25b42c680748157004c04e82c501fe185401c896d005653144f9409d802e124201cc0390026185430c8017011f1b4436e8fc109220b140598fb908b6013c17e838e8073004c30c86150da21b7400b8fc109220b147dc858d27ee015c01c4077a08e172a03ac05727ed011e8238fc68027225c009801701661244027904720a208d4036852f008e172a036c01709221b74368838f1f8e0074005827304f61e949fb805f1c7d004e009805b002e117c11a849100da023ca72896d080e01d403b85ca811f01b400b84910026016c11a845f0dba1b447ca8fb9080e01d47e3807781b207940e481c726de0ba4127807708da1d9203ac02b07ba125c994406d802e1244009805b046a01d4a72808f00da172a047c02b0e2e0f7424b880510a6406c9f68233018e14ba03ac01300b608d436e86d11f2a01d40368fc680eb1c5c402950700b238fa009c08f00ea1964009802b002e1244a72896d080e27cc22e80c5061e210c2e58fe90fda227407b809d0a5d023e009803880eb004c015801708be08d4248803929ca25b403a85cb0ca21d4406c81e50392071c17482330eca0bd45e682650312023c2e882bf08da1cb201cc017092200ac36e86d103163e543348fb880274b6400b8491046a01b400994e500ea172a009c0130ae6117c00b84910dba1b440c58f9500221174b0a827b0216218c43593f71f8e1e1401c80aa80eb00ac24b83dd0216214c434845d07ea112c27d8cca8027117c00b84910dba1b440c58f950022117413d93f702163f1c3288751118200e41a180751f824724009410b80561a9c1ee40f7ab6219642ea80f705060d543ab8a070115041e0278c388207017402740ff88ba27d207ec00b04e903ee3df81c681ef56c412485d506b9) (ReplayFast.packedGroup 6 0x16c0308065012e023c0ba80cf26f601a401680390772092c05a914d2282117ca3980b726ee0c44061806d045a04c4927870702fe0d7c3a08173070900e604780d1012d00b604b8175005a0efc4928fb0805b0134047817500d2416c01c838306ea56c40b9860d005a0af20bfc7072a2505d604b808f05d603460ba845e809b023c04b937b009a07fc8ff828b04560d7417581c280db1214068843700d901de03b82bc81170ee4045407380e6002209cc13920ad02c61dd80b082f700443ba413d877604f2077c0ef02a50396072803480df1b7403741799fd222742ad83f282ef02a49fb4175a6f61b120b5c2bd112e0b12079c2b301e504e609c856507f90596200804282c306fc0f0898b03bd043e14e810f03f61e6a0adc3c5077e098495d4159a39e22a20a8c5e90bca0ffa050c0450141010e00d8043000e4c8a0a7c41306dd046e2bf811a828b1ffc01a403f807e05144a98145007e236a0a2c1450d65053660886cf1825052e39f82de822b07ec0e340c79816375464987f91b0902ae01a82570156031c0f081fd022902c618680b0826704cc39841458c3200d204bc145012d051e0008097000205163679458828703041fb4021851e008209fc019000a4ad209ec3b907460542099c6830cfa13a49444083a122164a005c00b0105027613b809c812f56b474a401d803a023e04781ac803b025c00e412f924a10c409c9500825700dc0274129a5ce475c0ac40cba76e4bf426186010a664b9a03fc009131a07ec0fe839d0196059420e863104a2193c245829d08f61d8c8a14021801226340fe839d083a107c30c92190042477c1c68251091611ec03f825f06bd00860048023016a00841dc830b0f9a01aa08ac1511025044e0fe864b0c32022412889a6821b4a9c989835c816b186482f8251016a071a064c2eb01c9008e011930f26de492c23f825901921cda010c0ed083e26340fe841d016a00840c8830b06be14e408e408b87520e6c045410b8d5a08ec2318011244d03f60ff81c881ef18640e481cb04ae0222077d5d7274103b61ce8034801b045408e91d306720032072d1392c4a0d7418280e4818f0c1406340e5ac4a02240f040e3803e00646ae40b58c3202d206fc339067a072201ec03d136e29da05dc0090ffe02ec14380df001207f407740df8ffe074c87780d98ea21d943df81c308da464206bc3510cd501ce9bd81ff0c6e016c032804d00e647fc0f0828b045608b41ae914d06fa0bac8ca8731280e47b2063c30b04a102d60448251227d02568ff829303fe0784a1a838705d645343df8373218e025418b40ab808a00d2050d2ad052a015c1e140458c32486201fc045007d025e0e68096811f023c0d78034811f254c0d780968097334c66589d117c500fe00081ac805751ec8e1401d803a009e02282bc803b0004a764013826637ca001d4d5124100060098003000236ac36e8003002600046e740038d9e000436880131b45000600080690005003619e81c48007000c02d800080070b14025803f001a00740c58001035e1b74248800301421174063401d80263c1c0478027003a310a006c013009600fc015808f0316004c006934b10d600ac000849108ba18fc358806114a9023e77b8cd3060218fa01fc001011e27c402580ab0da212443678919234e00fc071884a815b13c402780d68157012c4f8802b05c61242050cf83004e31a2047c64f23f5012e000861b000500fe77f80271875000e82882bc8003000c9818003007e0174000403f8006017401f800300c602ac009830113e6246415a93f6807f000c019c8970579000e00182348047186c9b782590a7611fc925864b01690056119914080070b1400180150c36186430a8023009e015c01986150c32186c0d786dd0da2124404781d91f821634a594033923212444b693f70b1a02ca011c0150c2a186430d80130046039436e86d1011e0764275803e8047005430a86190c36000c00983ed00ae2464248852f27ee020c07e40158066000c01180130dba1b4415e86fd1f82373c050838f009e02cc015804b092200548dd845b04f61ddc0568a5523063f1c20088e30e75012e15e804b008d02860098dcf057a007400380d88047008c019c20b0579008e0118033009e004c48c849101660c0422d802b124200548c3403380260fb448c84910a5e0c049e3402381ca008c02780df0579008e48c82bd00ee4fdc29791cf00461fbc3bc80a100660752072c057000501f61d88416800708d4162800101ca000c02789f300261244059830100f903960008003057a0b1402780df8c3601dc02580b281a713b46d740c785fa52ca058c753254102069aa813b09020fa203ec02b0c7d01d623d85ae80ab46043bb91cd0f6e1e4420a403b8c360edc1bd92bd257e0fa2000c0030dba1b4401d8ed5009e1b4436e81af000252d467e94b72966018c04093f68003013c36d86d70dba004c03a800101a6015406382d9264a09cc6e88cff02be3f0a03ac04f112e00dc36d86d70dba3f449f1957704f656dc25a8d74807708d40d7803b0c32185403a400d801a338400a8c92801b00440068dba80eb1b4436e9569296a00ac03a403b8da21b74009803b1b9e00340c540559a0200346e9403b81be00ec36d86d100aa02c4072800d00fa3442072c0e50026371c02590471bb103960098ddc8163))) (q (q (ReplayFast.packedGroup 6 0x521a032cc9f17d21f5467b404b805613d4424804b07ae1b3c18990f5026100f601381df04ca0194112880b007a327c87a8be8807b009c0ef8265044a202c424851909ea018420095fd07f61234057803d0796049c8b890f518ad019601381df04ca146427a822510162124367804b00c21004afe83fb091a02bc01e83cb22e254a201ec3d7015a00f42aa404b80562fc49c08d04803f017c008823300ae0114031802707d613d40a687831096012c00f82d700c9018601382250242202c038923680a700b402b913704c101460fe90ef08bd013e8df8026809713d4015806107a9011601680450096015c02783c5077e0984970404f8096004422f81ff280e47fc05393cc809700b4008804503fe4bcc22f9407243247fc91f860d07420c1c9e682b7053a012c06c82bc809727540808609274900de95882ef01f900a606f89d52535007e02594e480231ffc0088017816202d2008c0170dba009c00b801f002200dca1780290166013c293805101d21e043c18779101621ac3cc89f5058a246404c93f080a3004400b8037003e50bc01480b3009e44dc06690bb08bd00a601486cf19a60474789403780ae0164008801f002e00dc293810301660b149f8806f285500de02c8011003e00dc02780e9058a4f2448c4037802e1b3c008801f016637ec162938b1c5d004602e891900c6007c3ff801700a200dca448027002208ec23186cf00a647fc1328f29055e3cda029c02701d21e0440593f122d63cda028c9f5004e02cc00f87ff002e004423186cf00e6148c2c48f28803f1ffc00f806300ba019c22f802726ee026ca0380c301a209940f2811f0a4e251c0288121187e0ab46a3405197c60ab463b401f8ffe117c04d8311280e02cc91f81e50a4e251c0288f0d1872007c0bc877680a302cc00b94fb08b61b3c2438c42809702cc4a380c50095005e028801726ee117a00bc05100a61ffc06480170c1a015c016805d012a3f3c22f81050116026c05d829c802f009c132805d00b2417c00b80e500d2016c1d3812d0a4e035c07180cb18ca3efc6b6826b1c75038e0138e3918c609b46b540d7804e359c2ec826d18ad032e01380cb17f634a48989215273d032e22d85270b1a02cc04d919b003214aa064c05100a601743ff8f1b1e323c2c02b8d430b1a02cc04d845e80a7014422f937704ca014ca3389f5004e118c11d93870446200a04ac31108bd014e13282eb05d2016c22f80d7062248fa028c02d004e014c05980950192032c02781ff00c604ac8ff923f024a099432e80510802519c09089f48197014c0598095019204e42a880cb05d6016c89b81e306ba0c3422f40cb80a602cc04a80c902721ffc2a882eb019607ec0ef826501af009ca33807927ee1e1c4fa40cb81920d74058c0b108bd03261e280c8812b014c05987ff00ae025498f89250aa1025622f802d020604e402e809501ea05c4117805901c64ee406b80cb0c06165c05880690c1a1cc415e40b181620af204ad30d0a2604a406b93b680a71ffc0298063057a117c16280b1226e022402b802728ce116c4fa80c904760d74175822310c247540be4053805a009c1f587ff057a4fdca33800b03fe47fc91f8053012a0994092865d00a210041708121027a0b12005c02500f2102400582c50b5204f602e89f4826f051c0d6402d843e009e09b8235004e00b209bc235005a00049fe8235005a00049fc413198ca116c62b410980b6077201cc98d03fa07ec0a080390af20422097c151027a066a08ec19509f218fa07fc01901fd043e9b088c90799008e02b802281ff001c3c140f781ee00d203ac25120de01d207bc98d01da07940b240898ca21d4401a90eb255a0a549a490bb290202240c480f70e7e0cbc39640fb806a186c3599047016203e60e6802d024a00d430d8089053a043c1e280fa81e300d410081df07f6479412040a1806a02840a940e3877e0bac0b7905a80130a4c00440d7806a44e409780d70772494c06640d7806a44e433f81e306b20782068c9e70069033601a80b5019204e41ae82eb0aa103260e6802d006a0efc13080d6816f113401a408785d6021a046c0ed083a00d430d808d131a017c85d953701c202dc044819302e6471205cc03509860d7c0c98169238a032407c4087876e416a042c61b002e263418a8089033a04f4042853906160472042c057131a03b4024861b011a417c226808502c2021c8e290690121021e078808711bd02168a0808520b502b6293958c80134ab40048089277e0d72047c0b900ae033203ec6c3057e0452039c0351bee118c2438c0f25e647fc6fa8265080e0482036c01720be01a604480fa80cb0d9c06285d880c310242038bea80b70a14148835c808730e40218da0809b320c5ee8cab2b16325a01cc46d08c900b615e9051012e0184306806900ca01b40168073057900b603093f7011e186c30a805b005a13c4034809700c20a341328619035e02b401c80e301a201f47ba804d1ee501f615d81371b8a01f47d540d19cc63d347a18f51081e1432056c05b011e186c24880ff0166121c03c406d811e016c30d802d00d20fac02782c5015a01b4068849081af07f498f81c281a303fc8cd80cf803201e2036c06127ed0196306808f012e4deca1d81df038208c406b82bc809b053c671403998ba31445fc8c5918b6311c15d850c805b) (ReplayFast.packedGroup 6 0x7fc0148036800b27d401a80030c3600140598007804e01e415e85fb0d66078c4059493005d0016013845f000e000c0f18291006a07840fe80e100ea0994002801307f2013c11d802e800f000c00380b303c203b4200800c801f411c8f1400d83ca27d40bb8078800f00d430d93f7057a1acc0074005805a000c01a861b0e261ffc002815b001a4e0c46f925501824d4c003400d8e2600d400890cb018216e40064011805a00d438987ff0c3600140ad800324aa139c09d80078876044422f4005806a1ffc00180050156001c23b847b001a432c92a843a801b000c01a861b07b6426428b88170ad60462003c0350286237a002c0350c36450495d95fb006a186c95d8003001a450413f80810232179401f85af08f611dc1af8561102d000e22f8311000a1c3c0168027006a186c00180572626117c18891370cfe02dc18f80190022001402f838f29aa1b4400380550dba52c200cc02d010d004e1c780f729a9004600280b70022006c1c74011800a117c188870e800b00b401a800308be0c4405b90bb00ae4c4c0088251041616bc23d80e1000a02ca008c02d006a000c02b93130ffe035422f90bb0c3644dc08681db03ca017c18880b700c60014059808d2a6e028407680db032e10040478011091a1dcc00c8df91882006c009401987f20064388801b00f1006638187470f0222f4348896d0d5a00ba002c61b282e00140b5809300ed004e6d48cd11e3a38b44388f2e8023010c6f84003806a000c4c681fd03f603b4024841d083e1ffc30d80110026006406a8021061a19fc1da880106f6024423e80f2804300d43ff8085006a186c90c86dd0dae1e3429680f71c29006600886fd005a00d4001898d03fa1ffc06a8013025e07ec076841d083e186c01c867f057a225c03580f3010605b2009c01106221bf2008d3f70006004401a898d03ca03b42008013006200cc00c80a919910066013803300060044009803104ee00d44c681e501da10043ff849d004200646678ccd02b245f200cc019017a115409f4021804e00cc01a80030022004c01886870ffe00fc010807f061a02744fe4033806a000c008801300621a1c3ff861b2432041c61e8be3006630fc01f802100fe0c344a7403386ca009a018c02704ee00d43ff861b2432008c02c808500621b1c0838c3b182a222c61f4031806a26340f280ed08021ffc0188da11e1a3c3c07f88ac8063009c13b80350ffe12740188da31b4a369c0b38d868063009c24e801904ee00d44c681e501da100407b800705721e0c3bb82ad0082069c158886b204e068c09180bf0b4219bc0518b630716173490e40138062172c00180ed006a26343ff808523be07ec01192ff00b2076c0fe8049083e186c90c898f096e12b40ab913508fa045cb1880910f7e0ed4831894f006a1ffc04280d301ee004a018c03d006200f40198003002200d44c681e501da100430d921900763cbc6208f1108c2283a01dc02d000600d43ff898d03f64bfc008806b03b60794076841d083e100430d80392432263c246874f096e02e401d815d030204bc188894f003202f409f87a1013d00ce019803d82aa33440018035131a079407684010c3648640aa80a9188100ce0138035000626340f280ed0802186c90c8031047602a461f4031805a000c01a87ff131a07ec97f801100d6076c076841d083e186c01c921919a2263c3a784b7017200ec0ae812f062227f2008c0350c3600ca001c0b70166004401a8003069608cc013861b27ee05ac087807680074fdc0088003016600d430d803112d9003e013807902d600bc00789f4806301e43cb816a800700d430d800308be0c3400f800580f200144fa401f80da00d2001c079000e000a008c145004e02cc01a861b27ee117c15e86dd0da203ec44b820b208e3ee47e08047014a01f414f86ad1549002e0d681370922007c01880b327ee004402284f500f210240a482c52606002a018c01f035a04dc24882bd004e00c4022820b27ee01e419b802e8063004402284f513ea01749fb8079057a0b1400c820b2336116c017400b801600ba015c02d0c3202c422f82bd04a21d9408a86ae803f12440d68137002201140288057003e4a8c956802b07720f040f081e304ca000c03c89f5057a00c4017861902260944325814a8063009c090817b0062057a015c05b03c5007e00f82d100220114015830108be000c03c831101ce1c42015c0110ffe007c02882ef06e2011402b89f506fa0de422f8079057a0c44015864b0c324c0c099402f9212246200fc051003e080492691af05220944119805704ca004402284f500f227d40308401081203c4059401f812a007c0e586190022011402b845f004e27d403c82bd011200ac48c83010b96042c4b6402b8dba1b447dc946702c6384a00fc01f00a202c4128401f812a017c029837f003e02cc077801100a2011409a823300ae00f40f28063090a00ac025802f18d23024632825d183100be28c84f5009a118c01781270036553c8cd8f8e809b3e447da87f91c1d012e242851909ea0134025802f00ca1f5413c40659bbe046c704402f8aee02b42318845137e1e64017807a8097012c026d5290a02140c063404b890a14644cf8463156e26fc50980dd27d100ae27a802b009a012c459806500d2019c5f3956b17d901a66508ca3194a0c4c96340678faa)) (q (ReplayFast.packedGroup 3 0x2cc012924507e6128478e8cd11e5e1b54075938728863ce2008c0350ffe001430d905f000600aa006c00d0166003e016800303c600d430d92190ffe001422f82bd01620234007400d806a1ffc00280030c360af436e86d101621acc82394671f8e3ee400f81e302d61ab424b89f504ca162a004c03503fe4ac40844007804e00d430d905f0006078c1328009044a0bac00a4005805a001400180350c3600444fa845f057a1acc05b81e102b601e4003800d003602cc95287128023001402b80b7019e4fda002c005006a000c3ff81e3006a008c02b861b01620af482380f8801b477c9a990ca800b000c01a861b000a) (q (ReplayFast.packedGroup 2 0x22ac03b896d005e0b14207846111664902003c00d006a1ffc002861b001e02cc0088013000e02c400f4013804e201445b807712da00549fb40078022003c00680350ffe001430d8007002610049c1845727ee00bc013807712da06dc4fa4013a7ee009c059801310a222e403b896d002b067c0174013804e) (ReplayFast.packedGroup 1 0x1d035e06b4000800b012e00d400287ff001e02cc00b80350c36000c002905f000e00240318057001a1ffc4fa80790bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30504 : (runProg 6 (evenMask 217) (s30504,get4 s30504 0) p30504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s30504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z5114,Z1019,Z1019⟩,⟨Z1818,Z6747,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z7355 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u69 Z276 69),Z3707,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1175,Z5436,Z1175,Z1175⟩,⟨Z1971,(R Z6898 u122 122),Z1971,Z1971⟩,⟨Z2784,(R Z7571 u105 105),Z2784,Z2784⟩⟩,⟨⟨Z521,Z4737,Z521,Z521⟩,⟨Z1383,Z5750,Z1383,Z1383⟩,⟨Z2144,(R Z7021 u105 105),Z2144,Z2144⟩,⟨Z3044,(R Z7699 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4901,Z724,Z724⟩,⟨(R u96 Z1560 96),(R Z6407 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z7178,Z2314,Z2314⟩,⟨Z3326,(R Z7778 u105 105),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨Z1847,(R Z6799 u105 105),Z1847,Z1847⟩,⟨Z2645,(R Z7420 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R Z323 u5 5),Z3763,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1201,Z5506,Z1201,Z1201⟩,⟨Z1996,Z6926,Z1996,Z1996⟩,⟨(R Z2834 u115 115),(R (R Z7636 u89 89) u105 105),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z567,Z4762,Z567,Z567⟩,⟨(R u32 Z1418 32),(R Z6073 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,Z7058,Z2203,Z2203⟩,⟨Z3115,(R (R Z7716 u89 89) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4923,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R Z7240 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3382,Z7806,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨Z1114,Z5222,Z1114,Z1114⟩,⟨Z1873,(R Z6835 u89 89),Z1873,Z1873⟩,⟨(R Z2676 u115 115),(R Z7472 u105 105),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z377,Z3826,Z377,Z377⟩,⟨(R u96 Z1244 96),Z5628,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z6978,Z2026,Z2026⟩,⟨Z2887,(R Z7657 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z622,Z4779,Z622,Z622⟩,⟨(R u96 Z1458 96),Z6177,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u105 105),(R Z7120 u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3194,(R Z7732 u89 89),Z3194,Z3194⟩⟩,⟨⟨Z922,Z5057,Z922,Z922⟩,⟨(R u96 Z1649 96),(R Z6633 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R Z7262 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R (R Z7824 u105 105) u122 122),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3661,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z1145,Z5256,Z1145,Z1145⟩,⟨Z1934,Z6861,Z1934,Z1934⟩,⟨Z2750,(R Z7521 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,⟨Z1329,Z5691,Z1329,Z1329⟩,⟨(R u112 Z2061 112),(R Z6998 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2956 57),Z7678,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z676,Z4835,Z676,Z676⟩,⟨Z1519,Z6293,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z7140,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,(R Z7752 u105 105),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5078,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u97 97),Z6719,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2432 112),(R Z7309 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3522,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5125,Z1025,Z1025⟩,⟨Z1822,(R Z6757 u105 105),Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z7372,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,⟨Z1184,Z5451,Z1184,Z1184⟩,⟨Z1975,(R Z6906 u89 89),Z1975,Z1975⟩,⟨Z2795,(R Z7584 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z537,Z4744,Z537,Z537⟩,⟨Z1396,Z5835,Z1396,Z1396⟩,⟨Z2157,Z7027,Z2157,Z2157⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7703 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z4907,Z747,Z747⟩,⟨(R u32 Z1574 32),Z6429,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,Z7197,Z2318,Z2318⟩,⟨Z3335,(R Z7788 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5206,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1853,Z6819,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7436 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u69 Z330 69),Z3795,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1212 32),Z5564,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,(R Z6939 u105 105),Z2002,Z2002⟩,⟨(R Z2839 u115 115),(R (R Z7640 u89 89) u122 122),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z590,Z4767,Z590,Z590⟩,⟨(R u32 Z1426 32),Z6097,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R Z7075 u105 105),Z2209,Z2209⟩,⟨Z3147,(R (R Z7720 u89 89) u122 122),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4928,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z6549,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z7244 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,Z7811,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3639,Z186,Z186⟩,⟨Z1122,Z5236,Z1122,Z1122⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6841 u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),(R Z7490 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z3830,Z385,Z385⟩,⟨(R u57 Z1258 57),Z5636,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2030,(R Z6984 u89 89),Z2030,Z2030⟩,⟨Z2892,Z7663,Z2892,Z2892⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4786,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1483,(R Z6205 u105 105),Z1483,Z1483⟩,⟨Z2242,(R Z7124 u89 89),Z2242,Z2242⟩,⟨Z3224,(R Z7738 u122 122),Z3224,Z3224⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5063,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,(R (R Z6642 u105 105) u122 122),Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z7272 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R Z7828 u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3668,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨Z1151,Z5264,Z1151,Z1151⟩,⟨Z1950,(R (R Z6866 u105 105) u122 122),Z1950,Z1950⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7532 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z484 u9 9),Z3877,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1347,Z5721,Z1347,Z1347⟩,⟨(R u112 Z2070 112),(R Z7006 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7685 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z704,Z4851,Z704,Z704⟩,⟨(R u32 Z1530 32),Z6317,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R Z7149 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7760 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z991,Z5090,Z991,Z991⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6724 u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),(R Z7336 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,Z5144,Z1030,Z1030⟩,⟨Z1830,(R Z6772 u105 105),Z1830,Z1830⟩,⟨(R u113 Z2549 113),(R Z7379 u105 105),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3735,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1191,Z5464,Z1191,Z1191⟩,⟨Z1981,Z6912,Z1981,Z1981⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7613 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z4752,Z548,Z548⟩,⟨Z1406,Z6029,Z1406,Z1406⟩,⟨Z2180,(R Z7035 u122 122),Z2180,Z2180⟩,⟨Z3077,(R Z7708 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z762,Z4913,Z762,Z762⟩,⟨(R u32 Z1579 32),(R Z6481 u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,(R Z7212 u122 122),Z2335,Z2335⟩,⟨Z3352,(R Z7798 u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z148,Z3613,Z148,Z148⟩,⟨(R Z1090 u81 81),Z5213,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1859,Z6825,Z1859,Z1859⟩,⟨Z2666,(R Z7443 u89 89),Z2666,Z2666⟩⟩,⟨⟨(R u69 Z340 69),Z3813,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1221 32),Z5604,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z6949,Z2014,Z2014⟩,⟨Z2864,(R Z7645 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z595,Z4771,Z595,Z595⟩,⟨(R u96 Z1444 96),(R Z6125 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R Z7100 u105 105),Z2223,Z2223⟩,⟨(R Z3156 u121 121),(R (R Z7724 u89 89) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z894,Z4934,Z894,Z894⟩,⟨(R u32 Z1634 32),Z6581,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),Z7248,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R Z7816 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3645,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1134,Z5240,Z1134,Z1134⟩,⟨(R u69 Z1906 69),Z6848,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u113 Z2718 113),(R Z7505 u105 105),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z400,Z3859,Z400,Z400⟩,⟨Z1307,Z5650,Z1307,Z1307⟩,⟨(R u48 Z2039 48),(R Z6988 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7668 u105 105),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨Z647,Z4801,Z647,Z647⟩,⟨Z1501,Z6237,Z1501,Z1501⟩,⟨(R u48 Z2249 48),Z7129,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3248,Z7744,Z3248,Z3248⟩⟩,⟨⟨Z942,Z5067,Z942,Z942⟩,⟨(R (R Z1733 u33 33) u50 50),Z6657,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z7276 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,(R Z7832 u105 105),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z262,Z3677,Z262,Z262⟩,⟨Z1160,Z5277,Z1160,Z1160⟩,⟨Z1956,Z6879,Z1956,Z1956⟩,⟨Z2774,(R Z7546 u105 105),Z2774,Z2774⟩⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨(R (R Z1357 u89 89) u122 122),Z5734,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u112 Z2076 112),Z7012,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7691 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z715,Z4857,Z715,Z715⟩,⟨(R u96 Z1546 96),Z6365,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),(R (R Z7155 u105 105) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7769 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z999,Z5094,Z999,Z999⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6728 u122 122),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z7345 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3559,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z5193,Z1039,Z1039⟩,⟨Z1843,(R Z6786 u105 105),Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z7394,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨Z1195,Z5481,Z1195,Z1195⟩,⟨Z1990,(R Z6921 u89 89),Z1990,Z1990⟩,⟨Z2821,(R Z7624 u122 122),Z2821,Z2821⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4758,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1410 u89 89),Z6045,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7046 u105 105),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3103,(R (R Z7712 u89 89) u105 105),Z3103,Z3103⟩⟩,⟨⟨Z774,Z4917,Z774,Z774⟩,⟨(R u96 Z1599 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u105 105),(R Z7231 u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3375,(R Z7802 u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z159,Z159⟩,⟨Z1102,Z5217,Z1102,Z1102⟩,⟨Z1868,(R Z6831 u89 89),Z1868,Z1868⟩,⟨Z2670,(R Z7468 u105 105),Z2670,Z2670⟩⟩,⟨⟨(R Z351 u67 67),Z3821,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z5621,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R Z6971 u89 89),Z2021,Z2021⟩,⟨Z2869,Z7650,Z2869,Z2869⟩⟩,⟨⟨Z616,Z4775,Z616,Z616⟩,⟨(R u96 Z1451 96),Z6137,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z7112,Z2233,Z2233⟩,⟨Z3182,(R Z7728 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4989,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6609,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z7252,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3418,(R (R Z7820 u105 105) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3654,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1140,Z5245,Z1140,Z1140⟩,⟨Z1929,Z6857,Z1929,Z1929⟩,⟨(R u113 Z2725 113),(R Z7517 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z405,Z3863,Z405,Z405⟩,⟨Z1322,Z5683,Z1322,Z1322⟩,⟨(R u48 Z2047 48),Z6992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7672 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u69 Z658 69),Z4808,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R Z1513 u89 89),(R Z6267 u105 105),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7134 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3254,(R Z7748 u105 105),Z3254,Z3254⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5072,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1749,(R Z6705 u122 122),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z7287 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R Z7846 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3688,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1165,Z5383,Z1165,Z1165⟩,⟨Z1963,Z6891,Z1963,Z1963⟩,⟨Z2780,(R Z7551 u105 105),Z2780,Z2780⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3886,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1374,Z5743,Z1374,Z1374⟩,⟨(R u57 Z2089 57),(R Z7017 u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z7695 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z719,Z4885,Z719,Z719⟩,⟨(R u96 Z1556 96),Z6381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,(R Z7164 u122 122),Z2307,Z2307⟩,⟨Z3321,(R Z7773 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z1015,Z5105,Z1015,Z1015⟩,⟨(R (R Z1812 u97 97) u115 115),Z6740,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2467 48),(R Z7349 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3517,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z5116,Z1021,Z1021⟩,⟨Z1819,Z6750,Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R Z7359 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u69 Z277 69),Z3708,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨Z1178,Z5440,Z1178,Z1178⟩,⟨Z1972,Z6902,Z1972,Z1972⟩,⟨Z2785,(R Z7575 u122 122),Z2785,Z2785⟩⟩,⟨⟨Z531,Z4740,Z531,Z531⟩,⟨Z1385,Z5800,Z1385,Z1385⟩,⟨Z2145,Z7023,Z2145,Z2145⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7700 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z735,Z4903,Z735,Z735⟩,⟨(R u96 Z1561 96),Z6409,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z7181 u105 105),Z2315,Z2315⟩,⟨Z3327,(R (R Z7779 u105 105) u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5200,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,⟨Z2646,(R Z7427 u105 105),Z2646,Z2646⟩⟩,⟨⟨(R Z326 u5 5),Z3764,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1203 32),Z5538,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1998,Z6927,Z1998,Z1998⟩,⟨(R Z2835 u115 115),(R Z7637 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z580,Z4763,Z580,Z580⟩,⟨(R u32 Z1420 32),Z6081,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z7059,Z2204,Z2204⟩,⟨Z3121,(R (R Z7717 u89 89) u105 105),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4924,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R (R Z7241 u89 89) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,Z7808,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z165,Z3633,Z165,Z165⟩,⟨Z1117,Z5225,Z1117,Z1117⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6836 u89 89) u122 122),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2677 u115 115),(R Z7473 u105 105),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z378,Z3827,Z378,Z378⟩,⟨(R u96 Z1245 96),Z5629,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,(R Z6979 u122 122),Z2027,Z2027⟩,⟨Z2888,(R Z7660 u105 105),Z2888,Z2888⟩⟩,⟨⟨Z628,Z4780,Z628,Z628⟩,⟨Z1466,Z6193,Z1466,Z1466⟩,⟨(R Z2238 u105 105),(R (R Z7121 u89 89) u105 105),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3207 u122 122),Z7733,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5058,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),(R Z6637 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R Z7265 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z7825 u105 105),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3663,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1146,Z5258,Z1146,Z1146⟩,⟨Z1943,(R Z6863 u105 105),Z1943,Z1943⟩,⟨Z2754,Z7523,Z2754,Z2754⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1330,Z5702,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z7001,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7679 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z694,Z4836,Z694,Z694⟩,⟨(R u32 Z1520 32),(R Z6307 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z7141,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3262,(R Z7753 u105 105),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5080,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6720 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),(R Z7313 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z5138,Z1027,Z1027⟩,⟨Z1824,(R Z6761 u122 122),Z1824,Z1824⟩,⟨(R u112 Z2487 112),Z7376,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,⟨Z1185,Z5455,Z1185,Z1185⟩,⟨Z1976,Z6907,Z1976,Z1976⟩,⟨Z2796,(R (R Z7585 u89 89) u122 122),Z2796,Z2796⟩⟩,⟨⟨(R Z538 u9 9),Z4746,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1403,Z5847,Z1403,Z1403⟩,⟨Z2159,Z7030,Z2159,Z2159⟩,⟨Z3052,(R (R Z7705 u89 89) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z748,Z4910,Z748,Z748⟩,⟨(R u32 Z1575 32),Z6445,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R Z7204 u89 89),Z2319,Z2319⟩,⟨Z3337,Z7792,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u69 Z1071 69),Z5209,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨Z1854,Z6821,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7437 u89 89) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u32 Z1215 32),Z5596,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z6940,Z2004,Z2004⟩,⟨Z2840,(R Z7641 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z591,Z4768,Z591,Z591⟩,⟨(R u32 Z1431 32),Z6105,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2211,(R Z7084 u89 89),Z2211,Z2211⟩,⟨(R Z3152 u121 121),(R Z7721 u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4929,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6557 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R (R Z7245 u89 89) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7812 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨Z1126,Z5237,Z1126,Z1126⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6843,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z7494 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z386,Z3831,Z386,Z386⟩,⟨(R u57 Z1261 57),Z5641,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2032 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7664 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4790,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1484,Z6209,Z1484,Z1484⟩,⟨(R u48 Z2243 48),(R (R Z7125 u89 89) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R Z7741 u105 105),Z3234,Z3234⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5064,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,(R (R Z6643 u105 105) u122 122),Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R Z7273 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,(R Z7829 u105 105),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3670,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨Z1154,Z5265,Z1154,Z1154⟩,⟨Z1953,(R Z6867 u105 105),Z1953,Z1953⟩,⟨Z2762,(R Z7539 u105 105),Z2762,Z2762⟩⟩,⟨⟨Z497,Z3878,Z497,Z497⟩,⟨Z1350,Z5722,Z1350,Z1350⟩,⟨(R u112 Z2071 112),(R Z7009 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z7688 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z705,Z4852,Z705,Z705⟩,⟨(R u32 Z1532 32),Z6329,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z7152 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7763 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z992,Z5091,Z992,Z992⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z7340 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3533,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5158,Z1031,Z1031⟩,⟨Z1834,(R Z6776 u122 122),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R (R Z7380 u105 105) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨Z1192,Z5477,Z1192,Z1192⟩,⟨Z1984,(R Z6914 u122 122),Z1984,Z1984⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7614 u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z4753,Z557,Z557⟩,⟨(R Z1407 u89 89),Z6033,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7042 u89 89),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3078,(R (R Z7709 u89 89) u122 122),Z3078,Z3078⟩⟩,⟨⟨Z771,Z4914,Z771,Z771⟩,⟨(R u32 Z1580 32),(R Z6497 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,(R Z7227 u89 89),Z2337,Z2337⟩,⟨Z3359,(R Z7799 u105 105),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z153,Z3614,Z153,Z153⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨Z1860,(R Z6826 u122 122),Z1860,Z1860⟩,⟨Z2667,(R Z7446 u105 105),Z2667,Z2667⟩⟩,⟨⟨(R u69 Z341 69),Z3816,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1229 96),Z5606,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,(R Z6952 u105 105),Z2015,Z2015⟩,⟨Z2865,Z7646,Z2865,Z2865⟩⟩,⟨⟨Z605,Z4772,Z605,Z605⟩,⟨(R u96 Z1445 96),(R Z6127 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,(R Z7107 u89 89),Z2224,Z2224⟩,⟨(R Z3157 u121 121),(R Z7725 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z895,Z4935,Z895,Z895⟩,⟨(R u32 Z1637 32),Z6585,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z7249,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,Z7817,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3649,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1137,Z5241,Z1137,Z1137⟩,⟨(R u69 Z1912 69),(R Z6849 u105 105),(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R u113 Z2719 113),(R Z7512 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z401,Z3860,Z401,Z401⟩,⟨Z1315,Z5659,Z1315,Z1315⟩,⟨(R u48 Z2041 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7669 u105 105),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z648,Z4802,Z648,Z648⟩,⟨Z1502,Z6253,Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z7130 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3250,(R Z7745 u122 122),Z3250,Z3250⟩⟩,⟨⟨Z953,Z5069,Z953,Z953⟩,⟨(R (R Z1735 u33 33) u50 50),Z6673,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z7277 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,(R Z7834 u122 122),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z263,Z3680,Z263,Z263⟩,⟨Z1161,Z5343,Z1161,Z1161⟩,⟨Z1958,(R Z6881 u122 122),Z1958,Z1958⟩,⟨Z2775,(R Z7547 u105 105),Z2775,Z2775⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3883,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1358 u89 89) u122 122),Z5735,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2079,(R Z7013 u122 122),Z2079,Z2079⟩,⟨Z3009,(R Z7692 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z716,Z4858,Z716,Z716⟩,⟨(R u96 Z1547 96),Z6369,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z7156 u105 105),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7770,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1005,Z5096,Z1005,Z1005⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6737 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R (R Z7346 u89 89) u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3560,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1040,Z5194,Z1040,Z1040⟩,⟨Z1844,Z6787,Z1844,Z1844⟩,⟨(R u113 Z2558 113),Z7403,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3760,Z320,Z320⟩,⟨Z1197,Z5490,Z1197,Z1197⟩,⟨Z1992,Z6922,Z1992,Z1992⟩,⟨Z2822,(R Z7633 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R Z563 u67 67),Z4759,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1411,Z6061,Z1411,Z1411⟩,⟨(R (R Z2187 u105 105) u122 122),Z7048,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R Z3104 u122 122),(R (R Z7713 u89 89) u105 105),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z775,Z4920,Z775,Z775⟩,⟨(R u96 Z1600 96),(R (R Z6507 u89 89) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u105 105),(R Z7235 u122 122),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3376,Z7803,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨Z1105,Z5218,Z1105,Z1105⟩,⟨Z1869,(R (R Z6832 u89 89) u105 105),Z1869,Z1869⟩,⟨Z2673,(R Z7469 u105 105),Z2673,Z2673⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨(R u96 Z1238 96),Z5622,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z6972,Z2022,Z2022⟩,⟨Z2870,Z7652,Z2870,Z2870⟩⟩,⟨⟨Z617,Z4776,Z617,Z617⟩,⟨(R u96 Z1452 96),Z6145,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2234,(R Z7115 u122 122),Z2234,Z2234⟩,⟨Z3184,(R Z7729 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5008,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6613,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R Z7254 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,(R Z7821 u105 105),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3656,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z1141,Z5249,Z1141,Z1141⟩,⟨Z1930,Z6858,Z1930,Z1930⟩,⟨Z2734,(R Z7518 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1325,Z5684,Z1325,Z1325⟩,⟨(R u48 Z2048 48),(R Z6994 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7673,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R u69 Z659 69),Z4810,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R Z1515 u89 89),Z6273,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),Z7135,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3255,(R Z7749 u105 105),Z3255,Z3255⟩⟩,⟨⟨Z967,Z5073,Z967,Z967⟩,⟨Z1750,Z6714,Z1750,Z1750⟩,⟨(R u112 Z2429 112),(R Z7290 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R Z7850 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3701,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1166,Z5422,Z1166,Z1166⟩,⟨Z1967,Z6892,Z1967,Z1967⟩,⟨Z2781,(R Z7558 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R Z511 u66 66),Z4733,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1375,Z5747,Z1375,Z1375⟩,⟨(R u57 Z2095 57),(R Z7018 u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3031,(R Z7696 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z720,Z4886,Z720,Z720⟩,⟨(R u96 Z1557 96),Z6385,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,(R Z7167 u122 122),Z2310,Z2310⟩,⟨Z3322,Z7774,Z3322,Z3322⟩⟩,⟨⟨Z1016,Z5107,Z1016,Z1016⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6741 u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2469 48),(R (R Z7350 u89 89) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,Z5120,Z1022,Z1022⟩,⟨Z1820,(R Z6753 u89 89),Z1820,Z1820⟩,⟨(R u112 Z2477 112),(R Z7363 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u69 Z281 69),Z3710,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨Z1973,Z6903,Z1973,Z1973⟩,⟨Z2786,(R Z7578 u89 89),Z2786,Z2786⟩⟩,⟨⟨(R Z533 u9 9),Z4742,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨Z2146,(R Z7024 u122 122),Z2146,Z2146⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7701 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z738,Z4904,Z738,Z738⟩,⟨Z1570,Z6413,Z1570,Z1570⟩,⟨Z2316,(R Z7185 u122 122),Z2316,Z2316⟩,⟨Z3328,(R Z7781 u105 105),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5202,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1850,(R Z6803 u122 122),Z1850,Z1850⟩,⟨Z2647,(R Z7431 u122 122),Z2647,Z2647⟩⟩,⟨⟨(R u69 Z328 69),Z3793,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1206 32),Z5562,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1999,Z6928,Z1999,Z1999⟩,⟨(R Z2836 u115 115),(R Z7638 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z587,Z4764,Z587,Z587⟩,⟨(R u32 Z1424 32),Z6085,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,(R Z7061 u105 105),Z2205,Z2205⟩,⟨Z3134,(R Z7718 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4926,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z6537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z7242 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3385,(R Z7809 u122 122),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z184,Z3635,Z184,Z184⟩,⟨Z1119,Z5226,Z1119,Z1119⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6837 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2678 u115 115),(R Z7480 u122 122),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z379,Z3828,Z379,Z379⟩,⟨(R u96 Z1247 96),Z5630,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,(R Z6982 u89 89),Z2028,Z2028⟩,⟨Z2890,Z7661,Z2890,Z2890⟩⟩,⟨⟨Z634,Z4781,Z634,Z634⟩,⟨Z1471,Z6197,Z1471,Z1471⟩,⟨(R Z2239 u105 105),(R Z7122 u89 89),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3210 u122 122),(R Z7734 u105 105),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z931 u81 81),Z5059,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),(R Z6639 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,Z7268,Z2399,Z2399⟩,⟨Z3433,(R Z7826 u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3665,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z1945,(R Z6864 u105 105),Z1945,Z1945⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7524 u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z3875,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1332,Z5705,Z1332,Z1332⟩,⟨(R u112 Z2065 112),(R Z7002 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7682 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z702,Z4841,Z702,Z702⟩,⟨(R u32 Z1521 32),Z6309,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z7142 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7756 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨(R (R Z1761 u66 66) u97 97),Z6721,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),(R Z7325 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,Z5140,Z1028,Z1028⟩,⟨Z1825,Z6763,Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R Z7377 u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1187,Z5460,Z1187,Z1187⟩,⟨Z1977,Z6908,Z1977,Z1977⟩,⟨Z2797,(R Z7587 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z544,Z4749,Z544,Z544⟩,⟨Z1404,Z5848,Z1404,Z1404⟩,⟨Z2162,(R Z7031 u122 122),Z2162,Z2162⟩,⟨Z3054,(R Z7706 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z749,Z4911,Z749,Z749⟩,⟨(R u32 Z1577 32),(R Z6449 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z7205,Z2329,Z2329⟩,⟨Z3339,(R Z7795 u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨(R u69 Z1082 69),Z5211,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨Z1856,(R Z6822 u105 105),Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7440 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨(R u32 Z1216 32),Z5599,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2009,(R Z6943 u122 122),Z2009,Z2009⟩,⟨Z2841,(R Z7642 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z593,Z4769,Z593,Z593⟩,⟨(R u32 Z1432 32),Z6109,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,(R Z7088 u105 105),Z2212,Z2212⟩,⟨(R Z3153 u121 121),(R Z7722 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4932,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z6569,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),(R Z7246 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,Z7814,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3642,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1128,Z5238,Z1128,Z1128⟩,⟨Z1899,Z6844,Z1899,Z1899⟩,⟨(R u113 Z2713 113),(R Z7501 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z3832,Z391,Z391⟩,⟨(R u57 Z1267 57),Z5647,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2035 48),(R Z6986 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7665,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4792,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1486,Z6213,Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z7126 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3235,Z7742,Z3235,Z3235⟩⟩,⟨⟨Z936,Z5065,Z936,Z936⟩,⟨Z1725,(R (R Z6644 u105 105) u122 122),Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R Z7274 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3441,(R (R Z7830 u105 105) u122 122),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1155,Z5266,Z1155,Z1155⟩,⟨Z1954,Z6874,Z1954,Z1954⟩,⟨Z2771,Z7541,Z2771,Z2771⟩⟩,⟨⟨Z498,Z3879,Z498,Z498⟩,⟨(R (R Z1355 u89 89) u122 122),Z5728,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2073 112),Z7010,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3000 57),(R Z7689 u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z707,Z4855,Z707,Z707⟩,⟨(R u32 Z1534 32),(R Z6357 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),(R Z7153 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7764,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z993,Z5092,Z993,Z993⟩,⟨Z1770,Z6726,Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R Z7343 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z5163,Z1037,Z1037⟩,⟨Z1839,(R Z6782 u89 89),Z1839,Z1839⟩,⟨(R u113 Z2552 113),(R Z7381 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨Z1193,Z5478,Z1193,Z1193⟩,⟨Z1988,Z6916,Z1988,Z1988⟩,⟨(R Z2812 u51 51),(R (R Z7615 u105 105) u122 122),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4754,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1408 u89 89),Z6037,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2184 u105 105),Z7043,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R Z3099 u122 122),(R Z7710 u89 89),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z772,Z4915,Z772,Z772⟩,⟨(R u32 Z1581 32),(R Z6501 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u105 105),Z7228,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3372,(R (R Z7800 u105 105) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z154,Z3615,Z154,Z154⟩,⟨Z1100,Z5215,Z1100,Z1100⟩,⟨Z1865,(R Z6829 u89 89),Z1865,Z1865⟩,⟨Z2668,Z7455,Z2668,Z2668⟩⟩,⟨⟨(R u69 Z342 69),Z3817,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1232 96),Z5615,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,(R Z6960 u89 89),Z2016,Z2016⟩,⟨Z2866,Z7648,Z2866,Z2866⟩⟩,⟨⟨Z612,Z4773,Z612,Z612⟩,⟨(R u96 Z1446 96),Z6129,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2225,Z7108,Z2225,Z2225⟩,⟨Z3180,(R Z7726 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z897,Z4936,Z897,Z897⟩,⟨(R u32 Z1639 32),Z6593,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2377 112),(R Z7250 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,(R Z7818 u105 105),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3651,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1138,Z5242,Z1138,Z1138⟩,⟨(R Z1918 u97 97),Z6852,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2720 113),(R Z7513 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,⟨Z1316,Z5675,Z1316,Z1316⟩,⟨(R u48 Z2044 48),(R Z6990 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7670 u105 105) u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R u69 Z652 69),Z4804,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1507,Z6257,Z1507,Z1507⟩,⟨(R u48 Z2254 48),Z7131,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3251,Z7746,Z3251,Z3251⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5070,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6677 u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z7280 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7838,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3683,Z267,Z267⟩,⟨Z1162,Z5369,Z1162,Z1162⟩,⟨Z1959,Z6889,Z1959,Z1959⟩,⟨Z2776,(R Z7548 u105 105),Z2776,Z2776⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3884,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1360,Z5736,Z1360,Z1360⟩,⟨Z2084,Z7014,Z2084,Z2084⟩,⟨(R u57 Z3011 57),(R Z7693 u89 89),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z717,Z4861,Z717,Z717⟩,⟨(R u96 Z1548 96),(R Z6373 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,(R Z7157 u105 105),Z2304,Z2304⟩,⟨Z3317,Z7771,Z3317,Z3317⟩⟩,⟨⟨Z1010,Z5098,Z1010,Z1010⟩,⟨(R (R Z1791 u33 33) u51 51),Z6738,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2464 48),(R Z7347 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3561,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,Z5195,Z1041,Z1041⟩,⟨Z1845,(R Z6795 u89 89),Z1845,Z1845⟩,⟨(R Z2574 u122 122),(R Z7404 u105 105),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R Z321 u5 5),Z3761,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1198,Z5491,Z1198,Z1198⟩,⟨Z1993,Z6924,Z1993,Z1993⟩,⟨Z2823,(R Z7634 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4760,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1412 u89 89),Z6065,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2188 u122 122),(R Z7050 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3105,(R (R Z7714 u89 89) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z777,Z4921,Z777,Z777⟩,⟨(R u96 Z1601 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u105 105),(R Z7238 u89 89),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3378,Z7804,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1108,Z5219,Z1108,Z1108⟩,⟨Z1870,(R Z6833 u89 89),Z1870,Z1870⟩,⟨Z2674,(R Z7470 u105 105),Z2674,Z2674⟩⟩,⟨⟨Z354,Z3824,Z354,Z354⟩,⟨(R u96 Z1241 96),Z5623,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z6974,Z2023,Z2023⟩,⟨Z2876,(R Z7653 u105 105),Z2876,Z2876⟩⟩,⟨⟨Z618,Z4777,Z618,Z618⟩,⟨(R u96 Z1456 96),Z6149,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R Z7118 u89 89),Z2235,Z2235⟩,⟨Z3192,(R (R Z7730 u89 89) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5014,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6621,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z7255,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,(R Z7822 u105 105),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3658,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1142,Z5251,Z1142,Z1142⟩,⟨Z1931,Z6859,Z1931,Z1931⟩,⟨Z2748,(R (R Z7519 u89 89) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨Z1327,Z5685,Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z6995,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7675 u122 122),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4811,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1517 u89 89),(R Z6281 u122 122),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2261 48),Z7137,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3259,(R Z7750 u105 105),Z3259,Z3259⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5074,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1752,Z6716,Z1752,Z1752⟩,⟨(R u112 Z2430 112),(R Z7291 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3467,Z7851,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3703,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1167,Z5434,Z1167,Z1167⟩,⟨Z1968,(R Z6894 u105 105),Z1968,Z1968⟩,⟨Z2782,Z7560,Z2782,Z2782⟩⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨Z1380,Z5748,Z1380,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7019 u105 105) u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3032,(R Z7697 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z721,Z4887,Z721,Z721⟩,⟨(R u96 Z1558 96),(R Z6389 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z7170 u122 122),Z2312,Z2312⟩,⟨Z3323,(R Z7776 u105 105),Z3323,Z3323⟩⟩,⟨⟨Z1017,Z5109,Z1017,Z1017⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6742,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z7352 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5122,Z1023,Z1023⟩,⟨Z1821,Z6754,Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R Z7370 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u69 Z282 69),Z3712,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1181,Z5446,Z1181,Z1181⟩,⟨Z1974,Z6905,Z1974,Z1974⟩,⟨Z2787,(R (R Z7581 u89 89) u105 105),Z2787,Z2787⟩⟩,⟨⟨(R Z535 u9 9),Z4743,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1395,Z5821,Z1395,Z1395⟩,⟨Z2156,Z7025,Z2156,Z2156⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7702 u89 89) u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z746,Z4906,Z746,Z746⟩,⟨(R u32 Z1573 32),Z6417,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2317,(R Z7191 u89 89),Z2317,Z2317⟩,⟨Z3333,Z7787,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5203,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1851,(R Z6818 u89 89),Z1851,Z1851⟩,⟨Z2648,(R Z7434 u89 89),Z2648,Z2648⟩⟩,⟨⟨(R u69 Z329 69),Z3794,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1210 32),Z5563,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,(R Z6929 u122 122),Z2001,Z2001⟩,⟨(R Z2838 u115 115),(R Z7639 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z588,Z4765,Z588,Z588⟩,⟨(R u32 Z1425 32),(R Z6089 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,(R Z7065 u122 122),Z2208,Z2208⟩,⟨Z3145,(R Z7719 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4927,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6541 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z7243 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z185,Z3637,Z185,Z185⟩,⟨Z1121,Z5228,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6840,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2679 u115 115),(R Z7486 u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1255,Z5634,Z1255,Z1255⟩,⟨Z2029,(R Z6983 u89 89),Z2029,Z2029⟩,⟨Z2891,Z7662,Z2891,Z2891⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4782,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1477,Z6201,Z1477,Z1477⟩,⟨(R Z2241 u105 105),(R Z7123 u89 89),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3211,Z7737,Z3211,Z3211⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5060,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z6641 u105 105) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z7269 u122 122),Z2401,Z2401⟩,⟨Z3434,(R (R Z7827 u105 105) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3666,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1149,Z5261,Z1149,Z1149⟩,⟨Z1948,(R Z6865 u105 105),Z1948,Z1948⟩,⟨(R Z2758 u53 53),(R Z7528 u122 122),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z3876,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1333,Z5713,Z1333,Z1333⟩,⟨(R u112 Z2067 112),Z7003,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7683,Z2962,Z2962⟩⟩,⟨⟨Z703,Z4846,Z703,Z703⟩,⟨(R u32 Z1523 32),Z6313,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z7145 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7759,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z990,Z5082,Z990,Z990⟩,⟨(R (R Z1762 u66 66) u97 97),Z6723,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),(R Z7332 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5142,Z1029,Z1029⟩,⟨Z1828,(R Z6768 u89 89),Z1828,Z1828⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R Z7378 u105 105),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,⟨Z1189,Z5461,Z1189,Z1189⟩,⟨Z1978,(R Z6910 u105 105),Z1978,Z1978⟩,⟨Z2807,(R Z7590 u105 105),Z2807,Z2807⟩⟩,⟨⟨Z545,Z4751,Z545,Z545⟩,⟨Z1405,Z5869,Z1405,Z1405⟩,⟨Z2177,(R Z7034 u122 122),Z2177,Z2177⟩,⟨Z3075,(R Z7707 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z761,Z4912,Z761,Z761⟩,⟨(R u32 Z1578 32),(R Z6451 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,(R Z7208 u105 105),Z2331,Z2331⟩,⟨Z3351,(R Z7797 u105 105),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3589,Z146,Z146⟩,⟨(R u69 Z1084 69),Z5212,(R u69 Z1084 69),(R u69 Z1084 69)⟩,⟨Z1857,Z6823,Z1857,Z1857⟩,⟨Z2665,(R (R Z7441 u89 89) u122 122),Z2665,Z2665⟩⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,⟨(R u32 Z1219 32),Z5603,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,(R Z6948 u89 89),Z2010,Z2010⟩,⟨Z2861,Z7644,Z2861,Z2861⟩⟩,⟨⟨Z594,Z4770,Z594,Z594⟩,⟨(R u96 Z1440 96),Z6113,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,(R Z7096 u89 89),Z2214,Z2214⟩,⟨(R Z3154 u121 121),(R Z7723 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z883,Z4933,Z883,Z883⟩,⟨(R u32 Z1630 32),Z6577,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),(R Z7247 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7815 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3644,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1133,Z5239,Z1133,Z1133⟩,⟨(R u69 Z1901 69),(R Z6845 u122 122),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u113 Z2714 113),Z7502,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R (R Z1275 u9 9) u17 17),Z5648,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),(R Z6987 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7667 u105 105),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R u69 Z646 69),Z4800,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1489,(R Z6221 u122 122),Z1489,Z1489⟩,⟨(R u48 Z2248 48),(R Z7127 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3236,Z7743,Z3236,Z3236⟩⟩,⟨⟨Z941,Z5066,Z941,Z941⟩,⟨Z1730,(R Z6649 u105 105),Z1730,Z1730⟩,⟨(R u48 Z2406 48),(R (R Z7275 u105 105) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,(R (R Z7831 u105 105) u122 122),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z259,Z3675,Z259,Z259⟩,⟨Z1159,Z5272,Z1159,Z1159⟩,⟨Z1955,(R Z6875 u122 122),Z1955,Z1955⟩,⟨Z2772,Z7545,Z2772,Z2772⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨(R (R Z1356 u89 89) u122 122),Z5729,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2074 112),Z7011,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3002 57),(R (R Z7690 u89 89) u105 105),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z714,Z4856,Z714,Z714⟩,⟨(R u32 Z1535 32),Z6361,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),(R Z7154 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7766 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z997,Z5093,Z997,Z997⟩,⟨Z1772,Z6727,Z1772,Z1772⟩,⟨(R u48 Z2457 48),(R Z7344 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5176,Z1038,Z1038⟩,⟨Z1840,Z6784,Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z7382 u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨Z1194,Z5479,Z1194,Z1194⟩,⟨Z1989,Z6917,Z1989,Z1989⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7617 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4757,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1409 u89 89),Z6041,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7044,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R Z3101 u122 122),(R Z7711 u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z773,Z4916,Z773,Z773⟩,⟨(R u32 Z1582 32),(R (R Z6505 u89 89) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u105 105),Z7230,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3373,(R Z7801 u105 105),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z158,Z3616,Z158,Z158⟩,⟨Z1101,Z5216,Z1101,Z1101⟩,⟨Z1867,(R Z6830 u89 89),Z1867,Z1867⟩,⟨Z2669,(R Z7465 u122 122),Z2669,Z2669⟩⟩,⟨⟨Z346,Z3820,Z346,Z346⟩,⟨(R u96 Z1235 96),Z5618,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,(R Z6964 u105 105),Z2020,Z2020⟩,⟨Z2867,(R Z7649 u122 122),Z2867,Z2867⟩⟩,⟨⟨Z614,Z4774,Z614,Z614⟩,⟨(R u96 Z1450 96),Z6133,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R Z7111 u105 105),Z2232,Z2232⟩,⟨Z3181,(R (R Z7727 u89 89) u122 122),Z3181,Z3181⟩⟩,⟨⟨Z900,Z4945,Z900,Z900⟩,⟨(R u32 Z1642 32),(R Z6601 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z7251,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3417,(R Z7819 u105 105),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3653,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1139,Z5244,Z1139,Z1139⟩,⟨Z1924,(R Z6856 u105 105),Z1924,Z1924⟩,⟨(R u113 Z2724 113),(R (R Z7515 u89 89) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z404,Z3862,Z404,Z404⟩,⟨Z1317,Z5677,Z1317,Z1317⟩,⟨(R u48 Z2045 48),(R Z6991 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7671 u105 105),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u69 Z653 69),Z4806,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1508,Z6261,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z7132,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3252,Z7747,Z3252,Z3252⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5071,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6685,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7284 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,(R Z7843 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3684,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1164,Z5375,Z1164,Z1164⟩,⟨Z1962,(R Z6890 u89 89),Z1962,Z1962⟩,⟨Z2778,(R (R Z7549 u105 105) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3885,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1362,Z5739,Z1362,Z1362⟩,⟨(R u57 Z2086 57),(R Z7016 u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3015 57),(R (R Z7694 u89 89) u122 122),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z718,Z4869,Z718,Z718⟩,⟨(R u96 Z1549 96),Z6377,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,(R Z7160 u122 122),Z2306,Z2306⟩,⟨Z3319,Z7772,Z3319,Z3319⟩⟩,⟨⟨Z1014,Z5100,Z1014,Z1014⟩,⟨Z1796,Z6739,Z1796,Z1796⟩,⟨(R u48 Z2465 48),(R Z7348 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5197,Z1042,Z1042⟩,⟨Z1846,Z6796,Z1846,Z1846⟩,⟨Z2628,Z7410,Z2628,Z2628⟩⟩,⟨⟨(R Z322 u5 5),Z3762,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1200,Z5492,Z1200,Z1200⟩,⟨Z1995,(R Z6925 u105 105),Z1995,Z1995⟩,⟨Z2833,(R Z7635 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z565,Z4761,Z565,Z565⟩,⟨(R u32 Z1414 32),Z6069,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R Z7057 u89 89),Z2189,Z2189⟩,⟨Z3108,(R (R (R Z7715 u89 89) u105 105) u122 122),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4922,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6509 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z7239 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,(R Z7805 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨Z1871,(R Z6834 u89 89),Z1871,Z1871⟩,⟨(R Z2675 u115 115),(R (R Z7471 u105 105) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,⟨(R u96 Z1242 96),Z5625,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,(R Z6975 u105 105),Z2025,Z2025⟩,⟨Z2879,Z7656,Z2879,Z2879⟩⟩,⟨⟨Z621,Z4778,Z621,Z621⟩,⟨(R u96 Z1457 96),Z6153,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u105 105),(R Z7119 u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3193,(R (R Z7731 u89 89) u122 122),Z3193,Z3193⟩⟩,⟨⟨Z920,Z5022,Z920,Z920⟩,⟨(R u96 Z1648 96),Z6625,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z7258 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3425,(R Z7823 u105 105),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3660,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1144,Z5255,Z1144,Z1144⟩,⟨Z1932,(R Z6860 u122 122),Z1932,Z1932⟩,⟨Z2749,(R Z7520 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1328,Z5690,Z1328,Z1328⟩,⟨(R u112 Z2058 112),Z6996,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),Z7676,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z4831,Z671,Z671⟩,⟨(R Z1518 u89 89),Z6289,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2269 112),(R Z7138 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,(R (R Z7751 u105 105) u122 122),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5075,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z7302,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3706,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1173,Z5435,Z1173,Z1173⟩,⟨Z1969,Z6896,Z1969,Z1969⟩,⟨Z2783,(R Z7567 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨Z1381,Z5749,Z1381,Z1381⟩,⟨Z2136,(R Z7020 u105 105),Z2136,Z2136⟩,⟨Z3035,(R (R Z7698 u89 89) u105 105),Z3035,Z3035⟩⟩,⟨⟨Z723,Z4898,Z723,Z723⟩,⟨(R u96 Z1559 96),(R Z6405 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z7171 u122 122),Z2313,Z2313⟩,⟨Z3325,(R Z7777 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z1018,Z5111,Z1018,Z1018⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6745 u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z7354,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30504 ok30504)
