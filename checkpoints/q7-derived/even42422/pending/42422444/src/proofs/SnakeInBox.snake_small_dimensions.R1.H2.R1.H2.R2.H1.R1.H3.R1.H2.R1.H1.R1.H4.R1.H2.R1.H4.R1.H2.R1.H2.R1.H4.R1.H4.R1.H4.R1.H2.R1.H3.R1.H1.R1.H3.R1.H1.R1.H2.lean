import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s30468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600842263873569800208) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 9224038644374604775432) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 7453250299084138692628) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706483601589) (lf 130849266565224) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13624500363) (lf 9150368770466037219352) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 9076870015751124008968) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 1107978974740693014) (lf 14295916693) (lf 14295916693)) (lf 9372076526007534436538)) (node (node (lf 115460667506835) (lf 7822176178857304195102) (lf 115460667506835) (lf 115460667506835)) (node (lf 16711622809) (lf 9002812825677532119052) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 13288407110) (lf 8389369947) (lf 8389369947)) (lf 3457297)) (node (node (lf 270361) (lf 7379535399074901999670) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 7305712371992677990414) (lf 2105535) (lf 2105535)) (node (lf 7584161865) (lf 1107978974741233706) (lf 7584161865) (lf 7584161865)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 7379400274593406222360) (lf 4764803079) (lf 4764803079)) (node (lf 34637770743823) (lf 115457848393736) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 7748542319452104507412) (lf 131405532717199) (lf 131405532717199)) (lf 1684415537855774774)) (node (node (lf 774704907479523466) (lf 7896026202248525037592) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170901) (lf 81373255860236) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748167) (lf 1071967769371164694) (lf 119311441748167) (lf 119311441748167)) (lf 140204578889967)) (node (node (lf 117108525703317) (lf 9298059819944828796958) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004373065261226) (lf 9003083041655174840332) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832738461) (lf 16509747304) (lf 14832738461) (lf 14832738461)) (lf 3473695)) (node (node (lf 1324083581899038726) (lf 11946434610) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1468220762757849094) (lf 945833994321805326) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8389501005) (lf 9224281861844227407922) (lf 8389501005) (lf 8389501005)) (lf 3244397))) (node (node (node (lf 22541129293829) (lf 9150296712871999160344) (lf 22541129293829) (lf 22541129293829)) (node (lf 7010555477762724118670) (lf 9002776794681489833992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 1071938082557493268) (lf 16174948559) (lf 16174948559)) (lf 66528440393833)) (node (node (lf 113811198697611) (lf 8043681219631762702360) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424633258007) (lf 891789696731103244) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 1108019656671526934) (lf 8120901719) (lf 8120901719)) (lf 1056881)) (node (node (lf 84023517546408279781031942) (lf 9150404808059149271080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091067) (lf 9224038647673139658766) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 891803992932794406) (lf 17114587343) (lf 17114587343)) (lf 3506477)) (node (node (lf 1035927981128999046) (lf 7748263089678137262088) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512009) (lf 9224480000436622770190) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 9003083062545895768114) (lf 140203773452463) (lf 140203773452463)) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 9297915701458217795608) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879686313) (lf 909801898499457032) (lf 11879686313) (lf 11879686313)) (node (lf 120410819158163) (lf 884758) (lf 120410819158163) (lf 120410819158163)) (lf 1702429936633724986)) (node (node (lf 114908697043081) (lf 9150548914451132366872) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 134149814779916) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 11409391658) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 846764701413179532) (lf 7379508373079091216430) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325111) (lf 108861181181966) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 801734199408476202) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 1342104577880981547) (lf 639585921125171208) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 981897982156300426) (lf 111060607123476) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16443662547) (lf 111057923014730) (lf 16443662547) (lf 16443662547)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1161938600137375748) (lf 9150404794865009737744) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879686315) (lf 891787497707847688) (lf 11879686315) (lf 11879686315)) (node (lf 61028197523471) (lf 9002776801278559600660) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 1126030756914511976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944059559941) (lf 6862999526919656341528) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376486105234) (lf 639588114377064460) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16443482325) (lf 945853783786012694) (lf 16443482325) (lf 16443482325)) (lf 139105067245789)) (node (node (lf 46730922074117) (lf 7379472335485979164702) (lf 46730922074117) (lf 46730922074117)) (node (lf 67623924949035) (lf 909804097791148044) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 135253218738246) (lf 6241820701) (lf 6241820701)) (lf 3211543)) (node (node (lf 1319065) (lf 7896107285733515526202) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 801718806245687310) (lf 2105529) (lf 2105529)) (node (lf 16846282987) (lf 7748524321546269409330) (lf 16846282987) (lf 16846282987)) (lf 3293523))) (node (node (node (lf 2617434119) (lf 6346391613663047041048) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510351) (lf 134149546344456) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 9076707892761608142868) (lf 131406606491791) (lf 131406606491791)) (lf 136905775440087)) (node (node (lf 918828892453732493) (lf 9297978751853001097240) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058197) (lf 7305577262904345001996) (lf 12685058197) (lf 12685058197)) (node (lf 135804653068499) (lf 115455969345558) (lf 135804653068499) (lf 135804653068499)) (lf 140204578824383)) (node (node (lf 954848893111279762) (lf 7379481348182792060968) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094124085) (lf 81373390077966) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 16509747308) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 96218610196615) (lf 2105448) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 1071934784022577166) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314162220) (lf 9002956961756329164850) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 6420223625954293252120) (lf 40134925950981) (lf 40134925950981)) (node (lf 8781505959783715618958) (lf 7748434226463977652232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 9003083046053221351444) (lf 14027432081) (lf 14027432081)) (lf 113643749955257345633878072)) (node (node (lf 7600842271574581174410) (lf 9371846792941266337816) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101717107957927) (lf 1071933684510277644) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 108862791794726) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 828750302635262088) (lf 7600959370658021179432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12684992669) (lf 801718802353143822) (lf 12684992669) (lf 12684992669)) (node (lf 1056861) (lf 945847188461338662) (lf 1056861) (lf 1056861)) (lf 3309875)) (node (node (lf 31338833174537) (lf 9002641686692668473352) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 891794094777614356) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 909835983359918150) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277179))) (node (node (node (lf 1006739467) (lf 7600833261072361553944) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 945830695518486536) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 16778215446) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 139105067163867)) (node (node (lf 7674638256168252850312) (lf 6715326497336932417564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 747674510937079820) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 137450362978346) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 1302559) (lf 7822320302841473335342) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9530343438) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 891806191956049962) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 102816082665643) (lf 9224011622776840503304) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 130851816718356) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1126010965705162826) (lf 16577880243) (lf 16577880243)) (lf 7600743184681767469072)))) (node (node (node (node (lf 9799024774) (lf 9150485859658302554128) (lf 9799024774) (lf 9799024774)) (node (lf 11879686285) (lf 74774038626312) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967751) (lf 7748434233061047418900) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135041812513849524) (lf 1108016358136594540) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 81000834017453136196747268) (lf 7896017195049270280216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834773) (lf 7748272099076415275020) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1098976173398310934) (lf 1761367) (lf 1761367)) (lf 9445872513900345000124)) (node (node (lf 83418980840614172431630340) (lf 7379508364282998194206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393267) (lf 8781596011980690964492) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 14093713490) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 12081004712) (lf 10805673996) (lf 12081004712) (lf 12081004712)) (node (lf 1671368) (lf 7748524301755060109326) (lf 1671368) (lf 1671368)) (node (lf 16846250155) (lf 9076689894855773044786) (lf 16846250155) (lf 16846250155)) (lf 3424597))) (node (node (node (lf 11208302727) (lf 6862900447727854010392) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 7305658325498614562824) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 8781596016378737475604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204310192311)) (node (node (lf 43432789811215) (lf 7896044216647034552344) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 666609717912698892) (lf 1499191) (lf 1499191)) (node (lf 999917878962176198) (lf 130849266532374) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445881521099734106302)) (node (node (lf 30238650343447) (lf 7379508369780556333096) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 7305577264003856629774) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 137454926381166) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 127004935774343) (lf 17248993398) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035941177416278150) (lf 1071934784022609934) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648386740367253582) (lf 1071954575231877170) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 7379454317788934766616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702993) (lf 7453376393276635529224) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 9224470996535902896148) (lf 1728595) (lf 1728595)) (lf 1153058410315055288)) (node (node (lf 9346855575561) (lf 8043708241229526974488) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322675) (lf 93467883945996) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885013) (lf 11140956198) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 9150485872852442087464) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341815) (lf 78072305074190) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 1107976775717945382) (lf 1827025) (lf 1827025)) (lf 3359035)) (node (node (lf 11342766217) (lf 639585915353808904) (lf 11342766217) (lf 11342766217)) (node (lf 1486237360156401674) (lf 81371108392980) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856946281) (lf 9224317901636362715206) (lf 62129856946281) (lf 62129856946281)) (lf 3391869))) (node (node (node (lf 5033287691) (lf 6862972505321892069400) (lf 5033287691) (lf 5033287691)) (node (lf 1378133375436881971) (lf 1071931485487693832) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544200349672429731860) (lf 801734195516096534) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578791643)) (node (node (lf 3422724115) (lf 7896026204447548293148) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 765688909446594572) (lf 12416639145) (lf 12416639145)) (node (lf 999920078253867210) (lf 11946229810) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326217)) (node (node (lf 10551960982613844549646) (lf 7896134300734210031662) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 137448483930126) (lf 17114325167) (lf 17114325167)) (node (lf 958573) (lf 945849387216158762) (lf 958573) (lf 958573)) (lf 3195211)) (node (node (lf 129205167038635) (lf 6567707497755597504520) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738507) (lf 6272640663966070390804) (lf 14832738507) (lf 14832738507)) (node (lf 2007157) (lf 1071972167417921618) (lf 2007157) (lf 2007157)) (lf 9150269686876188377104)))) (node (node (node (node (lf 1105927) (lf 6420169582758764707864) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 1125974681820774408) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717255) (lf 9076599806370551054356) (lf 131405532717255) (lf 131405532717255)) (lf 69827109511223)) (node (node (lf 112710479093899) (lf 7379517368183718068248) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622771) (lf 9002650696090946486284) (lf 12416622771) (lf 12416622771)) (node (lf 47834326425623) (lf 108858631045142) (lf 47834326425623) (lf 47834326425623)) (lf 69827243729007)) (node (node (lf 99516339626131) (lf 7600959365160463040542) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001528610987) (lf 1125976880844701708) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 135254024044626) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 1368103) (lf 9933168660) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 909805197034340366) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7584194605) (lf 909824988512075826) (lf 7584194605) (lf 7584194605)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 7822131139562495524888) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 9076545756577952743432) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 1071938082557460500) (lf 5436465169) (lf 5436465169)) (lf 9150697582724241866934)) (node (node (lf 43433863667727) (lf 9371783742546483036184) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 9224038646573628030988) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 130849266565142) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105473)) (node (node (lf 47832447049751) (lf 7600878305864728363048) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 666610817424326670) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 9224137740059081523238) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 127005875298439) (lf 6124949611188743929864) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453641) (lf 9003083042754686468110) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 1071954575231909938) (lf 140203773485263) (lf 140203773485263)) (lf 3309943))) (node (node (node (lf 110512261177481) (lf 7895963151853741735960) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 8781541966586139164680) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157712302098) (lf 11945787414) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 69827377979451)) (node (node (lf 79724190736521) (lf 9371873814539030609944) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311026) (lf 115458116829196) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711884953) (lf 97867943788586) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 10478164998020239958028) (lf 9150512894450206359592) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 1125977980355657742) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 1125991174495895590) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 12416524425) (lf 7305550239107557474312) (lf 12416524425) (lf 12416524425)) (node (lf 129206375243915) (lf 91269397528596) (lf 129206375243915) (lf 129206375243915)) (node (lf 1153054011731607728) (lf 1071965570348187718) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 7822203197156533583896) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 1098953083654602760) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832804051) (lf 93465468026902) (lf 14832804051) (lf 14832804051)) (lf 9372081034555501134010)) (node (node (lf 5570453523) (lf 6715371534432717832222) (lf 5570453523) (lf 5570453523)) (node (lf 12416622745) (lf 9224137725765430362124) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868874) (lf 135251876560946) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293453)) (node (node (lf 122058542678175) (lf 7379517383576880857140) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564861) (lf 765690008958222350) (lf 1564861) (lf 1564861)) (node (lf 16577781959) (lf 1098971775352242218) (lf 16577781959) (lf 16577781959)) (lf 3342667)) (node (node (lf 1053944579064430763) (lf 666607518889443336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990906280989769868) (lf 747678908983590932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528305913909) (lf 1071972167417954386) (lf 66528305913909) (lf 66528305913909)) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 90117) (lf 7895990169053459496976) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 9126985736) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 765693307493105684) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 134148204101736) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 909820592747806859) (lf 9297942723055982067736) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 837769598330101906) (lf 9224443968341068857352) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134704470319253) (lf 1125993373518610454) (lf 134704470319253) (lf 134704470319253)) (lf 68727732084845)) (node (node (lf 1220629) (lf 7895963155152276619294) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 891789699013197836) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 13288439878) (lf 6241869853) (lf 6241869853)) (lf 3178773)) (node (node (lf 270353) (lf 7822320307239519846454) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 7453286324582622838798) (lf 1548473) (lf 1548473)) (node (lf 7584161833) (lf 1125993373519151146) (lf 7584161833) (lf 7584161833)) (lf 3195219))) (node (node (node (lf 1543626759) (lf 7600761203478323494936) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810447) (lf 9127657480) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491847) (lf 909808495569223700) (lf 131406606491847) (lf 131406606491847)) (lf 140204444672231)) (node (node (lf 918820095555379338) (lf 8043600154838469885976) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154611) (lf 6124985642184786214924) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415315) (lf 1107996566926999574) (lf 135804250415315) (lf 135804250415315)) (lf 140204578889951)) (node (node (lf 117110136316053) (lf 7379472340983537303592) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126003273486450858) (lf 9076870017950147264524) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353181) (lf 16778215528) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 1324087979945549830) (lf 14094180434) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 118211393167559) (lf 8781596013080202592270) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389500973) (lf 945853785262669874) (lf 8389500973) (lf 8389500973)) (lf 3342701))) (node (node (node (lf 40133315338245) (lf 9297870665461944008728) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959783715651750) (lf 9076563770976462258184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 1098959680724369428) (lf 14027448465) (lf 14027448465)) (lf 66528305946681)) (node (node (lf 6420178585566483398790) (lf 8855337958876459368472) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638307581975) (lf 909804095509020684) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1126035154961088534) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 1253401) (lf 7379535391378320605224) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9529638926) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 909818391173873702) (lf 14966972575) (lf 14966972575)) (lf 3195187)) (node (node (lf 1035927981531652230) (lf 630578721601978376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399305) (lf 9932292116) (lf 14027399305) (lf 14027399305)) (node (lf 140203773255855) (lf 9076870038840868192306) (lf 140203773255855) (lf 140203773255855)) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 9371702677753190219800) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879686289) (lf 909801898767892488) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 15972810774) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204713140459)) (node (node (lf 6493974569610265067656) (lf 9371909843336049639448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655861) (lf 135249326424076) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 130853293113386) (lf 121510733439179) (lf 121510733439179)) (lf 3482023)) (node (node (lf 990879889489035404) (lf 7600878309163263246382) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325103) (lf 111060204470286) (lf 12819325103) (lf 12819325103)) (node (lf 9445732885817342951584) (lf 9002812842170206535722) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 1342097980676988938) (lf 8781289765007005958152) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1053955576194228362) (lf 115458653700116) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16443662515) (lf 1071967769371410506) (lf 16443662515) (lf 16443662515)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1138823) (lf 9297978747454954586128) (lf 1138823) (lf 1138823)) (node (lf 12684992683) (lf 909801896485765128) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465358) (lf 9224137730163476873236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982863572) (lf 1126034055449444456) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 42332338626565) (lf 7379508360984463310872) (lf 42332338626565) (lf 42332338626565)) (node (lf 1089973376620322962) (lf 78074720927756) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832803989) (lf 97863514603542) (lf 14832803989) (lf 14832803989)) (lf 139105067245757)) (node (node (lf 46732801155093) (lf 7379481342685233922078) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 9002920912068589207564) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369933) (lf 137452242026566) (lf 8389369933) (lf 8389369933)) (lf 3227927)) (node (node (lf 1319057) (lf 9150539933640156676168) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 8781451897892126474254) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040943819) (lf 891810589734125618) (lf 16040943819) (lf 16040943819)) (lf 3342675))) (node (node (node (lf 4764917767) (lf 6420178589958019465240) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 135249057988616) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 9224281845351552991252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775308983)) (node (node (lf 1171471) (lf 9371765728147973521432) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 7453151215494289850380) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164807) (lf 1071972167417741334) (lf 135804116164807) (lf 135804116164807)) (lf 140204310388927)) (node (node (lf 954862087250813074) (lf 7600842277067709333544) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094124061) (lf 6124985643284297842702) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 16778215532) (lf 6376087583) (lf 6376087583)) (lf 3260711)) (node (node (lf 127005338443943) (lf 1319020) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 1098956382189453326) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 9076743938051301589042) (lf 1957999) (lf 1957999)) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 6641584554839210524696) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 801715507442368520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 9076870022348193775636) (lf 16174948553) (lf 16174948553)) (lf 136905775554777)) (node (node (lf 7600842271574581174406) (lf 7600977376260437671960) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669491) (lf 1107962482066112524) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 111061815083046) (lf 16711885015) (lf 16711885015)) (lf 3162371)) (node (node (lf 972865490711117960) (lf 7822320299542938452008) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16980091053) (lf 891790796242731022) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 91266713714726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 57727112241161) (lf 9076428662987640897544) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 909808493555531796) (lf 50033081294923) (lf 50033081294923)) (node (lf 9372026984762365821102) (lf 945864780378947654) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309947))) (node (node (node (lf 2885787659) (lf 7895981166252251250712) (lf 2885787659) (lf 2885787659)) (node (lf 16174686353) (lf 945830695786921992) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 891803990382395414) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 139105067163835)) (node (node (lf 7674638256168252833928) (lf 7379409283991684235292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 9002758782482003574796) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356819) (lf 108863597101106) (lf 138003676356819) (lf 138003676356819)) (lf 3178761)) (node (node (lf 34636696838159) (lf 7896107279136445759534) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 130851414065166) (lf 12819292319) (lf 12819292319)) (node (lf 16242262246) (lf 8781541985277836836906) (lf 16242262246) (lf 16242262246)) (lf 3260743)) (node (node (lf 96218878664843) (lf 666607513118081032) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710733) (lf 134150351650836) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 1071967769371443274) (lf 16846315731) (lf 16846315731)) (lf 7895891089861657165840)))) (node (node (node (node (lf 872488965) (lf 8855401004873196158992) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 1071931485487022088) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 801722104512135188) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982617780) (lf 1126034055449444460) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 95117487743115) (lf 8043591147639215128600) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412501) (lf 639588119879991308) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 1107983372787269654) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606779068)) (node (node (lf 86321931657363) (lf 7896017198347805163550) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393259) (lf 76973062553612) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853197) (lf 14093746258) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 1409192) (lf 9396297740) (lf 1409192) (lf 1409192)) (node (lf 1736904) (lf 891790798524825614) (lf 1736904) (lf 1736904)) (node (lf 15772246187) (lf 9224263847445717893170) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 7379409281792660979736) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 747672311913824264) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 9002956945263654748180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372063017957968363734)) (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 8781316788803793485836) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101266) (lf 134148204068886) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445881521099733975230)) (node (node (lf 47830836387863) (lf 7600869298665473605672) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 7453151216593801478158) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 135256305746036) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 100617059360903) (lf 5239505895649074839560) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 1098956382189486094) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1648379043718479918) (lf 1098976173398753330) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211639))) (node (node (node (lf 79791760605864921497911300) (lf 7527028270378879615000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670225) (lf 7748524298456525225992) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 9224480003735157653524) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410180837560)) (node (node (lf 26939175854089) (lf 8855364980474223640600) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 97865930522636) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 130853024677926) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 1286173) (lf 9298059825442386935848) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 78072573509646) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 1125991174495862822) (lf 2105567) (lf 2105567)) (lf 3506491)) (node (node (lf 97318121824393) (lf 78074452492296) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290619402) (lf 1071938082556788756) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 111225898279995991730552880) (lf 1071965570348154950) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3416479))) (node (node (node (lf 5033517067) (lf 7379481339386699038744) (lf 5033517067) (lf 5033517067)) (node (lf 1378131176279400466) (lf 1107960283043528712) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 12544308438262711230484) (lf 891806189405683734) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 140204578791611)) (node (node (lf 5570207763) (lf 6346436652957855711262) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 765688909715030028) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051474) (lf 11946262578) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3391755)) (node (node (lf 122608365592719) (lf 8855364992568851546158) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 747675610448707598) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 945849387484594218) (lf 16577847527) (lf 16577847527)) (lf 3244363)) (node (node (lf 102816082649227) (lf 7305577260705321746440) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980237) (lf 6567788569145960087572) (lf 13758980237) (lf 13758980237)) (node (lf 8389599349) (lf 1098993765584797778) (lf 8389599349) (lf 8389599349)) (lf 9297843639466133225488)))) (node (node (node (node (lf 1006706695) (lf 6641530511643681980440) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743847) (lf 91268592222216) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 9224173758960495902740) (lf 113813078204559) (lf 113813078204559)) (lf 66528440148023)) (node (node (lf 112711552835723) (lf 7527091320773662916632) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025331) (lf 9076437672385918910476) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 945866977925742614) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634616894)) (node (node (lf 117108525670547) (lf 7822320294045380313118) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 1071933684510982156) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 884840) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 30239724216359) (lf 17248190484) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664488512367419398) (lf 909805197302775822) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 68727060930637) (lf 8781560004074392862770) (lf 68727060930637) (lf 68727060930637)) (lf 3473761))) (node (node (node (lf 891803995215036551) (lf 7895918115857467949080) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 131404458746023) (lf 765686710423339016) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 1098959680724336660) (lf 7583965201) (lf 7583965201)) (lf 9372063017957162926262)) (node (node (lf 81605370723237347941498886) (lf 7600959361861928157208) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638307680295) (lf 9395421196) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 135247849947158) (lf 1777753) (lf 1777753)) (lf 1056895)) (node (node (lf 84022336846697872777953286) (lf 7822239234749645635624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107381) (lf 8781316789903305113614) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 801732000116785190) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 819750800968704134) (lf 6567671468958578475016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259986953) (lf 9076870019049658892302) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 1098976173398786098) (lf 140203773485231) (lf 140203773485231)) (lf 3342711))) (node (node (node (lf 110512261243017) (lf 8043537104443686584344) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 9002902895471056437256) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846519826) (lf 13288128534) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 69827243499579)) (node (node (lf 97316511015053) (lf 7896161310237346398232) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107986675685277862) (lf 9396092940) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 111062083518506) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 85837127663781805736230924) (lf 7896161319033439420456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 91268994875406) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 9224443984833743274022) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 828759099802173576) (lf 7453124191697502322696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129207314800843) (lf 93468420816916) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663295664) (lf 9076870049835984470086) (lf 140753663295664) (lf 140753663295664)) (lf 3441023))) (node (node (node (lf 13624254603) (lf 7895990173451506008088) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 1107960283043561480) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206611) (lf 93465736462358) (lf 134705007206611) (lf 134705007206611)) (lf 9372081034555501002938)) (node (node (lf 12013707411) (lf 6862945487022662680606) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 7453286323483111211020) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 137450899849266) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 999903581619609742) (lf 7896026217641687826484) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 765690009226657806) (lf 1564857) (lf 1564857)) (node (lf 16577781927) (lf 1107978974741200938) (lf 16577781927) (lf 16577781927)) (lf 3391821)) (node (node (lf 1053937981860438154) (lf 8781316786604770230280) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 747678909252026388) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 1108000964973789266) (lf 68727329169461) (lf 68727329169461)) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 155653) (lf 7379517363785671557136) (lf 155653) (lf 155653)) (node (lf 11068316686594672508940) (lf 747672307484508168) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028197556239) (lf 765693307761541140) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 137447141638248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155085) (lf 9371729699350954491928) (lf 1155085) (lf 1155085)) (node (lf 1089973376620331187) (lf 9224479997138087886856) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16443449557) (lf 891810587452260374) (lf 16443449557) (lf 16443449557)) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 8043537107742221467678) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 891789699281633292) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 130855172161606) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 1319071) (lf 7896107283534492270646) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 7748434229762512535566) (lf 1548465) (lf 1548465)) (node (lf 8121032745) (lf 9224471008630530801706) (lf 8121032745) (lf 8121032745)) (lf 3227987))) (node (node (node (lf 2617368583) (lf 7895909108658213191704) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 9127690248) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 909808495837659156) (lf 122609439662223) (lf 122609439662223)) (lf 140204444672215)) (node (node (lf 918828891648401546) (lf 8855256894083166552088) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622741) (lf 6272559594774731063308) (lf 12416622741) (lf 12416622741)) (node (lf 135804250415303) (lf 1126010965704917014) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889919)) (node (node (lf 117110136348821) (lf 7600833269868454576168) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078634) (lf 9224470992137856385036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 15972810860) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 1324087980348203014) (lf 14093918290) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 127007486189767) (lf 9076743918260092289038) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 945853785531105330) (lf 7315497005) (lf 7315497005)) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 9371657641756916432920) (lf 22541666164741) (lf 22541666164741)) (node (lf 8781442908838841073806) (lf 7305712368694143107080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1107966880113328148) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445950812216)) (node (node (lf 7600770206283894702214) (lf 9150485864056349065240) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65425170161687) (lf 76972793446412) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901705) (lf 93469628776486) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 13745439023113) (lf 7600896320263237877800) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 747675606019391502) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 909818391442309158) (lf 17114587295) (lf 17114587295)) (lf 3227955)) (node (node (lf 1384489) (lf 630578721870413832) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 765693303332192276) (lf 14564270217) (lf 14564270217)) (node (lf 9372026984762366017742) (lf 9224443991430813040690) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 6420241640352802766872) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 8781559980984648679432) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 16375513110) (lf 981902380739747986) (lf 981902380739747986)) (lf 140204713140443)) (node (node (lf 7674566190327676371080) (lf 9298140881439586730008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 137448349712396) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 134151828045866) (lf 138003542139091) (lf 138003542139091)) (lf 3514795)) (node (node (lf 990895282853224596) (lf 7527172397661583638574) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819325087) (lf 115458251046926) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 9224173771055123808298) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 1342104577746755594) (lf 9002650693891923230728) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1053962173263995018) (lf 9932963860) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846348531) (lf 1098989367538286666) (lf 16846348531) (lf 16846348531)) (lf 6715299469142098378768)))) (node (node (node (node (lf 1204359) (lf 7600959357463881646096) (lf 1204359) (lf 1204359)) (node (lf 11611234445) (lf 945830694041600008) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300615) (lf 7305712375291212873748) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863540) (lf 1126035154961088616) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 80999653353768227677749252) (lf 7527082313574408159256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 6567680478356856487948) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 97863783038998) (lf 16443416725) (lf 16443416725)) (lf 1153060609606975708)) (node (node (lf 46732801122309) (lf 7895990176750040891422) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751533025091626) (lf 945832894541742092) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241755165) (lf 13556842570) (lf 6241755165) (lf 6241755165)) (lf 3277079)) (node (node (lf 12148121769) (lf 9150548940839411433544) (lf 12148121769) (lf 12148121769)) (node (lf 14295867593) (lf 9002812826777043746830) (lf 14295867593) (lf 14295867593)) (node (lf 16040943787) (lf 891810590002561074) (lf 16040943787) (lf 16040943787)) (lf 3375445))) (node (node (node (lf 4765048839) (lf 6641539518842936737816) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 137448081276936) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 945837292588253204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310323415)) (node (node (lf 17043571204107) (lf 7379535382582227583000) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443154581) (lf 7748299120674179547148) (lf 16443154581) (lf 16443154581)) (node (lf 135804653068487) (lf 1108000964973576214) (lf 135804653068487) (lf 135804653068487)) (lf 140204310257855)) (node (node (lf 954862087519248530) (lf 7895990182247599030312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107771) (lf 6272559595874242691086) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 134156391448686) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 100616656707719) (lf 2105452) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865450695) (lf 1107963581578412046) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826572574799) (lf 9224317890641246437426) (lf 69826572574799) (lf 69826572574799)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 6715371531134182948888) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719405) (lf 801715507710803976) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 9224443974938138624020) (lf 14027399313) (lf 14027399313)) (lf 136905775554745)) (node (node (lf 7600842271574514024582) (lf 7822347312344609701912) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802102669479) (lf 1125976880844029964) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 115459861659686) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 972878685320454292) (lf 7896107275837910876200) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091037) (lf 909805195020648462) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 1071947978162110502) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 11879653543) (lf 9224002615577585745928) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 945837291111366676) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9372026984762097385646) (lf 8781596043866528170054) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342715))) (node (node (node (lf 5033271307) (lf 6641611576436974796824) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 8781596009781667708936) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 91266444738582) (lf 1744981) (lf 1744981)) (lf 139105067032763)) (node (node (lf 1204243) (lf 7895918118056491204636) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 7453250294686092181516) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 111062620389426) (lf 138003676356811) (lf 138003676356811)) (lf 3211529)) (node (node (lf 52228882882575) (lf 8043681231726390607918) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 134149948997646) (lf 17114325175) (lf 17114325175)) (node (lf 893033) (lf 909820590197129258) (lf 893033) (lf 893033)) (lf 3293511)) (node (node (lf 129204361732267) (lf 81372987424776) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124504285802504204) (lf 135249863294996) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846315699) (lf 1098989367538319434) (lf 16846315699) (lf 16846315699)) (lf 8043465042451602014224)))) (node (node (node (node (lf 1409359877) (lf 5829873772398985314328) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123788) (lf 1098953083653898248) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967695) (lf 801722104780570644) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 9076897093423981297774) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787531) (lf 9150395792063801491480) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363464596172608782356) (lf 639588120148426764) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 52232641470487) (lf 1125997771565187094) (lf 52232641470487) (lf 52232641470487)) (lf 1153060609204125884)) (node (node (lf 99516071190675) (lf 7379517371482252951582) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276715) (lf 1071933684510949388) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353243) (lf 130855977467986) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 1474728) (lf 17248124940) (lf 1474728) (lf 1474728)) (node (lf 1736908) (lf 891790798793261070) (lf 1736908) (lf 1736908)) (node (lf 1126030764498567338) (lf 7748542335944778924082) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 7526983234382605828120) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 747672312182259720) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 9076743921558627172372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372063017957968363702)) (node (node (lf 43432789794827) (lf 9150422813661565763608) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796951) (lf 9002677717688710758412) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068102) (lf 135247849914390) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445881521099197104318)) (node (node (lf 47832447000599) (lf 7896017203845363302440) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 7748299121773691174926) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 137455329034356) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 127005875364007) (lf 630578716099051528) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 1107963581578444814) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648386740299874350) (lf 1107983372787712050) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 7600815246673852039192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 891787499989942280) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 11140382742) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2056315)) (node (node (lf 44531361898505) (lf 9150512885654113337368) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 108861046964236) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 135251071254566) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 10478020867438799912972) (lf 7822347321140702724136) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8523341883) (lf 1071934784021905422) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 1098969576329019430) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 101716168335497) (lf 6124958618387998687240) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 1098959680723664916) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663541456) (lf 1098987168515031110) (lf 140753663541456) (lf 140753663541456)) (lf 3441021))) (node (node (node (lf 9814001136676590682123) (lf 7527055291976643887128) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1378133375302656018) (lf 1125974681821446152) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14564368595) (lf 909820588183601174) (lf 14564368595) (lf 14564368595)) (lf 140204578660539)) (node (node (lf 3422740499) (lf 6420223629252828135454) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 8781415867995595816972) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967399051466) (lf 130853829984306) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3178765)) (node (node (lf 104464343359630) (lf 9150512897748741242926) (lf 104464343359630) (lf 104464343359630)) (node (lf 9371806279240076607646) (lf 747675610717143054) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040911047) (lf 93465736970282) (lf 16040911047) (lf 16040911047)) (lf 3260747)) (node (node (lf 129204361715851) (lf 7748299118475156291592) (lf 129204361715851) (lf 129204361715851)) (node (lf 14027432077) (lf 7305658332095684329492) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 1108000964973756498) (lf 68727597867093) (lf 68727597867093)) (lf 9371630615761105649680)))) (node (node (node (node (lf 1543577607) (lf 6715317487938654404632) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 93467615510536) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491851) (lf 7748524305053594992660) (lf 131406606491851) (lf 131406606491851)) (lf 69826975031351)) (node (node (lf 112711552868493) (lf 7600878297068635340824) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058227) (lf 9224011624975863758860) (lf 12685058227) (lf 12685058227)) (node (lf 65427317907479) (lf 111057654333462) (lf 65427317907479) (lf 65427317907479)) (lf 115457138711704186097745982)) (node (node (lf 117110136283283) (lf 7896107270340352737310) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844221098) (lf 1107962482066817036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832803997) (lf 15972810856) (lf 14832803997) (lf 14832803997)) (lf 3359007)) (node (node (lf 10846928735012546469894) (lf 141297177165844) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1468216364308684806) (lf 8781559984283183562766) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 68727060930605) (lf 9002920932959310135346) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 1122313) (lf 8043492068447412797464) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 765686710691774472) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1107966880113295380) (lf 14027448525) (lf 14027448525)) (lf 9372058511608756486326)) (node (node (lf 81605370723245044522893318) (lf 7822320290746845429784) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 30239992635415) (lf 765688905285681164) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 137447141638166) (lf 5973401685) (lf 5973401685)) (lf 1056893)) (node (node (lf 84023517438318590189256710) (lf 7896026211044618059816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 9002677718788222386190) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 801732000385220646) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 1035927981531660455) (lf 7305541231908302716936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027399367) (lf 9224443971639603740686) (lf 14027399367) (lf 14027399367)) (node (lf 131407411798191) (lf 1107983372787744818) (lf 131407411798191) (lf 131407411798191)) (lf 3408249))) (node (node (node (lf 756688309946753158) (lf 8855193843688383250456) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702673) (lf 9076689871766028861448) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 14093533206) (lf 120410953392339) (lf 120410953392339)) (lf 1702429936701104186)) (node (node (lf 114908697059469) (lf 8043744270026546003992) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9396125708) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909905995) (lf 115460130095146) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 103914386137229) (lf 8043744278822639026216) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 93468018163726) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 7453286339975785627690) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 1400875) (lf 7748272096877392019464) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 97866467393556) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 945866979402203210) (lf 16577896691) (lf 16577896691)) (lf 3506559))) (node (node (node (lf 11476787339) (lf 8043564126041450856472) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1125974681821478920) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510330785941) (lf 1071950177184858134) (lf 121510330785941) (lf 121510330785941)) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 7379454321087469649950) (lf 14161191059) (lf 14161191059)) (node (lf 12416524441) (lf 801717706465624076) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 111063962566726) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 270367) (lf 7822320306140008218676) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 8781415869095107444750) (lf 1564849) (lf 1564849)) (node (lf 15503777959) (lf 1125993373519118378) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 1053944578930204810) (lf 9002677715489687502856) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535523139655) (lf 8781397857995132813332) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852433461) (lf 9003083080138081812562) (lf 7852433461) (lf 7852433461)) (lf 7600815242275805528080))))) (node (node (node (node (node (lf 155659) (lf 7896026197850478526480) (lf 155659) (lf 155659)) (node (lf 11068532865974057410572) (lf 801715503818260488) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61029271330887) (lf 8781415872393642328084) (lf 61029271330887) (lf 61029271330887)) (node (lf 136905641074869) (lf 1099009158747635816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944059559947) (lf 6715425574329711493144) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177462849682) (lf 5460875833932270125068) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564368533) (lf 909824986230177814) (lf 14564368533) (lf 14564368533)) (lf 114852675792886373586534460)) (node (node (lf 29138736029701) (lf 9150341752166807830558) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638576115755) (lf 909804097522712588) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 134153707094086) (lf 8389369941) (lf 8389369941)) (lf 3293461)) (node (node (lf 1319069) (lf 9150485880549023481910) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 801718805977251854) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 7453376416366379712562) (lf 66528037642313) (lf 66528037642313)) (lf 3277139))) (node (node (node (lf 4764852231) (lf 6198817661073102192664) (lf 4764852231) (lf 4764852231)) (node (lf 97318524510375) (lf 130851011411976) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 8781559987581718446100) (lf 131405532684431) (lf 131405532684431)) (lf 140204444672183)) (node (node (lf 918828892453707914) (lf 9150404799263056248856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443187381) (lf 6567707499954620760076) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631495) (lf 115455700910102) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824415)) (node (node (lf 810733705035423890) (lf 6715398561528040243240) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1548349) (lf 9224479999337111142412) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 16375513196) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 100617059377319) (lf 1319016) (lf 100617059377319) (lf 100617059377319)) (node (lf 113812943986823) (lf 78072574181390) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792233005) (lf 8781596032871411892274) (lf 68726792233005) (lf 68726792233005)) (lf 3244399))) (node (node (node (lf 40133852209157) (lf 6346436649659320827928) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715651726) (lf 7453286321284087955464) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 1125981278891245588) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445145505848)) (node (node (lf 7600842263877932630150) (lf 9298059816646293913624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633159703) (lf 76973061881868) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 97867675353126) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 48929945329673) (lf 7527172394363048755240) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 765690004797308942) (lf 16980091061) (lf 16980091061)) (node (lf 9371950412022486253726) (lf 945847188192903206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277107)) (node (node (lf 26940786663433) (lf 8781280757807751200776) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882211819656) (lf 801722100888027156) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9372026984762366017710) (lf 9224480020227832070194) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244411))) (node (node (node (lf 1138699) (lf 7379472332187444281368) (lf 1138699) (lf 1138699)) (node (lf 11879653521) (lf 9076707886164538376200) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 16509747222) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140204713140411)) (node (node (lf 7674638256168252850316) (lf 9372062965723380514840) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 6567788564747913576460) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 135251339690026) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 990895282853224588) (lf 7600959373956556062766) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 9530310670) (lf 17114325179) (lf 17114325179)) (node (lf 1990887) (lf 891806191687614506) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 1342104577880973322) (lf 9076437670186895654920) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1053962173398212746) (lf 9932996628) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577880275) (lf 1107996566927245386) (lf 16577880275) (lf 16577880275)) (lf 7379382255796850196496)))) (node (node (node (node (lf 1204363) (lf 7896107262643771342864) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 74773770190856) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 7453286327881157722132) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117027414004367540) (lf 1099009158747635820) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 81000834017446539126980612) (lf 7600869289869380583448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 7305550241306580729868) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 1071954575231434774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153060609606975676)) (node (node (lf 83418980732527781374738436) (lf 6715425577628246376478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648939) (lf 945832894810177548) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 13556875338) (lf 8389369885) (lf 8389369885)) (lf 3293463)) (node (node (lf 12081004712) (lf 1319041) (lf 12081004712) (lf 12081004712)) (node (lf 14228750536) (lf 7453376396575170412558) (lf 14228750536) (lf 14228750536)) (node (lf 16846250187) (lf 8781541989675883348018) (lf 16846250187) (lf 16846250187)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 6715326495137909162008) (lf 9597689991) (lf 9597689991)) (node (lf 105015105904807) (lf 6272640657369000624136) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 945837292856688660) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204310323383)) (node (node (lf 25840603766799) (lf 7600896311467144855576) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 666609717644263436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 7248609302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099734106334)) (node (node (lf 954862087519273109) (lf 6715425583125804515368) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074925) (lf 6567707501054132387854) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 135255903092846) (lf 6375989279) (lf 6375989279)) (lf 3326247)) (node (node (lf 127005875314855) (lf 17248977012) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583378350214) (lf 1125977980356329486) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826572574767) (lf 97863783481394) (lf 69826572574767) (lf 69826572574767)) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 6862945483724127797272) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719377) (lf 9002812823478508863496) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 9076897043945958047764) (lf 16174948497) (lf 16174948497)) (lf 1153058410315284696)) (node (node (lf 1187857) (lf 7896134288639582126104) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 91268860657676) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 11140923430) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 972878685320454280) (lf 8043681228427855724584) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564735) (lf 945833992576483342) (lf 1564735) (lf 1564735)) (node (lf 1827033) (lf 1098969576328986662) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 12416524455) (lf 5460875831733246869512) (lf 12416524455) (lf 12416524455)) (node (lf 1486230763086635018) (lf 81370839957524) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9372022478413690945710) (lf 9076743949046417866822) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375485))) (node (node (node (lf 2885804043) (lf 6715398552731947221016) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 74774039298056) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1098969576328445974) (lf 64327135158293) (lf 64327135158293)) (lf 140204578857179)) (node (node (lf 1543675923) (lf 7379454319987958022172) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7748398199865981878284) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 115460666966066) (lf 138003407855819) (lf 138003407855819)) (lf 3293449)) (node (node (lf 10551960982613844549654) (lf 9150485876150976970798) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819226783) (lf 135249460641806) (lf 12819226783) (lf 12819226783)) (node (lf 958569) (lf 909820590465564714) (lf 958569) (lf 958569)) (lf 3342663)) (node (node (lf 102815948431499) (lf 6124985639985762959368) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432139) (lf 137448886583316) (lf 14027432139) (lf 14027432139)) (node (lf 16309182643) (lf 1107996566927278154) (lf 16309182643) (lf 16309182643)) (lf 8855121781696298680336)))) (node (node (node (node (lf 1409392645) (lf 6198808653873847435288) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1107960283042856968) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 8781451901190661357588) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511255)) (node (node (lf 95118293049483) (lf 6863008534118911098904) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136852) (lf 8781289767206029213708) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426781003847) (lf 945864778902454294) (lf 65426781003847) (lf 65426781003847)) (lf 2089087)) (node (node (lf 117108257235091) (lf 7527172388865490616350) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610995) (lf 1098955282677825548) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853149) (lf 134154512400466) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 1474732) (lf 10805739540) (lf 1474732) (lf 1474732)) (node (lf 1630279) (lf 7748542316153569624078) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 909824988243640370) (lf 7584194637) (lf 7584194637)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 7600770210677578252312) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 8781397851398063046664) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 81371109064724) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968232630)) (node (node (lf 43433863536651) (lf 9297996766251510611992) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339772698647) (lf 9076464693983683182604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101254) (lf 137447141605398) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881518900173848766)) (node (node (lf 30238650327059) (lf 7379517376979811090472) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 666610817155891214) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 137455463252086) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 127005338427527) (lf 76974940848136) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 1125977980356362254) (lf 1646665) (lf 1646665)) (node (lf 132507191861423) (lf 1125997771565629490) (lf 132507191861423) (lf 132507191861423)) (lf 3277175))) (node (node (node (lf 110511187435657) (lf 7822176175558769311768) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 891787500258377736) (lf 7583703057) (lf 7583703057)) (node (lf 1522263958689046546) (lf 11408850966) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 69827377979483)) (node (node (lf 82209907429036952849072140) (lf 9298086838244058185752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552530086) (lf 111060070252556) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564270233) (lf 137450094542886) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 10478164982626875768844) (lf 8855364989270316662824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228309039) (lf 1107963581577740302) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 1107976775717978150) (lf 1810649) (lf 1810649)) (lf 3375425)) (node (node (lf 11879653513) (lf 6567680476157833232392) (lf 11879653513) (lf 11879653513)) (node (lf 129207314784459) (lf 1107966880112623636) (lf 129207314784459) (lf 129207314784459)) (node (lf 1153054011731607728) (lf 1126008766681907270) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 7600842268271616311320) (lf 9597722763) (lf 9597722763)) (node (lf 1378133375436873746) (lf 1071931485487726600) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 134704738771155) (lf 945849385739436054) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034555501134042)) (node (node (lf 5570224147) (lf 6641584558137745408030) (lf 5570224147) (lf 5570224147)) (node (lf 12416622761) (lf 9002776796880513089548) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 134152364916786) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 122056529404046) (lf 9298239972726016966702) (lf 122056529404046) (lf 122056529404046)) (node (lf 96718788214909369626001440) (lf 6567806580245934718990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16040911015) (lf 1071950177185366058) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 837765199746654346) (lf 666607518621007880) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832738445) (lf 7453232284685629177876) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 1126015363751673938) (lf 68727597867061) (lf 68727597867061)) (lf 6198817656675055681552)))) (node (node (node (node (lf 2617319431) (lf 6862891440528599253016) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 97865662087176) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439694991) (lf 9076689878363098628116) (lf 122609439694991) (lf 122609439694991)) (lf 1684412239320891446)) (node (node (lf 112711552966797) (lf 7822239225953552613400) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460787) (lf 666609712141336588) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426780905495) (lf 111057922768918) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711701987074490430)) (node (node (lf 99516339658901) (lf 9150485867354883948574) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004373065261234) (lf 1125976880844734476) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353229) (lf 16375513192) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 1324087980348211239) (lf 6979592214) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762355195910) (lf 945833994053369870) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129722466349) (lf 9076707909254282559538) (lf 62129722466349) (lf 62129722466349)) (lf 3539297))) (node (node (node (lf 13745036271621) (lf 8855148807692109463576) (lf 13745036271621) (lf 13745036271621)) (node (lf 131404458745999) (lf 8781415865796572561416) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 1125981278891212820) (lf 14027448521) (lf 14027448521)) (lf 2039929)) (node (node (lf 96216999387275) (lf 7896107267041817853976) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258023) (lf 801717702841516044) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 1108016358136594454) (lf 5973401673) (lf 5973401673)) (lf 1056889)) (node (node (lf 84023517546404981246148614) (lf 8043600163634562908200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107357) (lf 9076464695083194810382) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 891803992664358950) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 1035923583082487942) (lf 7453115184498247565320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 9224470993237368012814) (lf 14564270279) (lf 14564270279)) (node (lf 140203773452495) (lf 1125997771565662258) (lf 140203773452495) (lf 140203773452495)) (lf 3424633))) (node (node (node (lf 900803498022609030) (lf 9150341748868272947224) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16174686383) (lf 7748542312855034740744) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 851990) (lf 118211795902611) (lf 118211795902611)) (lf 1702428837122097210)) (node (node (lf 114908697059465) (lf 8855401009271242670104) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 130851279847436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626341195859) (lf 11409358890) (lf 67626341195859) (lf 67626341195859)) (lf 3416479)) (node (node (lf 121506572181645) (lf 9150548923247225389096) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 97866064740366) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 801734199140040746) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 32438747504683) (lf 639585920856735752) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398221003) (lf 108861583835156) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846332147) (lf 8781596046065551425610) (lf 16846332147) (lf 16846332147)) (lf 3539327))) (node (node (node (lf 13624270987) (lf 8855220865286147522584) (lf 13624270987) (lf 13624270987)) (node (lf 133602810945683) (lf 9003083039456151584776) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443416787) (lf 1098971775351734294) (lf 16443416787) (lf 16443416787)) (lf 9298289549712696230074)) (node (node (lf 14161436819) (lf 7600815249972386922526) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 801717706734059532) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 115462009143366) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 270365) (lf 7896107282434980642868) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9002776797980024717326) (lf 1564833) (lf 1564833)) (node (lf 1108016365720617126) (lf 1098971775352274986) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539279)) (node (node (lf 1053944579064422538) (lf 9076464691784659927048) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 52232104534087) (lf 9076545763175022510100) (lf 52232104534087) (lf 52232104534087)) (node (lf 136905641320629) (lf 9076870056433054236754) (lf 136905641320629) (lf 136905641320629)) (lf 7379481334988652527632))))))
set_option maxRecDepth 524288 in
private def p30468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1b7836b06ca0d3c0c189171dae208c35d832b1dba05543af865b0e360c2c3728752856b208446488ad11321aec19581550e261c5437486df0ea21d641bb82e5056a231418586550cb6196446088c70c0a14543484f2f91aa02cc4404f299e522322796c18502ed3bf61df842c9dcb0e9c008498b887e0f1c1d281c303b518ee0c189111dae208c47582e31dc905d605581748c6f18dc2b3863a91cf0af45ff48b985ba17a414448b78932100c467475f8306245c411891102aa0d6c15a875e916b194c1e386510bfe22562bc863c91271794319481f90ca02cc434481b8d761afc4734355861209da0adc32710360d2c0ad83511156229c40e88a906aa3bf20adc81f116a225c45c88b705d60d6c0ad481b9126206c44888950a060554260898a9e5709040d583b5078d2236449888f07962232794c6bb1e493c9e0d382d69d1b0f1c74686509e4b226444583511159260e055803d13063c8e1bd81749c97392c3844f218dc21efa78fc1571317152c38a87d30f2d260e0c28eb90a9e05da4bec98b12fa260c35f829488e313f423847c18ebe0552293c4fb0a2e147441e883908e3149c238435186a20a523dec38706f602ac267811b002219143e0882a8c8b07a40d48240858b1afc14b874d0dbe1d643de8377058a191278ec51d0a420e5278dc1a903b53c660c38521013e059a238c4bd08a6152c238878f8f2e1f4c3c74f1786c620c41a7836906e220bc4228f0d8d760a523e0c0b3106e10fc1d383c68efb0cdc285473d874e00ea2cec6c50d8e1b244218841107e141c19b85f50986167423982070f221f0439e47418692065a2d3c4bb09921354267883b108220e417585f90a0e1272285c50b0b4e081c1f687410f3a1df20afc18702be3c3278ac2e30c3a3c4e1bb87b11e231d5c787c7d90fad3c3621f882d0ac612ec26484d5099e20ec420812b10720bac00780fd0bf2127405284fd107a0f542784f0b8f8a1c22784c6b90d861b143638845108621041ae8f0786660bac782c5f71e013c0e43980b31175248630c861d11c1246e484874f81320e5214ac32905c609bc1bb874f0529245e44280b311b1244643780b31139242600881db00720f1a475c86d0166223a411c8190166208a110c0ab0312052475c84bb0a9e155c2af84d309ae1364266817711fa247448d891f11d61afc08f89110bf20bac110849d0a0a141c48b8921069a0e2c0b3834f013e24241978f01852e0ddc3a7c74d0fa61d6224ec6bf08e61e3c36f87970f7a152c24e86448443098412d89091d860cbc14b874d0e9e1b7c37087590e7a0ddc11082049dff13543284efd85d6056a77dc1271df304bc0078ef7871a028a77ac3170bda0b3c1424ef38896176a778c317059e17b41454ee586623b92777c1891d72157c1c54717852e1c5c3e0874e9ddb17942b54eeb8b2215aa774c38d01513b9e75c84d31db13b961378351033b067414a4ee38afa15aa770c34304c20e2a76fc18902913b761bf80ab02ee0dbc2a785390a863ae443e80b311a105d60c281749db73ae476cc4d707253b5e45780b310e123ee47d82fd10613b56201839c8ebf1c6c1bb86e50ebd3b4e28f869492a721840a789529da31aa42e34d9d9b3215c46ce4ecf86c20c72766c03900213b2e1528ec9839e0652763c1271d7604b2762c5891d553b0e485814f10553b062b88c089cc339843844ebf8f521cd275ec3e907a13aee2698eb89c6b0f3c71a81e4829f062426b814e9d7306240a74eb7830a0d940ba46fb8df61f143b84eb58af615e401d80109d6739843934eb19cbe1e12757c57115fd3ab6731845a9d5715d42b54ea98b2615aa753c33902b53a962c68e9e9d471ed437e4ea18b260f9a24ac58f07cd124e24a84930a953a7e2b9856a9d3b1d9c3678771079d3a6e35085730c793a4e2c88e929d3312ac2354e9780020e7274ac7d90ea13a4e18d81fe9d2316242b54e8f81fa3a2a746c57907691a7e35d852d0d3d1ec635d869e82b71af4287837702b61ebe3ac875d8fa61c522e9c6c10ba60ddc3d787b10eb93a2e24084688f8f1ed43e34e8980f208340504e878bd215aa742ce351c713a0e03d83f301453a0671d87309cff0ab40cb419d8e9a1d3c36f86e10eb21c5c1bb854902b504ee0028001033a04ec73ec72b0e1b1ea43864e6d9cda0e723b6c7930ed939ee71a81e69cf301bc10e81e68e730f1c1c946dd8dba1ce273bc7371ceb002436bc6d90dad38b6716839c9ce71b743974e718e5e0e84737c6dd0edd39263e286fa935b39240d249a9935215b44d64e6d8eda1e4c3964e6b873a39a61db83909ccf116c732c3a11cc71d9c730c7c50f05397e3da87729cbb0afc13b4e5b8bda15aa72cc3f307291c0e3e187029ca30afc24b8e508f131e4c3c44e578f521e1a72ac02d0345394e10f81e29ca3116c13b8e4f8f121e4c3a44e4d804a08940d24e4b8f8a1d0a724c7270d9e1d0c13b4e47834a38743a14e4581fa391237ac7c30de93916240812c9c871ea43a34e4187a238fe00487730f6a1b4271ec0d9005e01dc0634e3b9c3a068271cc07307a138de36386c50546183271ac7371c671e4c3bb4e3181b20f1a717c3a11c5b389c3b84e2b80ee0042714c73703cd389e3e287669c4b1ed43994e23805a38860d28e1f8e6238763e287269c3710041d04e19805a069270bc57b0c69) (ReplayFast.packedGroup 6 0x2a844cc8e8901462f6c1f4844507e60fdc5f0854707363b74384854f078d151e01f80d303060054001821703c61cdc36c8777079e02c478b882c87370d3c0c1882311d618ec198815509aa1c5479786df05d60ae63ac8376856b004c15a8751025e123446442b58ea208140678ef882b70814007875102ea00fc06780150026056c15a818d01422a844c880fb15a60aa44c1838a856b1c6c4ca415b802a004c0cb826102b60a3e4cb899b115a2a820adc013019e0814007819704c21d4401f80d301aa060c00a80fb01fa04bc267848b091a0e340518991132a264c5698ad90716194c105833d15a20a3c21f85630a4a14d42a0853b02b60b6416b857b0c6615a42f283e515ca2b5c18484e111650a3e00980cf040a003c3a8812f032e09841c680a3132a26441c5820b15a203f456c80fb08da0804006803f01a602ac00a800500060a3c10b824103c606ac39986d30f0a115c2488499076a2b52147c0cf025e0e34051899513220e2c1938183104623ac0aa87af10460cc40c180cf091a0e340518991132a264c5698ae107160a3c105833d06ee2b441838ed6840b1d440ba8043007e034c0c18015002608141a7837907020ae441980af10e60dc41b18369056a3ca215cc20507020dfc3a88043007e033c05580150026000c15c85471542063474480a101522f6c03d83e907ee0e345f08be70d060fec76e83cf0a6a14ec3b884650d9e2f8c3b387a507362f7c38482170e7d0e6e000849907351a0e00a854700262a8406782b9031a02a45f380a100f62f841c683f7088a3a245ed803d040a0df41c083790ea205d4021803f0082034c45b875f042e0d8c1b4868317ba04ec5ec823b17d217645f284050ba2234a09dc2bd027602c444e468397ce2f8414582a30bda17bc5f58ed317de2f8c27b868309c223923afc18d13320e041a781831046207c4b3833506c20d9c0aa89110ebe1c545ee86df05461d64329837705ca3cba2a3c7510572004c2a3890b855a2326570856f15b5223678d80108a8f04a40678916857300f4102837d07020dfc3a880cf01560054009812715423a240cb8bdb04020ae421f8547072a39641fb809b1dba153c4844547887e00545f3801315420df402180ab007a000c267890900f6151c10b81e30e621b3c3b387a5111a1cfc460c1db047610c2446c3fb1d2e2f7a39fc3fb08462f945f487278ba216ca2a3c03d01560054267843f06fa24240058013154201ec1c0803f0a8e1c9c2a68479091210b45f18beb0ca60e8c5f281db05aa2fb424d864111c11c9e267843f07020dfc0558edd078e1c2621f8be707020df42118be50bb62fa411185d110fd151e01e837d13150ae601e80150ea2049c102837d00262a840cb803f05720e5472c844507ee026c45b89088573004c00a80d3007e1d4410282b9024e033c5508e8917b600f40cb82011332010c0018001099e0e34051800b00f62f8431d821706c60da40f182830e621ccc39b8bdd0d9e1b4c36c87090ece1e143bb87270a8e0ef476a8bde8a8f00544cc838106fe00fc0698183000a00042b18547092214cc09e813f111a02c41a888ae8a8f00540ba803f007a000c74685470c6e136c5f683d3058202c4417472786d211b400a8175007e034c0c180050a2211e44468be31e2e02c422b87198272227231dc38106fa0d3c0c1882311d60cc40aa87150dbe1d641bb82e305d62444797865105aa076a15cc37106da0d9c31d42058ea205d4021803f01a6060c055801500261c9c4198821015e05ac0b680b110e622ec12d88c1040a0634433420584b60cd40aa87130e2a1c6437486df0dc61f5c3ac873f040a07741208247034e16ac2e1889911921aec3d882b906ed2306093899713362a841c587738426065a393c75102ea010c01f8041019e02ac00a8013007a000c00088c112160fec75a899713362a847708e89014202a45ed807b07d20fdc5f083cf0ee21dcc36786d30e4e1d1476e854f0a8214ec773838b039a2f6410e81a09dcf266c1468005053a0aac5ee865304e60ac4160863717d93b7621f8efd0ac53ad60678129122e26444ca82a905420e2c569898384b6073456782d7057a2466417886f815e21ba485c0cf118202ac485899713362a847708e89015202845ed844507ee0e341f9800b17c222dc2b189190716260c19d829d12ce2f747938241048e3cac0d585330bb60f1c2e284a7095a16245f18bed17de0b0427088a29233096c0e68bd9043a24624c1cee101560e2c4c1833b12cd22de5f0854f09920efc3a98bdf116e2f8a4c1c5630a7a3caa4b3c81f1dae077c48ccec3016221da485c0cf0252242c4ca8917831a3ba2485c0cf031a0e34054899105520a841c58ad304b6073416b8acf057a2442460c127132e266c550819704c222b6109838a8ea7119423385eb09e91d4601e8ee68e37063405046918d2202cc058890a8d232464057896682eb02ac791817486171a6c0bbcf1106ed05d64c18185007e0104055817506de05dc42480b30d2221520bbc18501561a44185817506e60dbc1b5836506fa0de44c18185008600fc0698183002a00f44888f03122e3b5c35d835111d605dc2a6854f0aa205940b38119024a246a0bbc185015605da372c6371d6a18d42f38011075612c2185c1751306061401f80d301560054009803d06161a462a181768617)) (q (ReplayFast.packedGroup 6 0x147443e847110f1081e26082eb0d7e14d42a0887d110a185c185887108a60984134886510fe0cbc1bb87570eb21d6c37486df0dc21f5c39d87bf0f62081c1d1c5d10c8d0c2e17586bf06150d7621f83a3078d05de057816d02d6061c0c180ab0d8e194c19a86510be221ec30a81390e12246443e8627110a1aec23888790c061404441415f807a004c00a80d501a6010401f804302ea04ec0a98183105a057c10b825b1e2e0d5c4178177052a21020bbc13b030e05d401f80d303060054002800300021afc175835102ee20c405e833f0dfa0e2c36986c50e16210c09e83330bee1304162435784b6069c0ed417785d61afc0c3835110620cfc1c586c30d8a1b244228843107e0d6c30c83330b5a05dc34f4295830e1b1c3a0838a82bf20b40c38183019e02ac1cd8ec302be0a542ab85a710860d340b24295905a3c2421f8187066a20ec14a835d10821afc1ab435d8ca619442f886150c4e1c24422883d0d7614a41ae84711072180c42185018666140432b85258d361a143eb87d90f9d0e9e19f832b830e059214ac43f078e0e9c4c58261032d057e4168f09030e0a5442082eb065612ec2a785570992133c2d3883b1072210c2fc834d02ce12740af85098a0a3c6441a432b830e20b4784829510821afc21f833510760cac1abc3570a4e158a1abc2eb0d7e149429a8541107a211430b835d06ae114c418830b8652196c1854453830e0cfc1b0838a86af0d7417586bf04c209a4414883f065e16bc7894335887e061c29d8f1d0ac50cae41681871e120a5442086bf105e0d4441882eb087e20ec260832b107217e424e847109f61ccc41e432b908220bc41d83570d7e10fc41681870a3a158c2928541108a0cac1308269105220fc19785af1e290cae08d833f0a3a061c0b38909012e065a14ac43f09aa194c1e38651091a0e8c2ee8709107220ec231883d08a626942384153830e060c0a48eb9029e047c09081130976153c2ab84d9099a054c057816b0656096c284837f066a0a5417182eb130d0dfe1b481a711723c9a14ac33506fe0a5435f898d0272261a284c33f06c63bba14ac29512fa0ca44c385f91e010dfe4c0813913110cd64bc813912fd0cae0c1869112d225ac4b0896f0bf20bac35f849d08e214144b6896504430f540abc75309e1054e0a98220827705d4021803f0082034c0c180150026055c170813b0656214447e88ef05f20c040b5893106fe2542195c2e105ee0bf417f888b1066208428488c48277055c1c3837b05c205d401f804101a6060c0558015002600f409d831d104e205c057816b0162212442a850d0f820cac1988335109e212c42382ef05f607a44268241048e04e42bb85c310b20704264853b074612dc005800d0dc9143621f8389070e1aec360886310ba170c2ec431d85f206520adc38306f60c7419080fb0bda0a1a09dc15702ea00fc0698015002604ec0ad450982d60dfe19886bf0f81067605980b11055056e17e82f105ee0e1c1bd82e10306033c0558aa1039e3a245ec8bdb0482087448c881910da0af41618331033904ee0ab82fd05e20bdc1c4838707060dec0ba803f0082033c0558013024e04bc006800f01f60e340518ad30a8e073c245848d042e2b3c124813b057a16dc452889b15ba1a542cd88a882af05d4021803f008203540c18015002600f40ad815710a223f44778eb902da12ec26984d91296254428486bf1e3d055e0ad8175007e010406980d50306033c0558015002600f40a78827102e02bc0b5816d0162212442a837f02ad140e1b1838a8703177c2b54157932e266c4cc819503261c2412c834310b60e2c281837106c60da40ab8863109e2134389865b02721ba442c87d7099214ec1d184b70c2a1a6a1bfc14f102e209c1bf83808927096410a4381932226544c9819503261c2415482a104b2216c1c58ad30a060dc41b1836902ae218c427884d0e26196c16086e90fae1a6a1bfc14f092610fc1bf838106d2213409c8859099214ec1d18563085a122c72c4493887e053c40b8efb0ea2213c19581550e261c5437486df0fae1d643cb8493001e03f405080a304b20d0c1fb83f30aa613c4218885b0b5616dc2e1885d10c61b0432d869c8927053c40b8efb0ea2213c19581291dee3ba404d8493091a214c35c86c7135e14341bb885f0c86152a249c07b087e09641a1809b0aa60e2c2408853085a268c4c7850d0746124c42c475186761d4400780fb014207a418e4751867604a477b807905420c72322c3630c891cfe3b3839e8e6714d42b1471b899e123a1cdc39b05691c2621f8535051e3b742b183d5099e0e5236cc5330ac51b3e3648ef28aab096c44645538aa615541c5463b8a6a10fc1ea88c08bb71b242ed439b816602c4761428f8a22144c1ca420587aa10b20adc75102ea010c01f80d30306033c00a8013040a003c0ad8833015e05ac439828f0726047431d428f84b6065c341828f0d06222c41080fb073604ba341c37106c60da4794439b8662055438a86df0eb23c9c245848d11320b8c7538377118e1ae41a5869482b7081400780cf002a004c0ad839b0c771c6c55045478a8e24621cdc20502b6003c009839b1215151e15e82c1159e2b8c2bd81c28737033c38d42b5906e02bc43b415b82b60e041bf8205001e1d440ba803f01a6033c0558015002600f40cb8201056a) (ReplayFast.packedGroup 6 0x24cc49c89550d7e130c2fc8351058a2514197811f1249052618082f305fa0be4170818711fa23dc47c890709ae1afc0a58351024223ec48084c30bf20b1419788f3023f07a40ad4113822623f405789288227044c0c3818309ae052c090811f015e249c09c81531259047e21f8297120e240448281530d7e11c44814113822602bc058892a822723d405988fe807704ec0ba8043007e010406980d50306033c0558015002600f401d8113104e2144057816b02da02c44248855023e052435c86c50d8e254c42f81570a06215a0abc6c910ba04941c688530b3626720a4c345030e0524280885702be153c2ab84c910b204e4238884d10b60da408c838b04b2055a0bbc1b30e79055e0c3815702ce0f741ea80a4823f212c08f86b90d8a1b1c4a98f0710bd047e4258851087e061c0a4811f10ae057c25d854f0992135442c885f027211c417585f9109a216c24e83690a0e14144308853069a0f541c5842d08620e942de822d0ad60b742f482d682bf215c21f829702a6216c2388858823f2144267811e82a710fc0c3853b02ed052621f86bb0d82218c42e85c304be176208fc851087e061c28e85630a76216409c884d06d2047c1c58259031d047e428832706920d3442389530a160e344294113830e060c0a48eb9029e047c09081130976153c2ab84d9099a23f4498894b12a2253405885f90d7e0bac2388949093a253c2828221128d00ee09d8175008600fc02080d301aa060c0558015002600f40a9803b106602bc0b580b110e622ec14a815e865b131c1c942958a020e4a0afc25b030e222c341815f07161ae436286c7118e3c1c462415f8d06096c19f8349069a231c35e8f25034e0dfc1208249001e16f40fe403b807a004c00a80d501a6010401f804302ea04ec0a981870306057c1a2829502d605b419684bb0a9e155c2af84c909aa133c01d825b07160dc41b1836907da0d5c45088e3116224842a9833711b90d5e1b8836910360d1419b8524807702bc0c180ab073621ec440887902721afc48c847110fa046401d432d816205b40b5818306ae0cb41d184528a07130c281445384b615842ad81190b4d0fb644f813911b50e8e092899a865b096c1a2818707160dc41b18369065a206c229835d11b222bc44e88d50c320b9428088cd0986154c46885170a66158c222844b1196234c282854b0f2a1e5c3cc86e90dbe1b843eb877b0f7e1ec41d183ec88a70d140c3825b07160dc41b18369065a206c229843f052e140429288a111c2238c45888db11ba130c49085528a4b04e444f847111450cb632986070a8e19442f8860506ba185446b88d9115e233435e832c86af05b4057818307360d7443d850110f212f41ab86b90d8a1b1c44188810a0717d428384c18a961e3c2394357887e0a5c43e84710d7a1afc44188810c0a194a14ac3450306140c14a854f0aae132426a84cf1076210441c86bf08e220f419bc119030e059c0ab807b0aa90a561ab882f066e20dc1ae829510750cde1ab882f09821ae436186c50d8e1b244228843108220fc296835b05ca18642d687b10fae1ba43ab8377066e149a260c357105e096c1a2818707160d3c1b88363108a20c429684c10a4a210430c85011072130c2ce8553107a145c36c45538d7613f432d854b0aa61a6a292c6bb0ca6181c32885f10c0a20e430a8843065b0cb432c85070a4913061a2818704b60e2c1b888450d760d3c1ab882f107618742a388410982140441c8471107a145c08c859d0b4f0d140c3891b02cd167629686bb088a112c41a883f0a0a16b42a587b10aa73c3c3ca454784b6194c2ff865103b606ac31e4503830602ac1cd85030abe132426a84cf1076210441c86bf08e2151c41e403b80760f740ab4119868a061c08c81648a8f061c3844503887e0d7441d850310821afc280883908e220f414b859d0a4f06344144501868a061c280403b9dca00440d6803a8a0710fc36386530c0e0a5c3028839107a210c35e8470852b0a54420861b0a061b0c31b89b08a070d7441d829510821afc21f8345030e0a5c41e84711072140628e812502c90a5e0c38500852b10fc0c386c70ca622d4303854102ef0e54290856282bf00f4009801501aa034c020803f008605d409d8153030602ac0af816b02da02c40bb82950976157c26484d5099e149c229835704b6061c14b88a111c2236c17186bf0bf20d4416288b1064e140a14bc25b030e04e4453889f0d7e0bac14b85f908e20e2c24e88a30a0a18ec44d4453919e0d5c38c429584b6151c14a843f08a60d741ab81870aa6228447086bf06a222c419f836307161b0c31b88e30c3226c22a9c139114e0a5c2a986c3115618dc30b89b08aa7061c1c5837106c622ac44b86170616228c280c5170e650a5e17586bf064e0d341bb88a90eb217dc36f874d052d0a5612d818706ae22741718553052a235435f8351115e0cfc1c586c50a02235a2a9c37106c6236478688ae8a8f223c1ae8527912204e41ab888688a710fc12d86c70ca60a5419a8651078e17741b88369112905de0578187030602ac1cd886d02ee12ec2a785570abe132426a84cf10f6220443c86bf05d617e4238849d10fa141443a820787aa3b720bbc43f015e05b40b5818302ee220435f82eb06ba21ec09c891908a6081c36288830a030ccc7824207830e081c2b144538a2e))) (q (q (ReplayFast.packedGroup 6 0x6760ce82b48e1705fc753464584c21912324c6bf0c91191e35f864682b305fc0ac415582fe055234dc6bb0d351a7635d869c81af060c06b46858d7a1a12383c79d0e451b1e3aa86c68e0b1d543a546f98eaa1c42378c7550de11bde3c9870e8de71e4c38346ef8f261be2376c7930ddd01d63e980748db71ea438246cd8f6a1e82365c7b50ded1b263e286ec8a971e7c2a540758de601d2004c6cb00111b1e36d80088d871b34004416f82fa05ba0b8c17d02e1081629a82048a1b1b0c28645278d8e3bfa283c18b0a4d12760c5850683d30cf40f44333866612721d3c183074d01060c380408d8b1b1476940eb831603aa072c18b01c9038e0c580e281d3062c07440e78316039a0b1c18702c505860c3816082cf061c0b34179830a05e22ebc6c90bad175636485d482a306240a8414d8312053234ac6c50d29194e36386528d6f1b0c35b46518d8e1942327c6c70c9d05ee0c2817a8d6b1b0c35a46b38d861aca358c6c30d611abe36186ae8d271b14349468f8d8a1a3a346c6c50d191c061a48f188dff020475046fd84ee1ba40f243778eae0dda375c3770ec61d82374cebf0e8d16162c2861e8dcf15d421386e5806e0ed2371c07701b20292370c0d901891b7e1e984359d62116a217c0f91ca1092e21a8551085d0916122837d0495044e01681128db303e422b46d780fa08c401a80cc885b01f421646d58bd615aa369c6d500111b46118803503851ae603e80cc8d3f034405d46879c4e1d0a341c58d0ad519863c986fe8cb3127c1d046438066004231dc6d1001118761f983e28c2f00c400846058396068a301c7a90f6d17fe3d487c88bf7389c39840af923e25bc05788108bf316042d945bd8b7a0e822fbc7b50f4d17d671f83d28bb31a6433045cd834a172e00486d70e5916f63b486990f6a1e9c2da45af842e26b22d6c3a10b4f00243b387c50d9916763e2873e8b371a642da45618ee216d42afc7c50f49156e016839c8aab01cc71a455387f20e422a3c2b1034914b674281e48a4f098c07345258b660f3c71987aa8a1b14dc35b44af8a7a12ba285ce1f03c1081621e82048a13111428985628a0f113407341e983d2124a281c2630429140607f846a89f715342a883f88983132429d843f0ac5127635e85070bf61a1a238c5e101fa120c234445380f60f82089c113034510b611881fe87db01e400843a784ae10ec06b43a387820e421cdc5dd0ad50e261e0806286ff0e34305435d8dce1c921abc5750b890d463ea86e10f2211ca19bc02f02c90cd607f8010865f0204008417780fe05da08ec11d00210c9e07e84668617152c06b879b05d71b8c38042e18fb21c72162c743052f1f143d9429583a20652110c4571c9e09ca103c72b1c8609ca0f9c5690c15063e246839482ef00d40084175813600420b6c7d30fa105ae2e685650b95059603e801082bf01c41e7415b8bc638da0abc45b029700243c387a90da905262b985c4827715d41da412180120154365811f8f861baa089c72f1cde0e7a069c4e108b102c636185410ac5010628b81668077010c01f804101a603540c180ab002a00f40ba813b030e00ec17083890226047c4138851015e05ac0b680b110922154286812110ae057c25d854f0aae132426a885910be04e4238884d10b60bbc42585f9093a14141038852824310fc1c481870a3a133c2b182970a8214ec42d886310b204e442682f505de217c42586170616213c0bb851d070e0e0c1bd818702ce059408d801100f209041648ece823f044c1c182e10306033c05582f705e20bfc08f815702d605b40588121113222ec44588c502721afc45f8f25029622f426185f9058a0cbc1998867118e3c642918148829714ec1c481870a3a131c0a4843d0ac505261c1818702ce05940a4815a82430bfc17882f707120b840a5822103e604841f688a11122238426185f9058a0cbc435818f065207a4458418f870e0dec0c741f385fe0bc417b838706f60b84447889d11aa233435f84c30bf20d4416288af065e07cc4344221830e124409c83ed113a221c45384c30bf2127435f84fb0a0a149444d8535040d052e17f82f105ee0e0c2678221052a0d74450889111c21afc1a8814b11610a5617f82f105ee0e0c447889d11aa1afc1a8814b115d0886267851d05fe0bc417b83890706061c09c889d110e229c21f82970ac6228c2a088ab0c2e0c2c0a5889682af02ac17f82f105ee0e1c1bd82e1030620cc416882f10821afc1a888fb02ae20e426185f9058a0cbc41481f383d2063e0e7824082af0e0c067814b8296054e28e832a8297147417882f70706061c0b3815b071a05260f981e90149047e1788113033a246415a811f015e04e4439887b024313241ae411f8226067415a82f112320bfc17b838907060b840c18833105a210435f835111f6047c41c84c30bf20b1419788290242132441d85090939048621f8335052e20ec238883c823f14741d3851d05ee0e0c0c38167032e025c3de411387120b840c3818305f20bf41798301022605240b680b102a624c449b895102721afc4a68351099a250c0a581211296130c2fc82c5065e047c491415386020bcc17e82f907120b840c384d7029604840ab843f052e063c0a9893512be256c4ae86bf098617e427e84c0831f04e449f892f1276250427e84c30bf212720abc2e112b2) (ReplayFast.packedGroup 6 0x3874446819e8aab17ac39887370e6a389c7198e431c72136c34082df08d20c0c6c580ed04e909c62b6887e83bf01cc10b85710ada21fc46585550402077c2d28193038a22ac68f828d0b1217ac2b585750c2a210c151816b111a0fec1e787710eea387472181a304e200b46c545558ae215b468f80730b1217ac2b585750c2a15b443f88cb051a085c1e4847f10860a8c1538393072a149c1db886b07d21114305816b0d120fec1fc8555079e0c0c3b88775111a1a047138e43040a38ac07682730ab6362a465c56d0ae217ac30a8d1f118b11fc451c393032a183c17f852690ff16242f5856b0aee333a428cb1710a22eaa421c5eb08fe0a9c1c988430a4e1994305485180ee0f2e0bc80cc82270f2c089887e90070d0c12c838a8f3b15d41d841138f3a0f2c0898073100607142b6887d0e96372c01681a10e521cac7128e4303c608040cb8e7f051a0a8c6168da301e222ca401c79d0796044c0398193032a08040f187310ada21f470e874b0546372c6d182bf1c311e8634086790a2a21423cec3cb0ada162443e879d1a8d12be2c4823b1da10f2e43a811311461e842b68571005a125c2c48073095e07140d0872d0e521db471987891c4a222c1d081e303ce0edc1e5820106060e4c71c819709b6347c2ef86090cfd12be45184970f42044c2b6802d072e01cc1e481dd0c2a064c0ca82010686078c39887371c4e38743c4888b074206841db83fb07260e44236851908ae03b4008809b042a124c28183f904ca05ac030855d095e200c460c04b144522fe73b81e2917b0afc45b88bb838a1ba245cc2bf033d22ce15f8272914722cc45148b781f20afc0cf87290e56389472181e3116b1cec13948b38aea22c62b68d00915f15c42b68dd4915b15b46c548ab90d609a41c888a9888e176a453c3c103b522963988e1d033d228e2c4838110e11e962f6829d0f491ba60ca8193051a080413986e903c51e863d087409143134c0a6489f81e2220244ec0f11559226e1468194912b065430781c50c7e068c30f888f8c061caa439c2a30329044e4398113103315b46884725804e1c923dcc02903450bb607b881882271e843a0821b0ae215b43ac8d0102261db43c4888e8227225403986550e5a1ee408983b707220fa41e783ff05da225e1638c5e82271cdc396802d00e619540898d1f19e2177c1518197032a08040e281e503460c0c1588284912b1dc43ba8e271cae223e3ea83b71a3e0e4c236848d08ae03cc5f2488d858e0afc645481989360b1c40c488b892e1f52442c0f31101220e22083b09103007c3d3487f8ada37c243ec5710ada37ca43dc2f703b521ce439887490f30a8c14348758ada3472439c74b10e315c42b68d1e90db15c42b68baa90d71b3c1348265032521a6153819490cf1124283486581f203cc5f94863876e12441d9467d8cfa1de22cfc3cf0b3e16ca408c0ff05151eb603988110b2e16942d981e30dba1eb2430c4010569217e72186d290bb17ac23484670942210242dc41109b91ece07787b290af0edc1cf48558cfe19e41b6850c90a71a0433b83410d2921461a38694909f03fc144472588061c92425c1e50c931ba413a44c587d20e52176c02d1c32068c10d86210c3e131434e82ed0c910b7e231849107260edc3ea42db85be0dec16d47258e4a0e72424c47f072511f607e847d08d11d9e0778766908f17ac07e8481064e11a41c784a1077a2102422c4db092220f2421c4630a7a0e4c26484b6908313942758562907f11fc1ca483d8bd611aa41dc01d002a1b4a41cc4470bad20de22085d68ec31dc43ba82971c86395c3b0861e906b0f4c758845890670b640de483180420e7a415c589070120a6237845690473ac41e9481f8cc21cda40dc14b08ad20460398810903300a40a04817858e00a40d24811879e14943bc85990cfb1b740f1467b87820e4a26ec3bd0761130e33e85690cf50e6611181e285cf10041cc4113857e03e43ea81130ed6390c72b860304e61b6422d86210c3e0b9c26e869d0986192632487db9e421f6a3ecc21d004a06923ebce2103c51f56016839e8ec318fc3b047d387260e4426385190ac51f461db846d07251f3e18182b105151f262f68ec48f8b136c1e84455843a078a1e5c3e907960e5423684548f870eec1cf47c1838a064a3d0c56d0f411efe2d28e388f7b1cdc0f147b7804e100c71783ce8f6b0e441ca83b708da0e7c73186d88f431e8468e47b3828a005400e87af827e1c3436947a99cea1d2413947a7802a1b1a3d2c31105111e863ca879f8b121e762bb83808f37177c2c486810cfe1aa4345838a8f330a9c764479784e6042c36c47958ae2347a3c9c44901d11e4615481968f1f15dc1168787839a06fa3bdc3f707291dde2c485771cb51d9e00a8e74811f0344047476380560e7a3b0c0f90db209cc236828d0c1d1d7e22082690bb51d6e15881c28eb3125c24d8c988eaf08f40df475586961a523a9c01b01a2004c31d86cb011d1d4600d8a0e8e831d04668474d8402065a3a5c5890aea0e023a3c56f1aa91d062b68cce8e7f0cf410a473d83ca09d439dc2010e670a340cb472f8d0e0e7a392c3cf0e470edc1f483908b3b1674361471d8ae2353a084c001021a042438cc2731c9604fa38ac3c10066017a388c3eb079d1c3e310845b0d2e136c34046598a2613ca15ac02b0cb1)) (q (ReplayFast.packedGroup 6 0x153428a86b70d0124ee49d8d8f080a10246c34d8f9b36100c6c74ecf86e615140bd4ec98a2a1a4a3afc5770ebd3b1634986109d8707f40ff820b041239ee117832492772e2c5c08401170516de106893a888311042db81fb0412176a49dc1fb03fa24ec73d4ebf8b260dc41b389009d6b135426883929d4f164c1b483611201234e1b888d29d43130c34085df0d29241604085931cde065c0c981fd067624122e7c54106da1aca2e2c0810b263a5c64c425f8b8a173c12f85da865b14cc1c584c906593a7e260853b0726131c1c54e97872a0f941c884cf0a6a144421f838a932314cc4c84e8d889203aa73dc20d11ee38dc73d8196906b138441a4e7b867639ea742c58d03f524162c9890503f60d8c73dc25b064939be0cb82f7032539460ec81929c9707640ca4e37841a23dc17b81969c6b131c25b49678072259a717c0d100a538860e88dd49be700d42bb823d038537560c983430329372e01c83b4993302041f14bf389c2116a56bc43d086126c61058e89068a065a4d7c6350c7a26a62658652934b150435a48d38a82234a45ec57d1179268e0a280548dbf138436f498b80fa08c401a858d0aee262c216499d86960c924cdc4ef107926660ff833d03f5265e007808108ce233423549958df204fa4c9c58d0aee173a4c8c4c90a11263e20283d2931315f401c81bf131207fa4c6c3f1077e0e2a4c5c1bf131307ec1b0898785e225e24c1c1ff12f207ea4c0c36b0a7e05ea37dc3d30df602f24bfc565038525f62a185450b9d24162c9890492f3098419e832492df06fc0dd856506c207fa0c4c18b031200c40e8805c92db062c0c28231018525ae03786c692d317bc23345b7888216dc2eb49678afa0ec22eac44b0ba9259629f8f2c8df31be43b743f78aca00cc1e083a307260ecc1d883f7087a2586263853b07151d7e2e385cf0ebe06fa4afc4ef07c925762f6828892b70d9429c817892b30a8c1424955857a03d44a9c5cb0345254603b80d90dc6028c4a7c3490655253607580e504ba24424a5c4cb0ca11176263845d0965252617f8652928b14f44a2494786d605e24a2c36d0c621aca4a1c34b0d25250613580ea853f178c14f828489b313640a6493f8bca3a7a49dc07903f60d8c0fe49398a2614642344937814e028c13180e890bb04b409482f91d71200e4d48802908f26a4423479b93521e6a3e9c9a90fa521064d4885c8e1326a4420450993521422260c9a90981158e4d48708871726a42b1432593520e2a191c32306f20c9249ac027073924ce01888ef03a20274030493189b60fec1f3492f89b61bfa0f0c55503c11dfe205835d82e20d743bf492d838a0652494c41b07cd23b610188d68d3b0d7c34e482591da04c441248e991d204cc40e49278bd63baa492c5e51dd5248e23083949243036402f491f857a00a44d6491b873a1c8c471491989020e5248bc0790149244603e81fa921700e40e0490980de02ea483c169042e0332482c08103f9240604081fe8c3b01ec30e48ff876e23f620180271c5a057a47dc039076523de10681928a9700c40e8806282df05bc1ae854a91eb0fec0b548f380e639ec47148ef83a2064a33ec0730cf9226e0e2889a8cfb19f41e748eb844a00940d048e580660eca471c073079d023e034808e8ea701a43a948dd80d61bf2378c6f10edd236e0e888d9806206fa46bc06b03c5235601088b291a7170c35b48d185ea1942467c00b01ce0394133806282c7058c0b383450255233628884f4919701fc00848c5869208522ebc25f0bad22f601c81c2916f0efc1c948b38b4e0e72451c0cd018a225e12e80ea912b007c529488d803e00a4504487f84f606423adc2170eb5210e20083ce8ecf0bbc16c476186d20b620adc56d02b634420cfc26d0201056e0cf856d0ae2044c0ee884310fe223468f815b05461d820adc5df039a073c30a81970ece084c451848d02023bd40ad89a707152236076856d0ae221442f68d1f0546223444b8cce911b065c1008c5f093622343c48457199e11b40148894911b01cc39b81e3043e333a428c56d19e1210e0cf856d0ae218541368d1f0bbe040424682ad11451d8615681008eb3087c45b419f8ada344400881130f8215b42b88615033e1d6443f81cf039a21440ee81971a3e2d9c03b87668eb3004403981dd0c2a03e468f8b670f3201dc3ac81d1039a288c3b381971cfe0a345f2876104e61d242d28c5e8ec30b0462f475995b60fac68f85df022601cc0ee8193032a0d0c24981bf037615f41588d010eb210043b083ce833f15b42b88073108621fc0e28ccf043e067c0f1820110a2065a0cfc7311c3a067c68f8cf10562177c43c487f832a214668f82a319e1210e03980f9199e087c45e47c1880a1eb611187ac8ecf177c0c682150d16184430684850ca10ae607c88b282db05b415c474d979e0054507459f8bee397c7128073080a088c2cf81e28b7f39dc0f24113822621d22d2c01d0ecd156e16080f504ed155610087c083bf1d340f2411383be044a138c2610429077e2b6827103be16242f5856b0aea01cc2aa855b03c6079c10082030606064c0cb87a11156170435386a90b7e15c42cc88af10a2100c4b9455b8e6238742b888af1c320b1c65945558bd601cc30a847f118a210c1518395051a0fa42aa81e303ce080418181930d02071426d83d10ee2) (ReplayFast.packedGroup 6 0x3f9e228815a8a4b10142924fe580463f8e11188be8b5f07ec18185ae9fc300744ef4f21857a39324b4c42712d21b9c11b80cd06ca3c824d6c21f13593f7e011896a934b18e41b689a493570b044d544a5894a0eca02ac02b077605140e580549fbb072c0d04fdb88de116217ac2f50ca53f661b281789faf317407f8c5899db03f45ee4be199da03ec5f046e387d21b8a7eac30903cd3f4e5e180fd18b938b671683ce9fa31de44214fcf80d62b4a7e6c20303c93f260a18fc89f97150c0bc4fc9876e018a7e3cbe301f633ba7e2cad301fe2b627e1c6a10d013ebe7d7863c9f831d8c7318ed4867f058419f834903f93efe02e849d00c53ef613285da9f7711bc76a4fb5876e3ed27dcc0691ce9081e10381a29243133c26989208323076c0c84fb7813a01727d4c0211f513ed606780609f671cdc22a4fb183860bc40df4faf8d2e16d27d6ce7d05d9028606c80a08eaf07443ab4e659cca115a756c4991d5a1d8a7d5c497073d3ea60158a069f4f071c1bb4f9380563e4a7d1c0d9001a3e8a7d2c31b03f93e8e4908f519ea201827d0cf8700b93e760078f9c9f3f05140284f9d81b23e4429c80c49f3709741924f91801a003c7c84f9985a618e27cbc49900560e827cac1c50ead3e4e24c8e651da93e4606c8e3d018a3e3e1b781789f1b00ac0a58ed48ec712643b14f8b8466070a7c4c49707413e1e76f814d09ae01827c2c54d0aae12c27c1c0a1014a14841954f818a6a23327bfc07316b93df624889489ef70edc1fd89668cb30f9c1f185330cb11e4e0508793014d3de617d86529eef0be42668eb89eeb08b40de4f6d868a0d0c7b68385068a0d0c07480a09ccf12640158e66934f00ac4d34f7385a606f27b8ce4f08ad3dbe1b488029edb029c22480a096c70d84192494f929e02924bdc36106c622f2487c3630385221e4bd890f0266221a489c5391e5922465b18b6b08022d82416c82d122604c4448482d827204d44164f6b842e06f27b4c3710d693d9e28a868c933308cc4cc4f658aa213d27b1c0f104e93d7e07f8f5e9cc3398409f4f61846606fa76ac0f71da93d7e16982869e2f10641f38f1707c53d7607f82869eb7144428c83e492630e84498845a9eb30c6c427496189de257c4b083e69eaf12ac233492f87f624ba7aac99107cd3d4e0a584588e4b01c43924eb780e23ada4aac02912a9042607881089e5f01ec797431d83a20c72441c57511053b460c48ed0931b0ef44c64989931222f274bce9707c520ee077883a8f6f01c43db479b8d3a1e6a7a5c43d1e9512e617884b88a5b01cc296408f8026023a49fc589127d25be117896e929b3c744a643398a1e0ce208bc4d3022d3c9601a8f249e9f12341c945018bde14024c0c027130105262c481488e2701fc389429b8bc60a6a781c07b1e050bce179814c9317262c6f9445d8a6611724afc58f12bd25b603e896c92b3178c4ac49938466264a78fc02d034112be2bb84ae871300cc1c44f198b263d3a33ac3670ce9372e2688f1e92d301f478c418580fe06124a4c57d1b9523ee2be88fa928313544a4444f889e250226cc0ff12d10c0618084d89287147c4a149018b262402408c5ef1021213e2f7884e83bf178c15189590606077a73dc1c10386073c0e68e7a9ea30bf40a64f4f81020f927a6c34b0a361a4a7a5c43f072113e61be838705ad13de27c854d09ed3d2624f839e9e8f178c3074f4597262ea42008b989e8715947a0c3ef072210fc1f146758cea14dc35a4f3f80f60f9279ec4970f693cee2bd856a9e73085c0644f37804617d279ac57307353a662f38e989e67108477f49ab8d3218824d3c0f51ce910d621a83d08cfb1014111867c8d3b269c2b689aa8a6314c434e4f318b2219fa08bc11702993a6e350863513523a6a797c3f30c3a0f9476e856307213a7617782dc85cf10041c98395076e0fa474e82e68a2f145c1954f2b8a2e253a794c30f0512003c0fe445580de1152046c17f030601ac0464f2785f2048c0a8c4d302a13c9611881be9e47088c2d94f218a7e05e264cc59319313c7e17d86070ca53c7613180ea9e371214244838a9e33163411b81fe9e2f04ec4c8879c9e2b00b436346fb880a089437d4f13876610fc1da4f1187ca10f41f34f0f8a260fe2472c3c111c93c3600d84050be93c2615185e30c213c1e11a822906493c1630582fb0c213c0e1f983e090a7163c42943dd87b60f541ee8e96930f0d840cb89870329258621e85eb127217ac41e896108d13c0623a83929dff162c1f34efd8a36147c1ca429b85960a6c1424efb8bba18f20a4c6a10291062e1818274830b062c0c28713806e106c06241878316061c050468585c21c4a1afc53106be05c219cc3390d093be607887a89def217c13b4ef385e60702065c2f705de0702064c0c90016032a777c05d00c611342834eb7804e100c2d644b985de065225ac4b90a9e12d24c0c025003628c20bdc0ff0bde05ec75b828a82f717bc07f836b130205ec29c846a9dcf0fcc1c84ee5899e131c1d9427f84fe065a770c21104260c92318c36d0a7a18c435b4edd80fe106c1f14883876a17240b5858912891b3e36788830bb51d5e01a85770ead3b5e2bd8eec9dab126422b4ed384c6064a768c5770062074447788db0f1e065411d831d1005366e22680e8863b00c418e805d093a152a6c7c68f0d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x123a873c1cf053206524cec195032e07344ce50e59d6a1942871c567035e0a1a7a3c2a31e8d01960eb8ed300c91336266814ca1c31be41cf4f73832a25e40cb468f8af63dca28dc68f0d2a139428d90b2a1bf01fc06649a98bde03fc86f8f5f1b960a8c4d484d8a1bf19444a584d108cd43760e0825b038511ee1a0868f1d9211ec34950db85f23d72266c4cd09a6119a091c4d3024542be2f48e17215e132c7bc50bd84ce03aa3b3c1bd0376159485e451d831a18421a4c2790ecd046e28e8349012e0cac08d80109a170c444ae4cfd99fa33fc2708d0aa1b301ec0084f9b86d23e6a1a8c5e10c210cce1a88332a1af11241c850d585ae0b642bd81bea1a701e410681f6a1a30824867c1d70325425e2f182a3212d3ee60128fb8918b098446250cd8a3a123a865c49b08ad43262be9012a18f3b543e8876288f711ec84950c580d6005c3614b6385de2d8a861c21f03413dbe01a857b0f0f08ac3c3420785de262c7b78e928257065c0c9828d038a081a093c127025614740b3496980fa25a2443c5e3051120b64168886a183144429b838a8247048c0a650bf8b221a0285ec00b03fd42ee2bd857d096942e62c98081062a08bc0ff50b78102164c76150b5999a335c2708ccaa16717bc07f8468a1630f541ee88cd07290f5628983d509e942a6040859303f513de85484f6a15f17a4169857b0c793a764088e9d109d42b63b8855f0b3542ae14784f2a15313cc2898c98a14f003c74950a58aae12da851c20b053a065a84dc1cd21353f2e0618fcb018d3d762f78f5ca14300d40dd509f8a46059a84ec5e90bda1ac2752c5e91d49426e1048192a13300342f182a3050e425e4c38288a12b1784006908508cd424e2f08468a12309cc3a18e271e91423e26a864ea11b177c845c6110c16135417d86508223051400a8110a113178423f846691ab0eec46a50878a22131c299838aa10b42141c949919e2202c41f344c193220fc426083e6a10b0e544c884689d4701a4829469f9d461a7a841c2ad03294206146892d12a941fe5d880691635408e39687492046069283ec76f0f1624c20c4c031031140a621f902884ff159c13f4055802a01527c6c0f91f191bee03886fa9ee301e47b850138062404a0c2c07f0309268e00a89a292c3163c4b0431d870e0c72833c57b20cd3fd60788ff49fd700dc7f54f8b8aee3e2a4ccc58d13313d7e2f38f5e9f4b01c47bf498b8b223e924b6c98b006a25b2030c0d9005e0182465c037119541ee01a8164a0f31c040965077846615dc0df491f843a247a220c4410b8d09a613486cea0eb09841a58214931300e44b6807d131141ce2b2842c8277106409d45b780f216da0c3c079030d41c675c855702cd3fee0148ffaa0df01f40fe46e588361b92836c2bf0fb140260128b4a9ee31644804492f854e392a137c76b0ede390c73982b904de39720c4ce21031207444778209125d18fe5f280fb19e1187e61180fb1b2d0b16308860b051a18fc13982c50c3d24962bd89249d2b125c7b884570f061e2c70e870504de0ae2186ce95061909de15e827304de09da835c02d043e07820bfc17f20d509be146826f032a071472a506b8302043a7b8c4971ee239720f0c50b051a09d43a187451c3a38940f081a08a1706540cb81c50402142c0d05069832a065c0e78ee0a0cf0b5411c81c28d771aec35e865c9ccf13842008e66925f25bc192445b925e116a832c58b1e69418e2ee8ea49e77177479d506180d22aea82fc2a310e6065c0ec8ee1062e41761688958a0b739345ae50598546065a82bc26701d116be2d781fca08f18347259046a0ab08745d1437386e61ada110c2c109360882829c5cb1c99414670e8e4ca09f1e447658324a09b0afc726504b80d22af2824c58f0701411e2688650a067126c36c82bd2065411600e9043828a04fa820cce1043e3492302c01f0c0940fe11181e6935b00a415e89ac9def01cc1848ef6935b0c244d6503d80e60f4a81dc10302013c360388f0ca07301cc6864fff8a7a1ad2638c2c11ffd1b562c486d4978b31c407d8bc4a06f2e0c07d8b32a05f40bc663503596be03ec594502da05a1b4a7d9c06f1f6526964d28632a0671e0c3c58e1d0e0a1ee4818c89b057140be07d8bd89eab3d5467a502d8e1a0502815c51d126d1e461058790a05315642a8844509e60f82813c06d159d409624d8f710ab5404e0c49012a037087c73a872d0e6e406a7aac0fb17d13bb62c78eec830b061420d8f551db9408e13b821706062402810c20d1cfd402e66c80fb17b5061e0c3900aa03f0ac40ef501d843e406e0f18555034140661068196a02f16440ff4e918bda3a427a6c60f1e9a183272dc58f1cb540562f68eeaa027388446d81d111de07040ca825906d2032c1925011858e068a807c0cb100540362c883808e671ccc13a500b8b1a16da4d1c01d134540262db8187841a061a803c02313b9401610590038556065a4c4c23113110a06308860b05f6252a13fc00d050209fc1058e7aa003252c3074f178b163c5a7ffcc67057a33527fec58f0da9173601482bd0b993ece0128fb29ff70af43d44ff986760aba393c2250e4d3fde1638c189feb0a4c1394ff396ca03fc5af46e384021b8a7f8cfe91a1d3fbe25583b49fdb1094209838a9fd712b421283b49fd301cc6704afb80d62bea7d9ce751f65) (ReplayFast.packedGroup 6 0xc0c39949b193623e0a053c3e9014d416607f869c9f331e4c670c0e90ab20caa358c2dd039a0c92188c37d059e076a141c2d906f20aba0f4c1e905060dc4873822d064a0cf48a1819683d307a418881ab03250c460f48371213a439c18886b51ffe1ac42a78f9920b2194a188c28306e20c440f48ce08b872da42b68b6685070dc48738283213a07a42e1829d064a338612d819290ff337c2b68ce08eef327c2b68c9c8b870a1414481a710fd0a0e3bb837121ce08b4192829d22d60dc4873822d064a0a7442785c30bc617a483486b30a9a153c29b916d034e0a0c00780fb1dfe123c8b7c4fb072945b6873822d064a0a740ca41e986e2439c12c83251dc207a4401909d22d70a140d38dd486230c4418d832521ce090a8b4c299100515862b0898ea2cf1db47198724a10f0ed426e9086931f01c44c7492980fe24a28b2c5790956458e2358467076a3c4c29a85111dca0e2a8b0c36312f12d8e19d8b62a2bf14d421e838aa2bb0824192836706e207fa4c1c25b070e0df42c88982a2b703dc36151598a761f4a8abc3bb1345436e1c689509aff35fc2b78d7487cb163c78d838d09da0f9281fc22b03750bce26684d305e6436a807c06f207d1a1e077819703260a340e281110fa2268a15ac2b50d0e156a745c5e708d2119c27184a307151196006800b09023a2c2b483e507260e3423484650ad213022fdc399081217ec49a424184b609041bd81da91af087c46b427d84f209f442a41b5832a018c0918392836706cc0da900e921715f44855079859a0b547704d17857e1812337c2fd03b5148622283c682cf03b407c80f10cde2f8a04cc7010a4200440cb809902cd19be2b78d17091a0ab473f90790729112e290812882cf0d140b3435789ce19bc1c5844b06ad45562c785df1dc53dde04089609eaf03740514d9b89023d5a0b1c16302511f6e7bb81288d370ed478980b08c8f13bc2344205840a0e5230cc25d1b3514a6178832486b714a41ad86190d361f6c3234155820a0552053c00b014d454e249825906f2091a8a8c31f06460d8c0fd4f37880a01c479b514f86e21aca893d12715a1453623c8394a2972fac2b88be6a2930afc3d451138832162c88b857508f211d41f3838b0016129c09d493d86c225e234ec69d10f1240e17f832491f3238c0398e3e90b30cf4192831904292136222838a904f11248894133904e04cc42c8139109904ce09881331279209e4818827026a23e22e8cd671ad217446b551478bce12a423551459a5e318c1638cd2a2870cec1b18324a1c7065c0ca828321c6243e4878978910700e42be88830385450601c857d037e242c0ca8193201f0da48074cf781f233da89fc475071542e6482820b213642e48738324a10f39648438f02a27b162c89dc3f31d2d1f5e03987d69db311d476c509588fe425289cc443217909261c2837903fa07dc2c68248a26f1354473c43f07151f7616088e68e0f12b41da435f8fba1c1c1af5135889a0e420aac33102a944ce15e82bf17ad1b06360825506ed1046208838aa26339dc46b512f84b2090a896c0f904e944ae6708cf322530c24695512795ca0c245695125870a0e1c157512385f23b7a890c0fd0902421288fc57d12923c4c29a838aa23b16442c686b48f2f03cc3a187830f2d42b620290ad07a507560e981d50649148e291834d06553f0e2f285891f85446e29d8391087a1f4a7c0c4671f0211aa88cc5e1212f11fc84242f787060bdc0935085a10a119a47fc39507260fa447f4e719ce23c7a34ec69d212d426634e9098a10b1a74842500f8d3a403a7cdc69d1f35122e34e848a933b1a744ce49918d3a264284ac69d212942de34e90b6840f1a7410350b18d3a42c2860c69d2181421e34e908696c71a745b14f738d3a3dca260c69d0981417e34e905ea0d31a74834504f8d3a413a13fc69d04fd16de34e85b69fdb1a747f649618d3a258278bc69d1e2d3c6e34e8f1a9cf71a7473d4f2f8d3a3cba770c69d1dc13b0e34e8ec29e0f1a7478343dd8d3a0f724c3c69d130d260e34e898292f31a744bc432d8d3a0cb21fbc69d07ed3a7e34e8e9e920b1a7448245c58d3a17124c6c69d13193a5e34e8e9690071a7440148478d3a211a3e9c69d0fa5210634e88408e131a7438445098d3a14222b1c69d0ac502c634e80b087171a741c543258d3a0c921f3c69d222e0f8c1f3838d210e0eb288bc3bd07de0e4288ac69d006e01fc1d7908707cd10d62708434920f03dc40b8eb308ad0bb61768907102d3cce03f8f32a227027478e511180e2100c2d3c0270b4e24d2883d1070761443e1fd8f9691e315e431943a5874a0e42412c82511e144362f58462a21713841e8510989562522883c57909651be637c81408a8f151c1454e299cea38a2882c039065d1a7e34f863aa20708cc7425101804e39d2849c47f212543fe2bc8eea8e2301b438850fd8bda0c6c14550fb8636204283ec49920f943d687a8052a1f3162c2b98e869ff71dc43bc8e1d0dba1f6473c82b1060620424c2cffb1cf124762008e2c9063389c418485f90be09d248ac91d130a04cc48a491d826a04c448e50f7802a43d636486c2a1e711547fdce1f0fb11ffe07a8ffa8ff31ffc05c87f88917121c245838aa1e317a414350ef85fe43b613081da92833ad44a08f79032943ae1b3832090f3178c43c50e98a32)) (q (ReplayFast.packedGroup 6 0x1f0c364861f001a003c06780ad018a2ea215bc7831c4e443a129c23b20d1093e6038073184d0936037807300d61e3c59941c7965a01c40348c011dce2a920bfc00d001e3e2c11991030b1a06fc7d8893d03fd056605a8f9681af0034007823d019901d63c18e2700ea3e5a05bc7810e061e0c7858145021e044409f813d06620d640b8868502b101d6010878b01da012436384990f063c2c364800d07f601d405b806d00e601c41fe83ff02fe071c0a2813f027a0d640b8872105d609341db89a300a2094c06b424d801a003c1c8824d018a2d6a126c7810e061e0c364803d104e1a1a0e3cbfd17e2071c595417f8f06389c010800d01da1f541db835d07260af415b82c308da05fc8058f55206a071e11b86b882ff1e0438187831c3a3c2c3648145021e04440bf813d066205c438f82e10eba05642a48377038e0684127804e816f01d41fd80210f1603b402486c709321e0c7858e27049a1f541dc835d058601342058145027a14bc3bf404d9c3a3c2c05a80b7027a01340d0440b81da00843c184991c4e1f541ae82bd076e00f45f0435d9c3a3c2c09f804d0f710936010878b01da0124363849917b21e0c78586c9004203b40a2813f027a14bc05a824d08160ee421c8050849b0d641ae407587f6102420387831c4e1d8c1db839308da12640108e1b0f1603b402486c70f861e043818e1d1e16093436f892d028a043c088817f027e04f41718331058605c438f82e10eba01d40ac90c30a923e9a496c03d125a2f861c8800d001e40d45f0894d819a031477383ef112d1b7e3c18e270ec60edc1c9846d072200843c580ed00921b1c01e800d001e021403586df125a40d480580cd018a2f841f7890503da2532496c78b0e0a1e0c70e80ed04ed1b7e3c180210f021c0c36486de8c3f24b4027424d872611b43c087030f061b24076824d1656187c36fc145021e0444043889b009d09361c887810e061e0c364803d001a003c06680c504ba112441380eb1dce1a1c5fb411d801a003c1c8861f019a0314115844901d63b9c61140498f063c2c07680210932389c02491d50ec6011c09e8169076e0e842048e1b00261f0c01e8451049a09b4080840907f6003400783930722047436f861f97323b9c549424d876e0fec0098015007a093407d861f206e1e3e7738a868c3f0e44006800f019a031412e844901d63b9c30f424d876e00f4228810107f60e5c006800f07260e4408e824d0dbf03340628449112e02740cb424d92763b9c54640498f06389c01084990f8600545f28783093201242bb8013002a389c01087c3001a03b43c7863f15b645b48e98379047634848e381c280931e0c24c824d002a38747858e2700420034076800f0faa0e84024804707f6068c0d0813d057a085c0b480b9019a40d2126c013002a000c24c87850f8e38943c1845101da003c567902f23a6061c89e8cd5198a332c49f8cd7216a0c2436f865f086a079c0f283fd049a1df28eac7831c4e008424c87c31a39474e7858e2700420e7c1608047027d3f7600f8fdc9c830fac03684e11c810f5629a83d496eb15b45ba51d1843e2ec2738c385065514c620484031bd50d7e1af85309b2300b47384415818a10a420a4ae79b2212646d548e998aa0afc633483d8e1220f220ac415071520963a98b3e902b19fc29b86788fd30d8c401470b951a00d457342c5858203d4162425784ae1c2a3f1c37110051f862898533071506760ce87e90fc202e43f14139904a23a409c81351029103629a84e7081a0e2a8e7c57909560eb28e6c0fb090217bc84251cb878a0e4c269805e865b17141f783f1065a3a7c37f51c98a6612dc2ab84f4a38f0b5416683248fb71f6c2334fef806e15e47f751c58b1e13bc1ef51c3801a45641d951378956105c2068579071644dc26883b3001a3a2a8e0c5e708d5122e1ca8391087e122a091c2f9024546fe2c985b6a37b0c6419251bb855a04b23cec0370f3946962a8858b234946e6017807701b23f2a740c21d08aa009474051b7904e44d485e4f4985fa3b7a4cac49f003a05141dd89951e9146d601c857d037d46ce01080131ce946c62f6831b1d26003c14451af99ea03d463151ad857e068a344c68907f146ae00a80ef11a946a657f8afd8ada2bf27c7c0c51f1e031a8d3c00f2231469620e825e978f44cc5e351a38a3e1a4a336c66d1d91468628484ed09f5467e2a8855d0961467633481f2a2fb45f4520519b882600dc1de83ae9cd70fa4735508f87de0e2a780d08f1e02193a1f2c58f0c3a3b9c72c843f07c946662048f929ccf03dc73351979eba032c40850ef855a39fc84190ef0c1d43760158f489fff18e431a83671ffd032e86e81c30196450a8cac07f12c1464e23584692323129c23c838a9e57028c79580a4a31f11141fc518d8ad2183a8c5c5670c1d241e24d89068e0f15e43835189877a0e2a8c3c43f089a03128c2c40f07c5460e2f59120a2370edc773442380f644f2208c4230821259e47d911b12cd460622483a2a2ff125c22b517d8ade28ea8bdc6ab05aa26ba8bcc56722ef07040ca81bf0366064a8baca3d0ada28ea833c03520cd45b6765916ca2e714cc27a517194e215b453b475f84761d7c1b681c2a2db41a415483248f5b100c3d6516b800a000c184884aa13b15ec0e782cd0379296e52b857114b51cce106800521a6) (ReplayFast.packedGroup 6 0x235a5f0c1cd039e0c925c1c1cd039e41a45a2c2ab06492cb62ef868b0c192cae1c990e90721240e130890293ab0c5419247858ed21e1486349ad83260654100828d22d51f6615f9022845308a411a8803228641ba33fc0711515089e113830f06491276037910086e700e41b9425d89d2138c89f84d8817f01c473a40638016018c02e80bf04ba1272318c5ed051619fc26185890c61146e07f851b068e342a3e7ce790f9e1f620e9c1d304ed173e4a285cf076926a6237881a932b0afc184898492d30fd41c746c18d820a1a4adc55d0aa2441c8cf420f841e01e41244867813a219a072c44901c912c626484b090630df441848d980f20834881445383aa23621edc06f043a38ec36143a5801a003c1f98e591dce0f6c22983a3074a3b941de841b082e40ac1c543db801a3cbc2b283db210d253600b859c927b3d3c080492d801e3964773861d12133d6c26788e9883e0e2a3cbce5907e6118478c44a388ee128c23143e1801a129400783b10e0e26341c5828f07c104fe3cb813e91cb0efc25083b291a3072c86148a390263b7a42dc06b15a9215e36489a2903f207c484483b80e601bc5c1483184ce3f2a3e1c83100521f0a418c831168a007c4e84831804a1f5601187d4894b0efc25248239fc22d42409c2fd1de51f6e1be82d88fab006c50247c3804600744ea47b99c3a456a3cec8231fb51e3e1588fae8f0f003400780d923720d94061477f90761b6c088475fa38e39ea3aecebf0d691d5e0398fd4825f1c0409747219e4e448c1528eda885b164c37f86d712b610b238fd15103f91bee3ed812c8dbf138c1c546cd8c1a184426888d08a4b01c411285248d83032c14546b1899e4302342c51309f613d2161c6d91c9e0b0a1b9c5111dca0dca336c289130e43c2323c8e5078218fc8ac83b08c7f3d2c26e422181f2088230fc02b2121173607a85cc8bf7009475145d780de3f922b0cc7111d10f9603d83e48a9303bc4ca45458aee1d7a297c2f10d610a0e17782828a1f082c8ae42f38bde0bca21cc4050ac1102e03890ac880f106c88a43ff85a642ba1dcc03712d10e9e07b8eac86230dec18843998b1e3aaa1bbc06f0bf50dce01c911e86bb439c4d4411181de04421acc53521610d2607b902485d703d44d642e3804a1bea170c7571da10b0e07c8272856f00a48084277806a40fa129c5eb0c8d09460378398849f01cc0f1424d86c20d220e3c57510b5067e01a878682ff0bc449e417d884e1e720b8c3410cd90566289915e828315141b9411d8af23faa087c0f504ed035e07c8e94816f426c827404d8c7214f431a404b889a016482b40498f06389c88780b700421e2c07680490d8e1e0c71384990f8601b468680210f1603b402486c700da01ac02580fb020612643c180d702fa013415e811d19b1035e010878b01da0124363806900d602143c18e2709321f0c01e80d7023a337a06bc07516ba035c5ad4075801a003c03a40d78dae2d9a05bc04b00421e0c71384990f8602dc07d8cf101ae2b6a026ce27004200f407687d502fa0e841db82bd009a2f8203ac0cd018a01d486b889681af0fcc3da40b782e200843c580ed00921b1c3c18e2709321f0c78580b7021e05040be849901ae1b5c0ac8b6681af00340078ccb00e2386c5ad80d719a505f6713802106ba1f52087c04b01f600843c580ed00921b1c3c18e2709321f0c08740d7846e033205bc04b01f600843c580ed00921b1c3c18e2709321f0c08787831c3a389c006800f1a1a01cc7d280b7019a035c10b8e19198905c601080ed09321e0c78581690282012c07d878b00921b1c71387c3007a11440878adb1e06244c006800f0a7205e47c7837d051e13cc2c783e30c3a3a3208ec00f0b261bfc29c891312b605e411a81fe821f0ac481c8cdf021e33c415e8cce821f1e0c713800d1f16343470d8d1c816f336c70d8ce2816b18f431a8f85233e14fc265838a8097008407687831c4e12643e18f0b009605a409e814508a2067c31f40ad8b261872025c02109321e0c7138857009501d6006800f230e228a025c075056e012c3c18e27004212643e1803d001a003c1c880ad0aee0e8461c8e1b0812308c4a68b36815b0e4c2368075056e012c010878b01da012436387831c4e12643e180ad1dce02d412681c702fe02dc0389199184d02de59d8e1b166502d6773808500ea0adc02580210f1603b402486c70f06389c24c87c3007a02ac36b80d7049e386c08e40ad872200f4006800f015a03340628449112d02b61c9846d049a071c0bf8b3700d24664559404b80421e2c07680490d8e1e0c71384990f861e043818f0b0d921144006800f028a04fc09e82b106b220c41db8393072202dc236810f02220b8c198804b0382071402780cf015a0942025c17d1c4e00843e186c9001a003c2bb90bb074202d4297817105c2012c02780cf04a3021c0628a92809700f40e2804b0d8206ec12888970bae204a128c4470892204a05bc0850f063c2c010849901da051409f82b10f021c0c006839307223b9c23683e902220a3405b857704a6070a05bc145009203b43c08703021e044419887831e16008424c813f05c61e2c363813d06b205f43c286cd0d92389c006800f0586386c1d080b5080e05c405b872105c2152428782eb06ee226c02780cf074e094406285a917350b0e1468e270042))) (q (q (ReplayFast.packedGroup 6 0x15cc669513388fe19ea891c06d00e62b4288fc02d0042286a0b3c0f902cd44561db83e91c59206640c8d12a2271004732846d05cd443e01c843ca20f0f1c26a860aa1f700d47154435886a1c8c1d3479d81e61e72874c49b17e5435e07a906f22422f0a7b0c56f17d53bde62f856f18c9059e0b38d109a1f13842fa41578bea343c0ab48459a1e2fca2e7c3090b9d1d6e24884db2381173e0398ef70eb638a22e3c5ad108a17d2134c0390b1a3d847c5823304d2173c2e3447d89ca11f2865c2c10f51430668e856f1a5942d666f90b18ade3392857c2c100461ea2449c5910a363d6413e90fa840f081c87e46638bba15ac44986a30cc642b678d860a8947179c2ab854f09ea128a84fc5e70946192c8ce4fd597fa12ac2f38e9908ce11d484888cc887b2ff425585e711ca0ecc78983b505ea1c2421e914d1fa9424629b82f48e2f1c5c02f508f88ea0bd2843c0f901e62f72378c6f1134541be07780f118b1052e039814b01a5151e18185469fa33c547e8505b81f203dc62c5053805200b462d504f81ee432a49cc0ff0bde24642408e8f1272136425384f4a08b11fc84490931a1645ca323c0330c8d2ff65fe8158911f1a64447503f81fe0b6a43ec87d1a25081e18d820705111f4e82d8ce280c30edc030414f855a39fc7a7814f025d18e62bd8639009a12c68cf84b10fa53df635586349a1f0fec7be4d0d9a1e343281cc21f0a15016e1568e7f1e9e016c09744ad8af20f0401984ac8c7f15e400684ad876618fc25687d28ce7013433950378aba0fe2137c26f206d04be246812f072940de06b888b8fa2222a73ec0f309360b1c8228e7d056d40d640d87d10b3940be15f87a91cea0a343968195038a46b2687c56d1a1d409629b86711199187e16080f50c3d19ce31a83670ce644748754159a12a22a441f88e502b20ed25fec4ab094e128423f8d0b17fa0e2a808c02520a5402e7f683aea00303bc8224fdb9eba261c427482981e620a27a8c0f31fb525861e28960929b01b44a64e879d0e19c417a4f4588fe20fc1c983e9076e24726e9c3b71091234600f88d083ab00d471581d303aa185c19290a105f2018a574c3b721b9218e00f81a30e5a1bb437b89a310c6411202fcf5100bd1c5e26984cf00bd13ce2f583f908fe11d42c7899110a50c9e2f5832682ab13cc574410582aa041438b4dc99e8a37246f184031ba5372620484051b913fde184885e986703e40788c329fbb283c7c98a68978f44cc7fb8bc69f130c246344f6789c233ba736c02d077639b47ee4f5b844638a2758c3d11d62034a346c0271f1118ce3468f6708f242ca17ac63305ea18f2358c4790af2179c31986b11eb50d1615780a9868a02a278cc34b042a3b2478c434d869a427a7fcc86b07213fae2428e589d17179c74584e908d13f961b4816a9fc301ec7954fd5887e02c2474c40f11d13ef61c883952026133c1e343df871e0f7a2a1c0c30a8610aa1b9c5ef01fe0dca7d7c4cf099213627d3c54d0a9e123a2e4c5670ad217227adc5790bce4704319800d0d351ace8c8883d1f020eb21c7c475077e0e3a1efcf5b222e0f7c20b86b29eb73a542b28569072a11d423c8391077a3bcc1c5846b082e00341da4ed19da23b72797c461072510f62f38579087a3a64231838d23853c9e28c913e9e2f1c248864ec58ace3b3c328838305f63b12767c56723163b3c3054f0b806e0eba77ec033075d3bce23a81489c9f3b6c29c8e4e9db724a4768c5650dc9393e03a88ca868f250c3498347032d2c467278b109d9f0d1c3494c07a24a0d0e1a18214915311fc2f0846284d722a41358c069d5b15e42f3913713493aae0cb8e6f1ff13a8e14091a307060d1c8004e95894e128448f8e79094e128448f919107290f7e88b814907bd0e9603d83a500220eac7734e79877a0e4239fc2610e7d393e5d180d114d938ee1d290d89c473bf43494e1f805e0f0c06f805e9c37120433d4d0b8bc20a0428f883e99b731c41c5484d88fe20fc638884d0725332e1fa839098e311e43bd4bfd877a0e4a0c2c58f222e00dc03f89290836061420385330c3a19ec1e54aeb9c3e430a4b0c3c30715239e48f8479238a239c1c8488f843e223a49ac83f231e212244bd1a7107e130442443cb9f1e03ac44b837d0795247e1f8908e881b32642068f188dbf01fc8c246b3a29a0e2a279c56f15d5138e204876d126902d676780b48833179c89043738afa119c1b9846a876304bc0cb435787823d3a143c28b06760a1a0a4c4e90dbd04ee20c85750b16052488b813b00163bfc1f184e909c626341c584a1075904ee88984190aea0ec409d86b30729097e279825e829310642ba835702923bfc00583b102761ace2ba898d0a7a4692279d14f0d6617241be88a889cf0c2407a891e82930d5c28981490aea13cc1f3c53723490d5e20c858b07be05241f1800b027614cc855414988322ff41ab800b12c2125427384ed0b160f8c0a4838b07ce22da447c2c7111e205a61cc2c7056e223e4478620980f22a47de83851f0505262ba855d088e11140a484b3075930061018fb2873303cc07b8bc286af10642ba83b10b160e641ab83df088a097c353898c86af10642ba83b1027613242c584ed06ad2ff6007800d1e2d112e22581628243006c09043e78aea10642c5800b07cd2fde00783251eda41a25f8c21f1c46) (ReplayFast.packedGroup 6 0x1b0416787e10f4a2dd65f091408fc31f843a08053007217bc2be80ff0d820b2416783c91cc20c3e84d8325053a0c3c42747e180a61d041b9c03906e6128407f85ef038e464c8c887e10729114e077914a845b0c9411684528c6715b466842cd85463d62029c633059a014c8378bdd01da167e01c857d0c8e23942cf46d98db23252478cc1b192518ce02980f101ea03b416680390afa191c4728bc30b3f3b2c24089191d72026409442cd998e014c07a8c5480a72dd4029863316ea014c2be8bfd059a167c2b682cd0b3e15c45d5459f8afa2e9c5fe8e0a859b15f4166859f0ada15f42cf8bfd1ae9167e03883971b5e322c011863b124e47642cf8d5e859b15f4636857d00720b345fe89271a3623c42b88cb291e3348403890af051a065c10088f10bae35de2b88d7891e3044c6bb475180461d422dcc56d17110b362be86d480a72dd401c857d0792014c25585e7221223ec789856b0a8218f447882cd09aa2ff432945418a8216e4218405396ea014c6dd857d17fa2db2705c56f17652efe2b78bbe9b77014c5ba857d17fa2eac2b88ba680a7014c00d802316ea36ec00d80231c1615f45fe4e0ba19228562b78a149b7715f48098a0e80a72dd42be805319e22ff42b68d758ade36ea029cb750afa014c636cbfd1629173e2b685ce962b15b42d845cf8ade384a2d8c56f1a4d014e5ba857d17fa31b402982698ae2382a029cc6d00e2002408f86c70ef202fc01c857d0b9e16c466f826900a516c63d58405171a348434c85b080a700e42be91410c8e259c0e28a71076e012c02980d1162a31c403c820d1d12004408c819698df45044b380d1038a45aa636c57d202601c4004811f0d8e1de401c8e0514de173c8a089671aea07141db804b04d2014c70080d1171a2c4c1f4820d122d2dd66368b7396ea2dca358cbfd071f179c2558579071e136c8e08463001a3b9423c869b05e90e3e3638779095617d41e883fb07d2473c1ca838f12820ef43584c6da3e6008c63691ef004615bc63751f380e21b1c3bc91f30e8e2ff42ba883f07d247d65c68cd28e8f15b43a3473d8e921cdc39e51f380e21b1c3bc91f11a9e2ff441f857507d22e346a651f18ae2352a8f7d1330f85457e0778bd88b63165c2d8473d86121cf25adc5690b6d0cc60388b5a84d315f4134410586620412339c5690ce5239e23a88e69d5b04ec75650e3a1ce438a084c0f70211041e07b8106809f007402747b980521ee2887c06922bd3c664a18f1884df03e41374d0b88fe342a418c25b10610f862bc83e08cdb17a43364ee38af63b8a1adc2e506b50bde17e82f6a13f11dc84f46338afa443a28dc51b0c6504be0978e7ea3db0fbc1ca4227845e089a8c8c47523210d1e28f83469b37179c6cd42f381fe0bca8b2c5e722c9016e02d9082a2f70fc41ca467f80da19fa252c579094933b607f8cec9dc70dec8bd46fb81fa1bea341c5750d0539862ca8ee2983703bc60c46d981de306a161c2c313ae008c50342c3803600745a442898bda0a22084c49b020f000408482c30db2041c73044dd88261372735c00d1cd504fe3b58e270e1a04fa8f5c49b057a00a43ff87af0216206a80bc64d0c1d3ebe03e90169f5b03d40788bce809f05140274c399f5e0f1a5eac56f17a9150e7a5854286bf126c61c835f1f5945668ac8db4a3d31e248634165806e05927d1cd970ada3662735c9211f45210e2008e6b1085364610f84011b21479e24c80f92069285e50b893f1425479607b8499206947865368a0d23c227d40778a0ca3c703cc07b8bd2a3c300a42a351df81e6303a2a3c5cb0a8d01860e28060a3bb007c0148a0a8de31bc43b14c25984615b46124d638ade358a3dcc7b9102d476e73988168f8b0fa43e282dea3b3362c8e98db0a3af2e0407d8b309f5b3eb415b51d5971603ec59d4b8d880a057a4f2c9e50ade277a423cb870ade2e322e3c4010b8d2106240884707ea21028e9c5750da910f62bc843c88fb17ac23e4eb39d660ada8e2ca730ada29ea8e1ccb50ada32ea660ccc10ae232ea8d2ccb10ada32e28d1ca610ada298a533c93f14cd467649f8c28a31f24fc6514fc38ed2389412846a18d4217942c48fc30a2b19e428a8694a30f15bc58351858ae22dfa103c5ed040d45ce1588e4c85131e84144516b876e014a260c5eb09de163c26048d5802623528afc025002603441dd81cb21e92f465e7856d17a14576675813b19e9456e646856d19153d6e571893f15bd2db62b78b6c951701bc7ad493180d62a2a3ecc9310fb11036742840c92631e243b684971261151e10f85471c511f3e39687370f9d39c649b8e7101d139a60168e691165456649f8db09117222c8bf51519ae64484602514f8a7a214a79fc09d1f1d3c462bc8eec881b247c2064c038ada2ec2496c0331c752426602856d180506162c7892909da106c76e8037030a26341d746df87e61b7c496461d8c5e0a122b1c9090ac50f6e01283da8ac73b9c1f9861d0ac63cfa484c07b1dce396430e8f4312113a1620b84ed0dfd257e0178010912f13bc2c784f3912e22a2260c00f12be3c441f884f307261304231423780fa08dc74251379a3a15d4680440b844a102a66ad1371a5e15dc66a4d05a29e15e42b98d04a29f34bc2ba8d08a29b34042bc8d20a28734542ba8cfea27f01b4571513d999e15dc68e51378af6)) (q (ReplayFast.packedGroup 6 0x219c09540e582be066416d8053000a000423d80e50e2a0af42da812b040243cc6c185711b09039615e8005000203944e68017140204ac094c0fd090224643808e450e4204a2072c013002a00ec5938ab909022464890839301ca178458c894110121904592447b82be014c273847b0e2a0af400280010b6a42d2405c2bd000a00042da917c88f7057c0cc82db08f61c542f9ca290ade288a23dc053000a000415e812b0026005401d87151e020b3448c80e51286202440585f315c1057e029800500060f2461f803322660f0486486470cf60e8c2ba8479090211d41f4805f10ce11240cb8eab1ca20e2c8c882af09f60ebc10783fb08f6057c719873d198931166ac856d1aa530fe02987410b3f167c5df8015182f28942b68a22977f2f9c5d3c56d17c928ce00a8a330ada28d25bfcb7b1396005c4ff4b7b8026005455b459f81fa167a5bbc6b113fa005c51fc9c30ade27224fec9f70ade27f2358c013002a0b322a3cc3f0ade314223dcd5b1ab21f0469c42cd956a15bc5574137938a15b44e1405380a604dc5a14207857e04aa029c1370d6203fc23d805300ce01cc1038b5c80a71ac407f869d00a611ec3588a3f0d9a0b3409b80ff0bde00a48c18546967b03bc5944a3fa3a611ee1e486b1196611ea436c56f16cd151e4368a3f0ade2ea42a38b78947f2ee42a38b7e90db03bc3c7cb3d0ae22ce223dc1370d6211ec393c86d176615bc5d3447b8bde03fc23d46b18f1e15e409b80530332114439386b100ce01b40398a8d1fe62ddc106864308322ff40c98197224a21ea4c7c72d0e6e4072358c72700a604dc3c7857900521ac407680ef1b362cba393c0f500a604dc3c7857917fa1c9a3e7c56d16f51e3e09b87cf026e1e3c43ccb890ada2e1a3c7c78f026e014c5ea87268f1f04dc3c787cf81ea2d7a3c7c053026e1c54423872780520af43ff812b00da01cc1c747158bc220fc23f8bfd068e22dc1408463051e3b121c7c2b7041a0e3a2dac20d025510e61848bbf175d0e3e8c28b7a856f2a542b88a98826f04dc15b8579095617ac0388053071e101411285b501da3a6426d843907a50e3e09b82b7071e1b3625585790bd603fc28084d90d3a11d4743438fa3a601c40298025235e2f541c742b7826e0adc205cbd51ded0ade15b80ff081604dc2f58053004a473438a90851fb60bcc14680950d9a21e238ac053026e0adc20582cd239a03fc2f58071058e2f548428fdb08da0bcc14680950e2a114c808471580e200943c780ef0efe02fc3e78a3e859b0b3444942b7826e2f5477b898f081604dc029802523061c5415b80be8e2b1cb43d587151b8636f43938db48e2b3c8438a4bd5907e11fc5fe8393116e11145e3c3a91e2d263e09b898f178e456c2f590d6979f06548768196978f263c205807100a6009405f872d0f560b8c6458c8f191a1c9e2028726931f014c163840b026e263c07a80ef2306304a4c7c071004a0e5c05f90110e5a0b8c8ec88f18ada36e2205d1d3026d0ade07a88f0826f0f2409b8cb3026e03fc34e8053026e102c15b48cf97aa2f3a43cd08508da11d403886c70da61de436d88791896044454042b79dee473407f85ef004a0adc366908508ea01c436387790e2a21e679b8b8d09b60fa473c91928e2b38442b88e14856f47342f780ff210a0bcc15b409580660f041d187150022112404a88ce856f3f6c14685ef01fe421423691cd08a60b1c0388025017e1b4c808872d0db60adc0e283890f1e0444513478f988215c462446cd81de2fb2205c137081603fc2ba8d78881704dc2f780ff081611ee43c82a30d9a11ec427440b826e014c3c78575239a17bc341864708163bdc0778c450ae2313a205cfdb051a17bc07f908508da01c42058ef6913731ec2b88c7e881703fc2f7819901de0b1c20590f3130a0804181819305160c4474e440b9d82102a3c7d1cd01fe17bc0388025017e1f3c2ba85ef01fe1a0c32390851fb611b41468697081631ea34bc56d1aed102e602877f147904de09b857917fa102a2dac225080a01c401280bf20221eac3c7443988721dc434b8e1d22e618f209bc5b5026e014c44d8c93192a323c20282250b361eac7198b8d07d232342b8883f1921226e2da813700a6102c2f0889b01da425a44dc071004a02fc363872d0ef220fc17183e9171a32fa36cc56722411a66630856d18bd16d6636840a8b2f2314096440b826e3bda171d149113646b209bcdbb1eb2014c171840b0b2e03b40778e9909b604dc6cd8c168b2f01c4012838e85c73d640298dbb1c16178417180ef0b2e448460b4597804a08942cb81a11c9a07148418bc68b2f101439687291c6617dc4c785b509b611c447886990db10b8e0298f591b76382c03880250d8e1de405f87ab05c60b1c6e18dbd080a08942cb42e380e2014c8088db90ada0b8a2d9cdc10ade36c22cbcb8d0b2e16ca6ddcdbb00a50f6e7d9855507b5304e60a856d182523160ca88c5032d3d666368e0b80a636ec6bacd751b6715b42b88db29aeb35d46d74dbb80e21ffe84087fe9af30f247ea4cb38af203fc7ea4c1b8052306a636c57517f9306e0778546881715e4255815885c701c42f084511b6236d46db8405044a44cc890840b0b36292c60984db0f5616947eb9092826f263c1718771026e41423f0cc8d0ae23242029c0530bde1d0401c857d01fe) (q (ReplayFast.packedGroup 6 0x198438a867105d63302338c21f057e343477b843981ea00a421c466182b217ac5ea84eb043e0afc86b8d0d00e61ba40e288b90e521cac7128e43116a394a318c393116e0ef45e345cf8b9e1c5485a4159807600dc03f841b222e3a540ac8edb1c7613a41e545cf8b8642d401d81850bd611448998ce70b9e17de63c856d18f5173e66f802901ea15b48a88d6f1fd228f400a902e8b9b065c0c9883110f5170e1ef87408b371d1c8f88d4e8a2301cc68644eb9a6615bc690443988721f5a273c0fd00210bae1758d3689cb135476744dd8ade370226cce010ade383a23ec5cf1a4511760788bc2889700dc26e43df8afa2ff41d543c99a4215b469443ab962a04a668f85711a35039652580858ada293201dc03b026602142e140b1975a15b45da4085807604ec74a83df01620fcc1f88045010a430401d80b107be3a541f9804507e202146ba803b01623a541ef83f3008a0fc4042805307d205642b080e5120a080409483ab1c9a1cb439585f31dee1bbc72180f5011e09cc550829315c10eae62a8acf1436457c3a940e580763a541ef8053016215840ac83f3008a0dcc1e480f507561d04808801301c90fde2b68cb68793319c6348c5918ae265462a43b5804a2c9a1d6c37b0d690eae5678ad315ca139c56843a990a233ca1b9c06900de2b42188c8131d7109765cc856d173500ee12e831100760932188c3b50e29097601d8bd5049b09042b785711bc109066f2856d1bd9066e6f3856d1bdd05ee10e806f153e17320acc3df1d2a445c1e08efd0726105c7934133a22e3a5412e8500817715b46a240b19d2a0f7c1f9804507e2445c75683e1239e0e34745408b9aae15b46a8408597fa11fc42483bf1d89014e47d8949082e2632022c4c11335010607a802306122a2a01dc045008217bc01d8575079203fc04286830f92014c7ed829d196602c4842847508f210442b580830022022c28083ad204a21ac0b540b1892609040c9408b88ea11e420885ef0d061f241d591910722111c04590eb06420d8c0b5408b81fe17bc1458e9d128a3f92042c57500660f0433d81c711ca1aca029c04106e600ee029804120b2011407f85ef000600041e491cd210a3f6c179829d012a112c08b8085076a2dfc05c80b1058e04c42028e4d044a1cb439486611c6617dc05d8b8d0b3600ec04589cc826311f400a8017138d02e62be80390d8245041678be0810b010482c86cd11260104029804520b2473407f85ef210a0bcc04a86cd1fb60a7404280b116fe045c163844b08ea000c28d80b90a0220f426d83bd07220fa41e887711ff638743e940b9812a045c22e8631060602e208bc941101102e65bf82c7130a42d2058c327002e0552042cef116e9011602080ff0bde01142ba8c71210a11d4208854123221362022c0411fb60a7407f85ef210a0f2408b808502a6011403c820d11ee3a241338792808b014c042804120b20f2408b80b1076a17bc07f9085017231c40ac85950ad60ea42808f65008902e64f280150f1d01161e480ff0bde3e04122817b1fb60a7414c908505e6416405c824d06420df40ed80e903260674100804507ee13940988a150e9904c609981350262066c48640b9848a05ec07f85ef05163a74158837d062203a40c9819d04021394022c03f008a1fdc3fe80b90ff513961fb90f314390ea68c883a91995136602084d90a0214441e48117010a03fc2f79163075a002c1c68e711e5505661e480410bde02c401c833500f23982058c3c90082045c07f81590956459474c84d9001602c20acc04101fe17bc0ac850109b213ac27284750a820e2a0acc4a102b2464c2a0c3bd1995056622e8709077a25a208bc69b1271021602080ff1c3619ec1798094808301042558579010a17ac21e8159001a15ac8428e990ce2423a058c4eb09ca11d41c583bd07ea473c2218f2a8083021402985410162045c02087dd8fba005400b89ba8fbb27c40098aa68163014c04285410d3602c437dcbdd0d2b005450f40b1816202122a0c0850816014c0428541022e01045ea8b7688fb2acc00989fa864f2a8c00989ee808317ac07e847d09023a3c19386fb02c6128402083831d71045e0198e1b078219ec23a805f230211d42f5870901ce464c1c38267022e0e222a0c0850d2a02c48e98f710d36014c5ea854113a6005459445418a82005451583f7153e202a1fbca35146e1f0451740b198e21a6c2f5803322660f041fb867b074611d41fa805f2322219c1d781971d5602c43d0469b81fa210234ac0850bd615f401c90c917fa23948a0896718e207340e783bd0e120e2c8c984a717ee1a6c1bc897b0d2a130a2a0c7dd17b215045ed4c3f95e215bc57b4b27843a078254fc2bf0a830014000843921e502161e48085076b179c255857902b23f5400684a51e260ed42b5854105e9167e37e8439840204aa1c7c30903c103965168a2b132a2872042c9eb01ca02148998726810b03940298005000600042cf844b010a1c5442382bd025608041c784390df9112e4d980fd123204a424081970e42112a4d9ca9f136600545434a9f802e004c4e7459f80a6167c5b980e581ca27ae38a8ef69283005400b89b4901327ac0098a9e8c8336cc69e40e581ca11ee38a8d7485b736d42b68dbc82bf15b469e40e582be039401982bd00a6001400083c10cf6386c1d1847500be) (ReplayFast.packedGroup 6 0x1a2624d888e8cef006c54540758836101c71d80748c5b17ac23f883f07260f0c1e287091e2e12a4316884d0d1219da36fd1950b1e1b7c26046ef8e360e52338c2930efd139608e8f1b09c9196603e8593083624a476e865909ee3c2c1c68e591c9d13a600d867089cb0e4c45b877b023a4622203c3c10c8e19ec88b8565080d120623f87c5107d11ee1c984451e1d11967bb87970981117e23f859309e63aa48bd91ed08be139479742058b5a1d6c2fa40ad81021204008917b08ca081427480ad08f5139627484e50715132e2658ece865f00d4197467180d219c2373c5dd0c9642b2366c06923651ad601686b48d8320d435cc46d11fd1ad607c859301021f622dec02b093e16f2280d0b31c6a140221ac49901ee138421a46b38ede1de4392469f892e444a34dc6c70ede1de4421468da2ce1cda341c4010c8119c6009869e8cc31264889464180e623e439188b28b9b01ac2e680131ced125603f88e9092918c624284891e3623a427684948c0b0e4c293918a8b9f0c242e6c06b1f99172e24b90348b8711b472c45af87e6396424489508b3f40a41e3459d8bc244822cbc76f05bd137624c84dc8b0b1024346458388123c8a292ce250f09139e32989af0a9e3da226ec06b094d12ae731917e894f03cc00b90348943005c7dc447b9932058c76c891e88bf11fc8f68e8a88a71024736444987e6246221ec409044a39b221cc02107761672209c9e30046284a1efc0d309c20d7e2368ebd072902fe00d80be817302e41d443578ada33ca19ac0250b9641b20bdc309076902e605c8d0c82d3087c07c816881871f3c5bc40b98c8e15d41e0839107d212b41ab8397018602e419a4169857e22ec3ac40b980e603e40b480ab02f644dc6828c63076602e20bdc1990ac201cc07c821f06be1ba463381c50eb105a60b48d0518c605ec5b5416980e6087c0b4835f16850cd61e0839308da12b419a80df19ce40cc62b43358c8e15d41e0839308da12b41c4833519c50e2632385750aca0f041c983910a3200cc2db803b09f60fe456b895b075d0cd66738c5716ba089448340c38c8e0d5c061803b072e450c19a8c5c818700ec32383c107220fa425683972286337406f80c316c90d5e1e089670e81017e1e0803306ae121402f844901ce0e1c13388a107110f46156859687670c240be43ad802e47aa083c2bf0936041c8f5435f857a10e219ac2bd043e10e205cc2bf005210e424d80b9043e1eec2c2835e85eb00948368a9f0b950bce7838fae82af13840ab42db9ada15b46b741c78ada365a0d2c18d03f105f615e80290b3d05a65c680251c66263a06fc6470aca0f041c983910a3200cc03e85b707f213ec20980df1f1d05666f8856d1bf105065cf81338ada2e82061cb8d0a4a1dc470e904d11d6160c6fa40bb9a8e15b46a440b98e0a39cc81891ac811702ec6a1403b807600dc045857909560ecc3738fef023a179c06189a509aa2ff405c40c3807600dc21e40b985ea0eb4329408b807600dc04580c3011604cc05c9059049902e604585ef01fe421416d85751fb60a7405c828d08da00ec01b833500ce071c0be8e2b02822dfc633815917fe1dfc51c415982b21dfc5f641418116416477b808b0bde03fc84282db0aea3f6c14e80b908ea00ec23c8fed051a11b401b833500ce41640e3817d1c5605048c984db0b360b1c0b482f3229600a407786c71cea1de439683d1034a0fac8204169947e1dfc1664141877a466c1c884910892166c16380290282114c1798e75205a1cb40b48f3903490bce00b801313f90b6e01d8037089646448b141c782fa022c01d80370cf60f0423c847505e63fb470f9191075d05f68e6808a82b327fc5218c1b1501050651f87b30599030e03e83348117022c16d817d02b200ec061803700fa139c04581c708be004407685cf22b6343416380290fba0394569806d1cea1cb43028cf0811705f40a0808b07be470a230c56d19690f7e0ac83de88bf01f410685cc881701f410680d913610f7e0cd82bd01ea00a401d85b5006e01f427381c716fe44fc3ff408b828200ec0be80c3011505060a089eb07be05f40a0803b006e01f4273802901ea0afc2da81c70e2a0564126840b0ffe01b4464440b8006109c2b7856d081629e43968d16884f109c2b88b17002e30ea213cb13002e30da205c56f0ada29e42d28c428187030c4c443df828200ec0be871507be030c2cd43df9312166a175c56d0e39030e2b2807d006e08c479286d121923ec416c897b06d6434c35c9139018505060be82eb081603d42c8803b00fa00a415f85af07be16d401d803700fa249c2c885eb077200443188bd508f211d423087551fda19dc0a0807487bf00ec03e81c685d705f401d859113120bac2b6857117aa353a175cd4b0ade2f546aa41c7807600dc1e0895f0cf611e423a845f201505f617583df00761b9c25384a10aea05f42138037038e0f048c8838b18e20f2c0079085072a15a412f43dfa3a60bae175847b05d60f7c6d88bd509b90f7e1758bd50fc20f7c17585c30c822f5467c821f02b2144401d88170e5238947298201032e064c7379183224a21ec157867b07460de423c8123048646e470f83f88c832f5432045cf82be34ea2e1c2eb1abe170c38a8d628b87357c5ea8d6285d70bac2e187152181170e1758bd521810bae0ac85c30b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc3e687490436087c2d182911cba197c32e87df09be1ec2425c5b1107303b488c8837a10e0d423e3c3c70dd7153c26484f5115105a60988b7b02d22ab235dce750e7a2b92238c30906ab11c442f42bb9cea1cf44c78d30852339d43a4830906aa38a435d885f05760acc10c82910dd51df654d8293043e0ae23b9c03b15b11cee0788bde8e6b03e444e467f81e239d43a483091ec611c639d85be870b03e407989f086a32f8c0788cee83230e1419e8190869b2f1c1a88471069919e641b88391931120e0c98dd50a060172238c75708e23b241a8c483055a0d420bec0f502f917fe1fd8e2c8b4301c45b5425b8412064c12d81f6824f19e409342f7854a0bdc0ca45338cfe3432296c5650ad226ba282c54f0a66424225ec02d00523212199c4e100e60c2407c81e5109614b439b87350f1217fc5298bf30cbe141425e85a106651d5e1548772886f138403980f9061209d442587490e8a38cc71287c713f640f43ab865f086e08643be472f9d661cba33cd0711d8d188e130858f0ad6085483a873f165a188c33c4bdb84c208541c181da97ab14f425b4bc781fa120c8dd4b9b8d521452544cc7500de2d3252bca5700de01ac5444a57a0962d1a340cee103250bce42c82f2874303e401683a08ae717942b98e9a8a2b14543404a5381f21162528c019003e294452b8fe714a52dde73986dd20392c067578b00890f121c45b4b75804a007c4f04b5d80f62c22594c56f1a0d2c9e10f9054892b153c24a4b098b1e44ea57ac07707ea3d5a1d0c2bd07412bc649f90c08d9b177c3664ad7976a09bc5d04a418ada29aa429cc0317511b36246805b21dd1a8e02d8d748a9b15b4276cd2904de344a229cd2f04de345221ec5e50a9a13b4351885286e71c9c1b9843d043a430422985f2887b10f42b78a40887b10f48878af486e70dcc0168cdf1a3a288c56d86cd131d0c6618c85910bca1a9428a90be937726ec5b241a1805a39540d082b1042e0dd248cc919032e1c047224ad397722b462b78ba895172a2c6834a4f81f233ca438c02d00524022114c22903f5129652785711499047608e80370af21294225838a8b6321c42d84aa7975e0c245c34a9f9be215bc6fe4a8b8ade340248dc073005a263c200876d1c66246a1afc4e10e7a38cc3c4835e94ab01ac0398b08876b0c2407c83b4948707841da91d09473448c6864a2f9526004c4ef4a1d802613522d8c1990cde16c24fdc4e11c7127ae6d4856f1b4516c62d88d1a93c7384c2b78e0490e3066433788708743408c24c83a093b315c42b68e0693772dbc5ae816916d51fee00987fa8cdf016c33749b180da10d24d2c51103c9266e29f830a8cdf39fc841812f04c219ba087c72d0e92043a2aac0131c8109a62b6826888ab087401286b31ce61b740d0855508a91ece0cb81950402071474042898b220a22384c02f0f65196601d86588c63445c384445f80fe18c219ac06f06690ba62f3845e81bf101c06f410585d20412339c5650ce524861b98b5c8ab700ac2ad40d18026034203ac00d00e912ce01d84b28a0300ec28046e78a9e1b9a116c57704590c3e873830e809f00540274109858204221f0d11707c1117622e84ee907b00ac41e47bb81ee1eea431c02f124104be156812e8d8333b47e344f388f245ea223c02b23cd107e07788628617107c727426b888e09aa0c1c183061504fe07a813e899716342f08f350995135636387790f160f7a15cc2bf1c8e0ae2255c8850f163d4222dc0710d810e863c4876d08b60e82144c31b05110f9e2f0847f09e615ac8f6917b02923b3c26a8848844f0d8c113832087c712ac7d5425f8b163bfc1f183e707de097a4c6cb51104715b45a9472f81ee43a20abcbaf1046055c5cc455b893e1cbc2ad494f804e253a4c4c47f11fd1b0620186c0930b100c01384970d723992473c003000211fc41f9115072513be8378bdc808b11e42778045229e239a4bec0270b9525ee3b7878b0fa125a68ef8d9492b707147b549518d8618ec7138e5f0e49253e03884031a1d207e01384090446207c128494580d22b4a49bce71129e24da2e3c69b0b8d25062bb858b0ad510e624c84388fa33eac3e8917e8ac715942b149398ad2448222ec0f508b902b607e80ac924f00844e8484589c238cc3c4884507a50d7e1af80d282ff163411990771f16440c0bf81fe921b11fc72c490789ae0f1a472c9df0ada278245dc49b1355034600d806901a243d245cc56d1b1922d652b856d14a9224e0348ad8911f03c407c8c1c90ab35a42b68d6690a315b457848419a0215b4681483d804600744ec48319e8a36e2265c4cb0ad51b562bb86d48997178423f84cb08c60e5428984f50a9e3b12265c47f1a16132c76240db81b63e0a409c8131cd5205e42a82849027122486d480b88021c42404c02b0cc1125627684948ffb35cc2b68d708d3703b434d47fb80d61f623fbc0730869108601590ca847b00d411e85771be610842c590df12fa251a3ecc02b23c91f4e24c849719451b5e0bc86d68f9f30b42b68c2e8f8b364c4308c948f7703d40778c108f6703647d0479780e619823bfcd7b0eb715b46c04759995215b46534755a1c240023a3c49f2001123e2ac855d091d1ca615586108e3b054c8594717802a3c3238ac717072512ce2a8855d0966466a384c037083601fc2038e3b0795) (ReplayFast.packedGroup 6 0x1ac4dd43e18076059c2d440c3818616c41838017177d05b6001800116ed030e06185b107c201141ef86f5009e030c1f08045085e00b473a902f131e10dc2b8856d02da1caa21bc4ed127e3492217c5b1111e0f6c2c78b6100fe340c74b83ef07e212541c589610726121445743e1818614443ff842f086e0f842d883df076510de2d88bc8885f144406180f1108200b473a902f131e05f449f83c8876700b473a898f205e05f449f854d1a4105f643a8d248187030c2d883b3086e030c1d9800302f90ece0028003076610bc2d88bc2886f005c5f7417da24e05f456643e188a20f847e99118885f001400183b3002e2aea1a8c56d161d043600b843709c2043452940c38b62030c07680f901e20d4488c83e18b62452a061c3db08a6030c035885b224e2b74835857115be2b842c583e7085d030e22983e1005a137c061445394721ffc229802d1f120d52229ca3907c31ffc62d404f809e305a1b9c56d13890ce64fb856d13f10bd62b68a2485c7299c53242bb870a03c44fa4291942a283a134ca0f03c315b450841c9948229a20b4c02d06720722095c01500262ab202ac06d0cbd011626091190089002600f8009023e373c6fa8c3500aa32b2046c01500262ae2027c12b009e0f84134804f011a42d409d801f0b620a440f08f1102d201bc0358773150e2a5c3be8a9882d30784788813b0076007c2d88169027639d4396898f05c634ba0f0c2910276007c15d806f00d62a7418481e0852304ec00f8185057601ac4254269809e00ec04685b104d242d43588290809f013c09542539b0e172c6cf404f809e02342d886bb008a094c134c0f901e209a46194253811a013c35d8453008a0bd485a40458bd61304022825285eb0dcc17a806f00d6174c54742f586e6007c35e85b105ea1e8c15f820704de08048798b348f4716c45bf83db167d0bd62d88b3105ea307a35ec373003e005473a872d05c616a61ed8b6e86e724fc1b98a8a88a71aec02785b10dbe114c07c80f117c5114e046804f0d7642d42d48453003e16c43d1889a88a71b7c00f8015110239d43c5872d131e0b8c3958af11a12114c79984db1ea2346232fc4010cbe3f4235dc08d009e16c435d8a390d6216c435e87ff18ea007c2d886bd1cea1cb417186c70ef21dbc3ff8c81103a210c639481d927e31f2358c5b10d62207244ed19d184d226e2d88e750ffe1cb44c782e317a624fc5eb481d803e28e473a872d131e0b8c57884ea8e5734b449f8d328ddb463c650404f809e16c422e46bb81e2452a134c571185d013e027812b811a35d2027c08d04d21aec44d808d003e16c40cc82bd0256301c0ca88c5038a3d2413881a306f20e0c396872b05ae1bb4721804f1fea15c4602404f98122bdc0a2804f010e207235dc269011a16c435e87ff1135197e1f48e6884d302342d4826883c3078410f8b210ae22c6a2d4c06b11910aee00f82bb00261aea134c08d0b621ac400f80c3839239d439e8268811b16c4046803b106e16a466c85a91f9e16a404680c30e96007c2d887dd1cea263c67a45a9811a030c2d4865f1472061449045a98b5201bc0358a39030a1c4e549856d152905a600a801302d116a600f85b10f621d2c73a87ff131e4692061c08d018616c401d883687c316c401d83df81f20d421c7c56d1ac10cce6b283df1ab9030e04683a9071e030c19940c788360f8446540c38b52197c0339117003e066406182071e3a248409d803708361c4c063836f225d030e03480c30836232c1f0877e8cbf16c435e865e8b5328e42d886bd0076007c3ff889d0b5231ea44ec03b15f22bbc26a8aec8b9b1014274438f803e0a4409d85cd0d76137c1ed884b153a0e3c54b484b80ce445c09d80370836232c1f0884b03c20c2458f856d1631212e10b821f018e2c8c78e82068d77007c2d8801502622ae41c7c21f071d173600f801300d6137a148c2910b9a1aec039856d160d173600f85cd06120aca35dc01f0b621aec00a8aa0811b212c04648518b6220da3efcdb90ada36c23e6cd610ada357a3dfc07315f5023604683a886672144579408d866621fc2d8808d0f6300543d1c0130e232ac42b68aae843311fc88c883f0726130422283f90aae0f1a046c08d04321bd6035830795ba0c162b68ada8433007c73a902f131e02442b6816d9a42419468e40919a524194692408d8be2007c2888e75205e263c7ad801f1cea263c39b872d00121bd436387a30ef2195438882030b9a23b40468307060a08642b68d0d1a0205b404847119a4a24fc69446bd802a004c552437f868e0dfa199c33310fd197e3ff8c568cbb065c5ed81948b53320c63a855518ed0cce19985e107fb11fc41f8393068e111488343338b620ccc1fe8003002a004c55c83b3022d0ff61fe801f07b6137c03585a9085e449c8358ade885f41942e98f3309b6449c56c842f15c5174e54d826f152116a6035856d1605137e73a902f0e7a263c69b90651a610ff600f83fd002601ac0e443fd961e2c1458f826f06122c74835906516350cce2f8801f0b620a442888339002a004c55c8aad15561cf419984e11c661efa087c2bd093204fc8f4810e867339d439e82b38ada348a148c01f0b6229540e4801500262ac20e4ce750e7a34aa0b6c2b303923952048c3eb0e2202441fe85d30b521af40b6833884370c243638e751c52)) (q (ReplayFast.packedGroup 6 0x46e106807910f6099c7c14075833201d40c884c700ea1bd43fe802d05da064443981d7038a0a8c0cb909900ea052c08d82150e7e0a7c15881a30e5a1db43c490c718ad0bb640e8191a16a01d60c885e30546065c7a6887305fe09840cc81db00ea06440a582a3032e21cc84c811a8323052c03a86f50b62158c0c880e78c8e039a0c8c07b07e616c437a8e591dce133c8668e970dde3c0c741871b0ab23e9c2118e31086501d603a82a30782052c2d881990322065c0ca869d0402071413080ed042a3c6438a837907060a7c78482b105ba11b483282ed17be2fa45f88aa085db414c0d1872d1c3a1e24862845715aa126455d407582961bd42d8807500ca16c48a583c109ba00b454542b7802e232203ac5b10296218c15b8075084e0bb4012801f139d109e037806b150d0bb60a583c110c60adc03a813b084e16c4176889b20350bb659d8ab323c6300462042b7856e0f04079814b10c6134c03a863105da009400f89e48c6301bc4984075919618c44cd807485db1b4c3868e750e5a406c09d888f00fe00dc20d8ef705da13aa15bc8630782052c09d8199018e134c3e188a700de0ada453c0f3112b406c447c3db15a522364f9888b80262aa215bc06b056d22060358aa090c70f042d88863119e27f443ac8c90ff62a2a431c77d09b9210e2d8816d026113764648a8b09ba3bda377c3d7051e1bbc1c847879d6a3de2213c5b11ec2109a3bec02d11191b06363876f0f162a2c44584ea89a7005c00a8a3e8783052c0cc872b09a6064415185e3032e3d3410984d110e60bfc0cc8bcf0dea0f0443982ff0546065c109890321324364328906505a2256418183630a161e1c59344d18aae13443498f0882373964773811b00b23a0a269c72b09a606640c844d38e5609b426986c10d39134e39586f504da1a7443980ed038a1c7467f877d1f890f060168029192d039e03d8e59222e0e942b183f31dce1c6c372902a80cb00cc88b83c1080e19ec59591cb09a60194073471d80d62b6231fc12b002e27022bac02d112910c614c8e4a8297066438e814b0862131e42a819190e60a8c0cb82610bc6064434e4431a16a052e38e84310295064631f860d12860e8c0c844318546065c2f1881d108621020c8c2a303222f3a0a5c6f50b6222040a58541075e21d412643af8066191c1e0867b0aea2cac7d38863098e10c41d7487590ea223c23e44c5803e1312447c5b122963bdc01484c50be520d62b7856d14f1151e1e083a30cf62cac28c90368297343444088750dea16c4039814b0c8e12b41e083a30cf615d459583e908da131c77e83fb11c60e648608779106a087c0b68c690f7234da0a5c5b10296151c03985b113fa229c00f888e914f16c444dc0f7119d223e447856f143a2ad2447ca1d155d052e23e814b110b007c0148290829703cc03984c50296272400b84d4829703cc237856f0296005c4e148818e3a2a2a43ac71d0dea0664395869d0bc621cc151819704c23d3467f863f85fe229c31f90e4908712b41d1867b1286411a40ec8730546065c130819903b606461bd84b9032225623d1c5a5131d1c7638e87a3103a210c16d88730546178c0cb8f4d05fe06645e788730546178c0cb8f4d05fe084c481869d01da4394168895906c61e1c1f0cfa507c2320c22d8b4687c310d41f048438f4642d240ec7a30dea33723d1c71d03321e8c40e85e310e60a8c0cb87b31e9a0bfc4218bcf10e60bfc15181970426240c288869d21ca0b444ac81df06c638943c387851699210e48d871d103a0a8c3d985110f46066442d88730546178c0cb8f4d05fe084c481869d108643943fb82d112b20d8c3c38b4290b721cc15185e3032e212e7a682ff179d210e43982a30bc6065c7a682ff0426240c34e88ab21ca0b444ac81df21d60d8c39887871c4e2d645de88f51f2d20763d1824d08fa1fdc77b44c581e601cc00a888509891e8e39588730546178c38e81971e9a0bfc0cc8bcf10e60a8c2f181971e9a0bfc10989030f661a7413690e505a225648b087871fe51cae37a887c8e3b34342d8826d0dea1cac34e871d19ba28e43d1881d002e302c21a8bc4903b1bd438e8cdd14721f6462b47a395f210d455e471d9a1a1cac51c85b10f461c745f787f717851c763d18873038a1a74076877d0e3a2aea3d1c6f50b622f8c43981c50d3a03b437a8ad90efb00b400b90c51cea387439b901f1ca91cae39590b48d2f005c34b472b8dea16c4126802d119221f43958d2b1a4e1df45f3472b805a15c45f58d35002e1caa3bec01708de03cc0a54773802e004c4fc472b81e6390238ec43515c91c560cb873f03291bd635d90591a3e1af62b68d268a0b14148a346bb8ae215bc68d46b1802a270a34bc015137d197e2b78b188ba700542df43218d2e3fc20c8c32107060c8414e81908a2f145c38e40db80ee036a2d4cf991f05165e5d5856d1765036e1928ee101b515361928ee1219d137e6ba90650fbd13160a5877908da13144fd43a981860ea224ace410ada36da229d119107e11fc07683931e2a0f148d08596886f20fc23f868505bd10be1ca8393078a247a061c0c310fd0f866c1856d1af90cd6671893f19cd030e02785b1018600ec05c8033095a0f0420383a30276059c19a800107c2081c433871487c30f8400b8ae287c316c45f643358076059c1f083350e26) (ReplayFast.packedGroup 6 0x17b437a85b101be4782130c02d004a2e520efc1df0e5600cc03a90f90b62452c85a80f316ba04ec27588c9151601ac01685ca83bf01d401985b12296075e5ae82b6806701d42f680330b220c6c0d181d70546221c4ac91b1001e0da412d852910e5075e03a85ed006616440d1831b0a2a075c07481df0d6e363c40a41df80ea00cc0c8901481d303a480a41d786da0dc485390fc81d3164418d85ed034614542e091b103f20a6410480e883470a741058f2881d303a41924191863616442f68191001e428c4c58e930a2a0c648b4861c83230a2431790fc8257308400a8a5e806721fc2d88bbf00661a741518195038a065c100819100ea14442f685b103321ecc09581a30862439413c8f471dc2204c18b89590562214c10f88a51ca5068e1518195038a06645e782f103be1cc470e81a3003e00a413441a38332430c8a281a2825700cc15181951156065c0c880750bda1bd40cc882b0b12075c03a87c905461ecc34e80ed032e08040ca88ab0a2217b437a8199179e04ac17f82f11e8e18344ac83030cce142c2df8217002a05ac7a58f1b0852274a0ebc43121ca09e43028b2d1dc2122418b86a91d42256427883690a6a05aa0c8c5b103ae0e64165807500660a8c30a85b103321ecc0c891dd179e0b4414d889d060640e20c8c19900ea00cc1518191127e065c0ca826104861a7400790990bda1bd482f871520ea2564784860d0912189c26184f10a7214d4066825c85a30a8c0cb82010c2a01d4288819923ba2f3c14d83030a1616fc10f801505c50b2e0eb807500660a8c49f81910a22426437a826d0332065c0ca87b30d3a0984007824305a20b2c82f8431095a2164138907512b22cb478486270912130c27885390a6a03348ea891b23ad0b2e0e2869d00ea0a8c49f826d03322f3c1c1829b05960bfc33981df07021cc42bc8e1d0efa430c7aa42d1833201d401982a3032224fc0cb819504c2090c34e800f038a08043d985b10732144484c86f505a2417c21884ad10b209c483a8959165a3c2415886270912130c27885390a6a033443889530fae005c10f8a9685a30a8c0ca81c5032e080403a85b1073224fc0cc8bcf07060a6c16582ff060619cc0ef83810e6215e470e877d0b7e430c11ac015144d075e03a8033054624fc28886f5032e065410081c5046a15b46f881d7194d08d66fc8ca903af394c0148aea829b03bc62e4033a16a093403a8033029a17b437a85b10332075c11a8431032e06540e282791dc20c5c4ae800d0e5613ac77b83af02b6126c5458d9109b108d60eb85b10e56452c17685f283af01d4019814d0b62066439581d7046a452a0ebc5ed0862065c0ca81d704f309c439f837905ba0a1211ac0f300ea1f240198511029a17b437a81990256065c0ca8bcf04020bc414283030ba617ca095c01f0255075e7708213062e03a20a6d0b500ea00cc49f872b03221bd42d88511029a10c40cb8ee10a8e0f020a6c075006614442d8872b073224fc2f6826d0332075c0cb866d032a2f3c1008213038a0b2c17f8285060619cc4d2856b0e621cdc2bc8e1d0f121df486185bf1eaa005452c814d1425075e2d8914b00ea1444395893f046a17ca0c8c5ed062e0b441424033849a01d42f6829d053209e4019854d062e03a485a86f50b620ebc545891b218103a62c48b9a806742d4019872b04f21bd42d88547032100ce51c80e90e5609e414c829d00ea16c4190832503ae433c28183c100663e821e0c5b122962a2c079802d1192005c16340e980ea0a7414c80e90f921cac0c8c5b122962a2c01682b703210ebe2a083ae86430c5c2f682d10d4a26bc2b287a084f316c48a582790be61cac85a82ed802a03cc00f8511058f39d44c790c084f317cc00a872b01e6007c14c829d00ea1f2407486c10a220c82133c6a5135d08d635d8ce501e6007c00a8e750e5a18ec71286bb046a099c10188d71a59099e70188d11c1d08d658b88d11641064651c80f30d8105367dd8a7e825700b45288a5c81d31a8413c857281bf007c2d88be31a2a1e8c62e4087825618fc4fa407580ea021c06f82a30bc64344218819704163d3419284d1062a417432840df810e0a8c2f18199032e212c0ca4087810e03a406f41198aba0532074c07521a210c48518325062a16c42c985b701d23afc7538f07042e1bd41968065023221c443e8ef7151613ac1cc91db12f504662f4811881bf021c21880750dea16c406f820d00f216dc47b90a3038a153418a8f8321a63e6c1b8852d049a21f423e8ef70e5e13aa06fc0870b621bd42a380df0a6609340a5c87d08fa3bdc21a8a8a823318dc3c3828481bf1bd403a80df049a21f4464847d151626c477b40e9a14642a4480820913a9021e395814b0b62452c03a85c507e20cb485180e902c2066477b8087179e06540e282ff05e2064427585e902320a120c8ce7d0be5021e77b85b101d223248a58017120a08242e28827065a0204851859305321e1c390850f064a0c5475389010c6e085c1b784eb02720b1c3dc849b010e201a08cc59301023a9431b875d0cea153c4c840e980f2428c10685b7203238dc47b85691f06099c192831521a608d41b4879301d20a2c2ac811882971cac03a85b1033206440a59018853f3d2c21541918b6217cc00f824d2296232423e80f3002a01b42708e410956349a0a5c29d11ee))) (q (q (ReplayFast.packedGroup 6 0x9bc534424f80e603c41d585df0b62246c41f847f234e0b7413583f5072639cc78a889f078e239c75a84c907f6182c45486690cca289c103c1991e6a05ac10b85611c310436019810d058d018603980610e621dc412786e3079d04361d58033021a03b4079911919dd043602a80e11ee200cc1718055075603847b880330b6204340b48cd912361f7a0c8c02f01b201dc2a18e3c82d300bc06c91cb00ee0b2c41f847f18e221341fa8f170a7e1052086c05501c23dc401987cd006600b448d81910c820fec3ef8191075606642d8810d0326065c73782ab02d104361d5882b00e600b473a87370b621b1c3bc85df0402084c12785bf042e0c0c086837b054e21a448188ab231618340b58489090a1a9c1c5852315e906460198694821b08443cd8ee109b61aa471c816b07d23fe2070c84100aa064408682b7075603c4019819905da00b417980e100e23c5435940e18756406415585b5056216c4106807911ee081c2db856516b60382179c02d0b6a0ac41d588f7038a4064155820d040e16dc2b28b5b00f216c407091670e5a1d2478f82170e6503867c1805901c20e4c6e58f1b009a2dba176d019055623dc03c887b06fa0c7c12d42b780aa04341d585b120320aac2058e3711ee06640b4c2b710f5043617d82f30322015417680f1021a0f843fe410d81e201cc22a816916e201cc078873d0f1204340a042ed8b620eac49780330bc2425441f847f18e20bb41a3839312c2000c19187290c160b742a6830121ca39cc35684a91152244c0d081c51f6e064a17dc5b10756015417982fb00660b2a17dc0d900ee24bc2f08709107e11fc1a387290a3a3e0a179c19105e621fc17d801501e201cc0b442fba2ea00b4078807305f611c451642fb80e603c4516873d0f1204340e442f380aa0eac178c83f08fe31c41fa87c7072506460198191058f362c01988b8832301542d88191030e23dc0e282c7081600cc43c91670e5a23ac3ef42c780aa06441d585b10332046e47b90190556046a15bc37d01b506460198055058e0bb4428805500660b1c1768191056e16c401680330d8e1dbc3bc8725059621e20c8c03303220ade0398cd8832300b436387790f1600cc07282b706660644262856d1b7d0bb601683ab2232178484a883f08fe31c407683f5068e0e4c30886eb0c160f1c153884d0ca212a445483591f3a3e9436382dc858f0154019801501ca0b1c2d8803305960b8e43c845519b10b2e03b810112bd0b1e01983ab2232178484a883f08fe31c447383f5068e0e4c1fd84030c16184437583c705f6213432884a911523e745af41c78c9a3d3202acd0d038e340c0a682c701e6071c1658add002e015469283ab20c60b7e22884ec859700b407983ab00662bfc00b806d00aa172c6dc90631b790b1e0e382cb058e340c01680f107562b7400b806d205e015478a876f05be37ec8318df885bf0eac2f0883f08fe11ec16f42c78596071c0198d8d00660eac57f806d005a36941638830859700cc06182ca85a300cc06142cb838e00cc6c683ab006616c441c8033009e00b40e382cb00da005c363876f05a10b763bc876f0756178424042d1875600cc6d285e108a610da165c03315fd08a603e8228838f071c45842c7a0c611fc0ef84ca84530b1c11441c7838e3432163c2091306064a087c02d021d08a603e85910452082c17941c7860a00b40e380f100da005c1d5902f00aa05342b68d2120c63472114c229032d071e0e380331159071e16582c70066071c00b802d006601b42b68da301e612542e5805522b10b2e0198afc858f00cc25e8ceb075620fc23f8393088a3c3c4548491076e446407684510066071c4a68fc4856f00cc677429b904a27fa144c3ef1e4e10ba0c2c03b0b2624a420d8185061613da13cc07116bd077e01d8393072a13ec2228f0f07f2429488641d9889e05aa073c03b0ac6039a06ec0dd1cb1075e271898e81bb11d427983f311d23c0c77980dd1fc1064652581911b45068e539893f14e106462628db680c33874713802d073a018478f40a180ee02820a6c033075103a6078896880ff1cec6754075802a005c4de4065829a2f8a019c0750bda00cc2c780650636020472d81a31202096c0748515032201fc4698c9881d325644398ea70a5101fe2f6858f0346396c18d80e90a2a06443628ebf0a1a3cc2032c0750066019403f82a30b1e17b41f28197032a1c5483a8623102d01fe03a803300ca06642c78f35054617b41f28197032a19740ec827880cb42d403f81df006601d437a85b103322d7472d81d700ca15fa0ebc03300ea2d740ef85b103ae0614395914b110a03cc14d83db0511075e03f81df0b621cac0eb889b0b6200cc03a8b5d11021df416385b116fe210c4bd888b14b5075e019877d0e5601d45ae81df09a6075a144c9311129075e07990c10512406c2b8806b15b901fe85a85b1229600cc03a807f03be16c437a8b5d00ca1cac07981d721822324545806b005a406a0ebc03303ae01d203fc5b1229600cc03a8f110efa077c21e807f006601d45ae8f1109b90a6e00a85f28513406c0358ae081bf005400b89c880ff00cc37a807516ba1c742d880871e2215d403f80df01da0f6c80d8ba280ff1bd42d8807516ba021c788857515b21c7472d807f1e86037c076800d20360f2c6f88dcd14da0fec46a40df80ea) (ReplayFast.packedGroup 6 0x16c461e8e0d01e205ea02fc0c500aa024401985b1154e0f7c5c9906b1751015602a801f001224b402a801f001202441d585b101850156004801f16ba017c0278091018a03a408d8054806f00dc71d40e98012108c00f40c5805a002400f83ab00660f94211890d018a36d46d18db71b621a2464540c5803e00242b183ab0b62024406280c78c8e030a062c09100120eac00f8ee7076e2434019842301d223c2048c009003e0fcc04883a51da1024600f800907563fac2d8890d0b5e3b9c1f2807b0b3d00b604884ad0012007c8df85b1005a24242d8802d17ca013c0168091018e01562d88009003e0eac1f285af0ada16c46178c47076a2ce2016c009003e46fc062802d1ace013c004801f237e35c4004801f237e00cc6af810f18f100b6004801f16ba031402a80f100120eac832801f012216c477385af076e04340168dd702f62e4a016c033005a41ac553806f03ad0436704817b175101560198d8b00120eac83280331b62087c00f8daf237e02442d8819907e639647738055091216bc7fc83b706f209145c383770d26168c2cc8976818b013c062810d0012007c8df87fd0ada21540878c7a818b002400f8b5d018a043400483ab20ca046e0788009003e46fc019856d04c244ac521410d818e002400f91bf00660e3a063c0c5009e00240638033003e3b9c1db80e9917216c40198837005a03a40b6896b0b7103a63b7839d0ada10245c440c78066137c00440c580120eac00f80910b6216ba048c0090756007c2d88091018e030e03d83f31cb2445c24489368123002400f8b5d00bf007c004804f075601ec7738feb0b3d013e1d5801f121a0022014c29b156d007e00f85b117ce16c45d3801f87560024014814d0186002401483ab00be00a4027801f004a00240a6865913be15b45ba404f860e005c004814d0b2602040278029021a03c41d5805f1d2e0cb448283e90402061404880c501d20afc2fd8b6881d329ec3a98bb4818b00240278029027604340788e1120fe40ba048c10d01e2053400489050402164c0408e9707d200a41d5832d00be061404840c39d0a445c08d404f801200a408683ab006617742bc8ea9018500a608680090756013c0a685930052210400484ed0ada348435a8d10812315b4511875316cd013e1838017001205340cc83ab009e177475485930052185408680f1103203142b68d0301222da403484a1081208943d585f90b4d03168a683a118bd013e482820b041217141f883ef01d2013c1a3892f0dce0c94062891e8237103478d88b680bf0e8c33d840700bd041e2ee864b08ee182a074c5dd0b8a0fbc22f8229054e405a062c081005e23a40b98f070199013e2e283ef068e1b9c482820b04120cb42c98081018a0f1c15383930a1e0c943038ea70c6d00a602283e6801300242d88be70b622e9c004c04f0b6200cc00480b90756066408d81370066002402785b101d200cc014800901721a5c3bb85330ffd03a601d810102c9013e01482db026e013c2d88033001200ec01480e90172041c8d1801f0a2240ba09bc03300523e8a027c3ab001200a40278541026e13940cd413780520b6c0198029001216c401d80e9020e0f6c12e4107805200cc00480b9002a468a027c009006602e4027406d996e0c2463c4029805200cc00480b9075616c40cc806d00e6041c08d8cde820f01b40148033001202e41d585b10332046c2b68fe880db00a40868033001202e40368a23003e03c400a8e750e9206640838079203223dc146887b0316096a083c0f11cea0eac01d87ff0bee329c4cf8caf0436263c65b874b196101b6014810d01e200cc00480b905ea00540e58955003e39d41d5856d03223dc43a585f7131e32e2014c009006602e401d8029020e01b409b8adb03960d442b68ac71cfa2c72083c029001200cc05c810d0076041c0b48015003e03c481787ff196905a60788a731386283c1d68a68820f00a408680f1020e007c00a81cb0ada254c4aa82bf1975041e0148009006602e408680f10076290408380170ada28448f58a7a820f03c44e58107136900a6004803b006602e408683ab0bba0b4487f816900da00a4038857915b6072c2b68ac7152a0af401b841e805303c41b9802882d30eac2ee82d121fe00ec0b480150756177487f80f1007606440d081c70ffe32ba0e3c015003e03c43ff8ac50aaa32da0d0c7ff194d064600f803b039615b44aa8ca909aa32f20b4c0f102d200a64e18a0f14de29a453a8017005239020b4c1690ffe07820b4c01706e504360198cf101c300cc1ab40d98ada37aa062c5dd032e071c5e74055925e3b84801854c801334344208055001203847b8887e80c335ec1378d7080130024086805501c23dc40d0816900c2115448d8b6a80c30eac497819900ee03640178191042e01841fd80c506de3b84867824282d316c41d580330b1205a479a82070ada11545d6826f173d081e22a8ad6834306642d883ab125e01cc2ef8f71223220fc23f8c71234e0b7413583f5072639cc1e289611e2e14fc29d853d09520a0481f868b0a9a081c2bf856b0cd606841ba81c50e120912103c589040d002602a80e1021a093c03980f1001224fc15b801507650ade48d9170801316c402a80e1021a093c039802d01e20adc00a902f001234842b682de856f246c15b856d14d609bc53d42b78346)) (q (ReplayFast.packedGroup 6 0x42542ce80cf0012022c03f824e82d320fc083c51f12690366012865505d2128c424847f20b2178484a859d00764224454839507aa0a3c0a4850905e23e7429b80cf01b21a4c0b8820e81b33c1430885b70aca18f427c82d706d22d8c8694057993a0eec505402580ae00942f0847f00760e4c41f80d901b711143cc83c7202623bc2bd894321ca182a06cc47f0726016401285570dd5016601285e108fe13cc1f38393107e11141eb846309920e2c2548ea280af002466b8025801242542ce8897004a20fc02b80cf00b2022a067c8ef03a21e640b440598012009402b805500762624664405788fe0e4c1e183c51e2e469c84a803b00ae12dc02c853f0a761b82012cdd3112e343441f83e9004a071406780550076036c06c81930432080410688fd0cfa215206dc0cf00aa20fc1f4803b00ff23f40864025819e0154012807f11fa00ec067802500fe043406cc055212a00ec3cf80db043223f47b88dd91bb6044c6b5407f912e022c3cf80d91bc5009644b8d0d020e0094136803b019e225c2d5824b00aa11fc8d385e10b3a2e3420287790dba01fc1c9908d0baa08643cc852311fa06847b890e506fa183c3c98201031a09442e8895680ff01c42ce803b13023d1403f8bf50f4e28c2083c0cf00aa225c2ce803b01b6022c3e18331171a3d143b88c6b17ea215c51840db88fe00ec0834025912e009406d41079dae0e541c9909f0a410096067805500e22e3472f91190b3a00ec07680ff05863d1431d80251819036e82c8fa2819f11fc8d385e1212a167401d86df03be446482c883f072603b422283b71ee2041c06d823f0f3e08e41e3854f085603347c78947019e06ec0e282a705c63ea4678856d149a30547f8801521e90b8e0ef883f08fe0e4c1db8107007616742f0844501b60dec87282a70c1e0a3416fc3c90c3e1a62153c03b108108fe36f808b08fe077c1c9883f088a00ec2ce85e1020e036c1be85db076e0fa48d39095078e0b7c264823f0d5244340b584db07f60f343b88e27021a447c1ce40db87260f1c06d908c820f11fc1c9883f088a1b7c8d385e1212a167401d893f05ba0f1c16f810701b73ad4345860f054e036a16fc37d06f611141e381db0a9e064c2158f3e85bb419c0d041df807608620a4c685124502461eb83e680b3446423f84c103bd015e88c8393078a0f0c0a491a7005e00ec49f8f17012212a42c8842b1f223e3c02b805909050b6e36682ea85a3155c28c885c8597088c2e642c789c23ac215fc2a12031042e08482c1093200ac07b8f8d1df2042c3d742b9863a0744018829511de404c1709153068615ec3ed81ba856f0adc15c82bda1ce15ec2f482d321e20654142800d121e065a15cc2b70e4e03a62f190e721ca03a43068ef51339089e14e82a30bd20ffc113828a856f0a8c39341e9854615ec1ff81e903850a6e87382cf1da60c92144c94b0a4e23ea137cbaf173e2e6408d8b7884d7375425c832482af00ec0ab8b9e84c315c42cb825d8bc2015401d83fd049f44640048b73001a1e6402a834d11de07447d08867107d091624f82c10ea9090e1608718847b439c0e88031052a23bc1508118845301ac009801d08e1089e0f4836717c21a3a102c3bb0de1052641f8289029212a4454405580aa0814015898c8357064c75581ab03f1089641e89271695015602a820580762d8202ac04504ba089411e857b2026249420c8f7f044e100411e8f450f1e279400a869b00aa0812113c22715a6089c112823d008a2e742bd900d045108f61138045047a090c5dd824f1772425423f8bb103be044c122424f844e090c56842459ee22df2121c045047a2da42b68571048a090c41f8baa84870edc1f4838d123a090c0ef4245872611fc5d542439ee23e9211ec04504b908a67d282271e8a2daa113c6d5044b00245b9421f802a26a210ec1e100d608f456f421b84622442103c0210b950786318892083af0be417e8194839700f400a8326838f020411991031332066c4808ebf0a1e439c18f404596ba01120d0c79917061a020cdc2330aee11044c9419183a206240ca831d05de08c4850418ba13605cc85b4185a13624140c28859216d0616040801121721194765810082f73b0c0b9c313237905b60b68079063a07440189179213623bc71081eb03de0c940dd836d0a2a420c08c416d83123dc418e416990ce3e8208ccfa11dde0464283414d8f320a8c439814d1dea2f847b98b2d12b20b4c872414d8546065c2f18799029a4394074414da1320b4c2bd895903860cf411341379056043e004810e823701cc07c835e821f15dc3a0410d9a7e15b46a040e99e9a065a070c66f0b35035e00480ba818f331c07c8ccc818b01bc7f140c38af20e6a048c62d07010196015907c80c301c40118e3f1719017e039806f172d015659e8b42809f0e1452440378fb2172c633403389c23432016c39900c9009600a8a44803f01ec1f98ee700960292004c3ab0012007c8df8033004a00dc6af802d0b62158c48680611ace01541d286e4806f00241d5801f0b62013c02a8009003e00dc027c0e1009e017c0128009003e46fc72c846d0ffa035c42a405f8012007c8df8025005a1d6a012c091003e00241d585b1004a01562b180c6804b002400f8b5d009e015406280e900be1ecc10e828d018626546fb80250571030e02a80c5005a) (q (ReplayFast.packedGroup 6 0x8a4444804115b60a4c5b382dd1a3d09ee18481c50d320a340c68f630e861d2436486f304f61a1c511427ba2ae098601285f2843b00348bb417d82fe0a9c06e8257009a099c43f82190af6404c34c802b01da3ff46868511080205f451180150b8d05f634c91ab05e903760bf82a704ae099c06e821d0daa05f210ec615009a08742bd90130bce1a640768a2d1a4634c400a83bb128234342888d2b2222035c7ca8260843b0cd467440dd82fe0a9c12b804d04ce07f443f857b2026179c34c802b01da03745118d1d002a2504288847081bb15ec80982f50612013434c80fd005603b400a83550a220874037842301ba2daa133c17f01fa097e012914a84af033c0bf41fd82fe019403f41c1804a2a2a0bfc0ff0b6202ec07f8ecb10fa053e02d814e809b15ec006800f02fe426c49280e70326065c73781bf06f20aac19d81f703fa069c2b489af09ce013488e41bfa13615ec3af40e78af6039a0d9c18d038206cc0df4253878e2caa057c00f161202ba127cb9f161a0344534423f963e2edc0688a7c844b2c6c53b80d11761087e1c38383042a39ba10ccd230ada34aa0bdd09b0b2205ea044c00f011206420f4c15b08c106d62448728830b157475a84c90cc50536809812f1e9e135c1884107804a3bda07fc065020103ee2c58e971e8215dc3cf82ab068e097c309841d1e3502be2b180ae81d316c408040e784161d7a057c00f07e63b9c8148fbc811f08fc112408983a223da032c08f00ca01d6004859a80cb0194006800f2136439c13f90a3064a0c54167822f12de0a14034c18d03ed019607d80ed00d201d405780e9052a019424d808919be2f94511808f003a347c10f88290a2201ac0248adb01ce3402044c08f1629019603a800d00ca317c2b7808918c903a61518ef700ea0a8c14680af21ce003403480fb093603a468f8be508de20a43c187811c4e1c0c0888a23219207440da8ae91a0103a615190b100ea439c13d829d01d20a8c034800d01fe064c8a081bb0402085c11c82b700de078c7128785165103fe03a90e704f60a7407482a300d203ec076800f038a07440c6856f14522fac1028d0712ce22f41db82390c32035c7c1863081d300345f08325032609640dd40d7803a43dc4d140af80ea023c006806509d502461f9824c811f003403a806501130a8c074407580121d02034c06901fe035a034c14d01fe21f2032c2bd05a607a2029c799031500fe7d68cf0805300a40c590b90122164c76b87991d9620dc04085b7030a00642e2890504020fa40c88219011e2dfc04387dd022e04248a54029815602042c98f410b8a0cb40298091038e02b42a785b7032242e41e3839308da00fc3cc8f3b1d860c0c014889300d22514830834915c500a62c985b7217202040c885c507d224141008091038e3d041968053015602b42a783c7072611b401f8f3b1e9e1e6476183030202004400c8029106e02240328b7f010e1f74085807480cb20dc36388191036019424d8d088113164c2db811718ba3d4c26d86ff07f6280c62d8c5f11aa2aea014c83701561f3c0148c1306922f0a01fc0810b263d042e2832d00a616dc0c880ab0122071c056854f078e0e4c84d8679120a1c0485c8b2b02063b2c05b86531d86143c1a78ea7045e0d940838219008600fc41e801b052100fe48282010b8a0fa404085930b6e064401f808e8087059c82d8cee807f0cb431b85c5120a250c04085930b6e064484d80ab01c6093c1ee803f0112010c417886f0fc9010e02187ed0fd61fbc3f887f50fe612fc2c3865706b5010e02185f2811302bc41088c30fce231c44c82e50112095a01fc5f30026011c01f80af122a203c402861b1595093e127819d008e17ca127c6910ff22032056d0ab08661bfa048c5c5065a014c0408593015616dc0c890b9015a024411f845d0b2616dc10c8905040217141f4808f049317cc00a914a847f02ac013883d0036282210cc0691191023e31d86cb1192023c2f9420f804e03120efc0f521ba127c37c41cb8bca15ec16a826681430c9c0e580a0833f01d444641718442045a0b4c97b16fd05266ca89690fba094a083c1d71d75036e00d80131c5d036607a8420819f00942cd40a1802e26e203fc0251ae901662b2819f006a03fc77891970f4a14bc1354025807611fc2f080250caa4164048883f00b200241c984c9019d016641f80590122124403f80250bc211fc01d9119072603b42648393076e195400480db198a3154664851100560e7c3b6873c8123009432a847f11520e5404880a0819f036c66340a1801200ec84a847f0bc2469c0128655072a212445485130dd6036c04584f50a720fa41ea8445076e1a141e38cc90dc223f45b9407f804a19542f0847f0076033c06c807f109222a41ca85130dd6036c05040d9804a19542c983e680ff20fc03f80250caa178423f8ea2819f009432a858d07ce132a050c07f004a19548d385e108fe425401d857f1d524114424883f014222a41ea814905e23e7484589431d9205c412440a1804a1954424807f107e11148d385e108fe167401d82811a1613242918693020e250c1e383410142092203fc47f004a195417484a320c6178406c8491095221340b4860b0c5218ac03f86d108fe00ec004808b204e332431982e71a9901fe01d80250caa0ba442484a3107e11141e383e9076e) (ReplayFast.packedGroup 6 0x399c62a40b98142025406780c70052135404540958286166a040c3bb015d01c603080290116039c62a4061821a00a40b28389019e02ec086806117b2020403882db188902060868071188a0204366859a810301845fd407180e2043403080e117f501c6014808b021a01840b28b7300e20bac32a885b0cde21944f78aa300361552038c029011605945b9807100c2033c03c820d11ee15047b88e372032415c622828d122e0fa405d910b0eea076c721825b060644b40408d3d057e2fea040c56d01c22fe2030c02901160284079816516e601c40308079023e066c7b88019188a28cc26a4061814205945b98081030e00a408180a102ca02545b980f30102022c0ef8155002e28dc0308a04812b02e433d8095086222820aac9b90172050c0aa41df8052022c1f483a3146a0fac4dc41878052022c03880f3002a006c363877923ea33441f58ace81030204050c0cf199902066688103030e043c32380a101e600a404583b916e601c43ea84d5188a04dc1754053880217d42d6849109b603b2014c0530052033c040400d801a0b420eec00d07a107560068226824f003409341cb801a0bda0e3c00d0a09059600681648347003442e419b801a0fb20c5c00d20f5061600690fa812b003404a4183801a07520bfc00d050d05f600690d882c700340b14099801a02620bbc00d1d9905d600690e2829f00340ba4143801a1a7209fc00d210904f600684cc8267003430b412d801a3b1a08fc00d0c8504560068176820300343d240ff801a0cda07ec00d1de103d6006846681df003423440ed801a11aa075c00d025900460068010815b0034145408180a602ec014c081005203bc048c25d0e4d02060068593010216dc0c890b9012229a45868da31d2e24141f4820102ee2e7c0b38752812300a4077813280a71d04014800d02ee164c0298f3b0e4d014e006845100a602440bb80ed0b26020485c88791e8216dc0c8886d0b2e1e6476180ad0606153c1e3839308da02c41a48b4280a7062c2c980810b6e064484d802900a61c9c1bd8081006a08c407540ef801a0cba075c42d1f96103c07540ed801a4412074c0f50485039e07b880881bb03dc21c40d78412039a057c0ef01ad02761bd81ca8123162c0e3408984da0aea032c58d033501462ae86e68093009428d404180421d52006c0ff00920034070400f81a22322006c0410ade0034007857d01fe053435e404da31a184c1c086928083003c020804d0afa1144032800d0202346c0a68794809b0124667400f801e34042b6804108a201940808049001e35045458ecb029d003e007817f00930104228806501d1003e34c8041093200ac06e800d001e0a540e888ef1c4202243da804900ba075c08a8f8680930274281400f8d3201042288065001e0e4c2368ed5009224f42f9400f8d3200ac06e804109321ed40268397076e11141c683c7120e3f041d387630aae12ec27e876b0c06014400783f901220b040be855b03be187c310813f08e60d4c194865b061a1e32048c445078e3ad4275877f1ee22d6c1bf400f8d3200ac06e804109321ed4228806520760104228806501fa003400790b5229602dc48283b1031a25ba028c0410d320edc3b180dd074e3f0427e8451072e00ac24c87b5088a0f1c75a84bb10d6241c02681dd012202bc10f805101da053c2f987fb119103b634c804106721fec38840518ed61c343b2811f1c4e1dbc34c83970082114425a84990056037407690c5027e014416089ca8123010406e8699072e00ac24c87b5088a0f1c2ab804d07f2050c04840518d32010424c802b01da051400a89a311c2237c09e8fdf00a2095435f843b0a56060a048c699008203741db8fc1005612643da83e9001a024427587f700e624740be847d0226349a026c04108a21a6424c802b072e03742bd821d038a07343da81a300923b54863846d0eca0e4c08f83b7088a0f1c4d1804d0ff622ac0c288c9015e07f20c2ceb5030907f634c802b01ba010424c87b507d209348a587f700e624748b6847d095e4302026c04d0af611141e38eb5216a06162ee818506fd068e02681a30ada28f434c8041034615b42bd8451093200ac1cb800d03fa02bc4e2883500d6129c0a689f883fb1a6402081a30ada07f48d187f714f907f634c8041034615b401580ed127e298c3cb8a7683471a6402087851c4a013430a802b072e03b451d81fd14c21fdc0398a750cc2068a0fec04108a2013451d857b01ba02bc77689c314de173c53a417f80821144032859b0cde04020bec46d07260edc06e86990bfa187a06ec17d01ba0104228806501d234ea06ec0dd02fb01946ba814380ca010422880fd8f3203f207fc04108a203fa07ec14f02010376004806502bd0106004826702fe0a9c12b81fd0d3200ac020817d032a0a340a180dd02fa06541468143032a0a3407e869900560034076849f0c3e3f2412141438d3200ac0768d21093e187c12183b7028605142a58a2282fb1a6401580ed03a205f45118d21028a127c1218293004a347a0bec1d10d3200ac06ec0dd0776091407ec56f004a34ca06ec56f004a28a2020c26704ae0034032817f054e07f407e857b009a404c45180dd02fa1954191821d10fe0c2413d804104c21a640a288890ada0a4c0128d2680830c2402680650caa0c8c2bd90130d3203b45118145002a))))) (q (q (q (ReplayFast.packedGroup 6 0x834050814300e2001c014802301b3022c047807900c201f43cc909b04160c94034822f041a050c0508071000e00a401290e51c46037c23680d91e9a159c73d82b101a604c40cf808716fe1f7408b91990d3e042459940d3811e1b4c3638e571a1a03d4069881881eb03d467e84591ba103d635989e9175e2d645a0854917810366047828d031a040c0dd863b0562397c3d4893b029203641e940df8c16184c2b381b280672d2c5a787d116ad008e01d857d051206cc4b383b71c46184c2368023022e09a40198e57021900ce369801b1046055a011c967076e037c07a80330f06395c14b8023003a1b4c0988b7f0fba22ec0464023a38a0ce424d8023103604243ee40238586008c20989ab13d103d64b383b70076021c3e786c7015e401a06fc967076e00ec3c580330f9e093c0578a4080671164827803317da02bc542407980c201f43cc8143011601c4034909b000e00a40c98197038a0a341558011064a01e411780f501be00ec14488bd0562259c07780ff076e11b416182730e921e24086801d0046277482789e6821b1d6422c803307ee08fa07fc03b12ce03bc1db846d02061b1c3d4878b01fe456c01d904f103103fe8e28c93015e306207ac061213601f43cc819705560c9411785670ad203d473d40df80fa0094045808f00c2004403c8197051a01f43cc814300e201a4003802921ca03bc236810301be20647a9881b0066342424c8cc281bf01f40a180a100c2426c3cc819705560c94117801100f20a340388069000e00a408680b90606037c15887a901fe3622086cf530b9633f2081c08716fe05c43ee40ff80e2001c363878b0ede1f4440c40ef8c160d1c1ca40ed8262067c5bf87dd022e102415a40d78d8e217c3b78dc51b8e1f146d040b9810e39d442f87cb1b5a36ac6d38d951ece176203ec07d0117062c030407d80fa21f4045847d0052035c12080b900c23884014803301ae1c9c050807101da34b438b85f281bf25fc0fc40b980c2037c14a90190171037e030909b0022037c1928be101dd037e034806106f60abc16783151cf6159c05640b980c2035c393807100d2001c014824d01da037c4a780b881af1c9c06b80290066028400380ed0f3a15c42028d2481db01a48a540d780520932045c06100e201a400385911ee205b40458727017317cc00d914b002a1b0c36488c918de2a2a045c061124a16440b6808b00fa01c400384eb0be6081c43e408b9ee201f4050806100e201a40038029000204c4043892516fe1a7c126407d80d2031c12480c700c2004403e81eb0316082c06b803b017206ec73d8567027e11d45f081ef00e2001c014808f01161b1c1ba8bd501da14dc4cb8055019709343598a8a817301840c5803b00e201a400382b1011e1b4c38685f3151613ac8a58ef7093e410a03ec06100fa0044063803b00e2001c0cb828d019615940fa81c3056202e42f980211515032e0348197051a018403e803b000e06ac2b585e7019635d2050c061213616341198f8b0142065c07acb6303f10286030857704663ec484d820b01420c92063c01100f201840c5806903a2031c0c940ef9cde0bbc0f581ba81c306fc06b9002818f0c7408c407180e201a4030802d00fb0c3c1678315102101c622e806980c23b2c038807d00d200a4156824c80e301a40149021049901a6030909b005201c403c8133041a2d6c81082bf02ee062c3c9815d20320a34152812502f60c9438f822f0aca07dc0348303011e031c07791c901e9031e0218d7504ea1c14275887d12f62a2a05bc4031dee3e4c43e407180c23b2c038807d80c21e4414a812680e301840c580b7001601c403e40b785420ab405b8d7502ce01840c8817721360a941548325045e0a84156828d000e031c76181f70aca06340de808f0562033e05d80b8818f0c0c13a80110e92006405d8e7480fb02dc030909b054a0aa419282a1055a002c03e80c70aca15f40678007029503667b38cfa819f0184117909b02e61e840fc836d031a06ea065cef709d6036454540c780c208bc146800711b639ec02182b11dd602ec05c808f058609cc23e887d108a1d2205dc8c9002617ca05cc7a91ae901a6030909b064a08bc0df82d5135e002c0de836700d102de03080b701720184018837906f6049c05c800b00c208bc05d893903f502ee0c689390172002c030822f03fe0d8436c81bc817324e405c891900c206348bc91208173018405b822f032e07e41b086d901950286030858d0a89022e4b2891301d901c603085670ad245e40e58791016e404c73d8127045e0d840d2400780c2426c0388067005202840c480b9041a2d6c47b85b720321594146818b00221e4c7b68039035a06a419290d306ce0c0c18a80071cfe022a003c0bb000e26bc13a87431c4e09345458ef709d621842d040bb84f2343205cc0610052062c29940a181420184014837b0706073c8738e37063e14cc8398f248143019c03080290b2205ec1bd81cf11ee06442998035043608c47e58f1d0aa2110c36b408b99c23e0a038c061005223644b6853280c30284014808b00c231147b89027017201c466940b98b36018409b8c4480c3025406780c700c202e450d406181420184014808b01fe116c5b940b980c2008405c801501c22f6205cc095019e031c05080610052022c4a78b730172409c106823719a6) (ReplayFast.packedGroup 6 0x288c06b802f19e1035e00480951a7500be218802f03a202747108fa100ea0a6c0dd40cd804a21f2065d14112ce07141db80ae818f064c0ca84230685011611d8044813b0a8414a40978826006c00e8b5480ff242c0e288bd042e13a47bd80d080ef19240f3407181ee03e464740658aa213ec7de40078b62001c24681dc80bb0aa402a4059804a09bc5c34055918a04b2024c1852282259c025848702ee00e47659013008e06cc0248ee903450126092874e808f065c04b812c804b01c402c8025008e0b3c1648f73109d009601285ef128200942bb8047059e0b2414e80650a5e08b474885ef027e1a040654047804a15dc03285ef1be63d740bf9197001600c414c82a1008a0df407e823b0a2e06f40c689410f2601742ac855109ea1402022c57717c23dd4192403b8192033403b90bc804b00ec0e0807100920274063803b004a01541118409008a092c023807f01fa439c1ae810117c20c94340819304c6096411e820104ca20044ba892b12e60ddc2c388c0814b207c7da8376804b01c4012806500b100960128049013a031c275847d0e4e088c20485bd1ded0126038804900b201942f78185006a029408a813f019701742a888cd0a0101762f7813f08f201742a940a986120acc894404980920166023807e809301c407e804900ca439c08080591fb60c945f0827d04ed029687385ef0046074414a8483054204f204ec0252181019616981d51ebd017601d8c3880a701bc7fb404780ba011c2f3807100a60094771806501231d5c765807997c21a02032c05d008e179c0388053004a3b8c2bd81c704da15ac8349125027e1e1c23a8cdb07ea0e44226806520f202a48e340658af6385c2dd909d03863b8400580a480bb0094023807104da014c02e85e70af615ac0e381850046106409f807908ea165466d809d07ea41a41c89125089a091c84e8ee10689011e0388053030a0244038805300ba061403c8071054e014c02e80470196041c24f80651d6e009412640478196011c1468261002a009448c914a808f041c15380690c3e011c13040cb804a13aa029c26d00e2008c0298025016a02ea05cc21f032606546ea834309260df441940b583a200c410f829511de388415c834309260df486a81d280c7018c3588aae80c7005c00989f680a7014c0328107054e02d44d38023004a031c03180b9008a0932031c05300c601146864063854e041c05a89a70e6e018c2e7802508f9031e01180252169014e08382a700ca02d44d3806300e2008c01280530daa02e485a89a70e6e173c23e40b99afe1cf44f14053854e0094032810700561b0c71380230172136402988610802179c3208d808173041c153802b00ca18ec72f880b13b1018e0318023004a30fa031c26d00e20a9c083802b00ca02d405c85eb004a01140319183027e1b5423680c70196014c8c340cb938e19c455940c79616014c59040b9854e041c05a89a700ca009439e865f164902d6038808b804601f60338011006a078203cc07b07e611242798391126e113421f8f2b1e05018e01281d10062404c8bc857b2242018c09f405d83a200c48bc813311de024c02e81d7224204f203ac22b04720c92031c1d1006204cc14a91250506048c7df8063214101c6012807480d300ac24f80e880cb03c412f9183069a04a41a68b1480c3321c5448bcb0cfe3292014ca47181e1efc05740238012001e0148061000e01a4038808b0046006401c803100ca092436380cb0e4d019603080230062002c045806921364014032820d0b510196030909b0f32019403c80b5004a01f2032c023001601842c691030a1e019205acb63130d01f603c83030046002c030879902f6426401880390032022c03880692136001c014807d051a0aac1928367016a1c4c05c801700260ce205cc85f170a2d248f28b80816b0a3418180b50af617747ff863d1b9645bc25840b5817203b442f80d71276343c0a4407d80c2008c018808b2136038c03c80690f323b7c005817b0be200e400c8071000e00a40cb81950402082c32281f112f2071479d8365096a0cfc8728e2300fa184c23680f480fb1c4c8728e23018e184c06c846d171e03845cb407980c2008c01880690f323b7c005817b0be200e400c808b00e2426c00380291d8615942b4858d00f20804105820d03da0c94071807d05aa1d9c0e2818d1e9a009405a837502c21894711851d08da03d438980c71a1a036631d8e5f01b22e445d1880b1741031e0638a2e81eb092c0ce80f501fe045c5618951158103fe4168105027103d605088b501a6037e6e48fdc81a7468c4a880c78ada1dca050c7530e46034203ec0610f3201e4105802300163b0c0f6820d0b1a15a40bd9099006200e400c808b00e201a4003802900fa1d9c1588025032a0a342b480a11c4612241ca83e9018e18ec3d48e5f12760f3c0a440c7833e021c5bf87dd022e126416240a1832a0a343cc869321ca07cc236810301a501f60c690e51e9901e6011800b00c2064c0d481f6804700a404580a100c201f403c80c7004640342be8f7100e201a4003802501be3432070c7d31035037e04780df0262067c043869f16fd037e40c80d98d86389c3698e57108225448638b4280f301f407080608047018403e8799213601e41058325045e008c0e291b501b1008e030807d0f3201a403c820b0116)) (q (ReplayFast.packedGroup 6 0xb3c15b814300f20154016800e810738941288130807f000404880d5007e02a40418ef68153068416a80ed004a00e42be80491c76059c0bb80672192020c134801b17a200541aa8f891a1a07a463040838afa01240bb80672192305c0658bbe807f009401180ed0122000401c816701aa05dc0339141039a07144b383b7219215f415880c306f202a40078215029a065c146808304e61d1471280d106121bf4807803f0ada0892068d141038a259c1db90c9056608fa061c025012200040b380d52282073c16c80232282073c0e681c512ce0ef41db8039219202a400780f3018617744ce861101063c6c2ca84170e0d003e00785f2807f03b4031803f0f52034400d82031385034658980d114dd0356000817700ce432401c857d0e4e053405e856d16a627840658b38817b05dc03390c914462cdc0658b508107008c0bb9155010502a60118177013b04ec0414091800202445c38b6d2192275c0bb8067007215f40a68b4901962cba048c023000200cc0bb8091010643242be8049005a287c7d18bdd01da101400d822302ee019c8a081c512ce0edc06580150e2e1b0c09090f511f219dc7248181028e035427f80bd13420d4c295816e8123024467a800112ce450401c857d039a1b3c0d383bf2192220c208877b091212942be804902ee019c5ee80cb18b1024601180010066020c0bb4033a28207144b383b702ee43241cb807b10f200cc0488025149a369457f8a4f01a10246076820315f900ce076915d04a21cc436480e501b646a2000c03300820a5417780010d4623bc0e8803101260462020c09d01f900ce07688410066010415b814300de009c02dc0251dee479443e4041806600041588041108e03b401288411f5201bc3f091e513d50106076802510823ea402d845d008201bc08689510da61b0c39b86db0e1a1b240548a49182232246ca86872002080424f8ae704a20242054c0ed00de47948ad4041804a03b47d48b8513ae2d2459791e509321fec41d804122362a32048d0651b4d022601280ed170a275c5c38b49151a01ac06e4047804a13bc023856d170e368c4be8db4808f00945c48da512fa36f2019c0330002011c02a808905aa0244054405580463b2c15082cf00f20152044c0470066000404482cf1ae902a625280131601022676582d900f202ea023c033000217cc009801518260b3c03c82cc806700040a1805b0df50006012884105620224023879900b600040d082d50126023c05480330246005409391670e9209cc1468195032e06b40a78bed1e7a2f8a093c7990342024c16a8123002a0df4093817d1849049e076802300060ac40d681b9032a1ba44d6828d044609cc38281252092031c6264125804a30a44bd8c20824703b4012800303420df41588123024e065437489ad051a088c13987430e92389c3c48125037204a452f90c7141504a60119049018e2a0a093c1ad024b05f48d14123804a068416a82b122ce1d24139828d032a065c0d6814f238a3cf451040a9808e00043cc805b0152024e099803103a2024a054c0ed0002022442082b1011e00cc03789510f520a340ca81ad02fa3432019c025008e00040d0808f05aa016c0448841056200cc3a48273051a06540cb81ad029e02c479e8b648067009404788410eda1bdc3c48033218e2e944ee874716690006011804700b6022442082b10152064c0ca8201051a09cc3a187490e8a389c14b87891c4a048c8638001021a04940d9801914ae1ea2092c0ed0aca159c2bd871301c2237418180b122fe125c236870f01dd00060ca828d056209cc3a487890e86389c863870503260804000800312f6049c2bd81b9013604940528713002e2cfa093d013022d04960cc8cd4824703b401281930402047c128810d010e0b8468a411f804a0502086c49d01d903c60128b9f004e00940768b9f018a37c2066c02501da27741078a6c815306bc0d682b10112011c00880cd032e08040548023035a020c008409b804a026a054c0ed00ce412405486fc819b00940d6801100ce07340e8804700b6022442082b1051a0aac8e3808f013709cc3d4870502d2021a023c08910820ac4023828d01e1011e0768047011209b41588195032e0a540d781ad0402004403386fd061203340868393088a0f1c2ab809a821b009424785190137008c0d680110136073c0e6821507f20de41ec82d91dae0862066c025072a123c7de404781122104765810d051a065414a81ad0022011c4208089021a0a340cb8195035a004403380cd023e0a5439380270176172c275411f80460a54765907900a9043615880f184e61d0c3a48e270f1203c207cc97b218e3302078c02510fa431c77b40898112009407c887c8113009407c80f100b62f8a027c0250112013a016c0250059042645f80ec820f03b403791010f790416076806b2261040607e8e21055e0a5207fc5571dca058a07ed0e70062074401780930265029605280ec81eb03b47e1858481e71e645a240ed804621fa074c0750375038e065884081c3439475a87990c9d016e02d800681af006c06b40d98cfa1c8c1bb402f805e08f2049cfa1012623ba03cd0e720d20a7403c405b825e063c7a7805b09ae0fd41e340d781e600544b54095853a05d2042c0d70012021404a815e810b021406b80d9028620d2042c0d7010a0366017835681af) (ReplayFast.packedGroup 6 0x343cc80070126023c420828d0402050c0008043037a085c02584990ec61d943b487031c4a078c02d83950f6a11b44eb8111165d016e07683f30a21012e0c28b42808700340a1857b016221e430f898c80770f8c7e08b56803b03b400d818d2282210400687991dc208440c28201000e050c0008093023e01bc1bb801d004a03b40119141011e001c006814308ba21045e68a0d19560054087882b018e4444030401d804a0a3400e810f0af6369c30f8dfe803b00940c681bd003a08ec39b8c310b4a29b200dc213001a06140038195003612240218391009600ec19580a28077009414a8001001a1e6477081850402001c0a1806700f620dc01d88bd042e08ec02d80970212001c11a8be880b700940768001117a085c0f18737001a050c0038837052a061402d856d144a2f9c065801516a602fc64f405b804a03b40068143000e20dc14a8185017a288c3a880c5002a2f92024c025000e30bc53580cb195100ee01280ed001a050c003883700f6019c005804307220edc00d848508da0a543cc80011dc206141008841078e016c1bb8027009200ec39b81e3042e070c2b3810f0af6149c7a68df91bbe044c6ff4049804a03b44208185052a06540e28007001a002c033807b00b6009c1bb8143106e00041f1806500e201e40e1821700921a340f14079821e15ec5404071804e005408385a7016643d2032c02500160034000919f00ca15ec2ee81c306e218f2032c00717d9016e08f8fc11685010e0768025003611b40ca81c5052a0614100800707d20e341f9814f12ce0064420804300b62e7c4ee805f00bb2cd40408b4e80b70614003804d11ca01460768073000e00340a1805107762e1c59b8b51002a111a028c0ed000e00340a1845d00e60b1c48e8fc116b21e7c5aa404d9666276c5cc82051699010e0768841052a0034003814300de010c0148049009a015c1dd8d97184600547c6404d81da008c22e83e306ee3f045e586ed002a0182024c295234500a6076806f000e00340a1845d0806261447e80d90f6e0b1c32084990e9a0eec014404381da00940378841000e00340a1845d032a071414a8041080623f432081c9004a00541dd8c2c808300946ee8c2114be020464d403b81da009403780071cea459c095401b852a00340ca8213072a0e4c3bd83f5029e00e40d883c71d6a0132003c00d031e123473f82ad000e027c075400d81da0094000800d0036432409990130062074447780411082019c087857b0e4e06ec1008027042e02940f18a9f00e21cc439b86dd1c4e1e2407c401b81da00ec00687270be6452c037801b002a010c02d8840808703b401d914b001a1c9c03785f301963bda01dc025001a1c9c2f9887d1dee03dc01d824d009221042be80428093009407685f31dee0124860801b00de21f402d91990b8602ea024c02501da21f4211813b10e900ee0128ef710fa03dc006872700764304087804310821ae405b4043801a1c9c000804900fe232201dc02501da21f407b800d0e4e01bc16580e7119221042be8048801b008c0008185001a2104864890b117a073c03a805d01da00344208967076e000448581c52192045428885f3229602bc77b402f81da0c247c480af17dd00360008051005e01441cb80011be604540c28035001a0a7c03c806521ce010c04a81cd00ea070c2b380ad1fb2032401d8e8d226901e608a824d004a059c07680011be606142f990c10042100405d864080a3061408a80011be600d4765805100f201942f980bb00420094076816721821a0c6864079854205d2032c0ed004a16cc5808d9d094a004c20080210c8233c42b78cf71b510156076839d076e0e441f488e31b2e0eec523405183a238840744043800205d48738193037645e44018363015900be710829502020dec0c14029942e286200ec0ed040206347b581e2801f00b403b400d804a15442a782528003003c77b80230002061425c800d1ede471c2bd901300520074007807d0be602ec02d80e3229500a6011805c803b003c006857b202600a400e85f280533bdc007c001001a419c0c28f6f04d6069c2bd9013097204542ee80f3032e26748db80510c22122408e806502f20e2c7a580c8801b008c012800f000206140068007106e01f425c811505621d8416c837906fa0dac1b68029108200bc021803f004208540cb828d0135010e0118001030a003c05a403f804a280c4f68a21021628aa016c02d01d900be01280ed108220dc042803d00421f740a4864107f6100406481d919e900a601280ed0002061425c800f05b20dac3b0800d000e20dc01a81150afa43244b3914108960edc0e2803b07f6109478d839507d200bc3ee802911f2456c00e80e4805303b40148c86805f008c01280ed001a000401a857d089643248a081850972003c16c836b0ec200ec2128f1b072a0de41be8215032e0a341f483fb000e20dc08a82b104e61d2471988e31a1900360068ef6805b0c24516400d804a008c00081850972003c16c836b06fa0de43b08035008601f415880b5042a065c0c9828d05061c840d7802d108212cc07f803b084a3fb42458099001900b601580ce801f008c000818500fa09b4017814300aa003c42080852296008400a805a801f050c77b8023000206140178055028601f42f980cb2295000600090c912ce45041db81c5007e))) (q (q (ReplayFast.packedGroup 6 0x47144c2802702b629aa013c0ed004a00340a18003032e0a34477801d000e0014420808f002e274c28888371a1a254447f846d02060aac0a9800b004e029c47e402781da00940068143000623bc00b89d3000a023c00388370a2200744208193039a065c155828d076e0e4c236815301be1e4c08180d312a226fa00cc03500ea070a00bc0ed004a00144208021001a050c00388370a22006400b83b707760e441c983e908da009c0148b9f00a22e62014c0ed1a1a1eb468d40279752012c6584019800a21046e48043000a224200bc021116600545df400f81da0094011800d0286001c41b8511003a00140018193032e0aac5f081c5051a000447783230b2a15ac300839507260fa41db8445078e155c2a783f90d5e06147968375042e003c00c893b19e215b400b4019803203b2007c02501da00340a18007106e144400288410006065c14688ef13a623fc0078a46803b008c006857b0bba0e6c2ca8025000a000c0c9800d032e0aac5f0800111de1a9431e8635233e3ad46e58738800b00140768177001a1e640008003032e0aac45e8075003a011400380671a1a2efc0658c6316861f04630401d81da001c00681430002000c22e817700ce259c1db819705561e6445e8075042e15f40c981c5051a23bc824803300ee00bc0164019805e01da00bc02301da44ac47980771b31001600188ef182d000e00687990002000c42088bd000a01d41a58017023a17740da401781da00940018841000222f40bb800501822524248800d0f3201d41a580670402085c0f187370f12001c0a1845d0afa00e40d990c90512184c236845700921d643e7856d0b4a29a2002c023000621040bb8019013a008c0008003108222f400c915280070094003800d028620dc01180190002007407680250052009c015806b0006005c08780190402001c002807914da04c42e540298006005c2bd8019000200a44728025039204548d180ed004a021401a811b145a28ac0ad8a248057000c00c8001136e00a6011801d806207447108493037500160768027018a09441bb87310abe160c2c0806300620744052400381da005c2bd810f0032001c0068143033200f40108003000a117400d806700d601bc3858010803700941cb8007001a050c31d86c71cbe1dbc009814900aa10046d385cb1b85004e003800d028604540234005804a001c0068143106e008c00282010042000c00b857b01c2159c00c800d0002041410b80132142063483a860c802703b4002806b0042000c10080170af6006c2e580b101da00840cc80c519a900160128019000e1cd456c80030042005c2bd8019004601f42e58ae280070094010803d002e15ec08780190402001c0018005010e004c00a813116fe03d434f8a87022a2aaa00bc019000e00a43d880ed005600a400e802700de005c00c8201000e00340a1800108ba041c0628471042e06f40e280a1159220ac566402b8052007400b901300320804003800d028600043ee845d157e041c4ad80a08053005c809800d0286281c8098007003a005c00c811701da00340a19013000e013c013806f12d611c43b787790e4a282c8248a18803b008c0128017202600641008007001a050c0008837003a00d40e1807d042e045c0848021140500765a18017a0260064000801d1be6005c02b871301da1264015800700d6129c3fd89ce802f03b4006801d1056001c0a190130032080403780290f0a1f6471287dd03ca0c2404689cd002e2802014c02501da008c037801d000e00340a187bb0056404c00c82010002021c083896b042e1dbc3bc81c3037a1c9400581c50082419413880e101f500760768025000e00340a187bb0056404c00c8201003a02ac0378029010e033407885d70d860eec5888c310d923e7a00ec023003201f40118057001a00742ee814320260064003800100b6085c0e181bd006a09c483a872908da01844d98f8c80c31f74044405b81da0804030401d81da00641008001003a015c045805b006a070c10b80618a4a078a02dc019003a015c0459013000e26cc3ec405780460094003800d02861eec809801904020004043807d004a00ac08486c3042e1b240e181bd006a07144ee8b3522ae2e7a014c0ed00de006410080070f0a020c3ec401d81da008c03790130032001c0068143017241d40c680e10c2611b400d919902621f6200dc0251031006601180ed040200343cc8001030a3b8400d828d031a450400e83b707220e4c77383e91266053c3048601003206f42b582170fd21f8c11d805b0b2a078c261873709b638cc71c8d0c803303b40128007001a050c22e80190f320edc1c9815108da0e441f488410002043c2bd90bb036e018402b807300522d3c5ab869f16a900a6076802501b200a4655406181da092c420806100ca088c204896310ee04d44b84065804a21e4058822100d21f3c0a289dc80c30094076884100962e8c5ce80b116762e2c039810a809700940ac88411f263724021c56d0a610076076801b031a45044208201000e00343cc8093003a010c1bb804b021e158c8d287631f821dbc23688ff14ca035c613404b81da006c0c6914110820804021837700de00740c2800d0f32001c049808f028611747708001037a085c3f1823b03c61cc436e8e2712f61d8c1cf8cbf09223bea021c0ed003a006c0c69141030a) (ReplayFast.packedGroup 4 0x21044778007028601cc005801700b2006c1dd89e7139e275c08589d0803703b400b8073021e003441581430006064c00088ab00320384003819705562f8422e800511de37cc047823b108200ec236839501de0fa42ff85c8802f03b4087800d1056050c0018193000222ac00c800708ba00144778df3011e210420189850c82005c00a845b18a500660128003032600340cb82ab17c208ec087800500021774355863d02d6467c7c28e9e802f001c00681430006064c0cb82ab17c211740028841130a043c00088ef11fe471430086071ef9002e076802500e60004007810f0006064c006819705562f8411d81c30016001c0a1845d000a23bc6f9808f108207340e28017080619042d48086802f00944ee805d173d003e68680ed004a005c0c2800d0286001c41b8511003a0014420800311de0064010800f0fba006a007c0ed003a144400b8185000a210400c8021004e003c0018197051a066416f83bb227a039c62f402781da00940068143000e20dc0028841000623bc04386410802345200cc0ed000e14440028841000623bc01f8084802f0094076800d0286001c41b801d000a210400188ef002e274c68691c5130a29b43e08a6a801f03b4012800d0286001c41b801d000a21040018197055600044778799001e006400b89d31a1a)) (q (ReplayFast.packedGroup 3 0x11c442f80150ada08fc1dd8a7c802b009401180ed0006002c08a8193003e23bc002884114ea37dc58c87fb00d9003e002800311de002c08a808f0326007c003800d028611744208197051a1f7408b8b7f0582026a005c0ed004a001442080030326071400088ef000e003c6f9800b002a017c0204015801a050c00188ef000a2104007810f1056001c0c9800b2346071400b80151f45005e6158ca5040a37a200ac0ed000e00040078df3000623bc00580051082064c0e2800d032e01340a1828d08ba468c4558019011e0c24029912d002a1c14092400b81da008c0018193000222ac0078019001a043c4158df3000a) (q (ReplayFast.packedGroup 2 0x6c400880670af600144778115011e001c0a1845d1082003c01b400181da000c00581150326007c0008631002500060128015000a003400085dd0c7100560058005000623bc0cb8eb51b960e541c983ef078d004e0768003001604540c9801f11de001c006814308ba00140e2808f1082065c146800f0026) (ReplayFast.packedGroup 1 0x615b4004800119a1000e0048ccf0003009440c80030326002c00680012092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30468 : (runProg 6 (evenMask 217) (s30468,get4 s30468 0) p30468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h13 h50 h66 h75 h77 h82 h98 h116 h118
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z6763,Z1095,Z1095⟩,⟨Z1989,Z7230,Z1989,Z1989⟩,⟨Z2982,(R (R Z7833 u116 116) u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z239 65),Z4976,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,Z6879,Z1296,Z1296⟩,⟨(R u98 Z2171 98),(R Z7341 u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3157⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z5201,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R u96 Z1458 96),Z6989,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7455 u13 13) u77 77) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5653,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z7119,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 Z2640 50),(R Z7680 u118 118),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4911,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1162,(R (R Z6786 u13 13) u77 77),Z1162,Z1162⟩,⟨Z2019,Z7265,Z2019,Z2019⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z294 u66 66),Z4996,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u82 Z1341 82),(R (R Z6902 u13 13) u77 77),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2217,(R Z7373 u75 75),Z2217,Z2217⟩,Z3248⟩,⟨⟨Z498,Z5275,Z498,Z498⟩,⟨(R Z1516 u77 77),Z7031,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2389 112),(R (R (R Z7477 u13 13) u77 77) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3464⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6307 u13 13) u77 77),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7153 u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 Z2751 50),Z7711,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3813⟩⟩,⟨⟨⟨Z153,Z4934,Z153,Z153⟩,⟨Z1195,Z6826,Z1195,Z1195⟩,⟨(R u112 Z2064 112),(R Z7283 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3054⟩,⟨⟨Z342,Z5016,Z342,Z342⟩,⟨Z1376,(R Z6923 u75 75),Z1376,Z1376⟩,⟨(R u48 Z2248 48),(R Z7395 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z538,Z5360,Z538,Z538⟩,⟨(R u96 Z1549 96),Z7052,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),(R Z7600 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3533⟩,⟨⟨(R Z986 u81 81),Z6724,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1848 98),Z7172,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2831,Z7727,Z2831,Z2831⟩,Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4950,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1238 96),(R Z6857 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2116,(R (R (R (R Z7302 u13 13) u75 75) u77 77) u118 118),Z2116,Z2116⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z392,Z5044,Z392,Z392⟩,⟨Z1413,(R (R Z6943 u13 13) u77 77),Z1413,Z1413⟩,⟨Z2312,(R (R (R Z7429 u13 13) u77 77) u118 118),Z2312,Z2312⟩,Z3333⟩,⟨⟨(R Z718 u77 77),Z5511,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1599 96),(R (R Z7073 u13 13) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R Z7638 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6743 u118 118),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1919 u97 97),(R (R Z7194 u13 13) u77 77),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7803 u116 116) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4846,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u82 Z1122 82),(R Z6770 u75 75),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1996,Z7235,Z1996,Z1996⟩,⟨Z2991,(R Z7839 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z258,Z4980,Z258,Z258⟩,⟨(R Z1305 u81 81),(R Z6885 u75 75),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u98 Z2179 98),(R Z7346 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3190⟩,⟨⟨Z474,Z5212,Z474,Z474⟩,⟨Z1484,(R Z7011 u118 118),Z1484,Z1484⟩,⟨(R u48 Z2361 48),(R (R Z7459 u13 13) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5711,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R Z7123 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2718 113),Z7698,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4922,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1177,(R (R Z6790 u13 13) u77 77),Z1177,Z1177⟩,⟨Z2023,Z7270,Z2023,Z2023⟩,Z3033⟩,⟨⟨(R Z299 u66 66),Z5000,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u82 Z1350 82),Z6908,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2227,(R (R Z7378 u75 75) u118 118),Z2227,Z2227⟩,Z3252⟩,⟨⟨(R Z507 u66 66),Z5330,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1520 32),(R (R Z7038 u13 13) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7481 u13 13) u77 77) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩,⟨⟨Z968,(R (R (R Z6328 u13 13) u77 77) u116 116),Z968,Z968⟩,⟨Z1799,(R Z7159 u116 116),Z1799,Z1799⟩,⟨(R Z2758 u53 53),Z7715,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3823⟩⟩,⟨⟨⟨Z157,Z4938,Z157,Z157⟩,⟨Z1199,Z6832,Z1199,Z1199⟩,⟨(R u112 Z2071 112),Z7287,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3078⟩,⟨⟨Z350,Z5020,Z350,Z350⟩,⟨Z1388,(R Z6928 u75 75),Z1388,Z1388⟩,⟨(R u112 Z2273 112),(R (R Z7414 u13 13) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z612 u75 75),Z5374,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1559 96),(R Z7057 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2463 48),(R Z7613 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3560⟩,⟨⟨Z997,Z6728,Z997,Z997⟩,⟨Z1871,(R Z7179 u75 75),Z1871,Z1871⟩,⟨Z2836,(R Z7770 u116 116),Z2836,Z2836⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4958,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),(R Z6863 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),(R (R (R Z7306 u13 13) u75 75) u77 77),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3139⟩,⟨⟨Z404,Z5061,Z404,Z404⟩,⟨(R u32 Z1425 32),(R Z6965 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R (R Z7433 u13 13) u77 77),Z2332,Z2332⟩,Z3341⟩,⟨⟨Z724,Z5544,Z724,Z724⟩,⟨(R u96 Z1603 96),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2515 113),(R Z7655 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨Z1070,Z6747,Z1070,Z1070⟩,⟨Z1924,(R (R Z7198 u13 13) u77 77),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R Z7807 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4865,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z1133 82),(R (R Z6774 u75 75) u118 118),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2009,Z7241,Z2009,Z2009⟩,⟨(R Z2997 u114 114),(R Z7844 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z272,Z4985,Z272,Z272⟩,⟨Z1313,Z6894,Z1313,Z1313⟩,⟨Z2189,(R Z7350 u75 75),Z2189,Z2189⟩,Z3207⟩,⟨⟨Z483,Z5237,Z483,Z483⟩,⟨Z1499,Z7018,Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R (R (R Z7468 u13 13) u77 77) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3430⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6042 u13 13) u77 77),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7138,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2725 113),Z7703,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4926,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,Z6809,Z1186,Z1186⟩,⟨Z2027,Z7274,Z2027,Z2027⟩,Z3044⟩,⟨⟨Z309,Z5006,Z309,Z309⟩,⟨Z1360,(R Z6912 u118 118),Z1360,Z1360⟩,⟨(R Z2237 u75 75),(R (R Z7384 u75 75) u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3259⟩,⟨⟨Z518,Z5342,Z518,Z518⟩,⟨(R u32 Z1531 32),Z7044,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),(R (R Z7485 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨Z972,(R (R Z6344 u13 13) u77 77),Z972,Z972⟩,⟨(R Z1814 u97 97),(R Z7163 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7719 u116 116),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨Z163,Z4942,Z163,Z163⟩,⟨(R u32 Z1215 32),Z6848,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z7291,Z2083,Z2083⟩,(R Z3103 u116 116)⟩,⟨⟨Z354,Z5031,Z354,Z354⟩,⟨Z1399,(R (R Z6934 u13 13) u77 77),Z1399,Z1399⟩,⟨(R u112 Z2280 112),(R (R (R Z7418 u13 13) u77 77) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨Z617,Z5379,Z617,Z617⟩,⟨(R u32 Z1573 32),(R (R Z7062 u75 75) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R Z7621 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3589⟩,⟨⟨(R u82 Z1018 82),(R Z6732 u75 75),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7183 u75 75) u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2841,Z7781,Z2841,Z2841⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4968,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6870 u116 116),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2158 u34 34),(R Z7332 u75 75),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3145⟩,⟨⟨(R u1 Z414 1),Z5132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1444 96),(R Z6976 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7438 u13 13) u77 77) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3359⟩,⟨⟨(R Z748 u13 13),Z5560,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1607 96),(R (R Z7081 u13 13) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7667 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3663⟩,⟨⟨Z1077,Z6753,Z1077,Z1077⟩,⟨(R u98 Z1955 98),Z7215,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2946,(R Z7819 u116 116),Z2946,Z2946⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨Z88,Z4907,Z88,Z88⟩,⟨Z1149,(R Z6778 u75 75),Z1149,Z1149⟩,⟨Z2015,Z7246,Z2015,Z2015⟩,Z3006⟩,⟨⟨Z282,Z4992,Z282,Z282⟩,⟨(R u82 Z1335 82),Z6898,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2204,(R (R Z7364 u75 75) u116 116),Z2204,Z2204⟩,Z3222⟩,⟨⟨Z491,Z5269,Z491,Z491⟩,⟨Z1507,(R Z7026 u116 116),Z1507,Z1507⟩,⟨(R u112 Z2385 112),(R (R Z7472 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z936,(R (R Z6175 u13 13) u77 77),Z936,Z936⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7146 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 Z2747 50),(R Z7707 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4930,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z6816,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R Z7279 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3049⟩,⟨⟨Z320,Z5011,Z320,Z320⟩,⟨Z1370,Z6916,Z1370,Z1370⟩,⟨(R Z2241 u75 75),(R (R Z7388 u75 75) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3264⟩,⟨⟨Z531,Z5355,Z531,Z531⟩,⟨(R u32 Z1535 32),(R Z7048 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),Z7577,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3525⟩,⟨⟨Z982,Z6718,Z982,Z982⟩,⟨Z1825,Z7167,Z1825,Z1825⟩,⟨Z2827,(R Z7723 u118 118),Z2827,Z2827⟩,Z3856⟩⟩,⟨⟨⟨Z186,Z4946,Z186,Z186⟩,⟨(R u96 Z1229 96),Z6852,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7296 u13 13) u75 75) u77 77),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3109⟩,⟨⟨Z380,Z5035,Z380,Z380⟩,⟨(R Z1409 u75 75),(R (R Z6939 u13 13) u77 77),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2287 112),(R (R Z7423 u13 13) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3326⟩,⟨⟨(R Z695 u13 13),Z5394,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1578 32),(R Z7067 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),(R Z7626 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨(R u82 Z1029 82),Z6739,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1907,(R (R Z7189 u13 13) u77 77),Z1907,Z1907⟩,⟨(R Z2891 u116 116),(R Z7787 u118 118),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4972,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1281,(R Z6875 u118 118),Z1281,Z1281⟩,⟨(R u98 Z2167 98),(R (R Z7337 u75 75) u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3153⟩,⟨⟨(R u1 Z426 1),Z5196,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1451 96),Z6981,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2347 u77 77),(R (R Z7442 u13 13) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3378⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5588,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1643 96),(R Z7112 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2615 113),(R Z7675 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3670⟩,⟨⟨(R Z1090 u81 81),(R Z6759 u118 118),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1974 u118 118),(R Z7221 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2962,(R Z7823 u118 118),Z2962,Z2962⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R (R Z6764 u13 13) u75 75) u77 77),Z1105,Z1105⟩,⟨Z1990,(R Z7232 u116 116),Z1990,Z1990⟩,⟨Z2984,(R (R Z7834 u116 116) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z244 u77 77),Z4977,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1301 u81 81),Z6880,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2172,(R Z7342 u75 75),Z2172,Z2172⟩,Z3163⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨Z1466,(R Z7003 u116 116),Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R (R (R Z7456 u13 13) u77 77) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5665,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z7120,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 Z2641 50),(R Z7681 u118 118),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4913,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1164,(R (R (R Z6787 u13 13) u77 77) u116 116),Z1164,Z1164⟩,⟨Z2020,(R Z7266 u116 116),Z2020,Z2020⟩,Z3030⟩,⟨⟨(R Z295 u66 66),Z4997,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1342 82),Z6904,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2218,(R Z7375 u75 75),Z2218,Z2218⟩,Z3249⟩,⟨⟨Z501,Z5317,Z501,Z501⟩,⟨(R Z1517 u77 77),Z7032,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u112 Z2390 112),(R (R (R Z7478 u13 13) u77 77) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3465⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6322 u13 13) u77 77),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1796,Z7154,Z1796,Z1796⟩,⟨(R u50 Z2752 50),(R Z7712 u116 116),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3817⟩⟩,⟨⟨⟨Z154,Z4935,Z154,Z154⟩,⟨Z1196,Z6827,Z1196,Z1196⟩,⟨(R u112 Z2065 112),(R Z7284 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3068⟩,⟨⟨Z347,Z5017,Z347,Z347⟩,⟨Z1377,(R Z6924 u75 75),Z1377,Z1377⟩,⟨(R u48 Z2254 48),(R Z7397 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z565,Z5363,Z565,Z565⟩,⟨(R u96 Z1556 96),(R (R (R Z7053 u13 13) u75 75) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),(R Z7606 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3555⟩,⟨⟨(R Z988 u81 81),(R Z6725 u116 116),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1857 98),(R (R (R Z7173 u13 13) u75 75) u77 77),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2833,Z7728,Z2833,Z2833⟩,Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4951,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1241 96),(R Z6858 u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),(R (R (R Z7303 u13 13) u75 75) u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3133⟩,⟨⟨Z400,Z5046,Z400,Z400⟩,⟨(R u32 Z1414 32),(R (R Z6944 u13 13) u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2326,(R (R Z7430 u13 13) u77 77),Z2326,Z2326⟩,Z3335⟩,⟨⟨(R Z719 u77 77),Z5524,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1600 96),(R (R Z7074 u13 13) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2487 112),Z7640,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6744,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1920 u97 97),(R (R Z7195 u13 13) u77 77),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2928 113),(R Z7804 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1126 82),(R Z6771 u75 75),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2001,Z7237,Z2001,Z2001⟩,⟨(R Z2993 u114 114),(R Z7841 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z260,Z4981,Z260,Z260⟩,⟨(R Z1306 u81 81),(R (R Z6886 u13 13) u77 77),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u98 Z2180 98),(R (R Z7347 u75 75) u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3191⟩,⟨⟨Z475,Z5225,Z475,Z475⟩,⟨(R Z1489 u13 13),Z7013,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2362 48),(R (R Z7460 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3425⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5771,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z7124,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2719 113),(R Z7699 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4923,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,(R (R Z6791 u13 13) u77 77),Z1180,Z1180⟩,⟨Z2024,Z7271,Z2024,Z2024⟩,Z3035⟩,⟨⟨Z300,Z5001,Z300,Z300⟩,⟨(R u82 Z1351 82),Z6909,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2229,(R Z7379 u75 75),Z2229,Z2229⟩,Z3255⟩,⟨⟨(R Z509 u66 66),Z5332,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1522 32),Z7040,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7482 u13 13) u77 77) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3503⟩,⟨⟨Z969,(R (R (R Z6330 u13 13) u77 77) u118 118),Z969,Z969⟩,⟨Z1800,(R Z7160 u116 116),Z1800,Z1800⟩,⟨Z2787,Z7716,Z2787,Z2787⟩,Z3824⟩⟩,⟨⟨⟨Z160,Z4939,Z160,Z160⟩,⟨Z1200,(R Z6833 u116 116),Z1200,Z1200⟩,⟨(R u112 Z2073 112),Z7288,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3081⟩,⟨⟨Z351,Z5021,Z351,Z351⟩,⟨Z1390,(R Z6930 u75 75),Z1390,Z1390⟩,⟨(R u112 Z2274 112),(R (R Z7415 u13 13) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3317⟩,⟨⟨(R Z613 u75 75),Z5375,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1560 96),(R Z7059 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R (R Z7618 u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨Z999,Z6729,Z999,Z999⟩,⟨Z1873,(R Z7180 u75 75),Z1873,Z1873⟩,⟨Z2837,(R Z7776 u116 116),Z2837,Z2837⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4960,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1247 96),(R Z6864 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),(R Z7323 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3140⟩,⟨⟨Z405,Z5063,Z405,Z405⟩,⟨(R u32 Z1426 32),Z6968,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2333,(R (R Z7435 u13 13) u77 77),Z2333,Z2333⟩,Z3351⟩,⟨⟨Z741,Z5545,Z741,Z741⟩,⟨(R u96 Z1604 96),(R (R Z7078 u13 13) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7656,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3647⟩,⟨⟨Z1071,(R Z6748 u75 75),Z1071,Z1071⟩,⟨Z1934,(R (R Z7199 u13 13) u77 77),Z1934,Z1934⟩,⟨(R u113 Z2936 113),(R Z7808 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4890,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1138 82),(R Z6775 u75 75),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2010,(R Z7242 u116 116),Z2010,Z2010⟩,⟨(R Z2998 u114 114),(R Z7847 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z276,Z4986,Z276,Z276⟩,⟨Z1317,(R Z6895 u116 116),Z1317,Z1317⟩,⟨Z2193,(R Z7351 u75 75),Z2193,Z2193⟩,(R Z3208 u118 118)⟩,⟨⟨Z486,Z5241,Z486,Z486⟩,⟨Z1501,(R (R Z7022 u116 116) u118 118),Z1501,Z1501⟩,⟨(R u112 Z2376 112),(R (R (R Z7469 u13 13) u77 77) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z6043 u13 13) u77 77),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7139 u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2726 113),Z7704,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4927,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,(R Z6812 u116 116),Z1187,Z1187⟩,⟨Z2028,Z7275,Z2028,Z2028⟩,Z3046⟩,⟨⟨Z310,Z5007,Z310,Z310⟩,⟨Z1362,Z6913,Z1362,Z1362⟩,⟨(R Z2238 u75 75),(R (R Z7385 u75 75) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3260⟩,⟨⟨Z519,Z5344,Z519,Z519⟩,⟨(R u32 Z1532 32),Z7045,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),(R (R Z7486 u13 13) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨Z979,Z6713,Z979,Z979⟩,⟨(R Z1815 u97 97),(R Z7164 u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7720 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3852⟩⟩,⟨⟨⟨Z164,Z4943,Z164,Z164⟩,⟨(R u32 Z1218 32),Z6849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z7292,Z2084,Z2084⟩,(R Z3104 u116 116)⟩,⟨⟨Z359,Z5032,Z359,Z359⟩,⟨Z1401,(R (R Z6935 u13 13) u77 77),Z1401,Z1401⟩,⟨(R u112 Z2281 112),(R (R Z7419 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨Z671,Z5380,Z671,Z671⟩,⟨(R u32 Z1575 32),(R (R Z7063 u75 75) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z7622 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3595⟩,⟨⟨Z1021,(R (R Z6733 u13 13) u77 77),Z1021,Z1021⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7184 u75 75),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2865,(R Z7783 u116 116),Z2865,Z2865⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4969,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z6872 u116 116),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2162 u34 34),(R Z7334 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3146⟩,⟨⟨(R u1 Z415 1),Z5193,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1445 96),(R Z6977 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2344 u77 77),(R (R (R Z7439 u13 13) u77 77) u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3363⟩,⟨⟨Z770,Z5562,Z770,Z770⟩,⟨(R u96 Z1608 96),(R Z7101 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2612 113),(R Z7668 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3665⟩,⟨⟨Z1082,Z6755,Z1082,Z1082⟩,⟨(R u98 Z1957 98),Z7216,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u50 Z2957 50),(R Z7820 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4908,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1159,(R (R Z6780 u13 13) u77 77),Z1159,Z1159⟩,⟨Z2016,Z7247,Z2016,Z2016⟩,Z3009⟩,⟨⟨Z283,Z4993,Z283,Z283⟩,⟨Z1337,Z6899,Z1337,Z1337⟩,⟨Z2205,(R Z7370 u75 75),Z2205,Z2205⟩,Z3234⟩,⟨⟨Z492,Z5270,Z492,Z492⟩,⟨Z1510,(R Z7027 u118 118),Z1510,Z1510⟩,⟨(R u112 Z2386 112),(R (R (R (R Z7474 u13 13) u77 77) u116 116) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩,⟨⟨Z941,(R (R Z6176 u13 13) u77 77),Z941,Z941⟩,⟨(R Z1787 u33 33),(R Z7147 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2748,Z7708,Z2748,Z2748⟩,Z3761⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4931,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1192,(R Z6823 u116 116),Z1192,Z1192⟩,⟨(R u48 Z2050 48),(R Z7280 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3050⟩,⟨⟨Z323,Z5013,Z323,Z323⟩,⟨Z1371,(R (R (R Z6917 u13 13) u75 75) u77 77),Z1371,Z1371⟩,⟨Z2242,(R (R Z7390 u75 75) u118 118),Z2242,Z2242⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z533,Z5356,Z533,Z533⟩,⟨(R u96 Z1546 96),Z7049,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),(R Z7582 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨(R Z983 u81 81),Z6720,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1828,Z7168,Z1828,Z1828⟩,⟨Z2828,(R Z7724 u118 118),Z2828,Z2828⟩,Z3857⟩⟩,⟨⟨⟨Z187,Z4947,Z187,Z187⟩,⟨(R u96 Z1232 96),Z6853,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R (R Z7298 u13 13) u75 75) u77 77),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3121⟩,⟨⟨Z382,Z5036,Z382,Z382⟩,⟨(R Z1410 u75 75),(R (R (R Z6940 u13 13) u77 77) u116 116),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2295,(R (R Z7426 u13 13) u77 77),Z2295,Z2295⟩,Z3327⟩,⟨⟨Z697,Z5397,Z697,Z697⟩,⟨(R u32 Z1579 32),(R (R Z7069 u13 13) u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),Z7629,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨(R Z1040 u116 116),Z6740,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1911,(R (R Z7190 u13 13) u77 77),Z1911,Z1911⟩,⟨(R (R Z2892 u116 116) u118 118),Z7792,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4973,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z6876 u118 118),Z1283,Z1283⟩,⟨Z2168,(R (R Z7338 u75 75) u118 118),Z2168,Z2168⟩,Z3154⟩,⟨⟨(R u65 Z440 65),Z5197,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1452 96),Z6984,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,(R (R Z7443 u13 13) u77 77),Z2348,Z2348⟩,Z3384⟩,⟨⟨(R Z774 u77 77),Z5592,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1644 96),(R Z7113 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2616 113),(R Z7676 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩,⟨⟨(R Z1091 u81 81),Z6760,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1977,(R Z7222 u118 118),Z1977,Z1977⟩,⟨Z2965,(R Z7825 u118 118),Z2965,Z2965⟩,Z4785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1116 u18 18),(R Z6766 u75 75),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1993,(R Z7233 u118 118),Z1993,Z1993⟩,⟨Z2985,(R (R Z7836 u116 116) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z247,Z4978,Z247,Z247⟩,⟨(R Z1302 u81 81),Z6883,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 Z2176 98),(R Z7344 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3181⟩,⟨⟨Z471,Z5203,Z471,Z471⟩,⟨Z1471,(R Z7004 u118 118),Z1471,Z1471⟩,⟨(R u48 Z2359 48),(R (R Z7457 u13 13) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z7121,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 Z2643 50),Z7686,(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4915,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R (R Z6788 u13 13) u77 77) u118 118),Z1167,Z1167⟩,⟨Z2021,(R Z7267 u118 118),Z2021,Z2021⟩,Z3031⟩,⟨⟨(R Z296 u66 66),Z4998,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1347 82),Z6905,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2223,(R Z7376 u75 75),Z2223,Z2223⟩,Z3250⟩,⟨⟨Z504,Z5319,Z504,Z504⟩,⟨(R Z1518 u77 77),Z7035,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨Z2401,(R (R (R Z7479 u13 13) u77 77) u118 118),Z2401,Z2401⟩,Z3467⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z6323 u13 13) u77 77),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1797,Z7156,Z1797,Z1797⟩,⟨(R u50 Z2753 50),(R Z7713 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3820⟩⟩,⟨⟨⟨Z155,Z4936,Z155,Z155⟩,⟨Z1197,Z6830,Z1197,Z1197⟩,⟨(R u112 Z2067 112),(R Z7285 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3075⟩,⟨⟨Z348,Z5018,Z348,Z348⟩,⟨Z1379,(R (R Z6926 u75 75) u116 116),Z1379,Z1379⟩,⟨(R u48 Z2259 48),(R (R Z7411 u13 13) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z567,Z5365,Z567,Z567⟩,⟨(R u96 Z1557 96),(R Z7055 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),(R Z7607 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3557⟩,⟨⟨Z989,(R Z6726 u118 118),Z989,Z989⟩,⟨(R u98 Z1859 98),(R Z7176 u75 75),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2834,Z7729,Z2834,Z2834⟩,Z3868⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4952,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1242 96),Z6859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),(R (R (R Z7304 u13 13) u75 75) u77 77),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3134⟩,⟨⟨Z401,Z5049,Z401,Z401⟩,⟨(R u32 Z1420 32),(R (R Z6945 u13 13) u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2327,(R (R Z7431 u13 13) u77 77),Z2327,Z2327⟩,Z3337⟩,⟨⟨(R Z720 u77 77),Z5542,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1601 96),(R (R Z7075 u13 13) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2511 113),Z7642,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6745,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1922 u97 97),(R (R (R Z7196 u13 13) u77 77) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2930 113),(R Z7805 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1127 82),(R Z6772 u75 75),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2004,Z7239,Z2004,Z2004⟩,⟨(R Z2994 u114 114),(R Z7842 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z268,Z4982,Z268,Z268⟩,⟨Z1307,Z6890,Z1307,Z1307⟩,⟨(R u98 Z2182 98),(R (R Z7348 u75 75) u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R Z3205 u118 118)⟩,⟨⟨Z479,Z5229,Z479,Z479⟩,⟨(R Z1490 u13 13),(R Z7016 u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2363 48),(R (R (R Z7462 u13 13) u77 77) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3427⟩,⟨⟨(R u82 Z920 82),Z5776,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u98 Z1749 98),Z7125,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2720 113),(R Z7700 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4924,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R (R Z6792 u13 13) u77 77),Z1181,Z1181⟩,⟨Z2025,(R Z7272 u116 116),Z2025,Z2025⟩,Z3042⟩,⟨⟨Z302,Z5002,Z302,Z302⟩,⟨(R u82 Z1353 82),Z6910,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2232,(R Z7381 u75 75),Z2232,Z2232⟩,Z3256⟩,⟨⟨(R Z510 u66 66),Z5334,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1523 32),Z7041,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2409 48),(R (R Z7483 u13 13) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3505⟩,⟨⟨Z970,(R (R (R Z6332 u13 13) u77 77) u118 118),Z970,Z970⟩,⟨(R Z1812 u97 97),(R Z7161 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2795,Z7717,Z2795,Z2795⟩,Z3825⟩⟩,⟨⟨⟨Z161,Z4940,Z161,Z161⟩,⟨(R u32 Z1203 32),(R Z6834 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z7289,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3082⟩,⟨⟨Z352,Z5029,Z352,Z352⟩,⟨Z1395,(R Z6931 u75 75),Z1395,Z1395⟩,⟨(R u112 Z2275 112),(R (R Z7416 u13 13) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨(R Z614 u75 75),Z5376,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1561 96),(R Z7060 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R Z7619 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨(R u82 Z1016 82),Z6730,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7181 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2838,Z7778,Z2838,Z2838⟩,Z3872⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4966,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,Z6865,Z1254,Z1254⟩,⟨Z2136,(R (R Z7326 u75 75) u116 116),Z2136,Z2136⟩,Z3141⟩,⟨⟨Z406,Z5067,Z406,Z406⟩,⟨(R u32 Z1431 32),Z6974,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R (R Z7436 u13 13) u77 77),Z2335,Z2335⟩,Z3352⟩,⟨⟨Z742,Z5546,Z742,Z742⟩,⟨(R u96 Z1605 96),(R (R Z7079 u13 13) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7661 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3649⟩,⟨⟨Z1072,(R (R Z6749 u13 13) u77 77),Z1072,Z1072⟩,⟨(R Z1950 u34 34),(R (R Z7200 u13 13) u77 77),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2937 113),(R Z7809 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4904,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u118 118),(R Z6776 u75 75),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2013,(R Z7243 u118 118),Z2013,Z2013⟩,⟨Z2999,Z7849,Z2999,Z2999⟩⟩,⟨⟨Z277,Z4988,Z277,Z277⟩,⟨(R Z1328 u18 18),(R Z6896 u118 118),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2202,(R Z7352 u75 75),Z2202,Z2202⟩,(R Z3210 u118 118)⟩,⟨⟨Z488,Z5248,Z488,Z488⟩,⟨Z1503,(R Z7023 u116 116),Z1503,Z1503⟩,⟨(R u112 Z2377 112),(R (R Z7470 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z6044 u13 13) u77 77),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7140 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2731 u118 118),Z7705,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4928,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,(R Z6813 u118 118),Z1188,Z1188⟩,⟨Z2029,Z7276,Z2029,Z2029⟩,Z3047⟩,⟨⟨Z315,Z5009,Z315,Z315⟩,⟨Z1363,Z6914,Z1363,Z1363⟩,⟨(R Z2239 u75 75),(R (R Z7386 u75 75) u116 116),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3261⟩,⟨⟨Z522,Z5346,Z522,Z522⟩,⟨(R u32 Z1533 32),Z7046,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),(R (R Z7487 u13 13) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨Z980,(R Z6715 u75 75),Z980,Z980⟩,⟨(R Z1817 u97 97),(R Z7165 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7721 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3854⟩⟩,⟨⟨⟨Z165,Z4944,Z165,Z165⟩,⟨(R u32 Z1219 32),(R Z6850 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R (R Z7294 u13 13) u75 75) u77 77),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3105⟩,⟨⟨Z360,Z5033,Z360,Z360⟩,⟨Z1404,(R (R Z6937 u13 13) u77 77),Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R (R Z7421 u13 13) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨(R Z692 u13 13),Z5390,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1576 32),(R Z7064 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),(R Z7624 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨Z1023,Z6735,Z1023,Z1023⟩,⟨Z1899,(R Z7185 u75 75),Z1899,Z1899⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7784 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z3876⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4970,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6873 u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u98 Z2164 98),(R Z7335 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3147⟩,⟨⟨(R u1 Z420 1),Z5194,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1446 96),Z6978,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2345 u77 77),(R (R Z7440 u13 13) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3372⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5563,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1624,(R Z7102 u118 118),Z1624,Z1624⟩,⟨(R u113 Z2613 113),(R (R Z7673 u116 116) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3666⟩,⟨⟨Z1084,Z6757,Z1084,Z1084⟩,⟨(R u98 Z1963 98),Z7218,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2958,(R Z7821 u116 116),Z2958,Z2958⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4909,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R Z6781 u13 13) u77 77),Z1160,Z1160⟩,⟨Z2017,Z7258,Z2017,Z2017⟩,Z3018⟩,⟨⟨Z289,Z4994,Z289,Z289⟩,⟨(R u82 Z1338 82),Z6900,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2208,(R (R Z7371 u75 75) u116 116),Z2208,Z2208⟩,Z3235⟩,⟨⟨Z495,Z5271,Z495,Z495⟩,⟨(R Z1513 u77 77),(R Z7029 u118 118),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u112 Z2387 112),(R (R (R Z7475 u13 13) u77 77) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3460⟩,⟨⟨(R Z957 u17 17),(R Z6216 u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7148,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2749,Z7709,Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨Z1193,(R Z6824 u118 118),Z1193,Z1193⟩,⟨(R u112 Z2058 112),(R Z7281 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3051⟩,⟨⟨Z326,Z5014,Z326,Z326⟩,⟨Z1374,(R Z6920 u75 75),Z1374,Z1374⟩,⟨(R u48 Z2243 48),(R (R Z7391 u75 75) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z534,Z5357,Z534,Z534⟩,⟨(R u96 Z1547 96),Z7050,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),(R Z7583 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3530⟩,⟨⟨(R Z984 u81 81),Z6722,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1845 98),Z7169,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2829,(R Z7725 u118 118),Z2829,Z2829⟩,Z3859⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4948,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1235 96),Z6854,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R (R (R Z7300 u13 13) u75 75) u77 77),Z2110,Z2110⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z383,Z5042,Z383,Z383⟩,⟨(R Z1411 u75 75),(R (R (R Z6941 u13 13) u77 77) u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2306,(R (R Z7427 u13 13) u77 77),Z2306,Z2306⟩,Z3328⟩,⟨⟨Z714,Z5403,Z714,Z714⟩,⟨(R u32 Z1581 32),(R (R Z7070 u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),Z7635,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨Z1042,Z6741,Z1042,Z1042⟩,⟨Z1912,(R (R Z7191 u13 13) u77 77),Z1912,Z1912⟩,⟨(R u113 Z2921 113),(R Z7797 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4974,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1284,(R Z6877 u118 118),Z1284,Z1284⟩,⟨Z2169,(R Z7339 u75 75),Z2169,Z2169⟩,Z3155⟩,⟨⟨(R u65 Z441 65),Z5198,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1456 96),(R Z6986 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),(R (R Z7453 u13 13) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5610,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z7114,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2617 113),(R Z7677 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨(R Z1093 u81 81),Z6761,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1978,Z7223,Z1978,Z1978⟩,⟨(R u50 Z2966 50),Z7827,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4843,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1121 u18 18),(R Z6768 u75 75),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1994,Z7234,Z1994,Z1994⟩,⟨Z2988,(R Z7837 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z249,Z4979,Z249,Z249⟩,⟨(R Z1304 u81 81),Z6884,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u98 Z2177 98),(R Z7345 u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3184⟩,⟨⟨Z473,Z5205,Z473,Z473⟩,⟨Z1477,(R Z7010 u116 116),Z1477,Z1477⟩,⟨(R u48 Z2360 48),(R (R Z7458 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5669,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),(R Z7122 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,Z7697,Z2645,Z2645⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4921,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1175,(R (R Z6789 u13 13) u77 77),Z1175,Z1175⟩,⟨Z2022,Z7268,Z2022,Z2022⟩,Z3032⟩,⟨⟨(R Z298 u66 66),Z4999,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1348 82),Z6906,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2226,(R (R Z7377 u75 75) u116 116),Z2226,Z2226⟩,Z3251⟩,⟨⟨(R Z506 u66 66),Z5328,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1519,Z7036,Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R (R (R Z7480 u13 13) u77 77) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨Z967,(R (R (R Z6326 u13 13) u77 77) u116 116),Z967,Z967⟩,⟨Z1798,(R (R Z7158 u116 116) u118 118),Z1798,Z1798⟩,⟨Z2754,Z7714,Z2754,Z2754⟩,Z3821⟩⟩,⟨⟨⟨Z156,Z4937,Z156,Z156⟩,⟨Z1198,Z6831,Z1198,Z1198⟩,⟨(R u112 Z2070 112),(R Z7286 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3077⟩,⟨⟨Z349,Z5019,Z349,Z349⟩,⟨Z1380,(R (R Z6927 u75 75) u118 118),Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R (R Z7412 u13 13) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z580,Z5373,Z580,Z580⟩,⟨(R u96 Z1558 96),(R Z7056 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2453,(R Z7612 u116 116),Z2453,Z2453⟩,Z3559⟩,⟨⟨Z995,Z6727,Z995,Z995⟩,⟨(R Z1869 u116 116),(R Z7177 u75 75),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2835,Z7732,Z2835,Z2835⟩,Z3869⟩⟩,⟨⟨⟨Z194,Z4956,Z194,Z194⟩,⟨(R u96 Z1244 96),Z6861,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),(R (R (R Z7305 u13 13) u75 75) u77 77),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3135⟩,⟨⟨Z403,Z5055,Z403,Z403⟩,⟨(R u32 Z1424 32),Z6960,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,(R (R Z7432 u13 13) u77 77),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R Z721 u77 77),Z5543,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1602 96),(R (R (R Z7076 u13 13) u77 77) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2512 113),(R Z7654 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6746,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1923 u97 97),(R (R (R Z7197 u13 13) u77 77) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2933 113),(R Z7806 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z6773 u75 75) u116 116),Z1129,Z1129⟩,⟨Z2007,Z7240,Z2007,Z2007⟩,⟨(R Z2996 u114 114),(R Z7843 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z270,Z4983,Z270,Z270⟩,⟨Z1311,Z6892,Z1311,Z1311⟩,⟨Z2185,(R Z7349 u75 75),Z2185,Z2185⟩,(R Z3206 u118 118)⟩,⟨⟨Z481,Z5235,Z481,Z481⟩,⟨Z1497,(R Z7017 u118 118),Z1497,Z1497⟩,⟨(R u48 Z2364 48),(R (R (R Z7463 u13 13) u77 77) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3428⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z5895 u13 13) u77 77),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7137,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2724 113),Z7701,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4925,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1185,Z6806,Z1185,Z1185⟩,⟨Z2026,(R Z7273 u118 118),Z2026,Z2026⟩,Z3043⟩,⟨⟨Z308,Z5004,Z308,Z308⟩,⟨Z1356,(R Z6911 u116 116),Z1356,Z1356⟩,⟨Z2236,(R (R (R Z7383 u75 75) u116 116) u118 118),Z2236,Z2236⟩,Z3258⟩,⟨⟨(R Z511 u66 66),Z5340,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1530 32),Z7042,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2410 48),(R (R Z7484 u13 13) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩,⟨⟨Z971,(R (R Z6340 u13 13) u77 77),Z971,Z971⟩,⟨(R Z1813 u97 97),(R Z7162 u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2796,(R (R Z7718 u116 116) u118 118),Z2796,Z2796⟩,Z3829⟩⟩,⟨⟨⟨Z162,Z4941,Z162,Z162⟩,⟨(R u32 Z1209 32),Z6836,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z7290,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3099 u116 116)⟩,⟨⟨Z353,Z5030,Z353,Z353⟩,⟨Z1397,(R (R Z6933 u13 13) u77 77),Z1397,Z1397⟩,⟨(R u112 Z2279 112),(R (R (R Z7417 u13 13) u77 77) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨(R Z616 u75 75),Z5377,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1572,(R Z7061 u75 75),Z1572,Z1572⟩,⟨(R u112 Z2473 112),(R Z7620 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨(R u82 Z1017 82),Z6731,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7182 u75 75) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2839,Z7780,Z2839,Z2839⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4967,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1255,(R (R Z6869 u116 116) u118 118),Z1255,Z1255⟩,⟨Z2146,(R Z7329 u75 75),Z2146,Z2146⟩,Z3143⟩,⟨⟨(R u1 Z408 1),Z5078,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1440 96),Z6975,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R (R Z7437 u13 13) u77 77),Z2338,Z2338⟩,Z3357⟩,⟨⟨(R Z747 u13 13),Z5548,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1606 96),(R (R Z7080 u13 13) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7662 u118 118),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3651⟩,⟨⟨Z1076,Z6751,Z1076,Z1076⟩,⟨(R u98 Z1951 98),(R (R Z7201 u13 13) u77 77),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2939 113),(R Z7810 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4905,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R Z6777 u75 75),Z1148,Z1148⟩,⟨Z2014,Z7244,Z2014,Z2014⟩,Z3005⟩,⟨⟨Z281,Z4991,Z281,Z281⟩,⟨(R Z1333 u18 18),Z6897,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2203,(R Z7363 u75 75),Z2203,Z2203⟩,Z3211⟩,⟨⟨Z489,Z5268,Z489,Z489⟩,⟨Z1505,(R Z7024 u116 116),Z1505,Z1505⟩,⟨(R u112 Z2378 112),(R (R Z7471 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z6174 u13 13) u77 77),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1765,Z7145,Z1765,Z1765⟩,⟨(R u50 Z2746 50),(R Z7706 u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4929,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,Z6814,Z1190,Z1190⟩,⟨(R u48 Z2032 48),(R (R Z7278 u116 116) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3048⟩,⟨⟨Z316,Z5010,Z316,Z316⟩,⟨Z1368,Z6915,Z1368,Z1368⟩,⟨(R Z2240 u75 75),(R (R Z7387 u75 75) u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3262⟩,⟨⟨Z524,Z5353,Z524,Z524⟩,⟨(R u32 Z1534 32),(R Z7047 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),(R (R Z7488 u13 13) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨Z981,(R (R Z6716 u13 13) u77 77),Z981,Z981⟩,⟨Z1818,(R Z7166 u118 118),Z1818,Z1818⟩,⟨Z2823,(R Z7722 u116 116),Z2823,Z2823⟩,Z3855⟩⟩,⟨⟨⟨Z185,Z4945,Z185,Z185⟩,⟨(R u32 Z1221 32),(R Z6851 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R (R Z7295 u13 13) u75 75) u77 77),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3108⟩,⟨⟨Z377,Z5034,Z377,Z377⟩,⟨(R Z1407 u75 75),(R (R Z6938 u13 13) u77 77),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2286 112),(R (R Z7422 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3325⟩,⟨⟨(R Z693 u13 13),Z5393,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1577 32),(R Z7066 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),(R Z7625 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩,⟨⟨(R u82 Z1027 82),Z6737,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1905,(R Z7186 u75 75),Z1905,Z1905⟩,⟨(R Z2890 u118 118),(R Z7786 u116 116),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4971,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z6874 u118 118),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2165,(R Z7336 u75 75),Z2165,Z2165⟩,Z3152⟩,⟨⟨(R u1 Z421 1),Z5195,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1450 96),Z6979,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2346 u77 77),(R (R Z7441 u13 13) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3375⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5582,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1642 32),Z7107,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2614 113),(R Z7674 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3668⟩,⟨⟨(R Z1089 u81 81),(R Z6758 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1968 98),Z7219,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2959,(R Z7822 u116 116),Z2959,Z2959⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4910,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R (R Z6782 u13 13) u77 77),Z1161,Z1161⟩,⟨Z2018,Z7263,Z2018,Z2018⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z293,Z4995,Z293,Z293⟩,⟨Z1340,(R Z6901 u75 75),Z1340,Z1340⟩,⟨Z2209,(R (R Z7372 u75 75) u118 118),Z2209,Z2209⟩,Z3236⟩,⟨⟨Z497,Z5274,Z497,Z497⟩,⟨(R Z1515 u77 77),(R Z7030 u118 118),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2388 112),(R (R (R Z7476 u13 13) u77 77) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3462⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6269 u75 75) u116 116),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7152 u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2750,Z7710,Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨Z152,Z4933,Z152,Z152⟩,⟨Z1194,Z6825,Z1194,Z1194⟩,⟨(R u112 Z2061 112),(R Z7282 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052⟩,⟨⟨Z329,Z5015,Z329,Z329⟩,⟨Z1375,(R Z6921 u75 75),Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z7393 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z536,Z5358,Z536,Z536⟩,⟨(R u96 Z1548 96),Z7051,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2434 112),(R Z7599 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3531⟩,⟨⟨(R Z985 u81 81),Z6723,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1846 98),Z7171,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2830,(R Z7726 u118 118),Z2830,Z2830⟩,Z3860⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4949,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1236 96),Z6856,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,(R (R (R (R Z7301 u13 13) u75 75) u77 77) u116 116),Z2113,Z2113⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z386,Z5043,Z386,Z386⟩,⟨(R Z1412 u75 75),(R (R Z6942 u13 13) u77 77),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2307,(R (R (R Z7428 u13 13) u77 77) u116 116),Z2307,Z2307⟩,Z3331⟩,⟨⟨Z715,Z5405,Z715,Z715⟩,⟨(R u32 Z1582 32),(R (R Z7071 u13 13) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7637 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨Z1044,(R Z6742 u116 116),Z1044,Z1044⟩,⟨(R Z1918 u97 97),(R (R Z7193 u13 13) u77 77),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2924 113),Z7799,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4975,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,Z6878,Z1290,Z1290⟩,⟨(R u98 Z2170 98),(R Z7340 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3156⟩,⟨⟨(R u65 Z452 65),Z5200,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),(R Z6987 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R (R Z7454 u13 13) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5611,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z7115,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2626 u116 116),(R Z7679 u118 118),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3688⟩,⟨⟨(R Z1094 u81 81),Z6762,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1988,Z7225,Z1988,Z1988⟩,⟨Z2976,Z7828,Z2976,Z2976⟩,Z4816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30468 ok30468)
