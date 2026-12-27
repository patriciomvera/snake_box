import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s22537 : Store4 := (node (node (node (node (node (node (lf 1220749) (lf 8043600157037493141532) (lf 1220749) (lf 1220749)) (node (lf 16174686383) (lf 141298384797734) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771155) (lf 130851414065166) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872513899808129212) (lf 1062964968028782660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46731190542357) (lf 7527055302971760164908) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 1071967772794011722) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 801723201607843862) (lf 121510733439131) (lf 121510733439131)) (lf 3391789)) (node (node (lf 51131384569883) (lf 9372026966613175435342) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228309039) (lf 891802890870751240) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 9224119724561060380708) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 102816082665643) (lf 891801246435426318) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593524939) (lf 9076563773175485513740) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727597867093) (lf 801734196724121642) (lf 68727597867093) (lf 68727597867093)) (lf 9371864802941729341456))) (node (node (node (lf 22541666230281) (lf 8855419025868775440412) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 909820594022334506) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 8707610881700160389140) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056893) (lf 129755660517446) (lf 1056893) (lf 1056893))) (node (node (lf 47830836387863) (lf 9371846805035894243374) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949035) (lf 666609712007053320) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 8707773012386257649686) (lf 6241869853) (lf 6241869853)) (lf 3506487)) (node (node (lf 52231030431771) (lf 88520215609352) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 909824986230177800) (lf 516157) (lf 516157)) (node (lf 2056431) (lf 9076599815166644076580) (lf 2056431) (lf 2056431)) (lf 3244411)) (node (node (lf 95119232770189) (lf 1125988427461771284) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 111060070252556) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537855774774) (lf 9076689890457726533674) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6862963498122637312024))) (node (node (node (lf 918828892453732493) (lf 7379508364282998194206) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424759972) (lf 945853789087875122) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 1062930883168206868) (lf 8120901719) (lf 8120901719)) (node (lf 3408145) (lf 135255768875116) (lf 3408145) (lf 3408145))) (node (node (lf 13745439023113) (lf 9371846809433940754486) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 1062927584632881160) (lf 138001260044443) (lf 138001260044443)) (node (lf 6376087631) (lf 7453232287984164061210) (lf 6376087631) (lf 6376087631)) (lf 3342667)) (node (node (lf 270353) (lf 137449758998536) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 1126008766681628680) (lf 2105529) (lf 2105529)) (node (lf 15906480301) (lf 7748542328248197529636) (lf 15906480301) (lf 15906480301)) (lf 5756068777307456864272)) (node (node (lf 61026049777679) (lf 1157516374034399258) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 738668408778031118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153058410180837560) (lf 11945934898) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9372080980121890029592))) (node (node (node (lf 9346855575561) (lf 8043708244528061857822) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322675) (lf 141303216980036) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711884953) (lf 7305649325995941199894) (lf 16711884953) (lf 16711884953)) (lf 3375389)) (node (node (lf 1270064576834273307) (lf 9150566947541339553850) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 801723200399654920) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 108861986488346) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 11678318759) (lf 1157554856002420748) (lf 11678318759) (lf 11678318759)) (node (lf 14362935495) (lf 1108016358136594440) (lf 14362935495) (lf 14362935495)) (node (lf 17114718415) (lf 891803990382641190) (lf 17114718415) (lf 17114718415)) (lf 8043492064049366286352)) (node (node (lf 7010555477762724118670) (lf 1157518573728776228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 945833992576860174) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072701) (lf 135251876560946) (lf 2072701) (lf 2072701)) (lf 9371657643955939688476)))) (node (node (node (node (lf 122889) (lf 7822257242551085383708) (lf 122889) (lf 122889)) (node (lf 16174686377) (lf 945847192018108454) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716114) (lf 6272568606372032331796) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243728959) (lf 15972810820) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1243039680132513813) (lf 7600977387255553949740) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622839) (lf 15973228654) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 9224173760060007530518) (lf 122610245001371) (lf 122610245001371)) (lf 3506479)) (node (node (lf 86322065875085) (lf 9298239996915272777818) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 1062939679260966920) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 7453250307880231714852) (lf 1712289) (lf 1712289)) (lf 3228023)) (node (node (lf 1417261) (lf 1062938032275816462) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8781451896792614846476) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028053) (lf 8781451913285289263146) (lf 139104933028053) (lf 139104933028053)) (lf 9372080975723843518480))) (node (node (node (lf 24740957921293) (lf 9372026939125384740892) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 11409825834) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 93468420816916) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105597) (lf 9076870049835984470086) (lf 2105597) (lf 2105597))) (node (node (lf 3691241495) (lf 8043744282121173909550) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 76970377445384) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 130851950936086) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 105014032031895) (lf 90170758299656) (lf 105014032031895) (lf 105014032031895)) (node (lf 96718788214909369626001440) (lf 1107983372787269640) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2056363) (lf 945846087204765732) (lf 2056363) (lf 2056363)) (lf 3375485)) (node (node (lf 130304007577741) (lf 801729254424723478) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 137448349712396) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204310192311) (lf 9076707904856236048426) (lf 140204310192311) (lf 140204310192311)) (lf 7379517368183718068248))) (node (node (node (lf 43432789811215) (lf 9371765731446508404766) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 1157555958064201778) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 8781559987581718446100) (lf 8120901705) (lf 8120901705)) (lf 3522833)) (node (node (lf 84628054252200188107194376) (lf 9372026953419035902006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150619963546) (lf 765693303332175880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054815) (lf 765696603612069914) (lf 6376054815) (lf 6376054815)) (lf 3227987)) (node (node (lf 1319057) (lf 725164211797442572) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 1071967769371164680) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104127393965) (lf 9224281854147646013476) (lf 139104127393965) (lf 139104127393965)) (lf 5829873768000938803216)) (node (node (lf 97318524510351) (lf 88521021358106) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 90169483231246) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 1125997771565334578) (lf 68727731871803) (lf 68727731871803)) (lf 6641539521041959993372))) (node (node (node (lf 44533509398537) (lf 8855419026968287068190) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 909835987185123398) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 8781388851895389683734) (lf 52232909905947) (lf 52232909905947)) (lf 3359007)) (node (node (lf 120409073901723) (lf 9372026955618059157562) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 10066509832) (lf 16980091067) (lf 16980091067)) (node (lf 1056857) (lf 134150754304026) (lf 1056857) (lf 1056857)) (lf 3473761)) (node (node (lf 22542605918217) (lf 725160913396727822) (lf 22542605918217) (lf 22542605918217)) (node (lf 118761216090310) (lf 6567716507153875517452) (lf 118761216090310) (lf 118761216090310)) (node (lf 1144046262788145326) (lf 8707755006783841157158) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371720687753653223440)) (node (node (lf 8781505959783715618958) (lf 11007172644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823505596499) (lf 1098956382189158414) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672658419804) (lf 13288128580) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 6862963500321660567580)))) (node (node (node (node (lf 188431) (lf 9150422815860589019164) (lf 188431) (lf 188431)) (node (lf 168229171789875) (lf 1071947981584711718) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 8781325800401094754324) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889967) (lf 1099008059235991620) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14295441557) (lf 7379508373079091216430) (lf 14295441557) (lf 14295441557)) (node (lf 12416524441) (lf 17248993398) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 10066886678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227955)) (node (node (lf 8117414157133615939724) (lf 9372081028500401651824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 765703198936973320) (lf 12819325087) (lf 12819325087)) (node (lf 892965) (lf 9224137738959569895460) (lf 892965) (lf 892965)) (lf 3408249)) (node (node (lf 24741897609229) (lf 1125988427059118094) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 945832893065232396) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138555110105300) (lf 909820588183814186) (lf 138555110105300) (lf 138555110105300)) (lf 7379400274593406222360))) (node (node (node (lf 1207006484530069517) (lf 6862963501421172195358) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103915996995749) (lf 1157559256062263338) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 97866467393556) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 135253487173706) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 9372026949020989390894) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001394393243) (lf 666610811518697480) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 9224480004834669281302) (lf 16980353243) (lf 16980353243)) (lf 3522881)) (node (node (lf 122606218043535) (lf 10805084168) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 115454224400392) (lf 1564833) (lf 1564833)) (node (lf 8389533805) (lf 1098968476817063972) (lf 8389533805) (lf 8389533805)) (lf 3473789)) (node (node (lf 6936768500368374268044) (lf 909815645481811990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717255) (lf 6051207674188580175886) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654554370230) (lf 130853293113386) (lf 139654554370230) (lf 139654554370230)) (lf 7822320290746845429784))) (node (node (node (lf 113810124972175) (lf 7896044219945569435678) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 108862456250436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 129752305074196) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 972878685320454292) (lf 9371846811632964010042) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4094124085) (lf 909808493555515400) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 891797393312874522) (lf 14967070927) (lf 14967070927)) (lf 3375445)) (node (node (lf 99517413531813) (lf 801729253753634828) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 1062964968028782600) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 69826572574767) (lf 129753378816036) (lf 69826572574767) (lf 69826572574767)) (lf 7600761199080276983824)) (node (node (lf 105015105904807) (lf 1157540563290570778) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965201) (lf 7305658328797149446158) (lf 7583965201) (lf 7583965201)) (node (lf 17114833147) (lf 9076689894855773044786) (lf 17114833147) (lf 17114833147)) (lf 7526983236581629083676))) (node (node (node (lf 97316511015053) (lf 9372026940224896368670) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925142) (lf 1062958374515998790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 747680006079299606) (lf 50033349713947) (lf 50033349713947)) (lf 3178789)) (node (node (lf 119859250954395) (lf 9371927884122838220872) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992669) (lf 84666958954504) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 747687702660694052) (lf 1827033) (lf 1827033)) (lf 3211631)) (node (node (lf 101716168335525) (lf 738678859104550926) (lf 101716168335525) (lf 101716168335525)) (node (lf 118761216090310) (lf 8781388846397831544844) (lf 118761216090310) (lf 118761216090310)) (node (lf 13577380161132188794928) (lf 115459861659686) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 8855220860888101011472)) (node (node (lf 3288702993) (lf 1157559255659610148) (lf 3288702993) (lf 3288702993)) (node (lf 14631469267) (lf 8707754993589701623822) (lf 14631469267) (lf 14631469267)) (node (lf 114852675792886373586534460) (lf 1107994367903711300) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9371720694350722990108)))) (node (node (node (node (lf 581655) (lf 8043699236229295472668) (lf 581655) (lf 581655)) (node (lf 102266796671155) (lf 1157522972178006058) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311441748167) (lf 6272631656766815633428) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099197104318) (lf 1126034055449444420) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 954862087519273109) (lf 9297996778346138517550) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 33539064422427) (lf 1126029660020228204) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956382669815962) (lf 1125982378402545686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391797)) (node (node (lf 34636696870935) (lf 141303619682337) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 801734195516096520) (lf 17114325175) (lf 17114325175)) (node (lf 1958125) (lf 7748434241857140441124) (lf 1958125) (lf 1958125)) (lf 3506553)) (node (node (lf 90673421238059478307651596) (lf 88520618704916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298815628) (lf 1125976880844406796) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135043461982617780) (lf 1125993373518823466) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7379409281792660979736))) (node (node (node (lf 112711552868493) (lf 8043564129339985739806) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 1157562554597195818) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 891794094777991188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 129756465823826) (lf 3547567) (lf 3547567))) (node (node (lf 117658348617879) (lf 9372026952319524274228) (lf 117658348617879) (lf 117658348617879)) (node (lf 105015911211163) (lf 78069889089544) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 7748371185964799000602) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 1318945) (lf 1318920) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 135247849619464) (lf 1548449) (lf 1548449)) (node (lf 68727060930605) (lf 108862657576996) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 1433647) (lf 1107974029086474262) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 82472901722126) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872528070710125068344) (lf 9224480015829785559082) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9371864807339775852568))) (node (node (node (lf 113261375783055) (lf 9297996769550045495326) (lf 113261375783055) (lf 113261375783055)) (node (lf 101717107859607) (lf 2105412) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 6125057705276382412822) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 50031738724379) (lf 9371873833230728282170) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 1107966880112607240) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1062934181703090202) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 98967590600869) (lf 909815644810723340) (lf 98967590600869) (lf 98967590600869)) (node (lf 1468220762757857351) (lf 16509747208) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1648386740299874350) (lf 137449960325156) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6862900443329807499280)) (node (node (lf 131403384971407) (lf 1125988427864424474) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448465) (lf 97866064740366) (lf 14027448465) (lf 14027448465)) (node (lf 17114816731) (lf 9076707909254282559538) (lf 17114816731) (lf 17114816731)) (lf 8043492070646436053020))) (node (node (node (lf 936845490254913678) (lf 7379535391378320605224) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825639449) (lf 945866983227408458) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 765694404588814358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244331)) (node (node (lf 33537051025429) (lf 9372062994310682837068) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 747687700647411720) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 91270471270436) (lf 1810649) (lf 1810649)) (lf 3342703)) (node (node (lf 1400875) (lf 1157518572252381198) (lf 1400875) (lf 1400875)) (node (lf 181425459003467) (lf 9076545758776975998988) (lf 181425459003467) (lf 181425459003467)) (node (lf 1153054011731607728) (lf 134151559610406) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7822320286348798918672)) (node (node (lf 7583703057) (lf 765703206922960934) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 9224281842053018107918) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664527037) (lf 1071967769371164740) (lf 139104664527037) (lf 139104664527037)) (lf 7600842270470639566876))))) (node (node (node (node (node (lf 1351821) (lf 9371765730346996776988) (lf 1351821) (lf 1351821)) (node (lf 11879686313) (lf 891803996489564198) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 134149948997646) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445872510601273245884) (lf 1071972167417741380) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 46732801155093) (lf 9371765739143089799212) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 1107996569813041226) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 7453286328980669349910) (lf 121510733373595) (lf 121510733373595)) (lf 3457325)) (node (node (lf 85837127663781805736280084) (lf 9372026969911710318676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 909817289648668680) (lf 4228309023) (lf 4228309023)) (node (lf 2105561) (lf 6567806592340562624548) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 11745468587) (lf 909815644944941070) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 801717704049704972) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 7305712387385840779306) (lf 68727597867061) (lf 68727597867061)) (lf 8043708236831480463376))) (node (node (node (lf 40133852274697) (lf 9150566931048665137180) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 1157536166317735978) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068499) (lf 8781397857995132813332) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056889) (lf 130855172161606) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 8043708253324154880046) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949019) (lf 675616911396012040) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 9076707893861119770646) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 52231030431767) (lf 141297176444936) (lf 52231030431767) (lf 52231030431767)) (node (lf 516153) (lf 11945787400) (lf 516153) (lf 516153)) (node (lf 1958091) (lf 9224173767756588924964) (lf 1958091) (lf 1958091)) (lf 3277179)) (node (node (lf 130303739125925) (lf 738678859641421846) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 9076707888363561631756) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204444672215) (lf 9224263843047671382058) (lf 140204444672215) (lf 140204444672215)) (lf 7527046284777389129752))) (node (node (node (lf 1171471) (lf 8043591150937750011934) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1157540564901183538) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 1125981278890917908) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 137454792163436) (lf 3440913) (lf 3440913))) (node (node (lf 31337759301641) (lf 8043699250522946633782) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010609527555859234970) (lf 1107963581577674760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8523604059) (lf 7748380193164053757978) (lf 8523604059) (lf 8523604059)) (lf 3391821)) (node (node (lf 1319071) (lf 725157614727577612) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 945866977925742600) (lf 1450145) (lf 1450145)) (node (lf 139104396091597) (lf 111061680865316) (lf 139104396091597) (lf 139104396091597)) (lf 6346364587667236257808)) (node (node (lf 91277957943850287122137102) (lf 1157518573057687578) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 7305649321597894688782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056315) (lf 1062947375842623538) (lf 2056315) (lf 2056315)) (lf 6198817663272125448220))) (node (node (node (lf 26939175854093) (lf 9371873817837565493278) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 141303619682372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7453223278585886048278) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 1270064576834289691) (lf 9298140900131284402234) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 82467935666184) (lf 12685107381) (lf 12685107381)) (node (lf 778329) (lf 9224263834251578359834) (lf 778329) (lf 778329)) (lf 3375457)) (node (node (lf 12215189671) (lf 1071945231396356108) (lf 12215189671) (lf 12215189671)) (node (lf 14362984647) (lf 1126030756914511880) (lf 14362984647) (lf 14362984647)) (node (lf 17114718383) (lf 11140628518) (lf 17114718383) (lf 17114718383)) (lf 6346436645261274316816)) (node (node (lf 8781505959783715651750) (lf 90170758561828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9530015758) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 137450899849266) (lf 68727732084845) (lf 68727732084845)) (lf 6346436651858344083484)))) (node (node (node (node (lf 188425) (lf 7896044218846057807900) (lf 188425) (lf 188425)) (node (lf 16174686353) (lf 1157540564095877158) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217428) (lf 6567716511551922028564) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 115457138711704186634616894) (lf 16375513156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10537345173) (lf 9371864818334892130348) (lf 10537345173) (lf 10537345173)) (node (lf 12416622761) (lf 17248927854) (lf 12416622761) (lf 12416622761)) (node (lf 120410684874907) (lf 891795194289618966) (lf 120410684874907) (lf 120410684874907)) (lf 3522863)) (node (node (lf 103914386186389) (lf 9372026973210245202010) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341855) (lf 1071946878649925640) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 93469494558756) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3252619)) (node (node (lf 26941055131685) (lf 1071945231530573838) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 9076599801972504543244) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 9076599818465178959914) (lf 139104933028021) (lf 139104933028021)) (lf 5829873772398985314328))) (node (node (node (lf 42333143965709) (lf 6346436652957855711262) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 17248370730) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 8781415872393642328084) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105593) (lf 9224444002425929318470) (lf 2105593) (lf 2105593))) (node (node (lf 5838725143) (lf 8855419035764380090414) (lf 5838725143) (lf 5838725143)) (node (lf 103916399648923) (lf 891789696731021320) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 134150485868566) (lf 8389369885) (lf 8389369885)) (lf 3440961)) (node (node (lf 105014032031887) (lf 91270269943816) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 1125997771565187080) (lf 1564861) (lf 1564861)) (node (lf 1663147) (lf 11006410788) (lf 1663147) (lf 1663147)) (lf 3391869)) (node (node (lf 130304812884133) (lf 88520752922646) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 9003083041655174840332) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654621749462) (lf 9224281857446180896810) (lf 139654621749462) (lf 139654621749462)) (lf 9371765728147973521432))) (node (node (node (lf 43433863553039) (lf 7527109338470707314718) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 1157559256599134258) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 9076707892761608142868) (lf 5973286937) (lf 5973286937)) (lf 3178773)) (node (node (lf 828750302635278484) (lf 9372062982216054931510) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224218816401005428890) (lf 801722100888010760) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604047) (lf 7305676349792728727578) (lf 8523604047) (lf 8523604047)) (lf 3277139)) (node (node (lf 1351717) (lf 1157509776025010188) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1107996566926999560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135039063399170220) (lf 115459727441956) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 6420169578360718196752)) (node (node (lf 97318524477583) (lf 891801247240732698) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 8781388847497343172622) (lf 7583965261) (lf 7583965261)) (node (lf 69827243499579) (lf 7453376416366379712562) (lf 69827243499579) (lf 69827243499579)) (lf 6715326497336932417564))) (node (node (node (lf 82209907429036952849072140) (lf 9150566932148176764958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 945864784204152902) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 9002749780780306956310) (lf 52232909840411) (lf 52232909840411)) (lf 3408159)) (node (node (lf 102265185861787) (lf 8855365006862502707272) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685058221) (lf 1071939182068416520) (lf 12685058221) (lf 12685058221)) (node (lf 729121) (lf 137449289236506) (lf 729121) (lf 729121)) (lf 3490145)) (node (node (lf 10920724719606218145800) (lf 725162012908371982) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118761216090310) (lf 675616914483101708) (lf 118761216090310) (lf 118761216090310)) (node (lf 1974385) (lf 7748542329347709157414) (lf 1974385) (lf 1974385)) (lf 7527055287578597376016)) (node (node (lf 8781505959233624260750) (lf 17248321572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 1107963581578117134) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658419772) (lf 1062958370958917700) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 7527046286976412385308)))) (node (node (node (node (lf 319503) (lf 9297996768450533867548) (lf 319503) (lf 319503)) (node (lf 168229171806259) (lf 1157559255793827878) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 9076473705580984451092) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099734106334) (lf 1126029657402867780) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117110136316053) (lf 7600878309163263246382) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 16778535034) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 1071939182068793366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277107)) (node (node (lf 8117414157133615890572) (lf 9372081032898448162936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 91264028819464) (lf 17114325179) (lf 17114325179)) (node (lf 958533) (lf 801730898189238308) (lf 958533) (lf 958533)) (lf 3424633)) (node (node (lf 59926403964965) (lf 1157509776561881108) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 9395798028) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 138555110105268) (lf 11409063978) (lf 138555110105268) (lf 138555110105268)) (lf 7526974227183351070744))) (node (node (node (lf 10537279629) (lf 7527046288075924013086) (lf 10537279629) (lf 10537279629)) (node (lf 134702859460787) (lf 1107978977626996778) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 8781451901190661357588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 137452510462026) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 9371765743541136310324) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276715) (lf 675618010907656200) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 6567779565245240213530) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 108862456250376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 557064) (lf 2105535) (lf 2105535)) (node (lf 7584194637) (lf 1107975676206022692) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 8707709976289488486564) (lf 10805755926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 6124994650483552600078) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 134151828045866) (lf 2039929) (lf 2039929)) (lf 7896107267041817853976))) (node (node (node (lf 113811198828687) (lf 8043618172535514284062) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107957927) (lf 108860308766788) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 134150351650836) (lf 16711885015) (lf 16711885015)) (lf 3473689)) (node (node (lf 1269787) (lf 8043699252721969889338) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 9932275720) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 909811792090791962) (lf 17114587355) (lf 17114587355)) (lf 3391829)) (node (node (lf 11611218085) (lf 88520081833996) (lf 11611218085) (lf 11611218085)) (node (lf 1630279) (lf 15838576648) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 130852890460196) (lf 62129856700463) (lf 62129856700463)) (lf 8043483056850111528976)) (node (node (lf 96218744414351) (lf 10805788698) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 91268994875406) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140411) (lf 9224263847445717893170) (lf 140204713140411) (lf 140204713140411)) (lf 7600770212876601507868))) (node (node (node (lf 114908697059469) (lf 8043555127638289121320) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 1071965573770756166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694811) (lf 7453232285785140805654) (lf 67626072694811) (lf 67626072694811)) (lf 3424553)) (node (node (lf 119859250970779) (lf 9372026963314640552008) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091053) (lf 891797393312530440) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 7305658340891777351716) (lf 1827025) (lf 1827025)) (lf 3260783)) (node (node (lf 828759099802173604) (lf 747686058359308302) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14497218761) (lf 9076536751577721241612) (lf 14497218761) (lf 14497218761)) (node (lf 132507192107217) (lf 9224317884044176670758) (lf 132507192107217) (lf 132507192107217)) (lf 9371729694952907980816)) (node (node (lf 7583703085) (lf 1157560355171254308) (lf 7583703085) (lf 7583703085)) (node (lf 14631485651) (lf 111060204470286) (lf 14631485651) (lf 14631485651)) (node (lf 139105067245805) (lf 1126008766681628740) (lf 139105067245805) (lf 139105067245805)) (lf 6862972507520915324956)))) (node (node (node (node (lf 581671) (lf 9371864809538799108124) (lf 581671) (lf 581671)) (node (lf 12215287987) (lf 93469293445162) (lf 12215287987) (lf 12215287987)) (node (lf 119311441748119) (lf 9076536755975767752724) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881518900173848766) (lf 1126035154961088580) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1237015) (lf 9371783754641110941742) (lf 1237015) (lf 1237015)) (node (lf 67624059232283) (lf 1126030759531855982) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 108861718052886) (lf 6241869909) (lf 6241869909)) (lf 3424565)) (node (node (lf 52228882915351) (lf 137449759055994) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 93463052107784) (lf 12819226783) (lf 12819226783)) (node (lf 2056429) (lf 97867541135396) (lf 2056429) (lf 2056429)) (lf 3539321)) (node (node (lf 90673421238059478307602444) (lf 909815645347594260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 7453376395475658784780) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7453376411968333201450) (lf 2023543) (lf 2023543)) (lf 7526983234382605828120))) (node (node (node (lf 11611119757) (lf 8855220868584682405918) (lf 11611119757) (lf 11611119757)) (node (lf 134702859460773) (lf 141299190104114) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 909808493555908628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 134154512400466) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419859607) (lf 9372080995515052818484) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610971) (lf 891790796242665480) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353229) (lf 90170288537626) (lf 16980353229) (lf 16980353229)) (lf 3244363)) (node (node (lf 270367) (lf 2105352) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 137447141310472) (lf 2105533) (lf 2105533)) (node (lf 62129722466349) (lf 8781541981979301953572) (lf 62129722466349) (lf 62129722466349)) (lf 3408255)) (node (node (lf 25841409253391) (lf 1125988427595989014) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 8707538820807587446798) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554777) (lf 891810587452407858) (lf 136905775554777) (lf 136905775554777)) (lf 8043744270026546003992))) (node (node (node (lf 927837191354318991) (lf 9371783745845017919518) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802102669479) (lf 129753177489476) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 6272631657866327261206) (lf 14564368537) (lf 14564368537)) (lf 3277083)) (node (node (lf 50031738740763) (lf 8043735281518988918842) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 1125981278890524680) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1071941381092048922) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 1368103) (lf 10805673996) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 16778215432) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735759) (lf 9003074047650059616292) (lf 140203907735759) (lf 140203907735759)) (lf 7379409277394614468624)) (node (node (lf 105015105872015) (lf 1157562553523453978) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 8707664921597154050062) (lf 14027432137) (lf 14027432137)) (node (lf 17114816699) (lf 9224281861844227407922) (lf 17114816699) (lf 17114816699)) (lf 8855148809891132719132))) (node (node (node (lf 936845490254913676) (lf 8043618178033072422952) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639541) (lf 1157540566511796298) (lf 8120639541) (lf 8120639541)) (node (lf 104576584816600607743361050) (lf 7305676347593705472022) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260715)) (node (node (lf 51129237069845) (lf 9372081008709192351820) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 765702099425329160) (lf 4228341807) (lf 4228341807)) (node (lf 1810641) (lf 8781397866791225835556) (lf 1810641) (lf 1810641)) (lf 3408241)) (node (node (lf 163830319906859) (lf 801729253887852558) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 9224119711366920847372) (lf 181425459019851) (lf 181425459019851)) (node (lf 1153054011597390000) (lf 135251071254566) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7896107262643771342864)) (node (node (lf 11879702701) (lf 1157518573862993958) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 115458251046926) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664395965) (lf 1107996566926999620) (lf 139104664395965) (lf 139104664395965)) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1351829) (lf 7527109337371195686940) (lf 1351829) (lf 1351829)) (node (lf 11879686289) (lf 909818394999078950) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785941) (lf 137448483930126) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089087) (lf 1126015363751493700) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 7527109346167288709164) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 1157555960211685458) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 97866601611286) (lf 122610245066955) (lf 122610245066955)) (lf 3408175)) (node (node (lf 85837127663781805736280076) (lf 9372081013107238862932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 945846087204503560) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 765702101170208804) (lf 1777825) (lf 1777825)) (lf 3539313)) (node (node (lf 12550791339) (lf 945844441963970574) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 7305712370893166362636) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 7453286339975785627690) (lf 66528305913909) (lf 66528305913909)) (lf 9371873810140984098832))) (node (node (node (lf 40134926082057) (lf 9298140883638609985564) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 945849391041364010) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 6567806583544469602324) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056881) (lf 134153707094086) (lf 1056881) (lf 1056881))) (node (node (lf 5838675991) (lf 9150512897748741242926) (lf 5838675991) (lf 5838675991)) (node (lf 67623924883483) (lf 738667307118723080) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 115458787917846) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 88520752545800) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 1062947375842476040) (lf 516145) (lf 516145)) (node (lf 1958059) (lf 891802890871013412) (lf 1958059) (lf 1958059)) (lf 3309947)) (node (node (lf 130303739125901) (lf 747686058896179222) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 129751768203276) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672183) (lf 111062083518506) (lf 140204444672183) (lf 140204444672183)) (lf 7600842268271616311320))) (node (node (node (lf 3154255887) (lf 6863008537417445982238) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424645268) (lf 17248436274) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 108861583835156) (lf 8120901717) (lf 8120901717)) (node (lf 3457297) (lf 137455329034356) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 9371864823832450269238) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 675621309442588680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087583) (lf 91269800181786) (lf 6376087583) (lf 6376087583)) (lf 3162451)) (node (node (lf 1319069) (lf 1157506477490077708) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 13556596744) (lf 2105521) (lf 2105521)) (node (lf 139104396091565) (lf 8781559996377811468324) (lf 139104396091565) (lf 139104396091565)) (lf 7379382255796850196496)) (node (node (lf 91277957943849737030778894) (lf 801729254693158938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 7453223274187839537166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69827377979483) (lf 1071954575231582258) (lf 69827377979483) (lf 69827377979483)) (lf 6346391615862070296604))) (node (node (node (lf 26939175854089) (lf 8043735266125826129950) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 141303753916484) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 90170020102166) (lf 51133398212635) (lf 51133398212635)) (lf 3473693)) (node (node (lf 120407194837147) (lf 9371927876426256826426) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 891795194289242120) (lf 12685107373) (lf 12685107373)) (node (lf 778321) (lf 111061009776666) (lf 778321) (lf 778321)) (lf 3408225)) (node (node (lf 12215238823) (lf 1157559254048997388) (lf 12215238823) (lf 12215238823)) (node (lf 1646665) (lf 1126035154961088520) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 1071947978161815590) (lf 16040714415) (lf 16040714415)) (lf 6420241635954756255760)) (node (node (lf 8781442908838841073806) (lf 891802896977936420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 185823237144659) (lf 1062927584633323534) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727732084797) (lf 909835981346619460) (lf 68727732084797) (lf 68727732084797)) (lf 7379454319987958022172)))) (node (node (node (node (lf 319497) (lf 8043618171436002656284) (lf 319497) (lf 319497)) (node (lf 1466419) (lf 17248337958) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716052) (lf 7453160227091591118868) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 115457138711704186097745982) (lf 16509747268) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117108525703317) (lf 9372026947921477763116) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 16375881844) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 909809593067536406) (lf 138003407855771) (lf 138003407855771)) (lf 3162419)) (node (node (lf 121506572230797) (lf 9372063002007264231514) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 1107975676205760520) (lf 12819325111) (lf 12819325111)) (node (lf 958573) (lf 8781415881189735350308) (lf 958573) (lf 958573)) (lf 3309943)) (node (node (lf 26941055131661) (lf 1157559254183215118) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 891789696731480076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641074869) (lf 9224173771055123808298) (lf 136905641074869) (lf 136905641074869)) (lf 6346382606463792283672))) (node (node (node (lf 42334217707533) (lf 7379454321087469649950) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 1157554858015686698) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 801722102096216084) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105585) (lf 129755928952906) (lf 2105585) (lf 2105585))) (node (node (lf 47832447049751) (lf 9298140893534214635566) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 9395339272) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 135249997512726) (lf 14832853205) (lf 14832853205)) (lf 3473729)) (node (node (lf 122606218076303) (lf 93469293232136) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 108856349327368) (lf 1564857) (lf 1564857)) (node (lf 1126030764565676202) (lf 1062939679261229092) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3416479)) (node (node (lf 130303739076749) (lf 891801246972297238) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 9076870017950147264524) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654621749430) (lf 115460130095146) (lf 139654621749430) (lf 139654621749430)) (lf 7379535382582227583000))) (node (node (node (lf 43433863667727) (lf 7600896314765679738910) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 1157562555134066738) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 9224281845351552991252) (lf 8120901657) (lf 8120901657)) (lf 3293461)) (node (node (lf 7969822190145161576596) (lf 9372080996614564446262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 81368424022024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523603999) (lf 801725400631099418) (lf 8523603999) (lf 8523603999)) (lf 3293523)) (node (node (lf 3557138469) (lf 747686058225090572) (lf 3557138469) (lf 3557138469)) (node (lf 5167980613) (lf 1126010965704917000) (lf 5167980613) (lf 5167980613)) (node (lf 1957999) (lf 8707809048879858073636) (lf 1957999) (lf 1957999)) (lf 6862891436130552741904)) (node (node (lf 131403519221927) (lf 909815645750247450) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 9076536752677232869390) (lf 5436448785) (lf 5436448785)) (node (lf 1702428837122097210) (lf 108863597101106) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 6862900449926877265948))) (node (node (node (lf 82209907429036952849072136) (lf 9298140884738121613342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 13288874054) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626341195803) (lf 9076536757075279380502) (lf 67626341195803) (lf 67626341195803)) (lf 3490079)) (node (node (lf 119857371906203) (lf 9298086864632337252424) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058205) (lf 1107967979624251400) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 6272640672762163413028) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 10920724719606218129416) (lf 1157507577135939598) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13960290502) (lf 82472767504396) (lf 13960290502) (lf 13960290502)) (node (lf 111225898279995991998988336) (lf 111061815083046) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7600842263873569800208)) (node (node (lf 3288719405) (lf 1062939682818326564) (lf 3288719405) (lf 3288719405)) (node (lf 119861130461395) (lf 1125977980356034574) (lf 119861130461395) (lf 119861130461395)) (node (lf 114852675792889672658288700) (lf 1071965570347876420) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043555121041219354652)))) (node (node (node (node (lf 581647) (lf 9371783744745506291740) (lf 581647) (lf 581647)) (node (lf 102816619602099) (lf 1125991177113255974) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003799) (lf 6567734525950431543316) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099734106302) (lf 1108016358136594500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136348821) (lf 9371765740242601426990) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 17249026170) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 1098960780235669526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309875)) (node (node (lf 1302559) (lf 88520216551438) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 909818389160312840) (lf 12819292335) (lf 12819292335)) (node (lf 958501) (lf 7305712384087305895972) (lf 958501) (lf 958501)) (lf 3449251)) (node (node (lf 33538124898317) (lf 738678859507204116) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 1071933684510654476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355885252788) (lf 1071950177185071146) (lf 136355885252788) (lf 136355885252788)) (lf 8043483061248158040088))) (node (node (node (lf 11611021453) (lf 8043555122140730982430) (lf 11611021453) (lf 11611021453)) (node (lf 134702322573477) (lf 1157560355573907498) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 9076599806370551054356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 9003083075740035301450) (lf 3482023) (lf 3482023))) (node (node (lf 118209782210711) (lf 8043618184630142189620) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276699) (lf 738668406630367240) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 738675005847797786) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 111061479538696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 129749620391944) (lf 1548473) (lf 1548473)) (node (lf 7584194605) (lf 1125990074983940132) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 8707709976289488486540) (lf 17248206870) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 675618013994729486) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955258445950812216) (lf 135251339690026) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043681219631762702360))) (node (node (node (lf 95668115996815) (lf 8855274911780210950174) (lf 95668115996815) (lf 95668115996815)) (node (lf 101717107957911) (lf 111061479538756) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 137448886583316) (lf 14564384921) (lf 14564384921)) (lf 3490073)) (node (node (lf 32437673631771) (lf 8043708259921224646714) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 1062930883167813640) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 945840589646626842) (lf 14967070879) (lf 14967070879)) (lf 3424597)) (node (node (lf 12148088997) (lf 891801246301208588) (lf 12148088997) (lf 12148088997)) (node (lf 5302198343) (lf 15972810760) (lf 5302198343) (lf 5302198343)) (node (lf 69826438094895) (lf 134151425392676) (lf 69826438094895) (lf 69826438094895)) (lf 9371648630159615164432)) (node (node (lf 131403384971431) (lf 1062938033081122842) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448521) (lf 765690006542303246) (lf 14027448521) (lf 14027448521)) (node (lf 16980599003) (lf 111062620389426) (lf 16980599003) (lf 16980599003)) (lf 7822131141761518780444))) (node (node (node (lf 792721505079378060) (lf 7379508369780556333096) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825655861) (lf 1157559257941311558) (lf 3825655861) (lf 3825655861)) (node (lf 67626072629275) (lf 91269531746326) (lf 67626072629275) (lf 67626072629275)) (lf 3457321)) (node (node (lf 1286173) (lf 9372081006510169096264) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 10334978056) (lf 16980091037) (lf 16980091037)) (node (lf 2105567) (lf 7453232293481722200100) (lf 2105567) (lf 2105567)) (lf 3285391)) (node (node (lf 101166882300070) (lf 1157516373229092878) (lf 101166882300070) (lf 101166882300070)) (node (lf 1663051) (lf 91268860657676) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837104) (lf 129753513033766) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9371765723749927010320)) (node (node (lf 3288670225) (lf 1125990077601628196) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 8707773007988211138574) (lf 1744981) (lf 1744981)) (node (lf 139105067245757) (lf 945866977925742660) (lf 139105067245757) (lf 139105067245757)) (lf 7379481341585722294300)))) (node (node (node (node (lf 1677860873) (lf 8043735265026314502172) (lf 1677860873) (lf 1677860873)) (node (lf 12483723443) (lf 141298653233194) (lf 12483723443) (lf 12483723443)) (node (lf 119311441649815) (lf 7305658332095684329492) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105473) (lf 111063962566726) (lf 2105473) (lf 2105473))) (node (node (lf 2080579607) (lf 7600959373956556062766) (lf 2080579607) (lf 2080579607)) (node (lf 67624193450011) (lf 1157560360539963508) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 8781541974282720559126) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 34636696870927) (lf 88520081375240) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 11408850952) (lf 17114325167) (lf 17114325167)) (node (lf 1941707) (lf 8707664933691781955620) (lf 1941707) (lf 1941707)) (lf 3187075)) (node (node (lf 97318390292645) (lf 1062938032678469652) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 108861046964236) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 108863060230186) (lf 69827109511223) (lf 69827109511223)) (lf 8043492068447412797464))) (node (node (node (lf 13758734477) (lf 9371729702649489375262) (lf 13758734477) (lf 13758734477)) (node (lf 134702322458773) (lf 891810593559330866) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 945837291111743508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 130857722298476) (lf 3293453) (lf 3293453))) (node (node (lf 117659959230615) (lf 8043618185729653817398) (lf 117659959230615) (lf 117659959230615)) (node (lf 102816351084699) (lf 909805195020582920) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 8707601877799440515098) (lf 16980353181) (lf 16980353181)) (lf 3260747)) (node (node (lf 270365) (lf 129753177489416) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 909835981346619400) (lf 1515697) (lf 1515697)) (node (lf 7315497005) (lf 9076689887159191650340) (lf 7315497005) (lf 7315497005)) (lf 3506559)) (node (node (lf 61026049810471) (lf 738678859909857306) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 6272631653468280750094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812229816) (lf 909824986230325298) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371927857734559154200))) (node (node (node (lf 113261375897743) (lf 7600977379558972555294) (lf 113261375897743) (lf 113261375897743)) (node (lf 105015642841255) (lf 141303082745924) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 6567779563046216957974) (lf 16711885001) (lf 16711885001)) (lf 3293467)) (node (node (lf 1270046982769180699) (lf 8043744288718243676218) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094009373) (lf 738672804676943880) (lf 4094009373) (lf 4094009373)) (node (lf 17114587343) (lf 1107970178647883802) (lf 17114587343) (lf 17114587343)) (lf 3539287)) (node (node (lf 100617059377319) (lf 17248124940) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570236615) (lf 1099008059235991560) (lf 117661570236615) (lf 117661570236615)) (node (lf 140203907735727) (lf 9224434976534976888868) (lf 140203907735727) (lf 140203907735727)) (lf 7526983229984559317008)) (node (node (lf 131404458746023) (lf 747687708901818404) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948553) (lf 891790796243107854) (lf 16174948553) (lf 16174948553)) (node (lf 16846119099) (lf 129754318340146) (lf 16846119099) (lf 16846119099)) (lf 9150296715071022415900))) (node (node (node (lf 1220629) (lf 9372026945722454507560) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 13557309514) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 93468555034646) (lf 121510733439179) (lf 121510733439179)) (lf 3309867)) (node (node (lf 33537051025421) (lf 9298140911126400680014) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 801730896981164040) (lf 4228341791) (lf 4228341791)) (node (lf 2105565) (lf 9002758795676143108132) (lf 2105565) (lf 2105565)) (lf 3441009)) (node (node (lf 163831125213227) (lf 88520216051726) (lf 163831125213227) (lf 163831125213227)) (node (lf 13893214411) (lf 7305676342096147333132) (lf 13893214411) (lf 13893214411)) (node (lf 2007157) (lf 137450094542886) (lf 2007157) (lf 2007157)) (lf 8043681215233716191248)) (node (node (lf 11879702697) (lf 801732003941990438) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 8707809036785230168078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445872513900345131196) (lf 1126010965704917060) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 11007066252) (lf 7600896313666168111132) (lf 11007066252) (lf 11007066252)) (node (lf 11879653521) (lf 1157536166049300518) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319253) (lf 9224434964440348983310) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827243729007) (lf 15838576708) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1243039680132481045) (lf 8043618180232095678508) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639129) (lf 17248911468) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 8781451902290172985366) (lf 122610245066907) (lf 122610245066907)) (lf 3457327)) (node (node (lf 85837127663781805736230924) (lf 9372026971011221946454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 11006148616) (lf 4228243487) (lf 4228243487)) (node (lf 2105553) (lf 7305676355290286866468) (lf 2105553) (lf 2105553)) (lf 3211639)) (node (node (lf 102266259734699) (lf 10805690382) (lf 102266259734699) (lf 102266259734699)) (node (lf 42336231399437) (lf 97865930522636) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 97867943788586) (lf 68727329169461) (lf 68727329169461)) (lf 9372026932528314974224))) (node (node (node (lf 1155085) (lf 9371927859933582409756) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 1157540564364312618) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7453250299084138692628) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105599) (lf 137452242026566) (lf 2105599) (lf 2105599))) (node (node (lf 47832447000599) (lf 9371873826633658515502) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 765688905285599240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 129752439291926) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 87421577519247) (lf 88521021014024) (lf 87421577519247) (lf 87421577519247)) (node (lf 1056831) (lf 1071954575231434760) (lf 1056831) (lf 1056831)) (node (lf 2056395) (lf 909817289648930852) (lf 2056395) (lf 2056395)) (lf 3342715)) (node (node (lf 130304007577765) (lf 765700457405693974) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 134149814779916) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775308983) (lf 8781559999676346351658) (lf 136905775308983) (lf 136905775308983)) (lf 7379508360984463310872))) (node (node (node (lf 25840603766799) (lf 8043600158137004769310) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 1071954578654478386) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 111060607123476) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 9371900852629469298742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 738671705165299720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604055) (lf 9224119719063502241818) (lf 8523604055) (lf 8523604055)) (lf 3195219)) (node (node (lf 1319065) (lf 1157507577001721868) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 1062960569982205960) (lf 2105505) (lf 2105505)) (node (lf 132507057627309) (lf 9076707901557701165092) (lf 132507057627309) (lf 132507057627309)) (lf 7526956208386795044880)) (node (node (lf 97318524510375) (lf 1157522971104264218) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465229) (lf 7748371179367729233934) (lf 5436465229) (lf 5436465229)) (node (lf 69827377979451) (lf 1107983372787417138) (lf 69827377979451) (lf 69827377979451)) (lf 6420178592157042720796))) (node (node (node (lf 44531361882121) (lf 8043744273325080887326) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418967) (lf 137449758998596) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978075) (lf 8707601875600417259542) (lf 67626206978075) (lf 67626206978075)) (lf 3490077)) (node (node (lf 120409073885339) (lf 9298239979323086733370) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 909809593067159560) (lf 12685107357) (lf 12685107357)) (node (lf 761945) (lf 129752707727386) (lf 761945) (lf 761945)) (lf 3440993)) (node (node (lf 1384489) (lf 1125988426924900364) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 6051171644292049518604) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773255855) (lf 108862791794726) (lf 140203773255855) (lf 140203773255855)) (lf 7600833256674315042832)) (node (node (lf 8781505959783715651726) (lf 909817295487451172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 185823505580115) (lf 1071934784022282254) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727732019261) (lf 945864778902454340) (lf 68727732019261) (lf 68727732019261)) (lf 8043537106642709839900)))) (node (node (node (node (lf 581641) (lf 8855274910680699322396) (lf 581641) (lf 581641)) (node (lf 168228903354419) (lf 1062940782329954342) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 82473304375316) (lf 1761367) (lf 1761367)) (node (lf 115457138711701987074490430) (lf 16778215492) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12147957909) (lf 9372080991117006307372) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 17248977012) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 945838390623371286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195187)) (node (node (lf 8117288054694580748428) (lf 9372063014101892137072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 1125990074983677960) (lf 12819325103) (lf 12819325103)) (node (lf 892997) (lf 9076563786369625047076) (lf 892997) (lf 892997)) (lf 3375481)) (node (node (lf 33538124898341) (lf 1157560353694859278) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472298815690) (lf 909804095509397516) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104664330421) (lf 891806189405896746) (lf 139104664330421) (lf 139104664330421)) (lf 6862891440528599253016))) (node (node (node (lf 42334217805837) (lf 8043537107742221467678) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 1071950180607967274) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 7453286327881157722132) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 9371927869829187059758) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 1062926485121237000) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 137449020801046) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 105014031999119) (lf 97867339808776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 111055641018376) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 1071946878650187812) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 130304812884109) (lf 891795198249058326) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 81373390077966) (lf 122609439695047) (lf 122609439695047)) (node (lf 136356019486902) (lf 129753781469226) (lf 136356019486902) (lf 136356019486902)) (lf 8043618169236979400728))) (node (node (node (lf 96217938927759) (lf 7822257243650597011486) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 108856349327393) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 115458653700116) (lf 14564384981) (lf 14564384981)) (lf 3408153)) (node (node (lf 972878685320454294) (lf 8043681238323460374586) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548349) (lf 891794094777597960) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 7305712378589747757082) (lf 14967070935) (lf 14967070935)) (lf 3342675)) (node (node (lf 1315079681447624741) (lf 765700456734605324) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5704884293) (lf 14093533192) (lf 5704884293) (lf 5704884293)) (node (lf 69826572574799) (lf 9224317882944665042980) (lf 69826572574799) (lf 69826572574799)) (lf 7379400270195359711248)) (node (node (lf 131403519221903) (lf 1157536165243994138) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 9224110705267177717774) (lf 7583965257) (lf 7583965257)) (node (lf 1702429936633724986) (lf 8781541989675883348018) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7379409283991684235292))) (node (node (node (lf 82209907429036952849055752) (lf 9371927861033094037534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925158) (lf 17248600134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 9224110709665224228886) (lf 67626072694859) (lf 67626072694859)) (lf 3522847)) (node (node (lf 981886983952629915) (lf 9371873840927309676616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091061) (lf 1125982378402168840) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 6567788577942053109796) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 97318121824421) (lf 725164211931660302) (lf 97318121824421) (lf 97318121824421)) (node (lf 14497161414) (lf 6125012663782550487052) (lf 14497161414) (lf 14497161414)) (node (lf 13577380161132323012656) (lf 9224281855247157641254) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8043564121643404345360)) (node (node (lf 3288719377) (lf 1157554857613033508) (lf 3288719377) (lf 3288719377)) (node (lf 14363033811) (lf 108861181181966) (lf 14363033811) (lf 14363033811)) (node (lf 114852675792889672121417788) (lf 1098987168514752580) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9297933718055750565916)))) (node (node (node (node (lf 319511) (lf 7600977378459460927516) (lf 319511) (lf 319511)) (node (lf 102266796671155) (lf 801734202965245994) (lf 102266796671155) (lf 102266796671155)) (node (lf 103367511432038939215151126) (lf 6125057704176870785044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 1126030756914511940) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14295670933) (lf 8043618181331607306286) (lf 14295670933) (lf 14295670933)) (node (lf 1531963) (lf 1157559260491448428) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1107967979624628246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326259)) (node (node (lf 17044242358287) (lf 88520619204628) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 11140382728) (lf 12819292319) (lf 12819292319)) (node (lf 565285) (lf 7453286336677250744356) (lf 565285) (lf 565285)) (lf 3473785)) (node (node (lf 59926403964941) (lf 1157515274120101908) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 1107962482066489356) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 138554908508340) (lf 1107978974740906026) (lf 138554908508340) (lf 138554908508340)) (lf 6862900447727854010392))) (node (node (node (lf 13758505101) (lf 7600842271570151194654) (lf 13758505101) (lf 13758505101)) (node (lf 134702322573461) (lf 1125993376136511530) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 9224173758960495902740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 9076897073632771997770) (lf 3514795) (lf 3514795))) (node (node (lf 100066162573463) (lf 9371864822732938641460) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001528610995) (lf 747675606019325960) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980353237) (lf 7453223280784909303834) (lf 16980353237) (lf 16980353237)) (lf 3211591)) (node (node (lf 8191210140627843072142) (lf 115459526115336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 130849266237448) (lf 1548465) (lf 1548465)) (node (lf 68727060930637) (lf 7748524313849688014884) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)) (node (node (lf 8707709976289488437388) (lf 1062938032812687382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717199) (lf 7305586271203111387150) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872528070710259286072) (lf 137450362978346) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043699234030272217112))) (node (node (node (lf 113260302041231) (lf 9150422816960100646942) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802102669491) (lf 1318980) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368585) (lf 84672461881366) (lf 14564368585) (lf 14564368585)) (lf 3522841)) (node (node (lf 50029859676187) (lf 9298086856935755857978) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 1071938082556772360) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 10335322138) (lf 14967038159) (lf 14967038159)) (lf 3490133)) (node (node (lf 12148121765) (lf 891789700690919436) (lf 12148121765) (lf 12148121765)) (node (lf 5839118407) (lf 16375513096) (lf 5839118407) (lf 5839118407)) (node (lf 1648379043718479918) (lf 135250937036836) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6346391609265000529936)) (node (node (lf 105015105904783) (lf 1157559254988521498) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948559) (lf 93468018163726) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 8781560004074392862770) (lf 139105067032763) (lf 139105067032763)) (lf 7895918118056491204636))) (node (node (node (lf 7674638256168252850316) (lf 9371765736944066543656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 1126008769299300422) (lf 3825655833) (lf 3825655833)) (node (lf 104575551798932480008470554) (lf 6567806584643981230102) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3195179)) (node (node (lf 15944730714125) (lf 9372026965513663807564) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 1062934181702746120) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826977) (lf 7748380198661611896868) (lf 1826977) (lf 1826977)) (lf 3309935)) (node (node (lf 101166882300068) (lf 765700456868823054) (lf 101166882300068) (lf 101166882300068)) (node (lf 181424653697099) (lf 8781397853597086302220) (lf 181424653697099) (lf 181424653697099)) (node (lf 9445818464107209818288) (lf 130853024677926) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 8043618164838932889616)) (node (node (lf 7583703081) (lf 1157562554194542628) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 9076707889463073259534) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067180221) (lf 13556596804) (lf 139105067180221) (lf 139105067180221)) (lf 7527055294175667142684)))) (node (node (node (node (lf 2751602697) (lf 8043744272225569259548) (lf 2751602697) (lf 2751602697)) (node (lf 12483739827) (lf 891806195512819754) (lf 12483739827) (lf 12483739827)) (node (lf 135804250415255) (lf 91269397528596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056895) (lf 115462009143366) (lf 1056895) (lf 1056895))) (node (node (lf 30238650343447) (lf 8855337970971087274030) (lf 30238650343447) (lf 30238650343447)) (node (lf 32439015923739) (lf 1157562559563251828) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 111060741341206) (lf 8389369947) (lf 8389369947)) (lf 3408183)) (node (node (lf 52228882915343) (lf 141296639508488) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 97861098684424) (lf 17114325151) (lf 17114325151)) (node (lf 1941675) (lf 8781451909986754379812) (lf 1941675) (lf 1941675)) (lf 3219847)) (node (node (lf 103915460059301) (lf 1157559254585868308) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 8781541968785162420236) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684412239320891446) (lf 8781541985277836836906) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7379454317788934766616))) (node (node (node (lf 112711552966797) (lf 6862999530218191224862) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 909824992068845618) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401685) (lf 9932668948) (lf 5973401685) (lf 5973401685)) (node (lf 3375377) (lf 134156257230956) (lf 3375377) (lf 3375377))) (node (node (lf 117659959279767) (lf 9371783759039157452854) (lf 117659959279767) (lf 117659959279767)) (node (lf 138001260109979) (lf 9529573384) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087639) (lf 9224110711864247484442) (lf 6376087639) (lf 6376087639)) (lf 3293515)) (node (node (lf 270361) (lf 141303619682312) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 13288128520) (lf 1515681) (lf 1515681)) (node (lf 68726792233005) (lf 9224263839749136498724) (lf 68726792233005) (lf 68726792233005)) (lf 3539327)) (node (node (lf 61026049810447) (lf 747686059164614682) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 6567779558648170446862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410315055288) (lf 945853783786160178) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9372026936926361485336))) (node (node (node (lf 1187857) (lf 8043699237328807100446) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 130852689133636) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 738672806824542230) (lf 14564270233) (lf 14564270233)) (lf 3326235)) (node (node (lf 1270064574955225115) (lf 8855419042361449857082) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107757) (lf 747680004065902600) (lf 8389107757) (lf 8389107757)) (node (lf 14966972575) (lf 1125984577425801242) (lf 14966972575) (lf 14966972575)) (lf 3359067)) (node (node (lf 100067236446375) (lf 1062938032141598732) (lf 100067236446375) (lf 100067236446375)) (node (lf 13826064583) (lf 1108015258624950280) (lf 13826064583) (lf 13826064583)) (node (lf 132507191861423) (lf 93469628776486) (lf 132507191861423) (lf 132507191861423)) (lf 7600770206279531741200)) (node (node (lf 131403384938639) (lf 1157516374705487908) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 909805195021025294) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 134152364916786) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9297870667660967264284))) (node (node (node (lf 29139004497941) (lf 9372080988917983051816) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 17248632906) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 8707628897198181531670) (lf 138003542139091) (lf 138003542139091)) (lf 3326251)) (node (node (lf 51129237069837) (lf 9371927887421373104206) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 90164517175304) (lf 8523341883) (lf 8523341883)) (node (lf 1810593) (lf 9076545771971115532324) (lf 1810593) (lf 1810593)) (lf 3457393)) (node (node (lf 163831125229611) (lf 141296774184974) (lf 163831125229611) (lf 163831125229611)) (node (lf 14698537163) (lf 93467883945996) (lf 14698537163) (lf 14698537163)) (node (lf 8389599349) (lf 9224434977634488516646) (lf 8389599349) (lf 8389599349)) (lf 7600977371862391160848)) (node (node (lf 11879702673) (lf 91270270189606) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 129751902421006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445872513900345000124) (lf 14093533252) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6863008536317934354460))))))
set_option maxRecDepth 524288 in
private def p22537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d437486ad0dfa18cc32886fb0c621a0433183cb02122a5c2c188b305be02343d58281027e00f422483410676066c0a5824500fa02540628123100500e6313862d1192042431488cd0072292a01fc07d081900e6313862b119602343d58281027e1fbc46084490c5a23241e781050afe009c01f803910061dd40fc8a450c82190c32286310c6618d433186510d5a1ba409180c68aff04241a5c50709fa0e62082c627011a1eac3f788c1004615fc3ba408d807a189c31588cb0fde230422481090c52233430e834506760d2c389884900fa024c04688b310060b6c13d85b9020a1c440db863102961a62424c3cb007a140c27e840c8e270f2c01e86270c56232c31488cd0a0613f42c188b3012610321a5c6270c5a2324084862906962332082c0270c4e18b4464862b11961fbc46084490c52233430e8731020a14dc3ba803911890f2e2be86270c5a232431588cb0fde230422481090c52233428384fd150e14e429b8883118a0e640138039007e1dd4401810504fe09ec43b83cb11650d2e4418539150d00f631388c709fa141c08486270c52233431688c90fde23041a588c507322a1c29c803d11050d2e29b834b14b904163148627119a0b84255862d11920f440fc81410c56232c30e83470b721c4438986310c66198c32186e7020a01ac27680d3023e010c75a88488247026c3148627119a187427a8347066612ac17084ed020a0ca409180d302662122522c02700721dd40a08a449497231429b8a86948b0f440374a1388ea29ea4f8c07b0ee9265e0fc83d10ae122fe16d85f08e630b8425585b90be21c4432bc72d0e5515fe2838347068a00e403d43cb82a227ac28b8a5883ef18e432b4109821229141a086270a0e140c1a3834501a205dc1b9893b14261eaa084c6270c56232c31488cd0afe0424522851b0a3e1cc472d88be821327c4522851d0a5e189c315862d119218a4466861d0a0e13f41a3833b0226200c25582e10be21cac31886fb021216444cb854b118a05441e5887703ee15c24f8ca450c4e18ac4658629119a22cc2c9858313e20422522c005149522fe313833306760b1445f8a4514560a8454a4a4b8002147428f8a2d8c5a18a428384fd068a0cec0d883910a95284e460802510ed27c6000873093df2a7c51882a114951cc6013852f0c4e18ac465862d119218a4466861d0a0613f44f7814b035a220c0f982df03361a0c2068635118e1cc42c084a50be127be313862b119618a4466834106760914459858313e2267c112821b149524fe5168961032227ba48cc62d0c52141c27e854b0a3a0e42084c627067613f41a381131006267c0848ec3123104260848a750c4e141c281893f14c60dac1b388c0821304244b2862709fa0cec1a381111006141c1a2807b1d821dd401588c507220ecc02c81d31425042631384fd068e0d0419d8109133e044c4018ec313e2091448c88b3044a292c15e82169d87189c28183470682397c46380d101021eaa48cca3112ca189c1a2833b1d8627c2084c0d30c4e18b44648629119a246430e8345067601f4084880309560b8408186670c6e1ccc2f8852f0a72220c762c005036d0426313810901161eac3138507068e0d141a08005127e01ec3ba802102ee21da761c1b10322220a760c98d0c4e141c1a38345127e01e403087749427189c28184fd068e0d0419d8a13000a397c00180d1133e044c46387ab0102200a509ca130c4e0d141a089f1127e05cc0b488769d7f0afc10f4ebd8542398a75dc2bf01d53ae609380ec9d6f19e436447ef8a0e140c1b9430188de0f9a13ac30104ea0ca23f4c7e905ae0b4c3f747e98fd20b7c4094ea79d4e041a75ac33309ea04d2752c4ed1d4a0ffa34cc69904593ace0fe815d02e93ac60a282e7061a0d22757c1fb03693a5e3168e96932f12d41c8457b8c5a15ea4cac997132a0d22756c6a906513aae15082128ddf18e43774ea98c661c4a753c4ed0cc61cb43724ea58dca1b4e39686d28dd718dc37584ec8e6f1ce439b4d4f9a9e11c46a44ea38e5a1a62750c45d0b7d3a7e1f38e9d81c61c2e36486598e16196274dc2a31b013a6627c83729d2f0f742bd4e95856e3a4e12e821e93ef080c1758151036127d64fa89f706913a460a380cf0a060d22747c15102ed1a6e38a869a8483054417582409d1b0bac10183488197051c0654a1788ae0f6c1b949fb9432285c1a449f993f227ec1a44e8b861a0b0a744c65b1d0f1bd433d4e8586ee395c0be40cf828e033a741c3791d031aec3644e7f8cba39f637087248d471ce4351460f8c3e183a73dc62109560ca408386a90e5a198a73cc6250ade39de19486ff0e021ab273ac6c90e431c2c39046d98e721b62739ce5706f139c60de81c112f118be317867e9cdf0dec736ce5702fd1aee38586ba8e3b2a3c2898a588c971c743254e6b81ee0382734c4111cc5399e1088e619cc20f9a366c6e10d99399601689608d971bd43654a9d953a144c5324e6387d2084c730c6cd0dc21a5272fc50309fa0014206408981ee0222338c71d0ce1089e11382109cbb1bd43494e5b8c5618a411a85929cb339541bd4e578cfa395637086be9ca718ac31384270b55394614f82129c9f10a41b14e4d873e155a455c62d0c4e22ac457854f06f51ade38f86b68cf31c2c33c4e4b88520fca724c1bd02fd391e54281bd1415) (ReplayFast.packedGroup 6 0x25e049852708820af406983750c52189c316891105c212ac09e88490a0e13f41a2833b00fa040c33086670c7618dc36f873308ee0f8c20481b5111a00141cc8096881318a4313862d12220b84255862b121e187428184fd0a5e17c42be85810812240a220c33b066602ce29582c480cf008c04d88490c5a189c2818347068203344a280670f7d024e1ba802301362124316862709ea0d1c199813310e2024c48580d7098a252c05987bf013e00e4033807f1172110429389da888318a4313862d12220cec19985c30b9223a41b8c215058d019e313862b0c5a243c140844d0c52244417084ab027a212430e8507068e0d1408186630c62193c37280c909da019c32040b38c4e18b419984f50046026c1a3813310e2131406b862912220b84255813d0a060d0419d80cd00fa1ce408189d70cc218ec36f84790b8617244748681058d024e011809b0c52189c316891105c212ac09e88490c3a141c28184fd068e0d0404980b30f7e033403e87390206275c33386330c6e1ccc3ba85f08167024c313862d066613d4011809b068e04cc4388629122218ac48784fd0142027c48380390166240c1f58527092502ce140844d05c212ac09e862b0c5218741a0833307ea160404089d70206264c2cc82370cc602cc13840938c4e18b419984f50046026c1a3813310e2035404988e8816718c42cd87110b6902c61f5840a812f0cec1a281b10c5a18a401d854b05be24fa049c33b066614ac031c527059100fe7488370804718a4313862d12220b84255862b121e18741a0833b00c618c43958023007e14bc37d85f1117215f42c08245012e240a01fc03f10920d2a01fc023109218b43138345067600ec01f81b7111a0b7c0178960807f008c424808c8047018c31886630c52189c3168911095604f4424862b121e141c1a3834500f61e1c03b8903016215f42c188b9007e1bf4014888d02a21fbc47983cf0126008a01fc62d0c4e01dc481850309fa00fa058c62d0c4e018c31885070e56198c314891105c212ac30e85030be214bc05983730c4e18b41a383410a0601f406887bf00fe22e42838345109201ec3c388f3079e02c40a88029111902ce313862d0a0e0d141a3884900f61e1c3148911095604f427e80b28047189c3168507068a0d1c424807b0f0e140c1a080d11246008c3df40778c4e18b42838345068e212403d87870e56198c314891105c212ac09e862b121e187427e85810be214bc03b80b38dfa00ac1cc803a80ef18b43138503068e0d0403e808100ed02c6313862d0a0e0d141a3884900f61e1c314891105c212ac09e85030682041c48f807d004601de06887be80c7189c316813d109218ac48785070a060d1c1a2864f00c61efc2268281018e01ec3c3806580460dcc47940638c4e18b403188b9011e140c1a3834101a1018e354866b0c9e18a4313862d12220b8409e88490c56243c30e8507068e0d1413d888f0f7e22cc2718441088a241c48188b7016202cc438803906060ca4092804300ee1e1c0318064916f140c1a3834101220332031c62d0c4e140c1a0832500c6049443880b1019d0196313862d0c56243c4598441120e138c327888f0f7e09ec354866b0c522444170813d109218744a380b1016621c401c830306520494032891e9167189c315862d121e09ec31489110b06187438885b8911f09ec09e844d00fe0312441c62b0c4e09942d646758e0219d2328c7150ca121260018345068205dc3d5884890ef1aac19448498fde0f3a40dc13f019201bc401c6510e2a190a1b8c5070a060d141a0817506e20f3a36bc6370dad1ce631486270c5a2444315890f0b02160c481809311711a7639c869c8f57140c1a38341000203423bac52f0731195637686548e27287453081bd14011c1e5378a7f073e2a2a37fc0b3019d1bf617081068df7160c45f444988922962322c6690dc518d631a86448cd31ce4334468f8b421a3c34cc71f0e0d14ee31586270b591126224893a85bf18b4314862705be14ec48846818c5618a411b85928c9311bc75e464180f61e1a319c03b0c661904047862b0c5202442cc4641868a0d041e5800502ed0f2e283850306e618a431383cf150e14dc47a87c1079621fa319c62d0c520d1419d854b0212147c11e8001036115fe31486270a0e140c1b988f5004624ea29dc53b111d0b7e316862705bd11261b38a6e879f18b431387bf10fa23cc1e5c02512750b7e29b853f111907ce31c8648833709bc091c249007100ee01d86270c5a23dc31488fb0a622a1a046c6290c5a02342a541098c5618a42c941058c6a1bfa01dc6290c5a152c297862b0c4e23e447d861d0a060d1c1a0833b020a00ec000881b01a204243dc88b7089a0a04398857d00060912084c62b0c4e23e413d862911f6160c297861d0a060d1c1a081050076000440d80d10e6211343dc41058a5e18ac31388f90c5223ec30e850309fa0d1c1a0833b011a055c00288b701a2044c2c1827b0f72206c2268730811b0d1419d803d8a3e06c201cc62d0c5618a4313861d0a0613f446688c911961fbc46083cf089200f41e5808d0f5604fc1408039110607cc29c85710dfa18cc3288105007e0322082c105004e189c04687ab0fde23042838347068a008c4f841058c4e18b446487ef11820f3c31588cb0c52233401c88830a7218740f985710dfe)) (q (ReplayFast.packedGroup 6 0x19b6376866c8d2f1a9434b465f8d4a197a32ec6e10cb91936370864c8c7b1b8431e46878e021a1a341c7010d051b6e38a86da8dab1c5436a46c38e5a1b0a32dc6f50cb513b637484ec8dcb1b9c27646e38dca13b2357c6e309d90ca635783288d5b1ab4194406d828201b2092c13b02490dbe313836e888318a4220483b8c563a82046c14701190606172818084ff0b6c13f40678282019a414c625132d1aae001891884830a2c120407b829201ea03ac14900e901e60a48078821f05140874111828a044209bc143026d04ce0a181328af318b42bc45778c5a15da2bac62d0ae903460a380d08c0718a430145c18c56170230dc6270c3516fe31585be8b7b18ac2de4135828604d230cc6270c31185e31386168c2b189c30a46138c4e184a300c6290c0117fe31485fe8bfb18a42fe416b82d60ca435586738e2a19ca377c2130d2605f2358c32909da1bbc35848278a2238b2353c6a706511fc619486b30d611f86109817f0d273a1c34947c1824e015a3dfc3bb06c50f1620883c188de0dec74083e883d70f1427983c083cb079419781ea8f57074c02e478986f61afe2e78e7d0d7d18de0e981648c6718cc31c86290c4e18da3c3c463052e398a3c2c47307cd1dd623983e88ee7218c0238784868f0d1c283834500f11c8e37a87228ee3024405c476f8ee6012441e476b857a087a3b4c3470a060d0406880b88eab055c10e4681824e02e434080548e7300d40db472b9522181c01c8a0d049a26d238fc71f1426274238fc47308de273a37ec2a30df7181c23988e4804718b431480231212171c46f46f787360172252c62d0c4e1292378c6070b9d1b7e28b89f28d5311d41bd46818f560d1c283834500f5193e1a38507068a049c05b864f00a919fe0c8817c8cdf098c05f466b8b9e39d41f44667824e02fa331c12701e5198633f85cf0d4a1c9a327c7ab00f5191e1508e68833728d41a2833306820cec4fc819b13f519162e385c51cdd156630385588c83049c02e463f8e3e1bc231dc39b06f518e62e585c9004918de31988ff0b8e23f2319c6290c4e235446c85c511ad18c63138025115e172444d461d8a9e1dc4024883a8b0f0e240cb85859ce605f22bfc5550aa6008a2b8c76b0efe01343ae456f8a821d84026876e8a8301240258838894b2274477855111d511ee09e808104fa032223cc55708ef0ddc72a86f686df134c30d436d86da14041b744458c4a15ba220c58f096e17fa089c145022506060c08eae881308140da43cb85c217ba1a5c4ed0c8a049213ac275081209fe31084a50b0e17c2066c40707e1023622a80cc804b189c3148347004a18ac4898503068202343e080d1011e22ec04889050b0a2a3a046c6270c52141c1a28347011a01ec2bf8788811b000c00080250c52189c1a3850309fa0d0419d824501a2023420688bb0f82267c041890482db09fc0b6408d804a18a4313862b1226140c27e83410676091420688bb0b0a2412035c6ed0c8d019e0fc83d100d50096313862900ce22ec01f83470a0e140c1a2834101a20dcc3e088f51276009443f807782aa05da033c221021100fe000803b807600fc319403b811a189c28384fd068e0d1419d8113007e00ec03b807b00cd068e21480b880ef18b43148077007500fe283803e811b0d1419d808d034606c2046c3450676023431980050881068e0ab8108811b02340d1834b0076140c1a3834102a603441e5434b83460d2a046c33b068a0234220c541036d10d61a0833b047e0422204c6570d51025e04b8827102a036c3f04097812e216c06b88e4879f0dcc1ae40f581ea0f3c15182a514310f3e51c829f14990b7e27e84f50a361252081c6390cdd03d64e189db0542271a059ce770ae1025e06c80d510dd02361a2833b011a06da049c2a502f9019e0338755005e1da2033c02b005a1fc2011c0230a0e212401fc4fd072200f628e83988047189c3168507068a0d1c424807b0f0e00fc19d84fd004620a40898067000a00f2033c4fd10920cec1a386270c5a008c4148113068a3b1201fc03b109218b43148627111a152c16f8e648047212431486270c5a2444315890f0a0e0d1c1a2834106760ccc011809b00f63a443c387bf007e00ec015891f018200844a2887d0c6625942c188b900ce01de2a582df12c1019e1a2833b02a227dc028c51f036d00fe2838849007e13f41c8403f8c5a189c049805112060d14199833b0682008c04d8e91007e242c245850309fa1fbc1e7817700cb001420540518c4e18ac316890f068a0ccc19d83410046026c74887bf050211342838347109201ec3c3813d0a06020403b86310c9e0194064403f8046026c313862d0a0613d41a3834506820cec19980670982131425f890110e2241c09b83b308760144441803e80a318b43138067097e241c011809b0a0613d4260890106660d1c2628871026e0ecc21a83e30c522444255809301a60dd4272804300a21e1c02988b103de025c31d86df08f6170c23180f501e20cec05940978046026c31486270c5a244417084ab027a0d141a0833b066618fc330806d0206030474887be80cf118c04980f501e2118c04980d30046026c07a88490c5a189c28184f5068e0d041998527088203b409b8097019a019c3df807f1172085401c80a7120e18ac31385070a0613f427a851d0b5a10ec1d983990701) (q (ReplayFast.packedGroup 6 0xfe0c488a0807700e43038025145a396c54e40358a0e0d1401a40398a0e0d1401c803580f618b431480348073170c199833b00760b242528519004a00fc01c8e530a0613f402a812701d20fc403b8109081a397c0008a2c80ef08540b2872a8073394c19982970a0e13d41e18e4f026e01dc10a816500720d1c21a8975131e09344b6407789ea0ccc09b8507068a086c1238363081e01dc03c84358c4e10d43b788a6886b189c2bf877280ef18ac31485070a0613f427a8979131e22c42d087090cf205fc2898593121900fe2e18333067600ec164802500ee129421a803f09fa13d42478507068a183405a805501da00cc03d460d8a0613d421b858184ca252a21ac4a50a32141c27a819a8683195c37140778b8613d4199833b00760b2425285190c56189c28385030b5a01dc21b864f03370f0c4a34077894a00fe3f783608077009410f8025007600fc10e4035806a00dc2a5403f82c20d141a08076807700fc01d85c3094a146428384fd09ea0d041998273033606f43188495091e393c21486810785066e252803b0a32170c28384fd09ea28040cd8e4f08520f0c1f984950a2e049c30689de8337281c2e1862709fa13d42478a0b0c6211bc49f88e50cc60a944e0403f8076009428c85c3094a18ac31384fd09ea394c2d58265091e103c318857f037a1c4c7238633140e11bc1ad88c9069a23c201dca1d004a00ec5188e5b0a2e278201dc513143900962e184a506820ccc01d80250b02066c01f8164804b0ccc19d8341068a00ec4fd8a230b860b14252862b0c52189c27e84f51ca614ec2d5848f144e091c207846f0046398c1f486cf0d2e083c1108123004a2582091c551115900ee01d8a910b86129427e84f51ca6123c4558a7e81eb0dcc1b0403b8c0e166c2528341066600ec01fc2710b860cec19982c50c4e141c28184fd09ea0dcc1b080b50852123c07980f50e3e239201dc59b0c0e00ec54781650a26048a01dc03b000600fc21a49618b2627ba455c4a50a76189c31585ab081e091c72985190c5a18a44558a8514860a843f086ef042615fc0c486950a9639541c18376915711bc75e8a4907d21b2435d837b0afe22aa4a5c9b5002e2832091ca0106820ccc1378123147522b62e388ac928f141c281837306bd24fe1a2834106760ccc738893f13f1243651881bf1319160651c8607146900963158627004a24342c185811cc2083a4a2c46f119124fe0df81bd12e922861c1854a894b140c28383690a3213d428e83bd113e1124252489f8a322a2a252c62d0c4e12942bf889f0a9e228249dc2a10ddd248e14485be82230b9c088491f895a1252482c053026907960f281e703fa058a09ac31b026922c64be897f0a1518ee006801715c516ce24683f08aaf017429ec05703fe01ea1c4c00d16610ac647488b10a1e247c6b182b119ae0e2443186e910920e7c36386c90a7a37a434c867902f6155c23cc1b910fd0e26287840f082210546f48c9106c60e6c23c81b902ca091c13186ed1b810ac6287891f1ac622c445985b3056237a41cf838906ed0ac6287890517c6166c15881b908f20e6c1b1835f08a20dcc27983df0f8210da158ca5914ae05940b0828502de0ac4599800b0c7632422d9c50f0b6624666f485d5801e2cca2d9c6c10c5e143c45984bd123e358c458890517c616cc0dc817b032e24622d9c6bd1cba1c046e08a5914ae166c0b0816502e205bc12382b10b66083c207841504420d84648883b0cc617542c9491f8a1e244a1c4c3891233000c5c94913801a2cca488c37309e610da487c9b513660d22484c12b03b60172483c1b9073611e2482c3a3037e11e2481c0b71203115406848ff8bda195c75648fd891a0fca47dc24b042523e610181b491ef10cc05c438587120e145c148f584620ab2479c0b708aa10ca475cea90b7123a62878dfe91b30f5c1af48d7846a086a460c26f016d1be646086c08aaf0e6c2aa8363081e1682299c29f0fc111e623c85330a7a155c0bd862f0df123360dc817e91971a4c1084405880a0fc2464ce8307d116ce35c86bd0d32397436585b30b3d231e1bd88c59d020f9a086c0ed028a0434285486388e2218a29ace8106f511e61bb84790d8214d4460c62f02f522fe0068b069177003c56f4359873e0d6245cc66d0651220e1cd86408c77198c31d86408b6716cc44148b78d9a1ba2459c5110a1e34aa458c5210a1e3822457c695041d22760938054855b0ab410e42bb850a09c2158c2b1057512f6287850d1c150aee15d834885eb12f417a8112911f0734446c16f02c1220e1f2820f07ea08842ca487f848e059243ec37b10e3103c1cd836290df11c41af83610736103c431c37b1d021ba2424c4711d061ba241ec1df02c11da623886e9053e1b247318679048e05fc0dc81648e630024574472d84c63afa38ac6eb0e791c0611a86f5857e0872376c471053e0dec10986970d8118ee231863a8dd311c41f446e7820a13b2370c13d1d4d18762aa861c8d67188439846a5827a39ea306c0050ed111ee223847a879718841e5460b85163a322dcc6230b7116de31185b6820f04f408345eb8c3e182a2dac61f0c19050631185b4827f18842f5406f828201ba064c13f0191031609f80c4818f04fc06345ed8c4217b22f8c6210be117a631085e88bdf18842f7456d8c4a15b2345c6b30d15) (ReplayFast.packedGroup 6 0x51404b85c70b8a203447184ab05c2214c266830b028e1ebc0a487770c3e13dc09c8509068615342bb88df0aa207e41e8854f094a235445c816b077a0f0c021844b09da1abc35886350cd201b406181248897110c22588dd06b6233a45cc1470f5e05243bb814310a604e41a1833103c6079c02188b9117a057443d802104fa07a603686350d5905ae27f83390b8618042e385c50a120d0c2a6857711be05243bb81f90c0e050c4298145101a238c170830b028e1ebc30f8139066223c40f4815b02d621ec0ae88bd013e09dc353869d04a105ae0fc802104fa05aa478c54d0a120d0c2bb88df0f32074c2988a710036283a45cc09f04ee22e409245c7828605142e585c709f917160a181450b8a13d627a88588d7f0a8c23a86a90c0e1afa477c2ab043903d641680f49163196406f489183a6058243cc0b509b604ca43ac28f0b1a1702420c26d0d0120b61b083d506c51fd63ba84731d391f96118821c89c3138430b41d789160fca0e4c1d703920d223e7c21d0506087a1e7c4f109e60f3a3dac3f907cd1ece23787b187ce39d42e647ad882a01e219dc33f02860cc40a380b7067602e23d4c143028e09b405b479f8292050c02b47998292050c3bec3b300ad1de628b850f13d91d6e28b8a548e9f0d9c00f47458a2e27fa0d1c143028e068a058c14902860152050c50509ee142427f88b107f2261200fc149028605140a3895b0006000400f874f0e8a1d6c3cc80810ef2028405880ed0efa035c3bdc79f139102860a481430eb6051c3a280b90ef602844d1851713551e9e32888768f33256c000800313320ce419f834306621e6200fc95b0002000c19f833906860cc400f89990f33145c4ca479185c217b200fc95b0f9e051c0a18799028a1e4400080030fca007c07587ad01aa1e7a00fc00300021f940a381430f3205143c8801f01da1ed406b879f8a2e26f2042c215016d007e3f2814702861e640a28791105a1e9c04287b101621ecc3d4879f0156007c49247a9867e0d0c0bb47a7867e0ce40a387a7047e08543d4851713451ea60a387a9028602a43cc47e592621f943fa882d001626aa416c147028a1e4419f8143067202e405b80b10f62021447787a68feb051c0a18799028a1e4407587ad01aa27223f2c14702861e640a2879101da1ed406b89c88f9f1f3c00e89308f9f256c00180010a2e0cfc0a48143028a0d0c0a38929018200844d180b7105a1f3c3f2817302ba015443c87f4905b051c0a189290182268c05b8021067e05241a1807f105a21d4420817302ba01544488879808e25c2416c147028602dc19f814506720d0c11f8123042a05cc0758879105a03544de40b18a0a13fc05845db8bb61862477c215047d23b6143816285170a2c141816291cf0d24155827091b3049c33188c981d6231e2598112849b281412689b0915b086c171821e900707e41e88444887b0a0422680c7100601b221cc43d09e210e2455c047060e0492251c3cd09461b92450c2851d65227e22b844f06c1226e27784fb0785069e0d581a70691226618c84d90b52186a220c2ef088120d61b185690a42182a3f7c3dd11b215e23f5ce9711b215ea3b9c35f06c611441b9476f8402157c1ee835e8e7309a40b2418383060562395c4b10c011c7e1ec807a8e3b05540b0471387b63a641cc470983a20d22383c4dd0632185a09ac4db02691be623788c68dbf0d042f646b5889e10ea355c65f0d810f761ee85788d03077c0b2439788de0fa21c9c39709f60e4a330c4530b81193e26e86188c8b0a4405b46398822218a319c4750b9d048e0a18147024518c60a18145057a03aa316c1d300a918ae16280ea87af157c1eb8579077a07ac10584df00a9157e1eb855f040215e2074c31109aa03a40994205840a1ce2314c4530b7d13ae27384e909d6171c17f88fe8c4f10ac1f7460d8526170213dc27b0b060502305c4d9063216a430b458188c20a54068457f88a2117c05e453f88620d8a29dc2ef0a421802257c4af096a0fc2086c25b02c5008e011810c8a17008c305450780463ac2281c0230a150d260118348859b0a841528c1485970b2c19582cc89fb0ccc43644f581ae204a252c8991136171444b4449832e05ea21ac00303690da624680ec86cb22143f580d510650d463e2883501b220c21a3c7210cf205f429f85cc8047008c543850f14b10d16152817e867710c4137433391c6035441242df85421f82048c0910179066e23a82a51cdd048e13180b682133aa437240798c0e19aa03bc851108a029c3cb403f806e01ea011c51d004629fa01dce6d06ed008e28f803f0076008c03b839b037228ac52c834d0a2e00e44f581890d5501de01d836506bd00fe224803b807600fc1cd8946807f1c7428e8a7f0a3e28ac01f86b514b218b431586290b220fd41a88383070e145c2a5895d035a27aa01fc023037218b431486790d7605ec01f8376807700ec28e85190e0d00ee281850706d2147c515851d14fe008c0dc86290c4e13d428c851b077a2a54477864511d900e637c8376806b19840bf40258e4619ea011c51d0a3e008c28d8a948047227c25285070a3213d401180250335008e01c85c30c5a18a419d833305920b7c01186390b8a239c2a88898804718a401185510246225a012c025006a0154093803b0b0214ea01dc0390c0e299401d80030dbd)))) (q (q (ReplayFast.packedGroup 6 0x6dc46d84a7088e0204358811b018906de2be8589066612ac2f640c982921ddc0fc80c311bd01b60348149028604e40a2844b00da035416a87610192138c27484e7088e110c226886510ce21ac0a0816d012e06dc0f482410fe107a6282814304fa09e441788430b1a18320dbc505067e050c39f87350bd6166c2de857d0b120f2a0b6c505067e168c2df41418286051417c82ff108e105c04b40c9828601b406a81490ec20b542258069067e04e40a28339028220bc01081f504fa0a7404b81e910d218941e881f705f2211c20b886b0192206c037807d00fe190c4218ea90ce616e40b6857d02960912064c27d03ea00840a1814506720d0c013802901ee0d4406481b70ca6052c33a816c83ef09f40fa8021065207dc035832683d305240a18761027214241a185770ab6093c430805b10720f242a082fb122a07a214ec44b04fa05240a180d50ec207d401082d5027214241a1861f05fe07dc3f8832901ee1cfc035806f09ca0f442da88690a9a15da0a0c14300da03540a48761089601a409c8145067213fc14e8141064609dc1408279108e21ac42180c310d20f4420b80970b4a166c2d38867098e17ac39e86eb0e2a16a62c586028b4b141419f85be882f141419f85a50b7d050603680d5028605140a082fb05f20bfc41c8847012e05742b184168a6314c454c441789ee0d0c19884168b070ce427f855d8ba2180220bc6190a52078a127c509068615742bb414180da03540a481430ec20504120c1f9049d050603680d5053a050c16a80690a0a04e43f887350282210c120886b0c1a15f42c58715079717b4436424180da03540a18139053a0b5406188690d4e1a8c3f887350e360ce427f82410c060a9e2be85b8828304e403680d5053a0b5443b8651089601fc0a080c8848301b416a80d500d2050c0a2833906861c5443683cb0bda160c29c857d10860d441208151041a06cc0bc82a6864f03dc037429d82861894127c0c310d10506036814301aa112c0a4801d0ec101b6225833f0292050c09c8145067213fc1a181470fb21d4c17e806d104a180c2be81410b1616243fe8099103a0b4413c8083088e245c0fb87e7018620840fc88770d3608b40a5817683ef00840fa87a7019107ce09c80c6828305140a487530686142403688250896208c140844d0af620840fc862309fe0ce430086030afa050c3ec82fd027214a45148299018f1fc438d85b880db050c0a287d905fa112c16b806d10461784140844d018e177c310814502921d4c27b81390a120d0c198857b104207e41e887f10e3616dc73c859b0a9a186a063c0691525029e10f85a907e501b62f0806900da01de2ef8a9280db13dc198806d0c36148430b406d85ae18840a181450fb20bf40a48753089601a409c85090686051c2cd85a50b46200405d809f04ee26ec30885770a5220844d381f9053e1a9c34e824e80d313dc0a181450662051c2e1806d0c2e18640a085a50b4602ec0348077054a112c05380d5103e200405680c6814f050c0a380bb108e219c05380c78a4a269a03bc143028e13fc19c85c30c02052409c81450a120d0c429877711c620343d788dd117a188425582e10886132413b83030af6237c0fc83d10d6101a62e184f70662185c2cd861909fe0ce430081430272051c233847308da07cc19284f50c4201a406b832700ee214422186e50db6105a034c6210286051c05d8149027205143e6874d0ffe202c04f82770606110c20b89b70dba1b642f381f70d4e1abc03480c683e7050c0a2829c828301b427f83390b8618040a1814503e6050414ec0db01b217243ef41418b8613dc19886170b3618640a481450bc60a740a0832701ae1d341e883c9101e156c4034141864a113414084ff0672170c30084f50c4211b423381490272051428483430dd61c642bd81410bca1ac42b680d70e9a07e4407456d8292050c3ac81f910a90a7627f83390b86180427a832509ee0cc430c854d0c2e166c2b6829c8bc7050c0a2885701ae204227ac143028a13d22b6c149028a0c9c06b83070e9a1fcc1e8855d101d0c9e0a481430eb20f441e488550ab62132192c143028a051c3c780d70f2d0a761928323064e11b42338143027205142848343089a1bac38c87030af605042f1856d10aa035c40741f38b8613dc198806d0c32153430b859b09fe0ce43008149028604e42848343028e15ec467829d10a61ddc47187af11c2237c31082e1050211340fc83d10e0a07cc0fb87f1023a046445cc06701ee031214ec149028604e414d829d08960354435886d0ec222e443448cf829204e40a28147101a209441187530f2a208414d829d11731884140844d03f20f443f887058e361c140a085e30ad91e7641180d510d51c5606a84ab10d9112e0a18145028e1e7406a879482d7188c140844d021216da036c4ff0672170c3008149028605142848343012e171c2e2877700da05ac0fc84a482d7051440684ff0672170c30088e309560b840a18853099a0c2c30f81390a120d0c0b587f10e7e183c2cd844b094b15ec46f444b8272051c3d781490eee141419f83d10d6211342df88e082d7050c42984cd0616051c3d781490eee187c282833f027209dc1408279117a238445a80c311be0f442df88750b36169c46d860f11ba10fc38a40c38a120d0c2bd406d89fe0ce42e186010286) (q (ReplayFast.packedGroup 6 0x2e203bc149028621843c18047114501be30385a080db0e8c0df803880430084034c143028a03bc4e940218a0a0cfc0a481430272051419c84ff028e01a4036807701b603643c5874901861f6c31283d1017600842a6806f012e148417f86010b6a1f7c39d8737093e0b5c32b86af0bda11342be85c10fb901be010854d01760514036807701b605240a180d90e92030c3ed83d10c4a04e419c84ff0192200c38186eb093e15743ef406b9302019e00d897280430514036807701b6050c06c80c30fb601a419c850909fe019c30187df0042025c2ef8a99153614dc2a787d10fa60df41c74021828a01b403b80db0286036403587c909fe0ce430187df05ae127c05d81490e92030c3ed83d103f218940a3878b00d213dc09c850906860cc430c80c90dc613b429385290cae18d42f785370a721f441a883950366009c0a8806f00421f0a035c077028601b406d80d9028a13fc19c86030fbe0b5c24f80bb02921d2406187db07a207e431281470f1613dc09c833104f201ac30d859b01921b943588ea905f209ec3e584170fb903260a28143028e1e2c221844d0fae05b43ee406b80da01dc06d8143028a036427f83390c061f7c06187db00d2177c298406781760514036807701b605240a180d90e92030c3ed83d103f218940a3878b00d204e42be80670fbe127c16b85ed0e661bac2238443089a1f543eb87dd0b1a05b43e4809704f213aa033c0bb028a01b403b80db0292050c06c874901861f6c1e881f90c4a051c3c58139067213fc30080670b16163c3ee87d50a520a04226849b0ba21bac04b82ff06520a64514406789fe0ce430080bb028a01b403b80db0292050c06c874901861f6c0fc8625028e1e2c03481390a120d0c19887c905a209e42c1809705fe149c29483290fe201ac39f85b50aa21f1c0f3804300ce009c1ca81b50fa200b41a840bb80da01dc06d81450286036427b8331097e130c235846909821f5c04b87d301fa0514036807701b2036c0a184ff01760b5c16887df0a761f2205dc07700da036c06c8143028a130c04b84c10fa6159c3e382fb0a9a051c3c584bf0fae05b43ee828102921d2406187db07a207e409c8e7880ef05240a18509068601dc3ac80fb018601b419280bb0bc6113409c8143028a01dc3e684a1019203fc04b84c30dd61c0c38c828102921d6442a85b90a1a20a207fc06d064a02ec2f18143028a01dc3e684a109ee04e419880ff0212186c2cd816a821314241a1857b028601dc2a680c900da0c9405d85e3089a05143e684a1027203fc375870310aa15b422240ff80da050c03b84bf08d611a42608851109a158427b833101fb186c30c852709ee14241de842714f102ee064814300ee01b40a280fd01fe02ec25f84c310a205b404b40c9828601dc28483430c4a032207fc14300ee05143e6806d064a141419f84470886213c428816d012e030c2b680ff0b7e170443a85a70b1220fc42284f505b601fc13c83050d4903fe0a181490eb205143e6850909fe009c0158399109503f60a181490eb214241a180fb87a2032205dc06d0286051403b87cd094204e437586e30e661b4c05d40c98af6215205dc06d0286051403b87cd09420c940348505067e02ec2be85c08177050c0a287cd067213fc0a3879110b2180c2c4858b109e026404083ff0a1e267203bc06d064a05240a18139028a0ce427f814701ae13143a680bb012e187c061880f07a201dc30086030afa149c06485e30b12162c40487fb0132126c22380830dc6266c369847107f903260a2806d01ae030c40784c5028602ec04b861f02921d341e884ff067201dc301857d0c02149c1928281089a04e453e85b908ca042203bc0bb00d201da05dc14500da035c2848343017615ec40740bb828a01b406b832500d2141419f8143028e03ec06480fd0bc6105c0b687ff0176027c4dd86110b7d03f60a4814501ae1d343f983d10c4a13141928139089a03f43578669013a22aa07ec145067213fc24f855d1025032603680d7028a13dc19880c881f701b406b84f7028a0cc42b180c98c3618642cd80c90bc603ec24f85d1102503ee03683250292051406b874d07a2131409c816a81930cc40a280d7064a0cfc0a183390686051c20b816d0ffe02ec04f890e80db01b42848343094a051c03687af019223842268281036e051440681490eee050c429833f02720d0c0fc83d101f6031416c82dd01f203f445a888710360084747887a81f7051c3d781490eee050c429811d02320c1c181843d112e22f401088a110f5031608d83d103f21ac419480fb01fe01ac32a8067022e031208dc1f90242047c08d832900d6195445c40c9836e01b40a387af028a05243bb814310a601a428281f5019209f413b827910f622f445a80c3082e237c04b83d1099a18340a387af028a20340a18853027215f42c6858b11b60ccc25384470dbd06de036814310a601a40a2861f0c42246c04b85d10665032603681f703ea03240a387af028a20340a487770286214c0348505067e04e41948ead0caa195c0f4887b004211ec46d81b70b8107a603681f703ea03240a4877700d2030c0f483d111bd07de0a18853028a0c2c1818097082e22f20fac14500da20340a18853067213fc16c82e1116a16a419941e9828e1ebc0a2880d0286214c282813906523ab432a86570c1a) (ReplayFast.packedGroup 6 0x366466f829f1b910a9e0b2828502c10a76103827a85370a8c3fa4299853e05f213ec1d3016509ee0b08165050a05da13cc01915c109de1fc8ac6849f02a4731424184961a3a11ec26d02c508b634b872684570c6c09941f989a2247a0fbc501087507d61d78421079d07ce0b282bb02c107c6186830f02c907be27d889b0ee507a612c864502c5073627784f1081906de27d8501081906a61f781a907e506be1d48573106906a6256840c83330c7430c416d81d612520b5c1af03520d220a8c6050b5905062388378827f098c10d413984ca086a090c2a51c91047e1248e62823b106c1f7411b857a087208cc43106c1045e10985cf048e18142d84109854611cc731410589260082080c2a308e6399a07fc30d11cd03f60e8816081f70c5c43c40f988b221d2077c31f09c1036e0b1816502e205bc38440d985e6032625b8600818f08ec0ac40c5893213bc24b40c3839a0592059c26d02c9025e133821a810712c42ff407f83f60782034c4ab0be1008603480210292050c09c8145028e03242be851b00fe020c061862301b202cc42987af0eee03f42268097099a031416e82d9020203e41708887116a238c2c7854911b6234c1a784a30daa0ffa062c083028602cc429814500d20084064851b01fa025c185807f0186051c3d78281089a05243bb86230afa04e4062888703e2031a062c083016604e4034814310a605243bb80d9028e1ebc03f80c30c460a040a280210192146c07e80970616113406288df099a15f429785450a8e03bc46984ab0be20f341a040b381b201fc04180c30c460084064851b0afa01a42978149028604e40a285090686112c06a82d505021d8407e809705fe02cc08b80db01de171c38a87910e521cd42bc87370fe215340f785b51072132c2af886081b701a40418139004214bc03f80c301b20b5422582810292050c06a8761028a146c07e809705fe02cc08b86230a86151442f8351008200ac0f889670d5a0a9434181988167188c0fc83d10165036603f80830186188c01080c90a3615f40348149028604e40a28147101a1d4c3ca87d9089a0a0407e8097099a036416982d705a21fb441287fd0a92163c40c881d11d6128a06cc0db0286051404187d900d20084064851b01fa025c266880d05fa01fc06181470f2a0a0422681490ea6188c2be852f027203ec0f881f901b21fb408b80ef0a8e04fc40c8657079a12a437140fb8c4607ca06dc143028a01a401080c90a36020c07e8097101a1f6417e807f0186051c3ca8281089a188c2be81390536171c06380d9828a05243a9880d00d200840f881f90fda151408b40838042146c03484f702860514198808301b2172c07d809681b3008428d8a92810701fc01080c90afa01a42978149028a0c942f1844d0502020c3a680d901b620142dc87110e2e195c0828829101e150c27a849f0bd1036e0a181450f9a13140a4874d064a0a04226862302720f3424e80da81b3050c0a280830f9a13140a4874d00d20c9403f85e30502113431180c90afa04e423380d9100a0f3406dc6eb0e3216e206cc06908ce050c0a280830f9a13140a4874d064a01fc2f1844d0c4603242be80210a5e04e406c87110e32195c37583d1101e150c2a384f50fd217c206cc069064a01fc2f18281089a0a9c064408380d20c9403f85e30502113431180210a5e05240a1813901ae12843ac808309ea036423a846d01b6212c2a1885507a21b9c41440db879a00ac37186c3071903660a181490eb20084064851b0afa01a429781450b721c5c082882910aa150c2a2804110960d440168966810701a4192807f0bc60a042268021019215f429786b280ff0084064851b0afa01a4297833f0286051419c83430662051c07f80d9064a020c06b84a101fa025c06d84f50b8a0b842f4872f0d361b5403f884f088e02044d083ff0132145c11e89f480ff15f40a1858d107e01fc13c822d0a2e299a06dc143028a01a4010851b01b2020c06b8325028e16242c58099109e0204084408380d2036419280210a3615f42978143028a051c07e809701b616242c5809910121fec0418109934211d428e899a81b7050c0a287cd06161314282833f09ea171424f81190bd10366010851b0afa01a42978505067e050c0a280d901b603f404b85cb09860bfc08487df05ae04fc08cc7290e6e17ac2cd85be8213050c0a381450f1616242c580990faa1f2404189a081ff141419f85bf00d203fc08481170c4a112c01080c90a3615f40a481430272051408d80d505aa1d840a081f901fa025c08e85c7054616242c588651086020413c8118823b050c0a280690042146c06a80fd012e050416a859b089615f42978139023a03bc38a85f10e521cd439b87f10bd609dc26388470b4e219a08ec143028a051c2c4858b0132219404089a08237032403480ff0212045c31280210a3605240a2875303f22a4c0a1814500d2008428d80fd012e1f6417e844b0afa04e414d85c7054616242c5881d0ffa09e404181199d5a3a8c11541098212008208bc143028a208406a886881ff050c0a280690042146c07e80970212146446f851d0a3e03fa084c509068614642bc40ff95262a2453e8a290aa2153c0cd40fd89ee0cc407dc5190c31030e03480c311c103be0348143028a13f2064ca8d0a26295a061c143028a1e7205dc143028e))) (q (ReplayFast.packedGroup 6 0xcc4162816d0041167627b85090a9a010c1e183430662078c0d1833b0b3a08742de80770be20afc0098a05141211bc50a45f1802628145048471137d16f627b84ff09220afc247459d82ae06ca126c33109ee153430d856f0a12010c1e1834303c606cc282833f0286051c139824d0f4a20dc4538893013e26e44d2859d049222944d488d70b7915be19f833906860cc42b7424d867e0cc4139814902860e8c30e8a83049a22522b7c1bf038227e203bc149028615bc03b45e7873e0e8c4c041b38bda0d0c19c81b10366062452a8a1b0292050c0a2851b0a32179c2f88a5f08c603ac14b817d0cfa39541bd839b0746015c4be45f189ee13fc24a85e6858313dc0a1814509fe03b407582c1091d126e161849a8bdf005451e45ed8a2e27a20d2c1a50ef117ae004801312550ede1db81e28bcf008428284f702860ce428483310bcd0d9e49c836714d917a627b81490286142402a805703be0ef2011c50509ee050c19c85090662008401182c28bcf008c16445e58bca262c4b981bd073e00e22f2c3a100da00e40dd8a108bc705c40b145d389ae10da2e8c5c102ca0c6c1a445cb846a1652234c31108d117261f983f1089e135c21d45c78bfa180c23f84b707e106a621d81a88b8b16fc09c80f9046a19841f745bf8b7e18a422c83ee8b83058c0fe81648b6f0ba42d5c5fd0e56160c300436f8c360dbc26c83f28b53081c03d45a5854a0a8465945a3862a0c3c196832b043e08fa2c8c5d30c2d16360ff8568834306840c3458b91621b2204ac21507e20254078458985da044a2c1c40307e11156143845485330a7c465829887f7072c446414d853e19f434a8299029a0842114c3fb045111862ac860708c107760ee87388afb069c0c0457b81ee1e4a22ac4550dfd15de2bb857b08e211cc6fe457b9c0a11d46fa457799be33542378cd28ae715cc65f8cb908de32da2b9cd4f08ea11cc6a0456d84ba098c099456784ba057a20bc4171ae6330c23a8d6a882f105c239846f1981105e20b8cc68ac708d40ac44618b9e1c8c37941c7838e11822afc2650b61157627c848e8a8f1ae425fc63f0ab1127621c843708a20d7a234c317043d11860b7846085bb015416e805888c306742a3441d857a061a100c31504020d22043c0c1010d103620e83fd81a202da1fbc38706f10c0e14182890b250a5623082950b7d0a6e1ea840c815f006405742058a1e2fc2057c55d0a9e081429480ae849f144c60142058a92081423483c91b6e034c28d850f093906be1fe883d035e08243f540af8a9208140578297049e11a40088c04849f074c44881870406054c13d4205849e0c0c102824f8a36128a102c2050a92083406982cb07c6031404d8da51c660a7c239801105362fcc1ca8537026602ac42942058a92093c294809b041a081400883f6840b074c31b8891050a147c138832b03e20c5c0c3862d02a608121fbcbf7097e2fe2181ce31097e38ca127c5290a92034c04d8e3300222fcc1ca85250c6e14dc123813302121eac207830307ee0d82057c471049e038c32c86910d92084c05786e8849f02ac127455d8a9e00441f180d30abe0ecc1ac852706be11442ae455f8a1e14745ff455d881a0dca2adcacf000a2c022a7c00b167d152600b800b162d0a6e14d81088a8f1c740ac446988e20a8c1c6865f08d10d661d98362869b0e7c1ac834d06ed151628b8c648a87145c69c4541873e18e229dc50f1c4114e622785ae8a6f09ac0ed81648a63104403c432780062e02083c327020d13f62898e24879b39743918211079a1732225ce5d089513d627d857889db0a8c73544eb8be2070c345873489d3145c65d44e78a2e346a272c47106f5138e2878dae89c3143c67344cb89b2184a0d7c3bb0f7e1a040ef835f08a206bc1b944c78c0e00d2262c1b90689130e1ef8372845b08b42e744c18a2638ea25fc24b082a0422258c5f90b310a6e054829a89531c2c73544a58a1e3902191c46f00de0c8c1f444a38a1e38b2250c50f194d127e35f887100f112766738e2d079236ba24dc491004112662898d54892f144c71744938a262d5a23dc50f1ae911e628785171aa111b62878b5288d7143c71c44698d2e112a233c5171a95119623888c50281112e10980a901c5111e0df817e888b144c62944438aaa173a21ec46f054239ba216c62f0719041619884ff06720b1c082441b8a2632aa20bc4711add08a6114810086070c0c2d54151848e0542206c4fb09e60f6c24983808207183c09281030e7d0ae623a837881b3165406c859283930d240e482b9030d0ff61dd81df106a1a02147c5970b220a3c31443f788ba03d21e6c5e107990f4614f82a31a210f361108596879710c43df43c9853e11c43b4840f06c60e6c37684791cdd0ee61cd83508753109c1b1439987720eac2814395885a0e3e1dc836285af0b5c109434184520d021c6c4710d9e1b0443e86e886a311c41bd8e810f690d0604380a3041d0cce0058ab486530f8c15843278d0e1992192c2970fc10a761dd81df107a0a7402c43238d9a1c3218fc00b157d0c761518da2860716bc18c864e85ff0fec1f34227853e0a64349822685fb0a840bf42fb86ae1ba217cc19702f90b7626f813285b7192c34642d987f20fdc62942d781c6197434a42d5801e006457142d38032316213cc00f04f10b460dc80b28577) (q (ReplayFast.packedGroup 6 0x7c0248a6c803f007c4c38023024617aa00fc1430346007c0a480550f3206140b64049801e008c091801b1255008e05d892f0046003c51e4023817610d400f80bb0292050c011897b0c5a0cec02440238176007c01189c503760b02011c02309ee13fc06981bb0921008e05d8a3f003e05240a18147064a271401189fd0c5a02e44bd840f0096068c52084710dd21b2435d8061148e075403b839b09c901861d184e48097050c05d802313fa052400f862d0bde25ea024c01f09ee05240a185090f3e01540ec83bc804702ec0ad833b003628f200fc0bb0096012400f802312a1007e03080490a0a142400f406180c6050c0a2804b01da048c0248067008a05240a381a30172103c1d48061129a2824020838300d501860a4814500c201041c1806b001a24da035c8490ef50186006891c8093012c010833906620c9416181231272019c024806106860cc403681e300ce0cfc0b9814300c601ac033804500960514076879f0be2006c1cd89e5032205a4042406186860cc403681e300d60cfc19c89f90be20182036c14300da01aa042c021052e05240a1814510e620ac3f187630056035c74289cc80d7261c031806b06860cc409181e109fe14240138391008a13dc02383bf035a0f0a033c04b0042050c0a28339066202140918066810b050c0a2804b01da018c022833f068602140ba8158810b0ce4025802106620b0c0a181470109018e025802102860cc40a2833901da018a035c04b0042050c0a283390662019e07682c2809705240a18343066206cc0918067009601541db8056809706cc091804b00260034490404b8bd625ca024c74513b9011e0a48143028a01242b88047110200a43fb4047808e012c42e4067836613dc0a1814509fe019c2488ebb091d007e1b5806b003d019e0d981230346019c1a183310162078c06a879e80db052402a4067836601b40d981a31302048c033406d8246068c00a806c837702ec0d185ee836706cc0a18145037603aa082c5050a120d4c08241b3817606cc05d837f093610d63cc897b001224ba1bfc0bb034606ce51e800f125d04161b5874e817702ec08281a314d902ee08281a3086a05240a180bb036617a41bf80568acb01140204435820a0cc419c820d00420c9416183f3085606cc106833f0292050c19881470c5a23021d4c75b13cd0c960a1814501d906ee19c83310bba0b1205dc105041a0cfc0a18331028e02ec05b842b04dd06ce0078015124104160d98353037604143d481b3064a006c50443258286051c05b80b9081e091c1924105841a0414293820d020a14a424d41bb8a0a13dc0a1814711ed06ce0d98143028e02dc05c840f048e06ea1d0c999044a278a192c143028a0c920ddc20d028605140dd832581d61e1c07641bb837604120d9c143028e29ac0d98247016d06ce0d9814902860e844c287990c5a01540b68a2503720c921d0c009126d06ee29485270935041627b81048367083419d41ad89ee050c0a284ff034606b40dd80ec835b1484126416d89ee050c0a284ff0752008206ac4f70292050c28483bf0aca0152024c14902860354024816d005e1d5c026876482db05240a181450e9601343a4404982860514016804900561f1206ac16d005603520b6c149028a1d9c0178750808b06b40d9804502da13dc28483bd0f3e0d0c19881e706cf054c0b041ad83660ce41a185fc82db05b41b384270a0a03d20b6c0450292050c0a281ad0b3a09340b6805500ae03ac076812303720e6c14b8463074239bc4d3800b12590e860a18145035a167412680ed08c603ac14b8045029201540dc85e90be228845418e33098e2a021b3c59d0b7907064bb8009125906ee290848e835b01140d9833906860cc40d681610bfa079a0d6c153036502864b5807f80162482035c36714ad018600d8a1e808b01140308149028601542b28056808b011450280a1003629a2022c1b301420cc403f84f70a120efc514806b008a0e84036c013140501160c4806d035a011401c41ad81aa000c2f240d5828605143fc80470fa501b60c48149028605143b6875f0ea206ec0368003129a0e1c4ff406d82860514742829701aa03ac4df4061814206cc27b833f02920ce4284834306620ef40f1879f086a06b40368a21145e27e44bb894f0bce07043b68061125901b60d98435035a13dc28480a1077a1e7c1a1833103c606240a481450af201b42b78a731422262c4b183a1037617fa2b7c06d06860cc40f18149028a179c2b78973128606f42ffc7f900561db22b7c3430662078c0a481450ade1fe43b685e58056253400d8954886b0d0c0d98339086901b62f2898100da29ca2bcca050026260a126c4f7067213fc198824c8143028419c83430bfe15e430185190369180e00181b28bff02840d983390686004c50885fd8a3210d22f8c14902860eec02b45798292050c1a1833103c601544c5449b89ee0ce427f8331093509361648495004102860c4824d036600141a183310a9a078c0a48143028e01544bb897312d206f40bd867d0d9a005c4b581a3130a02e420780a107c909361a181b3067215e412643a981d61242126c24d09ee14242a6804307860ea42dec33109ee050c0a2833909fe123c01080ed059116760d98339068615e628d8434849b14242a683430b3a15e4126416d89ee050c0a2833909fe) (ReplayFast.packedGroup 6 0x5ce189859082db108c1f9416b85c60c3c020416987b216a20a4c24111f5051e23782a10df20f9c36486790e42110c0bf4145824e02da0a1c5171c21048e28b8d0e820b145c6c040ff8cfa197407040db865e06c206bc50f1a0902562468ebf012a1bd2048c26d0856024431340b989a20f3a013c0b9017e116c01340d5824e02e2058c0ed05ce0b12054c4d509b60fca052c26d086202861b080f508ba16ba04fc3a30a8e0dea01ac607054a06f401a4085854a00d203fc3ef03f20fca00fc01f040101de00f857c80db007c2e8406b803e0722033c01f0731018e00f816a80c3007c06d404b803e03fa024c01f034d011e00f850a808b007c2814041803e0d2201dc267043d00b609685568057049c33380298172009e14380d080470e7c354402188de0de200fc01f00921e64010401f89fe142400f83910046000c2f6402380ce002c498401f80ce007c06a801f010a007c0338149028a051c082897d00460114020802712a60274014802d005600bc3a1402d829205140a380290f1a00b43a04027803e05240a280410076254a00fc0270a4e007a013c149028a009c023804b129201040b480448097007c0258047003e05240a280450082143c28d895e808f011c1c380b08097050c0a283690581011e033802100460114014809d007700ec0504029828a051c3c98149028e1e8c0148746807705240a1814500761f44014875c807705240a18145005e00b43a44027803e019c0a48145001600840118045008202c4013891d0046019c005892d052e050c0a2838706ca019c00581970a3624f2013c149028a008401180450082019c005814300aa015c1cd8027070e2472013c1b900ce002c01d892c8043019c008807e803f05240a28021004e007c025804702da019c0a481430245011e0a481450aca253a00fc04713a6012c023824d004e01840a481430c5a13dc27f849500c601ac00f84f709fe12540338147002e282420b8849014a1eda00fc149028618b4033801f067e0cc41f9801700da02a450a842708ea09cc461406b804e012c023824d00c205240a1862d0346019a031c067070e068a030c06700c20e1c0b9406180ce05cc27b84ff092a09340338143028e0184082896f08ea217c04e87b680c3143c28f8a98808f012c013802100d613dc2848343066218c451b804514420e1c03080770c32018c4bb81e70786011a031c631145e288427b8149028614241a18331064a1e7c231839b077a0de435c80550c7e06e40f1855900c628ca03bc04b00ee17c42f4806c80ef008403586310381018631885bc8097008403087990096019c0a481430c5a027a025c04b00c30084033852b0349009e01080271435012e3cc806c804f019c0a4814300c218b40254021804e05e40108149028601dc1268a55020a06b44be40a18292050c0a288330f8a00ac3ab407780ce035c013c02100ee009c08280a1016324d40058066814305e41268045070e06cc1bb80b10d82028431788cc836705240a1839b03660c9402d8463037239b41fb41b380fe019a058c149028a1dfc4448029102d02860a4814307363a140cb805509ee14241e185191311009e03b80b10142009c0bc833906860cc408285230a3a079c0da8989032e0e2c44040a1816201dc013817909ee0ce41a1833101420414291851d0c32262c0da8989032e0e2c444855511150286050806707620044058806700322602050c0b1003e06cc0df80a0836704144c540b18f32012203bc02100ce0414058894300ee05e40a481430f3209344ac81ad864a015c02a8463073606e473740b182f2019c0a4814500820114024879900fd01260338019009224ca036c067002e0064501402189ee13fc14b80210286051407584950a560a5c0a1814501d613dc27f8021092a019c03680190022272c3cc896e80db0a5c0a1814501d613dc27f8021092a019c05882a5002226443cc806c816302c403341a5802225da0d1c017140905ce008898280d701ac033801700ce05240a1800b002224ac31689208247005c091416d808205a600181a4824725343168011128502a60338143028e028c054879a820b004403340d7810a0356008897c810b019c3cc808481770644113408580322942035c33906620b140a1814501d60ce419882c500ce093404280d500d6286c4968105143e00443cc897680d7019c03580bb0016249a05dc149028a02ec4a980410006062414c8001074102ee03380bb1282041453b80110f32264205dc149028a02ec0c4804112b502ee033802108c602ea06ac067001624ba042c24d06720cc41628067010a00444bd8799003228f2042c24d00ce0214058c01112ee1e6404fc019143d0216126806b010a272401383390686027c28e81b4813f027c28e89d4810b01ac126802108c602c453380d50a3a021206ac02706720d0c0c481b10126001433e89990cba39aa058c24d00d6147405840bb812619f433d865d089502c60138339068606d404f8067002226243cc801914e1027e1c58197110902160338143028e296c0cb86ef1062027c3d0407780322552036c01914ed01ae14f82a113b1019e00f833f06720d0c198890e80c7109c2af4061803e25f400889aa8097005c4ff40238292050c011862d0016007c00689a48093007c00589ac8047007c4928149028618b400b892a803f))))) (q (q (q (ReplayFast.packedGroup 6 0x44648468b85d2101a343cbb500162ae2341c00b161919d6657867380162d6a335ccad0ccb002c5ac4661995219560058b548ca73244328c00b1665193e354819b0d7a06e472e841e8c8b34d4321c50f1ab918d641683c309e203d2318ccf90c4f145c6b1462580223192199c0110665160e24085828bbb177468d46239646145c310c00b19010dce218811901aa20b41b9461d8a2e383230dc4c3084208aa30bc3490969184e0068b4e8c2312d424e450b8a2e324225ac1270a15102e25a840a8c1f14545d5460d966a0ca459c45f7801a005c57340a7919203ca018c3870061025647e848d014e1bd475f82bf012a117414182450bee0ab2305c39f09c9180e20788628bff143c5dd45fd8a2a32522fac5171bf517c628a8e34849b091c12645ef8a2e37da2f6c5151c2117ae00b8c5a874f0e9c69545e9801a2c022f3c51717c5179628b85df8a22370a2eec5171b81176e0dc80588bb3145c6c945d78a2e144470345d3801a0ea22e8c00d00262afa2e3c41b192117160098be28b7b003459645b38a2e37fa2d8c5171bd116be1028bdc8b5b145c28a8dee83330664149c29302ed14f622781768757224431b83ab0b5203ec31644df816609b429f853d09be24122cecaf50016315a1cbc871072d134e21584d288ff17e4164440588fe1012197c32f02ed0f161cf83c48b2313a466b442988520d8209ac0b7026a02f21dfc2870092158a0ccc5ad077e06640b2458f81ce087201dc4310075134e313826d07e6134c2d84379846a235c10e8407061a0de42eb85f90a3e0b22269c4d30bb2247a214c57106bd082e214820b1c9516360e6891e858308d446b84070582098c16182e90439162e23f85828b03134c2d841c1899e07022becaaf166a0e1c5a340b1816203ca2bcc2e3058915c620c80668adf064449d45658a2e342a26ec4dd0c25135e26b80448ac3145c6de455f9d020c022a3c30f03c514f621880be87d70d641d983eb0701032617480c882630a8c1084027884a04c401341a389160e0472581a2805300a405f45358c0e0e8218ec5351b060c7466545358a7a14d41528dd28a7b333c1508ce2871703dc1c54539837a131a29ac2a3053e368a206c40d008a12bc1c041a38766068a286c22b075e0d7a285c53d0c8113fe15284fe811f049c05b866301d6085c04782ed118d14262878cbc8a0b144c6bc45038a1e347227fc4730cd513de28b8c6e89b7143c60344858a1e2ff2206c485081913664748e0085770aec26c82a50542333226cce9b19911336287850d0a2234c2028c315061a0cbc1958051030d12fe0b78171008112e61748596846f08dc10e44a98bea164a22fc165030a087a1b9c45f06e510be68b8cb71a8202bc63140b9885e02e224dc3d3072112461cd81b90c81117610f85df0a422262156c5c705de0ab222dc60b0e0e0d8a09ec513174d037e09d813d01bd043e08784b30b05116617182151d1501ee1ef807a888f0cbc2234457874606fc73740cb889e032a223c20705b9110e22380170885111e2238bb3001a2aca223c0130022111a18fc31f1771113e14888ec889711c42398dda888f002456f44438022002c55b4435865a05da216c00b19150bfe29a82fe884f10b4049441f90fe3aaa20bc1d1008104460888060881b11f402244078b26165c22c892287bb103405f43d984da02fa0d2c4f303490b0e14282c2805b13cc01642c1865a0b021d8c2870b8901de187807686170c2c1d8403f87b600fa1eac2a90fc90f3e1dd835e86f30ba41bc419788ae065a1dfc5af09b216b21dbc76f02c103fe14f80ff02fd0ec62668124875f11441ef80448753145c59943a78a1e35421b7c5171c110c6674480e284d7145471b4267955a03dc57a416b89f214041c840f984ce10ac07c4139827209940b540f984360fbc07c85ae8403133c21d84f9092900ee13382010075096e131812703d202dc12d808f056a01040f381cb040e0152047c08f042d096e08582ab01d50446135825b0081039e11782330081029e24685b30dea0afc75f858f0bbe0c6429080a706dd033611b821d0376101c06680990002039c2598110874308b447d4399888e06fc25f8676871f11cc25487848717024c15280fe8707145c638437f83fa0c540ae81e28347122c1c083af074e0fc41f981a3089e12e4022422b80ae08ac02c404d860e01321bcc5d70e55035e6d7851101ad0dde1318371843605ae0b5821e86d7235c49185ca82d717040b2828b02d5039e1f580e701310da601383ee86cb0a8c23a837b06a71af432d844a86930f541ef805686870d842e9835e867f02f42c085ae867704f409d84710b161ba219cc41107c90cc611b821a864b143c2898b5c862714dc2e080408623076c39c42e1861a0c5c07542db816e107c06842c384e605bc02042c1865e09740ba429997ca2fac5ef832917c10a1e12985e2849b045420780be8483109c113c3f304170fbc1b1882d09a212b444f804484030d8c2d884dd062615842ed41f988b214e2043c20f05b6021a0f3c1cb02bd07861ec804483b301540b4805c834703b40d180f083ab098c0b241c984120a14020410385c60c341b8404d899a01342aa81028383114402241bb880e0fba034c2e100d106ce10483dc835b082c2c641a79be60a846c741a5871e0daa0d1c311026d065e25a83db0089) (ReplayFast.packedGroup 6 0x19f434a8149883e0bf208bc51f0bad027e237809e818300743e0836300ae04b424e40af8a3e1b0a037c603022d019e05783c918b5017e02f801d08cd017e00e8dfe807b003459d4031801a2cba00ec20b048219ac0fa803d003a00c40ad85290ca611e402f403d80de00740fa831f007a160c00188d70062056c11a821d061a09cc14485cb0802019c016835d081e02542db88ef0586158c0c48297048e005c63e817d0cee1a642d086750c0e198201ec1f50062056c01e806f8ca6017e20d8017006100f600e81d7060500c600e81f50062089c01e852908f208aa01ec421063e007400181d308be0ab41d5856d00b900c618f801d03ea00f400282ad006206dc639805f07e6122c6b6405f81821032018c1f5063e00f400e82ad04560c7c00e81f5000600f404a82ad0ca616dc11a88d70b0608744778247061a0a5c16182730ac60cf4144818903c6172c2008067005a01641ae805f081e357c0be86770cfa1a6431e803116f601bc5bb403d803a07d400183eb000a10640a48303007a06842068c7283430c7c1d981a106bd10360058b14829305242064419803a07d41f58375081a0c0c115440d803a07d418f81af06e2097437586b087d70c7c00e81f5075e08ac0ebc31f003a0ebc1bc845b07e506de0eb80c18842106418f83b30182103424581b707e100f618f83f307de163423e83eb036e00f2181c2350606235c10e8407061a11fa1aec3ef07e60c7c11a8401043a019c02280e906920d7223cc51f0605116e00e831f012a14a411a88d70a42162c10e830d01f615c4139805d067a078a214c6df19190f6e143825d0d5d0ab6143837107f6012c12e82ac87a311d41528586875f23d41438e9507430fec0204385845e086a0d0c35b034107d60fa837d851e0c9e583800b0a890a3e57f800b18bd07d628b865283430c7c20c861a832f072c1a5816082930c7c0fa83b3044e065c3b984fb0a1900e61c3803880a3074c31b82a700a209c200ec01d051e005c00e40c18292030200ec01d0a3e0c9c18f801d08f2068423d4327863e00743618d630343074c4488637054e09c40f88317034207620d1c4cb09ba0d8a00ec1a3003a0a3e0068ae8803b068c00e8c74845714146b141a3803a15220a4c583063e122c0d18429142e0fc2069c6070c65030618f83b306b21084286847d08060e0425d828e803b0c7c0d7801d1952007418f81af0ca9007606080d3003a065c62b401d818208ac0698c91029232b462b8003000a327c18f854d195e181c2898b6d15d232ac1c38583044e15c42148419099602343b984c307b61ee400e8780829303042a28c908183052411583af064e000c0028de1032e37541c2831f0a9a144c5918de318622e1c6ef860701820e1c2c182270ae210a4265808d0ee60f6c3dc43278bba052611583270cca19cc30382a102920e84207846306fa03d21d7c0d30de908ae1d7851b0ca6143c0058b528247138466b40d381a60f440918c7d04563212227c4f7193108ae656829f063e327c657864f08ea0e6c263836306be06e411543d181a6048c1d7c51b06a7128464840d381a60c7c1d983590832108428684fb08190c9e0058b1c8247048c332422b80b210642614123824608ac193800b16450c9e14f800b16b614d45a24123824608ac1d78db91b2e36a46c582a308ea0c9c1a983f6875f08ac6c38db70546181c1d084751b49048e0918e0d0a2e355a091c12309ce0e160058b1e8247048c11580d30596092c14f87e103720594153845b04e20c5c1c2851700162c0c29a8b0e870b1bcc7074123870a048c6cb4385870a0414681438584560e14113840f0a2e0f442278d10870b034c15d8d991b0214d46c8432589c6364a115c4050a3608ac113808d0d7e0e14192800b0a1e2d7a192c3af00160c921d7c31f044e10842c5857108520ebc2ed848c870b1b64001851b097a0c7c11384210726034c2c5810f0ae210a41d785db163e36f46e18c2d170603041c2857a8bb7092c14f85db0fc11afe35f851b09c5101628d86c28457034c18f8405044e15c42148421075e08aa37ac00b15e91bce303844f0156216a227c6070291033e22780ce883f06e420f46ed8a32128a375c2870d5e14b4373c2c1077d18d631a83628dcb125c6fb46e3993e002c5a246df80162cba251c4a31bed0fb628e83a686fb227c1f641978346122c11383f108420df40cb835e8dbb145c6fe46db9b8a145c68f44358b82058c21a81e4811b113c0464245843622b4122832d059116361f9858d07dd1b660058b388dab0a8c23a82d68b57003455f430391ae08d410e830d04e60cd42d583028b6f14642db46d38a1e2ffa2dbc8d7046a101c2db821c897b12f470346c39166175c6a845fd802e31922f6cc650a2e17f2266c4cd0d8617b469646c38a26145c6ad46bf80162c6a35cc00b16bd1ace0058b3a8d63194c2898b57001632aa357c1c707aa0102156c7e50081025604a88fd0a360ab2356c005183d1a9e00887308d4b12f471f85131c0d12366ee850f1b81045e23a86a905461af472e8723022d0c7e246820b063d1a8e601869d8a262f8a246c0090022082c574445d8d3a34d2223c5131bbd0afe0018b74855b1c0424682bf055a11721a5c1fd088d069627881a4827704ec1a5453588ea14d234ec5151c311a6e2888e128d271764685468f97c6)) (q (ReplayFast.packedGroup 6 0x13e42198028811f197406e4035806a007425e4035806a14a42a6808e806b1534202803481470024586409b83a60752047c0af006b00d46a5408d88ee156201ac08d09ce023425e8199011e028c68583750ae6164401a809b03fe0e34317812105b500d61d181e3054a00d467f82c306c90e8e680800d161d078e01d838d18b218bc09040a3811e023468580a3097a06640f1803b08fa318a0f1ccf91ab2078c65d8035806a355a0f1c57308e632d428e8508811f12f40468199011e078c67685eb1a2211bc60c83750076343c68287b50d921c8437882970481078e04680a303c50b6e25d8af883ff005c68041e3897a066404681e3007617f462c41e39ab2319425e808d011e078c2378375037a090414b84c705b5078e0cc82c319e21be4289839b19fa1f0432083eb03fe097c0f1408f811a023c051c01719f1023e63284bd011a06646a183b308b6023a046c4bd07da02340cc813908f2028c6888bbd1a1e316c1d184150781028e0cc84790272028c5e6801118d9028e0cc84790146105424c82af06460a5c123821702ca168c0f244998932028e5d88c6f013f06fc04f408d87da066404680a31a22127609c8d0f06e2091c1318323082a316a051c4bd0332028c1ba85910ae604e4341848300162c3a241c2a50f59028e2c881990272028c6378c6d054a0aba051c377033102361f68199097a04e40d184830d06106409c84151ab211bc30383c106460e6c0518363093a023426787bc89071064632442f86c600b424e43ed885e066423c83ed178a0044631447d98be143c23e447984c607540f281f10b46085a22bc263086a0752217c4bd033210bc0cbc139007e35246848d470b2215cc1528607010a1eb40dc81d518c500fe09c835907660d7c1b8845104c603ec21b81970efa133c01f8380885f350c1dbc13906b20ecc1af80c106e211441318437091204b4016803301d90df6630800b16010d962418784866711cc271430389e604ca07fc47101fd08261db82090fdd0b6e0068b0c833310140cc4277824e09b41ec81e905b509ce23a83f70d5639aa0ccc421033206de00e8d38833309dc26e8277097a06640db857300be132c273859104e60024581830307460d941be42738b222f141818333085e2f320dbc277036e09cc582442f89be2ec20dbc52b036d0df658684df15b909de25e81991ab209dc68c8afd06fa345c2178d031a26143c28f8d1c885f16940068cef055e002c69084df18b90df668c8cb308e62bf41d9852b1a0616941b1840f00f23484005853f18b909de6ac84bd033209dc295859100be10bc1be8456885f0a8c31b824704261a5c1c68d4284ef12f402f81b79ab2066423c84bd00ce09dc0db40678b2215cc06282cb0922019c2178d2680cf0f240338d0485370d7c14d877289c739ac73f86f08923164415184df034623943038d470792343a241c6c90e421bc222bcaff0a1e147c5844199815e06621bec00d19f106de581800d19e906660db81990906138c02f8d5904ef342c0a382c3001a09dc57f42c3982e0fe467841b79a3606642418d0b00be35641618147036e02941be41b7836e34ca20ec00b18b51036587800b18dd066624184211a2a341c20e8421160206640058c608333108469f82a11a6e11bc22b8bc3033234f42068491098d139e5e4801319f1138e57e800d19dd13865e280091605137657e8009177d132e5e78009161d120e23c8d428383049c04583490906070225ec4211a7112ee006800b18b110762f48cf284ab0cb412a404783a61dac08d841d04ba011c44844a183a6089a24fc487077912660088bce84ab0cf412a80e680df0e7c03741518d2a1c9410981510b9d10ae27c84f1091d04d62e0853d02690e9623982a30a610b9e267848f09f210ca12bcd291a6a10ac699825719690476200811c8117049c3318eb9074a0b9c1628007061a022c05b441f8c0e11d420f448b87e21ad41f943a5824e198c75c82e700660b14187805487330e941cc434d88220d32126c24d01c50d361f286c70d921adc35d834c88ff1264073c0e7043511f628e8c6688f31474361445f852e08da18ac12711e6199a047c12700ba1f040ff81e3056a0c54047445b824e01743e0803300e2151c07544559202199a215cd29082234ca210c00f160d0246048833f84da10ac19f441f854a1e2220cc25b04c6049c33381e91205103615086070f110666059826d047a072c0cc40ff81ee03fa17cc2a105f10916122821e87d7049c10d8667016e08bc48043ab801e006456e42d380360b4a1c2c2a5071d095e30384fe8377095c1c240cd819a06ec22a8330866f145c19b8d6286bb169c2dd80f4866f145c1d4831f0012002c6488be306e6137a18fc517122608b2181c2a3093d0146106889103a618dc028824703b2045409386d50b210906331812701720902161c2a1055f11bc303807910e21e22116c1170c62145c11683a900be364c1e4859117260644144800b001224ec6488be3048e049c2e0816303d205da116c6310a2e0ab46c9800100be0a245f18e0d187e0a8423781af044a3824108860704590ab600483a88513175c28d8e0e84e700245e34241891e12cc07542039122074c294873904f60cdc1018207030e18b409382c6844f07640b0420b824e07620fac2af030d075e62d852518d106de1fc8c1a8343) (q (ReplayFast.packedGroup 6 0x3b414b80ca81ab09ec02a8071044d032e231812705ce199c12382130d2a1a4472a86790002089c0dc80cb02fe03546c783f716f903561cf837a8197145c16d4081824e020404dc0b3047a07a40e58176810312f4026808b08c6049c0008199062a091c12c8269010201040e582268103049c08580eb052e0b8c1748e63081e03543b882950a2a144428e85990285013604d804d008e14940658081164e002c64340818196013404d80810a4a05e40eb800b1615020602680dd0a56056c19b80808137013410180478136011c0e9863711220a9c12e834b00820aa410e82eb030d037602684bd019614941b740cb806a045c02640818a3e209a037c3ed0b6101a623a82a50c0e107c263839b0aa606e41af890b03660582026c06f00be01bc14e81c1009a0894040859100d230a409c80cb08e20bec152838d0cbe18bc0718345022a06e40ea80dd055e304420a86f710c50376609800b15b1032e6258c49189a181c2398085090606e40ea8c0c80d301bc0268225010207042ec815b0b2204e414e8043019611c404e82a5084e0e340c9818b0cbe18bc07180e1068a06e418381d50a2a03740e186850cae01a42e687b10e4a0fe43668c9301561ba206ec38d0c5e0d140dc8115054a0abc06e80ab09fe155443140dd80ba0ee464b40cb82721b7423980cb193e0374241800b169103760058b4a81970a94239813903aa098c18881b90396039c1a2867b0a2a1c8c71b86f11c690206026806f03820a7404e80cb0016020428b8b36810304e404081010c39032e20c850a813b145c1444081844a17ba026c1c100de08fc0d28591018a0b3426f804d06460c241e482ee809b14dc1ca84df0266032c1658591053a0374167844b0a6e0e5430c859b0ac20c7c152838d11ca1ebc429865f0c5e02740708345009a020437c431f9656002c64440dd84ee145c165859107920372166c1a5059608fc062806f0b22070414e81a306760c7c6128c33186a30bc61b82cd055d0c7e18f8c2718963124626829f0df50cee1658591053a0cec082844b03460d5c437838d0c5e378c152834511ca06e40b081b311be145c2a88dc486af375c6ec8ddb0c0e0a94472433b853a068c16585910a2e0c7c06e8da71b521bf46d540dd9bfa0a7c23980dc86472b2c0058c0a86132b240058c0885f7145c62142ef95a2002c60642cf9632002c63b427782b60cdc6d241a5834a09dc0e0862300de08fc0d282770382056c19b86e2834b0694618806f047e06940e0831f188d0696037823f03820b3c17d8de306120d8c0d2839b05de0c8c19d86f907f20d1e3108b1e8677376420a8c828647022c2ae802a86130d6c22884c301810bee1b0835f081e0e6c6f182ef87821582167c06f047e070428b831f1bed08fe1d181c08453145c34d4225876e00fa0e0c06f053a04c601a8d52809f1dd408486c9048e19e4262816480670d641d9835f08a203044848121085e07cc21b8033009e1224076412187660d7c0e0835880df01bc23b4101882a0c8c123837081bb010c1128511029a08a409888b50cba1b34348828b047e0bbc07080e307d21c8447180690156173c3948669061501be14080dd07d604842c881390202108426e8db71b4a0b3c615806f18490b3e13c86950262041213cce550d9a0bec3544101824204e41f581010d0221041ab410187d6037409084210b220b3c0808507027212ec0cd81b9016609e2080c139188e1584112810107f20d92167c6dd0272141c0078b2a82430484140c00f169d07b61cf841e824303741f581210b2207b428c80d683db36946da8639073e36c2090c3eb01ba031421084e7095616443408263107a09740ef80cb024210e40f68281059e104c22d42cf854a11c443188490dd222a427f87f50d9201341a385190d710a065b2800b196107b623882470a9a104431c833b0dd222a43dd839b073a1b1c36486990cf216842cf85150c0a187c184844d050215a42dc81c90e1e1c6c16787370fe216d40f6809289570fac06e84ab084113ae1528471073e008c00c83c10d7a103c32d80e3195a045433744ab89ee1644021815b0956003c5ac44ab88e2104431c86e9073e1b2432c86790e4214542888505054a13fc1a280930b9a0384304818f031612ac2754505801e2d8a27bcce50bea13dc23982a50a62003c5a444e78a0a139c2c843b588e214641da44e789ce141c288800f0a322c92283c14d09cb395436682fb09c9141628285910a12141c0078b288a1314240a68e550c16003c5b04509882222dc0a645078c7212ee1cf84ba8a0b3394273c4e70a0a003c5a5450588220534366877509ef003c5a644e7801e2c8226ec8410032144428c8c7e86af091c00c84e709ba0d5c6424121803214642888ca081bb108406e827707d9037621083ed0832049c1f580dd0242022a1abc46f1d56192434a83571cb1139e00c800f15cd1376007801915dd12ee0078b26871706441c54499972e386c0c8809282630894098447988e60a9426344778b6212f222dc00f15d9012e025858e87d7148c1f58e2308420fac1b744338a2e10b62168b2c87db145c16a43eb874600d21dac51101ae390c6ee86471c810e8e28e85d686cb003c59742db9bfa364416f8dbc858708ec2cb41ff81e6141c07641e3858a029a0ccc4f3076a155a090c2e7091e13c401540dd89de) (ReplayFast.packedGroup 6 0x1eaa028c0250a2e12f2012c033009a014409c804700de000414e82250b2201f42bb808b004a0e3431785d9054a1264157867f172900966c88dfb1bf22e3c1528024811737f46cc8b99071a0644317817d08be117203ec03300a201bc11280c5008e164409c829d034601f46998d051a6a01a46974081893a343203ec05100de089414e8047006601e60cb8d4480df0144019804d00f2033c2c8807d0d02098c037407d827202042d880470272022c000807c8117034c6c8407d827201f419882630032026a040cdf31bfa385c2a08e1a80fb04e403e80df010213ac5d6408181be07b4307407d854a09ac23985310be101e60288047027200cc02680010a46020403c8cd7020211cc152807d1bda2e346f880258cfe0094378407d80fa2e542988b9680fb19fc33d800f0e462cdc3788b3880f3022c6824051806601340288079000201f42c880ad0176147c2ef80cb8c6e091c44884730546042416b840f022a0d8c0b4862c8177164400080bb020a15842138191170d02ee2c88277054611cc000804f07920534207865d01c604545c7810b085102b6019807900a201f4056851f0d3502b62c88de302b602b419b8daa815b0f2436e407d87660a6a03cc0510066013406e808100f200042bb85910a3e179431b824705460b5c08a84a080f30204019804d00a20374062807d0086056c165800100f215340ef86810b22091c05680bb1b06361400c8c7701660ed205dc4730546084c08482d7112e1a5418381c50cba1b3434480e10f0a1b5c253843f0a2a0ffa056c0dd0b2211cc340824703be1534165807d054a225c0568dbd1b76037c5c140ad854a11cc021815b029a0b5c377856f0cba1b34183818f031603843c281c3094e041a03cc04d0066014406e80010596020405685911b02031403c8d911b3a166c15184730086056c13c80190d2a1c9410882130b9e1734111830504a21a8434f85110cda195c185827f1d3d01e615184730176034c6cf8da100f2181c3d6840f11ca032c63d40d39b2a0f146cb40bb9b36369c1d28da8815b164405680bb1b7a36ec06f8b89073e00640cd82d116d102ee15284730176045c6e88dcf170a034c012867e822f037c5c483c51715037e152867f04f219f205dcdcb1bb214c46eb40ad854a11cc03e814d0cba395436680e301c2037c3ba8785022a129c207811707b202b428386a905720f1c05d8b8c815b11cc15280e3191a104c056856f1735045e0a686cd0eea1e1421f82a508e6197407084a701c6132408a80df1caa01f402181170a0e1aa415c83c7017637c44ab8b9f0dc21eb4190813a817710fc20784c9022a15bc05d8247015a3a9405f89ae822f379420784130822328c5d1810b817e091c2b740dd80fa14ac000852301ba04066c7800f1635037604082bb01ba0404085867d029a19fc5c1410b88e6197436680e30eea0454055840f07b2322c0078ae2820311cc0218101029a197436680e301c21dd43c285150156129c21f84c907fe1b44334812506160c1c042410188e61b6c6dd85311b8d0376578800f19a102066f9800f16750146019804d019e000406e80c50ae602046898d351a4e0a3c13e805081030a7416580811a0634446868afb09221072040c29d0b2203942d280ef09be349c1e4808081df03940d188e501da0f2469080691a3d03b66a386071a89039669183c91a9103762958359081e344c65a8d05009e34d2067c4211a49032e077861504d202fa045c0330a46349412b8d2e806700cc2338dff006700cc09c804d04b60004045842f0736089406585170196096c067840c81ab105405740cf8272096c14e80cf0d0604e412d829d019e10541e0800b1605033e6318c6918da11bc30385130f12117c63540cb853a096c09c80cb019e04e46fb83c1082a1b62067cc8d192e324c23786070f12117c2f640cb84b602e63598c98815f0e1c4a2409b991a324c1e28c968117022c02680330a2e096c216825b07d9022e026803304b610841be40338066017c04580330135022e019808a8137145c6f3800f166102662d9808b884234da019c0af011600cc1a38517010331740058afc80670204019808b0132145c1938099851e056c19b84288067013404080010066177404c851d01ae0d6420783b306be1474150809b08c60fa475e86cd048e05440b185c10525026e389838081331474114864481170134040829d00020294093808b044e048423180b903720904247829709f612d41cd80990136032c7378d8908c2362a065cdd708c2376204dcd8d1cde376a04cc29d02b6026428b809b019610f468684611a1d032e6a284611a8d026e6888e6f1a91026604c822d1bf237ec2308dfc813334bc69984611a6902062ee80af0102013406e80cb0002013406a809b01da077c340883d044e091c0b380e501320884107868d0ce2033c1be8517029e2e340c88d8e819f00641d58517089e31e42b78b6a8133148c24784f9095a033c04c40ed81da388a04dc1270135032e026800101ba020406a80cb0202367c69d8e2b173e38a42b7824b048e0c5464e410181960204076c36f0841032e0ef80cb024e089a06ec08b01ba10cc1be40dd81160fb404583aa810302bc04040d589a200b2065c16503e60c5c1134081810201bc25e4081824e026c02684bd0102049c18881e901aa072c020810b01d6)))) (q (q (ReplayFast.packedGroup 6 0xa5c0018701000a056c04b81890ac60a144508175040e00340678059073602bc56a832915b102be287835115ed025e0be867d1caa143c0068af70afa050201ec0af01ad005e00986a50e0208d40ad8097007a148446b821d11ea06ec0018041002e0dfc06140178ac60604204801681af037406b84a30026003430640dd8d4a08d404b863a81af053426c40cf819e0ca406b403d856e098410c4013807a004c11a811b02b6147c10e82b30552026404b81bb008206742b181fd0187081c00b4099846a087404c88d6815f05342354099880e032430084f906d500f6009803b8a3e1a9200bc2dd0885004e009851d064a000c00b800d16b5005e00b8013013200ec0068130807718ec2e2803b0079026600d800d167d00f61d9800d0a4618ec59b8b39037a11e45788031896a049c1a4835e802f004c0a680dd001a143c28e8b508027004c6d28013000a30a400b8031002636dc1fc800308de0c0436486bb07ee00345534031802605346d640178026003458d40138026005c002800d15a1005e0018099002600c411a801707f2235c10e8297015e158c5d0800d018617dc5a6838f007902be04c80130062235c11a821d061a00342fb82550a1e01245a3403d82ce339200bc14d001a2d0a009c099046a00140a5803d02a2041410e8003052e004c00d800d002e156c5508ac515622b6c01d8387015e11bc56c8021081e1af43df87230de22b5a0b3c8a1041504160a6810482a300140068acc807b026411a803d02ce235c10e8003052e05a4006815100762d6c1fc87b30bc2101a0a8c017001a05440908aa282d3000c00d800d155604845a04167829a184a01ec09901ba000c0b3803d046a087414b846f001a18ec554803b0b0e2ce459a85190a722cda0b3c01b0b7903760a683888133000c04c8e2f0a2637dc04cc0dd000a244c2228513013204845d340dd829a03720a8c00d002e2bba071c0e3003a37a2092c3ad0249053e11888ee829b006c0a1c00d003a2cfa09dc68b059104d61e88df2824b073c0d6805a823f046400e82010b1904661f881cd0159042600e81a881ff0ad410f40998a263912015c00d024a2c7c0068125163600340928099005600340928b3101fe149c59740ff800a2b34554801b165a148459b81bd002e004c5718ab9021203fc578410982b6049c1b98b3904921f8414b88d906560cd413783dc805704940068b1b0056026600e801b165900ae002801b165a2cc459d801315720a8400b8ae302122cdc0de87e102fe091c124867b1672026408c843115e215fc01541099662148c1e581090f7e2ce42bb840f023d0496092800d0a1e146c5a94125801a0494098c50f0a3a2d4a092c01b001a2cfc556801d000a2d3c5ad8b4515a604861c3811787f2042e2af80208213049c1e783bb0c2d041e0b5840a820b001462740ef8aea07ac1f040ed8a1e390a072c4fd1bd1038e00e84fc81bf11ac26c40dd898237fa06bc013001a2b02067c013001a2b0a061c013001a2af205dc01d068502b600e848a814700742e44079803201e2026c4210099027e0128cf680a301440084025804a004203ec4cf091d017e1a78300802302ec5e480cf002202ec04f8d2900be01f204fc0bb002a06da02fc50f0a323532008c05f0272027c1f1807d0176017c0088d2b0a8a098c0ee80c308fd01f603e809f81762f2203ec0bb01ba02ec03e80bb014602ec02f80d7015a037c07184570022318c637809f18b5038e396862481bf00d415e851f046e1332056c0bb0a5602b4008847c81bb002458240d780be035c13181d5026a058a06bc0bb0c49035600e8e1c8177145c05d8be281a7135409b40bb817614642eb40cf8272017a05dc5d7017605e405680110a1502ee28f85d8815b115c02fc05f1792145c02f8be28137003c55f4085801e2aca040c4751cd5017e00a809b1a72026c68d8081013602ec067805f0002021405640cf8102148c04d80010261020604d80bb0102148c02f80858a4a033c00480d2810302ec04d80810109034e5de80ab1789033e5818afb0157032c0d0408581562f240048afb037e021416f40818176026c067837500be034c0048b6701022f02069c375154a2bfc040c081015d033e04d852b09c1032e2378e550d9a0e5c1bd40bb880a026c26540ad806a02ae03e8bca8133196c72e8098813b00245964085848e021204dc2ad0bcd0266365808b854611cc3ba824d0425021621a81648103103c31a407d80122c2a03cc01100162aea034c01906a5019e2d8804c80a3019c0348051004901a60db802480cf00cc2104051803a16c2027c00f16b5013601a8d3a808f049c0754025804a146c1d380250b86027201fc5ad1a7100ce00783a8804b009402f8099004b009428b803300a200fc2c8804d0002009402780470a3e18dc12384a1022a190c03386d50a05019e2c880cb1a2d013e028829d007e00cc2b98591018a01340008025009e04e40d18d5900f202041c6865f054a019c0dc81d501c601a45b98c6d015602ba034c06918d203545b8407980660094028829d007e01e40274067868a0214317838d01d9013e2c88573018a0b2c027806700fa137c19340678b22013c68680671a0501f62c885a501dd013e0728d10807f014401280330a56147401f8359081e145c281864301ae013c274406f83a60b740b485a90606) (q (ReplayFast.packedGroup 6 0x108400180f11ada03242878d5f16ea35dc6bd8d750a360e1c1cf8d7d083e0a840468cc481e3006c287851d1ae9032600d80950122053204ac0950032032206cc1cb03b60102064c095003a153a05ac01d0b59025604a800f15d1025600e8c9a811b0e7c1cc808d17a606e411580698b060474320889d012a0782013c02700260752013c0f101920014034804509a614640bb852100060cd411d85bf0b2a036420180c7004e0644021814b003a005418e8009167a2aac2ad8af304e62d02013c1df0d02009c0ec80b5092a0fca078c6ed0a32000c064801d01a203c40078b8d1bd63344290813481e32bc45548b350a420f4459d40d18086007408040c9800a01140348519000603440bb8521066a08ec04885bf0b2a164c17a80c9008e03c423180f5094637040828109001e2cd2084c015032d0416021801d034e2e346f585871b1d03d6002800300d203440bb823b066a02442df859305ea165429085190192011c00e850f17fe005405740d1802600740a0851901a10256212848707e5011603480cd01f20954082818b11ae08d412f821d039e0424098840706d612dc1748173008a010407a80950a32032207ac235043a235c20382e90026007402182c906f217cc1f980fb024a02dc00a80f4826302a421283688213004c0c58b13001e0422088c0dd0c61042600e80dd1ac1041606e810480d301a400e8519015d03be02185d880d3146403440d1802611ea05ec0130349027e00e820101450216054813280eb00741f1809e80df006c16980190705010e0218143005501ae06e802a8087006c015403b84b209a4020402b807601ac021802a80d701ac098819b038e067a021c06b0262066c0e3871d0476105a015c02b033604c4035800301de056402185bf067e04441958075010a01bc0c04075833604c4015806b008616fc08881cf02b2147c00e8525000603bc0e3852b03a606140ae8075017a01142c185fb021e0bda05ec16d08461602021c06b033603bc01581cf01a204c40e3851f0a4a0564294801d000614ac2ca8593080603240c381d302ba01d40228043084a02f2035c19b00d6055c0844181803a010a084c19b026205c40c182a681fb13cc280810880d704c40cd851f00c305c40ac82390d4900ae030851f00550186098819b038e0a1c1ea804103a20acc07e8153030d00ae294806b00c200ac0048be2805701ac030800f0016324409881d30336071c030800301de14ac0ba848d005637a2035cb3300c311b429481310336000c03081d302c2059438e815300d6061c18682c700de0ba413e815080c304c4292819b0a56002400581c50bfe018405281eb048e075c11081ef0302068c0ee41eb833604c405280610a4a14ac0b181ef0302068c0aa81dd8a0201942ca86a483af121426d850f17ea2f6c06588ae838b0024007820481df00140cd4075872601d41b680ee83370144098406b838e074c042819b00d504c66b18517038a07546b8409f8262027a0eac01d029a359a0e7c4010b2a114c1f7419f82a6067c07e804082a3101c3524061866a0964030414182823582006c00d02a105de0bb8050839b00140668024817f02fc14c41c59ac633e40e2852b1ad907160018b75000a0e1c294851f038a0fe4287810b1afd05e60bc8016838b143c61041c3803a37320e0c01d1acd06f600e80ae8223071c088412f83b604bc0ec402b8aee048c5c984a309b20e3432f802b188213b4709402b805639ac1518e0e837708ec2544085833e07d2021c043010901e617184b88087010c00a807900122b920dbc0150367002459f409d802a0272041c44101060fc204fc09f003a33ca09bc13709de044a03bc58900ee0562060c0190b8d00b600e80c1005a0d7c1b183df0c2101b600e8025035605ac0b1817100d906b6150817f079a19ea0d4c01b034b006445d412d87fa10ea079c2111b75024e243812d01e5008e0118e570125034e07880d301d503d62878d68817703d448880ba834718a441d836080ef06ac024811305c2057c18d8077014d026e0c8809a830307bc3b983c309e2135c07a409b97f6146c6028011000a2ebc008869d030206845ec851f034a1a1c5ea82a10a32026c5f380a517d60abc0d141a58a320fe4600851f17ae051c0d1c51d17e5068609c819d91ae0b0412e83be80db01b41ee419b82e20a2c0ac419987f20d320cbc50f001e2ae205bc5ab17a61a8c00880b707b6235a05bc0bf016e064e008818f11ae08d41d8825d043a164c2ca82c90bf203220c8c01d0137026c5f7418f91ae08d4477826504ba1b9c04c418b84c6235a0c0c24f17d102fe28d801d013616ba042c079010a2eda05bc5d117a5005e05b80bf12020a3400b4177911e0774020825902ed05e645081d882d709640b5417783ba12fc0b14151801e05420bac6410e3e227201ac03519f505ae134804882d3009467641678026150a0a8c00917a105360078b168283003c58941318a2e358208dc5171ac90416028863081bb174c00988be81af22b410f80bf0cce04bc16440cf88ea0e2a061cba50a1e2e4a015c50f187d004e00180c30026147c01540c3801a2d4c2878b32815f14ec6f4401785220562009c0130a36005a04bc4931665005e0098527002d00f611a821c802f004c29483250d4a035c00b803d012e00342878b46812f08d400988d7043a) (ReplayFast.packedGroup 6 0x11dc0068003173900360008e1f00ee003400f801b0a2638940e68c44801b00346e6401b803e003400e8387022e006c0218dd28037006c03b401d803a387200fc0131ac200346e6801b803e0392006c01d0036379401a801b005e0834006402f8026358200dc0130036010c6be8013003600746b680350242001460e401b806a083400e8e1d001b02bc28d80e51b9a02bc01b803f070e37cc237800d028e14646f6400d870e37cc6e6803707ea06b41c38df3003637340d38b3f006e06e4022893b1d5600bc006800b0d2a322c32e8e5501c20dec4418cd0808b0e1c12381b91be6006c6e681a7167e000c0028c3900160034645815f04161a040598cd11bda138c6f8403f9b9a02bc2978037003601145278a53034e37cc23780210b0a1af4360818d032a397436587230c5e3aac01f83e70b9a09d417e4045800a389c0908c448087146c057403f803636ec0d380f2806f006c6ce40358002387a015c25d056a085a011c235043a04e40d082c10ac60b942938098803f0684057400d8012003404d85ae803b1474057401b9bd2059c015401980022d3a00bc00102b600ac5f08bd517be02ac05f8bec802b00046e28cdb1bf20f24701401180261592000c011000206f2008c5d50002001e007846c8003000400b801f002a04e4046819d000d000628e8001003e005400b8139011a067400886e28003007c00a8017027202340ce851b0086064c0088519003600041ba801d007e013402d825d010a018c02e80570372072c06c80370b1e17e414b817f0a9619dc2b5863f1c9a003c00c8aea803b007c00a8017027202340ce851b0086064c008851900b200cc00e401f811a033400b40158222007c00b851d011a000446b82350006158c10e8023026200541868043011a005c022837f0a3601a40ec82c901f601e448f83f2804706a4000401f802e0234000801f11ae1d54186804904aa02f200fc0dd00de023400b851d008a006c06e8035031235b428d8d7d0002095400f806304be03fc2c880230235007e04680170a3a011407c801b01ba062428d8d7d0002010c02a81fb003e01a400ac015016d007e01a8d6d0b22007c06780231845015602a81b105ca163a02ac32b01b5013628d809f00fd00fe196833505921f3a00fcb7716f207b45b7401b81a2144c00d8043003e2c440078000803f000401f80ef0841004600880170832007a01fc0170272010c0ce8db28037010c009869280030374000801a803f004400b851b0086098c02682448003007c00183750382007c28c80170272004401f80010066106402c801d8556025400e81cb01b2094c073401d803a015402e8073093e028a02cc017083200cc28c8139003a08743e780930b1e018c03881cb00b20ef41eb8074800300fc0e0801f0022000400b804d00b60974033858f00e2072c16e4067802e070401f805b04ba04e428d8043020604ea02dc011002e146c021821b115a087c11780d905920cbc0af404d802e04e428d8043003a04fc131813101ae047412a8233043e04b423482c8807f007400f8519000202d4026401f802e070400d8375003e00fc02d8067039a025a033c01b06ea007c00b821b043a146c021825d05920ba409f8139080e020a02dc017027e04e4002819d010500fe00b801d00b608cc118803e80b7070400b8139003a016c0ce81cd008a019a02dc04300b627dc048804313ee005c14380491d260c3c2b3405b802e04e400f801b06ea016c00283770107146c08f405b8022146c00b808306ee0dc4145809104ba03640e48041010a152c103805b095e126a048c01102c20a2c06c401f802e007c1298370803f005c00d8375003e02444778233012f007401f4091802e007c0088419006604e402080d9012208741138095815203a4056409182c2005c00f8011012204e410a8093083200cc021801d13ee0724103805900ea14641de40758a36007403a83d307de11042a54091883204e410f81e7040e076402c80e90145007e00b803306ee007a019c2b51d25007e28d8017031e053c00282870272012425f81590106046407e84810722152c1b8801f02c1006e28e80d4802f005c00d801d006601de0098d668067006c00e8de9003600742a1401780a2010c00e801b1b3a005c00d81c2802f006c28d801d1c4e007400d803319c2007400d851d1c3a007400d80950a3600cc021831d08ea000c00b82470a660b5c0d981b9022a089c04d4017800a058c0b281530372005c1a28115063100ce00d801d0066001404a80030a36010c093804f012205ac12c826902b202c42bc848100ee011a048c127000a057c00b81db0356078a027c00502a605e2019c1b30135006e2ea801b0086003c58e4027802a026a00dc01b00a2001400d8027001e005404d84930036025c04a809100a2003c5ac851916aa181c56980030542146c021803302aa08e411d80d902be01a4134845904ce043c30a88148067006c04b8095012201440078b59003a0db4150851b008614645aa8607006605640c481ab02d605f40af86770372076c31f8615058a15641aa88d08067000c0488171025e16fc25f85f90b25009e28d804e8037025c06480970036004c01980270455006e00d86308193148c0194097801e2c8a03ac4f303ed01be0378074811b038c0078096806700cc00d8d628067006c02180950066))) (q (ReplayFast.packedGroup 6 0x6fc16f400d8016001c28d8009168a006c5ad400b80122c8a002c003002a009400980050da6001e004846c800b178c0028027001a146403581650136079418d83dd0d4d000e0098025002a001c00080170046059406c81b907f61a04001800500162d3c56983f9001e04e40528b2315d2028420783e50d921b1436786790c961a5c014834100562d5a007c0010046002c5a7800515a6000c556801702ca03640d1801d08da2d6c28e81211689002e00880170046059406c81b9000600bc01881a30016144c061801d174e14745d488d717422e1c01082fc8017008c00b8031034600bc0b280d903b606e4340820900060014287801d001631542228c5111ae1474618801b188d002e1fc802d0a3a003c1c3811708ca002a016c0110a1e129471e80ed08f2048409184a3076600b200ec51b03761a92005cceb003a002c657400f8002125c251823b0092003a018c0a50272001401a402f8002005c011816501b20fec3408003000a00bc260802b08d500be00084c10002008c34080170346000c0b280d90412001411d800b194a11ac036851d001f17e425881070a95001e000800d050200540128013000a008c0038681001a003c5ac846d15a62d540cc851d1689007622a8144800f008c00b831307f600343408003000a0074003802b800206ac2fc851d0586041c0fc854b09ea0192014c011155a11245a94023802e008c014823b01b21c72014c023002e00a412e8231074100a622380050046005c12182e305da000c1238221027a00a400082d9098100a610786950a26124c222864d010e022420d804719d1008e01783fb007600c413682630046091c0018005006600ac08a80370a1e123409180c30052314201bc5f9080d00a6014801080670044018802f04c6008c1238003000a144c2238445005633a45d38115005303dc014829f011e1a52018c02f0046000c093802a805f008c0018017005e0c5c0ac816f02ba00c4019813900961ac2019c005006600d6005800100220d4c6428ca5181e146428d851d07f232a46578147193d00ce000801108da2c8c5a78ad30a32146c28e83f916aa2d6c0a38b44806304cc16e84f30b5100be0118003005705640ae81d88047008c00b804903b60d9a011c02305e600ac13681508057008c17282f30656005c003800d0d4a00f4138835d0b25008e035800311f2005c06c8160802f000c0b880170372058200bc00100d6178c12c8005050e05c40868017050605640c48247066a0cb4011800d02c2147405d84f90a02044c3b9839b00a600ac28d862a805700440bd867b1cba16740148dd500722e1a014ce510021008e0008011001e2b4c5a78b5902f60fe475b8338803b003c249401780d60cf419a81b500c1005601280050002005426c8c3f004a004c00a8653166600bc0088b33004600741e4801b006200ac0118b33003a02941ba80290012005a014c011004600741e48cd9000602941fd8127005a05d40f483dd073605740ff802908c60bfc708402b80020044052801d06ea0ac466e8003001202fc0d783fb005a00ac70a40318022029400e837519be384c0018009002e06bc1fd802d1c2e00ae483817480471234011868f006a01ac00e8375035e0ebc296402383161a9200ec4a3003a008c352401d891a128c0008dff000600ac33e867b0cba1b3472e85d5001a2ccc29380311c1e022c0048cd7003a2f8a018c65106a500ae0088e0717260be42938e0e8053036409380c705e20b940754015804a004c00a8b33005e2ccc01481a10a3a1b92014c06b0a3a0014001802b0a36002c0048c8d013601b418881270052013c2bc815880570044015851d00062e3c0028c3b1b7a339414f80090016026c64681af09be37e46fd83330a3637f2015c0010a3a37d200ac0250026146c000802b002a06846ff8e0f19ae004400180310cfa0d140dc816102de0594131825d01820034437868f00f60b72018c4e50196003200ac06b005600140018031057600cc0208919000201ac00882cb05760dd40628577035e032c0558209002a19f43928ccd11be0d142a885ce806700040088dbf19aa30f45c880810cb2196c348867b029100c600080111c0a372466f8b3b079200ba015c03103e201ac28d802b0062000c2bc803f058900c6002802b0a36000c1ba80330062026c01b8029824e00a201fc1ab02b200fc020c031013500a60358001016203ac21584b300fa00a201fc037024e013a01bc01105aa003405c803701560d1a01bc0011662002c64740338656029c09581290d1d00ae00180330056000c0198287009205640a784be806b0b540064033850e0014118803300821704131821507f6029c09b80d2806302740188009167500c6000801100122cc40558b1e803702ac0084013804a006c0098d6280370094009850f003635d40098d6d0026001460f8031070e0afa018c0011ae2045c28d8d7c8037009401880130d5a00040088003002600d46b88b7507f20e146628b1700122f4c00e801a806b0034009814c806300940098d7d0a1e146c0098d74805f003c0064025800203740128cf8804319f472a86cd00be0082008c06b1b26004400285648023364c0088001005e364c2ec8169000630a45bf83f90a1e36bc28e8da50a360e1c0858db6805f00046d6401f8012026a00ec3b30061006e0058c74801b) (q (ReplayFast.packedGroup 1 0x22000c013002a000c0028001000e037c003801f0031001e003800981361b4a003c00704c61a9a003c007048e146c005800d0a4600440048b5516b6) (ReplayFast.packedGroup 0 0x1ba000c3138000800701440a58001802600540018001036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22537 : (runProg 6 (evenMask 217) (s22537,get4 s22537 0) p22537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h68 h98 h116 h117
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have good : Claims4 f s22537 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5133,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1236 96),(R Z6412 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2165,(R (R Z7159 u52 52) u116 116),Z2165,Z2165⟩,⟨Z3208,(R Z7749 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z472,Z5422,Z472,Z472⟩,⟨(R u32 Z1432 32),Z6614,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,(R Z7343 u98 98),Z2328,Z2328⟩,Z3528⟩,⟨⟨Z681,Z5834,Z681,Z681⟩,⟨(R u32 Z1577 32),(R Z6797 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2481 112),Z7500,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨Z1070,Z6134,Z1070,Z1070⟩,⟨(R (R Z1919 u69 69) u97 97),Z6980,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2958,(R Z7633 u98 98),Z2958,Z2958⟩,Z4875⟩⟩,⟨⟨⟨Z158,Z5183,Z158,Z158⟩,⟨Z1307,Z6462,Z1307,Z1307⟩,⟨Z2226,Z7222,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7782 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z519,Z5550,Z519,Z519⟩,⟨Z1484,(R Z6714 u68 68),Z1484,Z1484⟩,⟨(R u48 Z2352 48),Z7372,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3578⟩,⟨⟨Z740,(R Z5958 u68 68),Z740,Z740⟩,⟨(R u32 Z1627 32),(R Z6831 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 (R u113 Z2718 113) 117),Z7520,(R u117 (R u113 Z2718 113) 117),(R u117 (R u113 Z2718 113) 117)⟩,Z3869⟩,⟨⟨Z1127,Z6230,Z1127,Z1127⟩,⟨Z1990,(R (R Z7010 u52 52) u116 116),Z1990,Z1990⟩,⟨(R (R Z3025 u51 51) u57 57),Z7658,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4955⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5237,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1355,Z6506,Z1355,Z1355⟩,⟨(R u48 Z2248 48),(R Z7252 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3393,(R (R Z7835 u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z567,Z5671,Z567,Z567⟩,⟨Z1512,(R Z6743 u68 68),Z1512,Z1512⟩,⟨(R u48 Z2403 48),Z7415,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6026 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6855 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u117 Z2770 117),Z7539,(R u117 Z2770 117),(R u117 Z2770 117)⟩,Z4733⟩,⟨⟨Z1167,Z6300,Z1167,Z1167⟩,⟨Z2026,(R Z7085 u98 98),Z2026,Z2026⟩,⟨(R Z3104 u116 116),(R (R (R Z7691 u52 52) u98 98) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z5056⟩⟩,⟨⟨⟨Z354,Z5287,Z354,Z354⟩,⟨Z1399,(R Z6556 u98 98),Z1399,Z1399⟩,⟨(R u112 Z2287 112),Z7311,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3451⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5744,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R Z6768 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),(R (R Z7455 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3756⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6084,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6879 u68 68),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u117 Z2827 117),(R Z7588 u98 98),(R u117 Z2827 117),(R u117 Z2827 117)⟩,Z4779⟩,⟨⟨Z1195,Z6356,Z1195,Z1195⟩,⟨Z2079,(R Z7130 u98 98),Z2079,Z2079⟩,⟨Z3158,(R (R Z7721 u52 52) u116 116),Z3158,Z3158⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5141,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1245 96),Z6422,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u98 98),Z7176,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3224,(R (R (R Z7755 u52 52) u98 98) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5473,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),(R (R Z6658 u52 52) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2336,Z7352,Z2336,Z2336⟩,Z3542⟩,⟨⟨Z702,Z5864,Z702,Z702⟩,⟨(R u32 Z1581 32),(R Z6801 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),Z7504,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3853⟩,⟨⟨Z1095,Z6150,Z1095,Z1095⟩,⟨Z1934,Z6988,Z1934,Z1934⟩,⟨Z2984,Z7639,Z2984,Z2984⟩,Z4903⟩⟩,⟨⟨⟨Z261,Z5189,Z261,Z261⟩,⟨Z1317,(R (R Z6470 u52 52) u116 116),Z1317,Z1317⟩,⟨Z2230,(R (R Z7232 u52 52) u116 116),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7792,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u3 Z529 3),Z5572,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1497,(R (R Z6721 u68 68) u98 98),Z1497,Z1497⟩,⟨(R u48 Z2362 48),(R (R Z7384 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3615⟩,⟨⟨Z762,(R Z5974 u68 68),Z762,Z762⟩,⟨(R u32 Z1642 32),(R Z6837 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u117 (R u113 Z2725 113) 117),(R Z7524 u98 98),(R u117 (R u113 Z2725 113) 117),(R u117 (R u113 Z2725 113) 117)⟩,Z3873⟩,⟨⟨Z1137,Z6250,Z1137,Z1137⟩,⟨Z2009,(R (R Z7026 u52 52) u116 116),Z2009,Z2009⟩,⟨Z3044,Z7665,Z3044,Z3044⟩,Z4992⟩⟩,⟨⟨⟨Z309,Z5257,Z309,Z309⟩,⟨Z1375,Z6520,Z1375,Z1375⟩,⟨(R u48 Z2259 48),Z7268,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3399⟩,⟨⟨Z591,Z5704,Z591,Z591⟩,⟨Z1516,(R Z6752 u68 68),Z1516,Z1516⟩,⟨(R u48 Z2408 48),(R Z7424 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6042,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6859 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2780,Z7545,Z2780,Z2780⟩,Z4751⟩,⟨⟨Z1177,(R Z6310 u98 98),Z1177,Z1177⟩,⟨(R u48 Z2039 48),(R (R Z7089 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R Z7696 u98 98),Z3115,Z3115⟩,Z5060⟩⟩,⟨⟨⟨Z372,Z5303,Z372,Z372⟩,⟨Z1403,Z6570,Z1403,Z1403⟩,⟨Z2308,Z7316,Z2308,Z2308⟩,Z3460⟩,⟨⟨Z660,Z5749,Z660,Z660⟩,⟨(R u96 Z1549 96),(R (R (R Z6773 u52 52) u68 68) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2466 48),(R (R Z7476 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3761⟩,⟨⟨Z992,Z6102,Z992,Z992⟩,⟨(R (R Z1865 u98 98) u116 116),Z6921,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2838 u115 115),Z7600,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4812⟩,⟨⟨Z1199,(R (R Z6378 u52 52) u116 116),Z1199,Z1199⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7134 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3179,(R (R (R Z7735 u52 52) u98 98) u116 116),Z3179,Z3179⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5145,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6434,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,Z7184,Z2203,Z2203⟩,⟨Z3248,(R Z7760 u98 98),Z3248,Z3248⟩⟩,⟨⟨(R u66 Z500 66),Z5511,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1456 96),(R (R Z6668 u52 52) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2343,(R (R (R Z7356 u52 52) u98 98) u116 116),Z2343,Z2343⟩,Z3557⟩,⟨⟨Z721,Z5871,Z721,Z721⟩,⟨(R u96 Z1601 96),(R Z6806 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7511,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3859⟩,⟨⟨Z1101,Z6166,Z1101,Z1101⟩,⟨(R Z1972 u98 98),(R Z6994 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7644 u98 98),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4911⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5211,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1338,Z6484,Z1338,Z1338⟩,⟨Z2235,(R (R Z7242 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3331,(R (R Z7806 u52 52) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z545,Z5583,Z545,Z545⟩,⟨Z1502,(R Z6731 u68 68),Z1502,Z1502⟩,⟨(R u112 Z2377 112),Z7397,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3619⟩,⟨⟨Z768,(R (R Z5990 u68 68) u98 98),Z768,Z768⟩,⟨(R u96 Z1646 96),(R (R Z6841 u68 68) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2745 50),(R Z7528 u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3877⟩,⟨⟨Z1142,Z6262,Z1142,Z1142⟩,⟨Z2015,Z7054,Z2015,Z2015⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7674 u52 52) u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5014⟩⟩,⟨⟨⟨Z335,Z5262,Z335,Z335⟩,⟨Z1385,(R Z6534 u98 98),Z1385,Z1385⟩,⟨(R u112 Z2273 112),(R (R Z7278 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434⟩,⟨⟨(R Z617 u68 68),Z5716,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1520 32),(R Z6756 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z7444 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3707⟩,⟨⟨Z920,Z6058,Z920,Z920⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6864 u68 68),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2796,(R (R Z7552 u52 52) u116 116),Z2796,Z2796⟩,Z4760⟩,⟨⟨Z1185,Z6324,Z1185,Z1185⟩,⟨(R u48 Z2050 48),Z7098,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z3133 117),Z7703,(R u117 Z3133 117),(R u117 Z3133 117)⟩,Z5064⟩⟩,⟨⟨⟨Z382,Z5309,Z382,Z382⟩,⟨Z1409,Z6582,Z1409,Z1409⟩,⟨Z2313,(R Z7322 u98 98),Z2313,Z2313⟩,Z3488⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5782,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),(R (R Z6783 u68 68) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R Z7491 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3820⟩,⟨⟨Z1017,Z6114,Z1017,Z1017⟩,⟨(R (R Z1869 u68 68) u116 116),Z6955,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R Z2866 u52 52),(R (R Z7612 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4822⟩,⟨⟨(R u32 Z1215 32),Z6392,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7140,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3184,(R Z7739 u98 98),Z3184,Z3184⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5160,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1302 u81 81) u121 121),Z6452,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2217,Z7203,Z2217,Z2217⟩,⟨Z3261,(R Z7767 u98 98),Z3261,Z3261⟩⟩,⟨⟨(R Z508 u73 73),Z5540,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1474,Z6686,Z1474,Z1474⟩,⟨Z2347,(R Z7361 u98 98),Z2347,Z2347⟩,Z3564⟩,⟨⟨Z736,Z5942,Z736,Z736⟩,⟨(R u96 Z1605 96),(R Z6818 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u117 (R u113 Z2708 113) 117),Z7515,(R u117 (R u113 Z2708 113) 117),(R u117 (R u113 Z2708 113) 117)⟩,Z3863⟩,⟨⟨Z1119,(R Z6194 u98 98),Z1119,Z1119⟩,⟨(R Z1976 u98 98),(R Z7000 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2998 u114 114),(R Z7651 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4927⟩⟩,⟨⟨⟨Z289,Z5230,Z289,Z289⟩,⟨Z1348,Z6492,Z1348,Z1348⟩,⟨Z2239,(R Z7248 u98 98),Z2239,Z2239⟩,⟨Z3339,(R (R Z7818 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5649,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1506,(R (R Z6738 u68 68) u98 98),Z1506,Z1506⟩,⟨(R u112 Z2387 112),Z7404,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3663⟩,⟨⟨Z777,(R (R (R Z6006 u52 52) u68 68) u116 116),Z777,Z777⟩,⟨(R u96 Z1650 96),(R (R Z6846 u68 68) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2749,(R (R Z7533 u52 52) u116 116),Z2749,Z2749⟩,Z3881⟩,⟨⟨Z1148,Z6286,Z1148,Z1148⟩,⟨Z2021,(R (R Z7062 u52 52) u116 116),Z2021,Z2021⟩,⟨(R Z3078 u52 52),Z7687,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5028⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5266,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1394,(R (R (R Z6548 u52 52) u98 98) u116 116),Z1394,Z1394⟩,⟨(R u112 Z2280 112),Z7307,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3445⟩,⟨⟨Z628,Z5731,Z628,Z628⟩,⟨(R u32 Z1531 32),(R Z6762 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),(R Z7448 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3716⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6070,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6872 u52 52) u68 68) u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7556 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4773⟩,⟨⟨Z1190,Z6346,Z1190,Z1190⟩,⟨(R u112 Z2065 112),(R (R Z7122 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z3145 117),Z7710,(R u117 Z3145 117),(R u117 Z3145 117)⟩,Z5068⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5363,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1425 32),Z6602,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2319,(R Z7333 u98 98),Z2319,Z2319⟩,Z3521⟩,⟨⟨Z677,Z5815,Z677,Z677⟩,⟨(R u32 Z1573 32),(R Z6793 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2477 112),(R (R Z7495 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3825⟩,⟨⟨Z1042,Z6124,Z1042,Z1042⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6969,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2891 u116 116),(R (R Z7620 u52 52) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4861⟩,⟨⟨(R u32 Z1221 32),Z6402,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,Z7151,Z2145,Z2145⟩,⟨Z3202,(R Z7744 u98 98),Z3202,Z3202⟩,Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5137,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1238 96),Z6414,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R (R Z7160 u52 52) u116 116),Z2168,Z2168⟩,⟨Z3210,(R Z7750 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z475,Z5453,Z475,Z475⟩,⟨(R u96 Z1440 96),Z6622,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2330,Z7345,Z2330,Z2330⟩,Z3531⟩,⟨⟨Z694,Z5849,Z694,Z694⟩,⟨(R u32 Z1578 32),(R Z6798 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2482 112),Z7501,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨(R u117 Z1072 117),Z6138,(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨Z1924,(R Z6982 u98 98),Z1924,Z1924⟩,⟨Z2959,Z7634,Z2959,Z2959⟩,Z4878⟩⟩,⟨⟨⟨Z159,Z5184,Z159,Z159⟩,⟨Z1309,Z6464,Z1309,Z1309⟩,⟨Z2227,Z7223,Z2227,Z2227⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7783 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z520 3),Z5561,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1485,(R Z6715 u68 68),Z1485,Z1485⟩,⟨(R u48 Z2359 48),Z7375,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3589⟩,⟨⟨Z743,(R Z5964 u68 68),Z743,Z743⟩,⟨(R u32 Z1628 32),(R (R (R Z6833 u52 52) u68 68) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u117 (R u113 Z2719 113) 117),Z7521,(R u117 (R u113 Z2719 113) 117),(R u117 (R u113 Z2719 113) 117)⟩,Z3870⟩,⟨⟨Z1128,Z6238,Z1128,Z1128⟩,⟨Z1993,Z7014,Z1993,Z1993⟩,⟨Z3031,Z7659,Z3031,Z3031⟩,Z4957⟩⟩,⟨⟨⟨Z300,Z5242,Z300,Z300⟩,⟨Z1356,Z6508,Z1356,Z1356⟩,⟨(R u48 Z2249 48),(R Z7256 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,(R (R Z7836 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z573,Z5675,Z573,Z573⟩,⟨Z1513,(R Z6746 u68 68),Z1513,Z1513⟩,⟨(R u48 Z2404 48),Z7416,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6030,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6856 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2774,(R (R Z7540 u52 52) u116 116),Z2774,Z2774⟩,Z4736⟩,⟨⟨Z1173,Z6304,Z1173,Z1173⟩,⟨Z2027,Z7086,Z2027,Z2027⟩,⟨Z3105,(R Z7692 u98 98),Z3105,Z3105⟩,Z5057⟩⟩,⟨⟨⟨Z356,Z5291,Z356,Z356⟩,⟨Z1400,(R Z6560 u98 98),Z1400,Z1400⟩,⟨Z2295,Z7312,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5745,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z6769 u68 68) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2457 48),Z7460,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3758⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6086,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6880 u68 68),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u117 Z2828 117),(R (R (R Z7591 u52 52) u98 98) u116 116),(R u117 Z2828 117),(R u117 Z2828 117)⟩,Z4784⟩,⟨⟨Z1196,(R Z6362 u98 98),Z1196,Z1196⟩,⟨Z2083,(R (R (R Z7131 u52 52) u98 98) u116 116),Z2083,Z2083⟩,⟨Z3163,(R (R Z7722 u52 52) u116 116),Z3163,Z3163⟩,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5142,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1247 96),Z6424,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2184 u98 98),Z7177,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3234,(R (R (R Z7756 u52 52) u98 98) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u66 Z496 66),Z5480,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u96 Z1450 96),(R (R Z6660 u52 52) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2339,(R Z7353 u98 98),Z2339,Z2339⟩,Z3543⟩,⟨⟨Z703,Z5865,Z703,Z703⟩,⟨(R u32 Z1582 32),(R Z6802 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),(R (R Z7506 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3854⟩,⟨⟨Z1096,Z6154,Z1096,Z1096⟩,⟨Z1943,Z6990,Z1943,Z1943⟩,⟨Z2985,Z7641,Z2985,Z2985⟩,Z4904⟩⟩,⟨⟨⟨Z262,Z5193,Z262,Z262⟩,⟨Z1330,(R (R Z6472 u52 52) u116 116),Z1330,Z1330⟩,⟨Z2231,Z7234,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7793,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u3 Z530 3),Z5577,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1498,(R Z6722 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2364 48),(R (R Z7385 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3616⟩,⟨⟨Z764,(R Z5978 u68 68),Z764,Z764⟩,⟨(R u96 Z1643 96),(R Z6838 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 (R u113 Z2726 113) 117),(R (R (R Z7525 u52 52) u98 98) u116 116),(R u117 (R u113 Z2726 113) 117),(R u117 (R u113 Z2726 113) 117)⟩,Z3874⟩,⟨⟨Z1139,(R Z6254 u98 98),Z1139,Z1139⟩,⟨Z2010,Z7031,Z2010,Z2010⟩,⟨(R (R Z3046 u115 115) u121 121),Z7666,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5001⟩⟩,⟨⟨⟨Z310,Z5259,Z310,Z310⟩,⟨Z1376,Z6524,Z1376,Z1376⟩,⟨(R u48 Z2260 48),Z7270,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3412⟩,⟨⟨(R Z612 u68 68),Z5706,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1517,(R Z6753 u68 68),Z1517,Z1517⟩,⟨(R u48 Z2409 48),Z7425,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3703⟩,⟨⟨Z883,Z6044,Z883,Z883⟩,⟨Z1723,(R Z6861 u68 68),Z1723,Z1723⟩,⟨(R Z2786 u114 114),(R (R Z7546 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4754⟩,⟨⟨Z1180,Z6314,Z1180,Z1180⟩,⟨(R u48 Z2044 48),Z7091,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3121,Z7697,Z3121,Z3121⟩,Z5061⟩⟩,⟨⟨⟨Z377,Z5304,Z377,Z377⟩,⟨Z1404,Z6574,Z1404,Z1404⟩,⟨Z2310,Z7317,Z2310,Z2310⟩,Z3462⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5764,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6775 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2467 48),(R (R Z7478 u52 52) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3762⟩,⟨⟨(R Z1014 u52 52),Z6106,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6922 u98 98),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2840,Z7605,Z2840,Z2840⟩,Z4817⟩,⟨⟨Z1200,(R (R Z6380 u52 52) u116 116),Z1200,Z1200⟩,⟨Z2110,(R Z7135 u98 98),Z2110,Z2110⟩,⟨Z3180,(R Z7736 u98 98),Z3180,Z3180⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5146,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6440,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,Z7186,Z2204,Z2204⟩,⟨Z3258,(R Z7762 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z501,Z5524,Z501,Z501⟩,⟨(R u96 Z1457 96),(R (R Z6670 u52 52) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,(R Z7358 u98 98),Z2344,Z2344⟩,Z3559⟩,⟨⟨Z723,Z5872,Z723,Z723⟩,⟨(R u96 Z1602 96),(R (R Z6808 u68 68) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7512 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3860⟩,⟨⟨Z1102,Z6176,Z1102,Z1102⟩,⟨(R Z1973 u98 98),(R (R (R Z6995 u52 52) u98 98) u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z7646 u52 52) u98 98) u116 116),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4912⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5213,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1340,Z6486,Z1340,Z1340⟩,⟨Z2236,Z7244,Z2236,Z2236⟩,⟨Z3333,(R (R Z7807 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z548,Z5597,Z548,Z548⟩,⟨Z1503,(R Z6732 u68 68),Z1503,Z1503⟩,⟨(R u112 Z2378 112),Z7400,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3620⟩,⟨⟨Z773,(R Z5994 u68 68),Z773,Z773⟩,⟨(R u96 Z1647 96),(R (R (R (R Z6842 u52 52) u68 68) u98 98) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 Z2746 50),(R Z7529 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3878⟩,⟨⟨Z1143,(R (R Z6270 u52 52) u116 116),Z1143,Z1143⟩,⟨Z2016,Z7055,Z2016,Z2016⟩,⟨Z3052,(R (R Z7675 u52 52) u116 116),Z3052,Z3052⟩,Z5015⟩⟩,⟨⟨⟨Z346,Z5263,Z346,Z346⟩,⟨Z1388,(R Z6535 u98 98),Z1388,Z1388⟩,⟨(R u112 Z2274 112),(R (R Z7280 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3436⟩,⟨⟨Z618,Z5720,Z618,Z618⟩,⟨(R u32 Z1521 32),(R (R (R Z6758 u52 52) u68 68) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R Z7445 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3708⟩,⟨⟨(R u66 Z921 66),(R Z6062 u98 98),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1765,(R (R (R Z6869 u52 52) u68 68) u116 116),Z1765,Z1765⟩,⟨Z2797,(R (R Z7553 u52 52) u116 116),Z2797,Z2797⟩,Z4763⟩,⟨⟨Z1186,(R (R Z6326 u52 52) u116 116),Z1186,Z1186⟩,⟨(R u112 Z2058 112),(R (R Z7101 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3135,Z7704,Z3135,Z3135⟩,Z5065⟩⟩,⟨⟨⟨Z383,Z5322,Z383,Z383⟩,⟨Z1411,Z6586,Z1411,Z1411⟩,⟨Z2314,Z7324,Z2314,Z2314⟩,Z3510⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5785,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),(R Z6784 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),Z7492,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3822⟩,⟨⟨(R Z1036 u68 68),Z6118,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z6957,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨Z2869,Z7617,Z2869,Z2869⟩,Z4825⟩,⟨⟨(R u32 Z1216 32),Z6396,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7146 u52 52) u116 116),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3189,(R Z7740 u98 98),Z3189,Z3189⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5164,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z6454 u98 98),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2219,Z7213,Z2219,Z2219⟩,⟨Z3262,(R Z7768 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z512,Z5541,Z512,Z512⟩,⟨Z1476,Z6698,Z1476,Z1476⟩,⟨(R u48 Z2349 48),(R (R Z7364 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3566⟩,⟨⟨Z737,Z5951,Z737,Z737⟩,⟨(R u96 Z1606 96),(R (R Z6819 u68 68) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u117 (R u113 Z2712 113) 117),(R (R Z7516 u52 52) u116 116),(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,Z3864⟩,⟨⟨Z1121,Z6202,Z1121,Z1121⟩,⟨Z1977,Z7001,Z1977,Z1977⟩,⟨Z2999,Z7652,Z2999,Z2999⟩,Z4928⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5231,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1351,(R Z6496 u98 98),Z1351,Z1351⟩,⟨Z2240,(R Z7249 u98 98),Z2240,Z2240⟩,⟨Z3341,(R (R Z7820 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z561 u73 73),Z5652,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1508,(R Z6739 u68 68),Z1508,Z1508⟩,⟨(R u112 Z2388 112),(R (R Z7405 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6008 u52 52) u68 68) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),(R (R Z6847 u68 68) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2750,Z7535,Z2750,Z2750⟩,Z3882⟩,⟨⟨Z1160,Z6290,Z1160,Z1160⟩,⟨Z2022,Z7063,Z2022,Z2022⟩,⟨Z3081,(R Z7688 u98 98),Z3081,Z3081⟩,Z5042⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5267,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1395,(R Z6550 u98 98),Z1395,Z1395⟩,⟨(R u112 Z2281 112),Z7308,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3446⟩,⟨⟨Z634,Z5733,Z634,Z634⟩,⟨(R u32 Z1532 32),(R Z6763 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),(R Z7449 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3719⟩,⟨⟨Z936,(R (R Z6078 u52 52) u116 116),Z936,Z936⟩,⟨Z1796,(R (R (R Z6873 u52 52) u68 68) u116 116),Z1796,Z1796⟩,⟨Z2821,Z7558,Z2821,Z2821⟩,Z4774⟩,⟨⟨Z1191,Z6348,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z7123,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z3146 117),Z7711,(R u117 Z3146 117),(R u117 Z3146 117)⟩,Z5069⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5368,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1426 32),Z6604,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2320,Z7334,Z2320,Z2320⟩,Z3522⟩,⟨⟨Z678,Z5816,Z678,Z678⟩,⟨(R u32 Z1574 32),(R Z6794 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2478 112),Z7497,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3827⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6126,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6970,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2892 u116 116),(R (R Z7621 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4862⟩,⟨⟨(R u96 Z1229 96),Z6404,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2146,(R (R Z7152 u52 52) u116 116),Z2146,Z2146⟩,⟨Z3203,(R Z7746 u98 98),Z3203,Z3203⟩,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5139,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1241 96),Z6418,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2169,(R (R Z7162 u52 52) u116 116),Z2169,Z2169⟩,⟨Z3211,(R Z7753 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z478,Z5455,Z478,Z478⟩,⟨(R u96 Z1444 96),Z6640,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,(R (R Z7347 u52 52) u116 116),Z2332,Z2332⟩,Z3538⟩,⟨⟨Z695,Z5852,Z695,Z695⟩,⟨(R u32 Z1579 32),(R Z6799 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2483 112),(R Z7502 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3832⟩,⟨⟨(R u117 Z1083 117),Z6142,(R u117 Z1083 117),(R u117 Z1083 117)⟩,⟨Z1930,Z6983,Z1930,Z1930⟩,⟨Z2962,Z7635,Z2962,Z2962⟩,Z4882⟩⟩,⟨⟨⟨Z161,Z5185,Z161,Z161⟩,⟨Z1315,Z6466,Z1315,Z1315⟩,⟨Z2228,Z7227,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7784 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u3 Z521 3),Z5563,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨Z1486,(R Z6717 u68 68),Z1486,Z1486⟩,⟨(R u48 Z2360 48),(R (R Z7377 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3613⟩,⟨⟨Z749,(R Z5966 u68 68),Z749,Z749⟩,⟨(R u32 Z1629 32),(R Z6834 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u117 (R u113 Z2720 113) 117),(R Z7522 u98 98),(R u117 (R u113 Z2720 113) 117),(R u117 (R u113 Z2720 113) 117)⟩,Z3871⟩,⟨⟨Z1131,Z6242,Z1131,Z1131⟩,⟨Z1996,(R (R Z7022 u52 52) u116 116),Z1996,Z1996⟩,⟨Z3032,(R (R Z7661 u52 52) u116 116),Z3032,Z3032⟩,Z4971⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5247,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1359,(R (R Z6512 u52 52) u116 116),Z1359,Z1359⟩,⟨(R u48 Z2254 48),(R (R Z7259 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3395,(R (R Z7841 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z588,Z5679,Z588,Z588⟩,⟨Z1514,(R Z6748 u68 68),Z1514,Z1514⟩,⟨(R u48 Z2405 48),(R (R Z7417 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3697⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6036,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R (R Z6857 u52 52) u68 68) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2775,Z7542,Z2775,Z2775⟩,Z4741⟩,⟨⟨Z1174,Z6306,Z1174,Z1174⟩,⟨Z2029,Z7087,Z2029,Z2029⟩,⟨Z3108,(R Z7693 u98 98),Z3108,Z3108⟩,Z5058⟩⟩,⟨⟨⟨Z359,Z5293,Z359,Z359⟩,⟨Z1401,(R Z6564 u98 98),Z1401,Z1401⟩,⟨Z2304,(R (R Z7314 u52 52) u116 116),Z2304,Z2304⟩,Z3455⟩,⟨⟨Z648,Z5746,Z648,Z648⟩,⟨(R u96 Z1547 96),(R Z6770 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2458 48),(R (R Z7462 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3759⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6092,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1818,(R Z6883 u68 68),Z1818,Z1818⟩,⟨(R u117 Z2829 117),(R Z7593 u98 98),(R u117 Z2829 117),(R u117 Z2829 117)⟩,Z4799⟩,⟨⟨Z1197,Z6366,Z1197,Z1197⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7132 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3165,(R Z7733 u98 98),Z3165,Z3165⟩,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5143,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1254,(R (R Z6428 u52 52) u116 116),Z1254,Z1254⟩,⟨(R Z2188 u98 98),Z7180,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3235,(R (R (R Z7757 u52 52) u98 98) u116 116),Z3235,Z3235⟩⟩,⟨⟨Z498,Z5505,Z498,Z498⟩,⟨(R u96 Z1451 96),(R (R Z6662 u52 52) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R Z7354 u98 98),Z2340,Z2340⟩,Z3553⟩,⟨⟨Z706,Z5867,Z706,Z706⟩,⟨(R u96 Z1599 96),(R Z6804 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7508,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3856⟩,⟨⟨Z1098,Z6160,Z1098,Z1098⟩,⟨Z1948,(R Z6992 u98 98),Z1948,Z1948⟩,⟨Z2988,Z7642,Z2988,Z2988⟩,Z4906⟩⟩,⟨⟨⟨Z263,Z5198,Z263,Z263⟩,⟨Z1333,Z6476,Z1333,Z1333⟩,⟨Z2232,(R Z7238 u98 98),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7803 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z531,Z5579,Z531,Z531⟩,⟨Z1499,(R (R (R Z6725 u52 52) u68 68) u116 116),Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R (R Z7386 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3617⟩,⟨⟨Z765,(R Z5982 u68 68),Z765,Z765⟩,⟨(R u96 Z1644 96),(R (R Z6839 u68 68) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2731 117),(R Z7526 u98 98),(R u117 Z2731 117),(R u117 Z2731 117)⟩,Z3875⟩,⟨⟨Z1140,Z6258,Z1140,Z1140⟩,⟨Z2013,Z7032,Z2013,Z2013⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7667 u52 52) u116 116),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5002⟩⟩,⟨⟨⟨Z320,Z5260,Z320,Z320⟩,⟨Z1380,Z6532,Z1380,Z1380⟩,⟨(R u48 Z2261 48),Z7271,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3418⟩,⟨⟨Z614,Z5707,Z614,Z614⟩,⟨Z1518,(R (R Z6754 u68 68) u98 98),Z1518,Z1518⟩,⟨(R u48 Z2411 48),(R Z7434 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3704⟩,⟨⟨(R u50 Z901 50),Z6050,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u50 Z1724 50),(R Z6862 u68 68),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2787,Z7547,Z2787,Z2787⟩,Z4757⟩,⟨⟨Z1181,Z6318,Z1181,Z1181⟩,⟨(R u48 Z2045 48),Z7093,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7699 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5062⟩⟩,⟨⟨⟨Z378,Z5305,Z378,Z378⟩,⟨Z1406,(R (R Z6578 u52 52) u116 116),Z1406,Z1406⟩,⟨Z2311,Z7318,Z2311,Z2311⟩,Z3465⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5766,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),(R Z6777 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),Z7489,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R Z1015 u52 52),Z6108,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z6926 u52 52) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨Z2864,(R (R Z7606 u52 52) u116 116),Z2864,Z2864⟩,Z4818⟩,⟨⟨(R u32 Z1203 32),Z6382,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7136 u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3181,(R Z7737 u98 98),Z3181,Z3181⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5147,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1281,Z6446,Z1281,Z1281⟩,⟨Z2205,Z7191,Z2205,Z2205⟩,⟨Z3259,(R Z7764 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z504,Z5531,Z504,Z504⟩,⟨(R u96 Z1458 96),(R (R Z6672 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2345,(R Z7359 u98 98),Z2345,Z2345⟩,Z3560⟩,⟨⟨Z724,Z5883,Z724,Z724⟩,⟨(R u96 Z1603 96),(R Z6810 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7513,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3861⟩,⟨⟨Z1103,Z6178,Z1103,Z1103⟩,⟨Z1974,(R Z6997 u98 98),Z1974,Z1974⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7648 u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4916⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5217,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1342,Z6488,Z1342,Z1342⟩,⟨Z2237,Z7246,Z2237,Z2237⟩,⟨Z3335,Z7812,Z3335,Z3335⟩⟩,⟨⟨Z557,Z5603,Z557,Z557⟩,⟨Z1504,(R Z6734 u68 68),Z1504,Z1504⟩,⟨(R u112 Z2385 112),(R Z7401 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3635⟩,⟨⟨Z774,(R Z5998 u68 68),Z774,Z774⟩,⟨(R u96 Z1648 96),(R (R Z6843 u68 68) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 Z2747 50),(R Z7530 u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3879⟩,⟨⟨Z1145,(R (R Z6272 u52 52) u116 116),Z1145,Z1145⟩,⟨Z2018,(R Z7058 u98 98),Z2018,Z2018⟩,⟨Z3075,(R (R Z7676 u52 52) u116 116),Z3075,Z3075⟩,Z5016⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5264,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1389,(R Z6538 u98 98),Z1389,Z1389⟩,⟨(R u112 Z2275 112),(R (R Z7282 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3437⟩,⟨⟨Z621,Z5727,Z621,Z621⟩,⟨(R u32 Z1522 32),(R Z6759 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R Z7446 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3710⟩,⟨⟨(R u66 Z923 66),Z6066,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u3 Z1772 3),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2807,(R (R Z7554 u52 52) u116 116),Z2807,Z2807⟩,Z4767⟩,⟨⟨Z1187,Z6330,Z1187,Z1187⟩,⟨(R u112 Z2061 112),(R Z7108 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z3139 117),(R (R Z7706 u52 52) u116 116),(R u117 Z3139 117),(R u117 Z3139 117)⟩,Z5066⟩⟩,⟨⟨⟨(R Z400 u68 68),Z5342,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1414 32),Z6592,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2315,(R (R Z7326 u52 52) u116 116),Z2315,Z2315⟩,Z3512⟩,⟨⟨Z671,Z5788,Z671,Z671⟩,⟨(R u96 Z1561 96),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2475 112),Z7493,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3823⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z6120,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1871,(R (R Z6965 u52 52) u116 116),Z1871,Z1871⟩,⟨(R Z2888 u116 116),(R (R Z7618 u52 52) u116 116),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4848⟩,⟨⟨(R u32 Z1218 32),Z6398,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z7147,Z2136,Z2136⟩,⟨Z3191,(R Z7741 u98 98),Z3191,Z3191⟩,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5173,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6456 u98 98),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2224,Z7218,Z2224,Z2224⟩,⟨Z3264,(R (R Z7770 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u3 Z517 3),Z5543,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1482,Z6704,Z1482,Z1482⟩,⟨(R u48 Z2350 48),Z7366,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3572⟩,⟨⟨Z738,(R Z5954 u68 68),Z738,Z738⟩,⟨(R u96 Z1607 96),(R (R (R Z6823 u52 52) u68 68) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u117 (R u113 Z2713 113) 117),Z7517,(R u117 (R u113 Z2713 113) 117),(R u117 (R u113 Z2713 113) 117)⟩,Z3866⟩,⟨⟨Z1122,Z6214,Z1122,Z1122⟩,⟨Z1988,(R (R Z7003 u52 52) u116 116),Z1988,Z1988⟩,⟨Z3006,(R (R Z7654 u52 52) u116 116),Z3006,Z3006⟩,Z4932⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5234,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1353,Z6498,Z1353,Z1353⟩,⟨Z2241,(R Z7250 u98 98),Z2241,Z2241⟩,⟨Z3378,(R (R Z7833 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5658,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1509,(R Z6740 u68 68),Z1509,Z1509⟩,⟨(R u112 Z2390 112),Z7406,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6010 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R Z6848 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2753 50),Z7537,(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3885⟩,⟨⟨Z1161,Z6294,Z1161,Z1161⟩,⟨Z2024,Z7083,Z2024,Z2024⟩,⟨Z3101,(R Z7689 u98 98),Z3101,Z3101⟩,Z5050⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5277,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1397,(R Z6552 u98 98),Z1397,Z1397⟩,⟨(R u112 Z2285 112),Z7309,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3447⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5738,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6765 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2435 112),(R Z7451 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3724⟩,⟨⟨Z967,(R (R Z6080 u52 52) u116 116),Z967,Z967⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6875 u68 68),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2822,Z7560,Z2822,Z2822⟩,Z4775⟩,⟨⟨Z1192,Z6350,Z1192,Z1192⟩,⟨(R u112 Z2073 112),(R Z7128 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z3151 117),(R (R Z7718 u52 52) u116 116),(R u117 Z3151 117),(R u117 Z3151 117)⟩,Z5070⟩⟩,⟨⟨⟨Z459,Z5414,Z459,Z459⟩,⟨(R u32 Z1430 32),(R (R Z6606 u52 52) u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,(R (R Z7337 u52 52) u116 116),Z2326,Z2326⟩,Z3524⟩,⟨⟨Z679,Z5830,Z679,Z679⟩,⟨(R u32 Z1575 32),(R Z6795 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2479 112),Z7498,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3828⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6130 u98 98),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u117 Z1900 117),Z6973,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2946,(R (R Z7622 u52 52) u116 116),Z2946,Z2946⟩,Z4863⟩,⟨⟨(R u96 Z1232 96),Z6406,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,Z7153,Z2159,Z2159⟩,⟨Z3206,(R Z7747 u98 98),Z3206,Z3206⟩,Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u66 Z87 66) u68 68) u98 98),Z5140,(R (R (R u66 Z87 66) u68 68) u98 98),(R (R (R u66 Z87 66) u68 68) u98 98)⟩,⟨(R u96 Z1244 96),Z6420,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2172,Z7166,Z2172,Z2172⟩,⟨Z3222,(R (R (R Z7754 u52 52) u98 98) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5459,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),(R (R Z6656 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z7349,Z2334,Z2334⟩,Z3540⟩,⟨⟨Z697,Z5859,Z697,Z697⟩,⟨(R u32 Z1580 32),(R (R (R Z6800 u52 52) u68 68) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2484 112),Z7503,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3852⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6146 u52 52) u116 116),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1931,(R (R Z6986 u52 52) u116 116),Z1931,Z1931⟩,⟨Z2965,(R (R Z7637 u52 52) u116 116),Z2965,Z2965⟩,Z4900⟩⟩,⟨⟨⟨Z247,Z5186,Z247,Z247⟩,⟨Z1316,Z6468,Z1316,Z1316⟩,⟨Z2229,Z7230,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7786 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z522,Z5565,Z522,Z522⟩,⟨Z1488,(R Z6719 u68 68),Z1488,Z1488⟩,⟨(R u48 Z2361 48),(R (R Z7383 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3614⟩,⟨⟨Z761,(R Z5970 u68 68),Z761,Z761⟩,⟨(R u32 Z1631 32),(R Z6835 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u117 (R u113 Z2724 113) 117),(R Z7523 u98 98),(R u117 (R u113 Z2724 113) 117),(R u117 (R u113 Z2724 113) 117)⟩,Z3872⟩,⟨⟨Z1134,Z6246,Z1134,Z1134⟩,⟨Z2004,(R (R Z7024 u52 52) u116 116),Z2004,Z2004⟩,⟨Z3035,Z7663,Z3035,Z3035⟩,Z4981⟩⟩,⟨⟨⟨Z308,Z5253,Z308,Z308⟩,⟨Z1360,Z6518,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R (R Z7266 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3397⟩,⟨⟨Z590,Z5692,Z590,Z590⟩,⟨Z1515,(R Z6750 u68 68),Z1515,Z1515⟩,⟨(R u48 Z2407 48),Z7422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6040,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6858 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2776,Z7544,Z2776,Z2776⟩,Z4742⟩,⟨⟨Z1175,Z6308,Z1175,Z1175⟩,⟨(R u48 Z2032 48),Z7088,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3109,(R Z7695 u98 98),Z3109,Z3109⟩,Z5059⟩⟩,⟨⟨⟨Z366,Z5298,Z366,Z366⟩,⟨Z1402,(R Z6566 u98 98),Z1402,Z1402⟩,⟨Z2305,Z7315,Z2305,Z2305⟩,Z3456⟩,⟨⟨Z654,Z5748,Z654,Z654⟩,⟨(R u96 Z1548 96),(R Z6771 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2461 48),(R (R Z7474 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3760⟩,⟨⟨Z989,Z6098,Z989,Z989⟩,⟨Z1822,Z6887,Z1822,Z1822⟩,⟨Z2833,(R (R Z7599 u52 52) u116 116),Z2833,Z2833⟩,Z4805⟩,⟨⟨Z1198,Z6370,Z1198,Z1198⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7133 u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3167,(R Z7734 u98 98),Z3167,Z3167⟩,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5144,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6430,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z7182 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3236,(R (R (R Z7758 u52 52) u98 98) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u66 Z499 66),Z5508,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1452 96),(R (R Z6664 u52 52) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2342,(R Z7355 u98 98),Z2342,Z2342⟩,Z3555⟩,⟨⟨Z719,Z5870,Z719,Z719⟩,⟨(R u96 Z1600 96),(R Z6805 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7510,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3858⟩,⟨⟨Z1100,Z6164,Z1100,Z1100⟩,⟨(R Z1971 u98 98),(R Z6993 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2991,(R Z7643 u98 98),Z2991,Z2991⟩,Z4910⟩⟩,⟨⟨⟨Z267,Z5203,Z267,Z267⟩,⟨Z1337,Z6478,Z1337,Z1337⟩,⟨Z2233,Z7240,Z2233,Z2233⟩,⟨Z3328,(R (R Z7805 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u3 Z532 3),Z5580,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1500,(R Z6726 u68 68),Z1500,Z1500⟩,⟨(R u112 Z2376 112),(R (R Z7387 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3618⟩,⟨⟨Z767,(R Z5986 u68 68),Z767,Z767⟩,⟨(R u96 Z1645 96),(R (R Z6840 u68 68) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2734,(R Z7527 u98 98),Z2734,Z2734⟩,Z3876⟩,⟨⟨Z1141,Z6259,Z1141,Z1141⟩,⟨Z2014,(R (R Z7047 u52 52) u116 116),Z2014,Z2014⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7673 u52 52) u116 116),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5007⟩⟩,⟨⟨⟨Z334,Z5261,Z334,Z334⟩,⟨Z1383,(R Z6533 u98 98),Z1383,Z1383⟩,⟨(R u112 Z2269 112),(R (R Z7272 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433⟩,⟨⟨(R Z616 u68 68),Z5712,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1519,(R Z6755 u68 68),Z1519,Z1519⟩,⟨(R u112 Z2428 112),Z7435,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3706⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6054,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u50 Z1729 50),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2795,Z7551,Z2795,Z2795⟩,Z4758⟩,⟨⟨Z1184,Z6320,Z1184,Z1184⟩,⟨(R u48 Z2047 48),Z7094,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7701,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5063⟩⟩,⟨⟨⟨Z379,Z5306,Z379,Z379⟩,⟨Z1408,(R (R Z6580 u52 52) u116 116),Z1408,Z1408⟩,⟨Z2312,Z7319,Z2312,Z2312⟩,Z3467⟩,⟨⟨(R Z668 u69 69),Z5767,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1558 96),(R Z6778 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2472 112),Z7490,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨Z1016,Z6110,Z1016,Z1016⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),Z6933,(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R Z2865 u52 52),Z7611,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4821⟩,⟨⟨(R u32 Z1209 32),Z6384,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7139 u52 52) u116 116),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3182,(R Z7738 u98 98),Z3182,Z3182⟩,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5157,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6450,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2212,Z7202,Z2212,Z2212⟩,⟨Z3260,(R Z7765 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u66 Z505 66),Z5537,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1466,Z6680,Z1466,Z1466⟩,⟨Z2346,(R Z7360 u98 98),Z2346,Z2346⟩,Z3561⟩,⟨⟨Z735,Z5887,Z735,Z735⟩,⟨(R u96 Z1604 96),(R (R (R Z6812 u52 52) u68 68) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7514,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3862⟩,⟨⟨Z1105,Z6180,Z1105,Z1105⟩,⟨(R Z1975 u98 98),(R Z6999 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7650 u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4926⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5227,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1343,Z6490,Z1343,Z1343⟩,⟨Z2238,Z7247,Z2238,Z2238⟩,⟨Z3337,Z7815,Z3337,Z3337⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5624,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1505,(R Z6735 u68 68),Z1505,Z1505⟩,⟨(R u112 Z2386 112),Z7403,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3644⟩,⟨⟨Z775,(R Z6002 u68 68),Z775,Z775⟩,⟨(R u96 Z1649 96),(R (R Z6844 u68 68) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2748,Z7532,Z2748,Z2748⟩,Z3880⟩,⟨⟨Z1147,Z6274,Z1147,Z1147⟩,⟨Z2019,Z7059,Z2019,Z2019⟩,⟨(R Z3077 u52 52),(R (R Z7677 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5024⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5265,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1390,(R (R (R Z6546 u52 52) u98 98) u116 116),Z1390,Z1390⟩,⟨(R u112 Z2279 112),(R (R Z7301 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3439⟩,⟨⟨Z622,Z5730,Z622,Z622⟩,⟨(R u32 Z1523 32),(R Z6760 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7447 u52 52) u98 98) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3713⟩,⟨⟨(R u66 Z926 66),Z6067,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u3 Z1783 3),(R (R (R Z6871 u52 52) u68 68) u116 116),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7555 u52 52) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4769⟩,⟨⟨Z1188,Z6340,Z1188,Z1188⟩,⟨(R u112 Z2064 112),(R (R Z7112 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,Z7708,Z3141,Z3141⟩,Z5067⟩⟩,⟨⟨⟨Z403,Z5362,Z403,Z403⟩,⟨(R u32 Z1419 32),Z6598,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2317,Z7332,Z2317,Z2317⟩,Z3519⟩,⟨⟨Z676,Z5813,Z676,Z676⟩,⟨Z1570,(R Z6788 u68 68),Z1570,Z1570⟩,⟨(R u112 Z2476 112),Z7494,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3824⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z6122,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6967,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2890,(R (R Z7619 u52 52) u116 116),Z2890,Z2890⟩,Z4854⟩,⟨⟨(R u32 Z1219 32),Z6400,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,Z7150,Z2144,Z2144⟩,⟨Z3193,(R (R (R Z7742 u52 52) u98 98) u116 116),Z3193,Z3193⟩,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5178,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6458,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2225,(R (R Z7221 u52 52) u116 116),Z2225,Z2225⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7776 u52 52) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z518,Z5547,Z518,Z518⟩,⟨Z1483,Z6708,Z1483,Z1483⟩,⟨(R u48 Z2351 48),(R (R Z7371 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3574⟩,⟨⟨Z739,(R Z5956 u68 68),Z739,Z739⟩,⟨(R u96 Z1608 96),(R (R Z6829 u68 68) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u117 (R u113 Z2714 113) 117),Z7518,(R u117 (R u113 Z2714 113) 117),(R u117 (R u113 Z2714 113) 117)⟩,Z3868⟩,⟨⟨Z1126,Z6224,Z1126,Z1126⟩,⟨Z1989,Z7005,Z1989,Z1989⟩,⟨(R (R Z3023 u51 51) u57 57),Z7656,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4942⟩⟩,⟨⟨⟨Z293,Z5236,Z293,Z293⟩,⟨Z1354,Z6502,Z1354,Z1354⟩,⟨(R u48 Z2243 48),(R (R (R Z7251 u52 52) u98 98) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3392,(R (R Z7834 u52 52) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5662,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1511,(R (R (R Z6742 u52 52) u68 68) u116 116),Z1511,Z1511⟩,⟨(R u48 Z2402 48),Z7410,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6020 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R (R (R Z6850 u52 52) u68 68) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2754,Z7538,Z2754,Z2754⟩,Z3886⟩,⟨⟨Z1164,Z6298,Z1164,Z1164⟩,⟨Z2025,Z7084,Z2025,Z2025⟩,⟨(R Z3103 u116 116),(R Z7690 u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z5053⟩⟩,⟨⟨⟨Z353,Z5280,Z353,Z353⟩,⟨Z1398,(R Z6554 u98 98),Z1398,Z1398⟩,⟨(R u112 Z2286 112),(R Z7310 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3449⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5743,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6766 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2436 112),(R Z7452 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3733⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6082,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6876 u68 68),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2823,(R (R Z7572 u52 52) u116 116),Z2823,Z2823⟩,Z4776⟩,⟨⟨Z1193,Z6352,Z1193,Z1193⟩,⟨(R u112 Z2074 112),(R Z7129 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3154 u121 121),(R (R Z7720 u52 52) u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z5071⟩⟩,⟨⟨⟨Z471,Z5417,Z471,Z471⟩,⟨(R u32 Z1431 32),(R (R Z6608 u52 52) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,Z7338,Z2327,Z2327⟩,Z3525⟩,⟨⟨Z680,Z5831,Z680,Z680⟩,⟨(R u32 Z1576 32),(R (R Z6796 u68 68) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2480 112),Z7499,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3829⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6132 u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u117 Z1911 117),(R (R Z6976 u52 52) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u50 Z2957 50),Z7626,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4868⟩,⟨⟨(R u96 Z1235 96),(R Z6410 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2162,(R (R Z7158 u52 52) u116 116),Z2162,Z2162⟩,⟨Z3207,(R (R (R Z7748 u52 52) u98 98) u116 116),Z3207,Z3207⟩,Z5127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22537 ok22537)
