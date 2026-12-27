import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s11588 : Store4 := (node (node (node (node (node (lf 155655) (lf 1581121) (lf 3260741) (lf 105015977410598)) (node (lf 1187981) (lf 1728595) (lf 900799095143366672) (lf 765688906225369100)) (node (lf 2214830097) (lf 8389501029) (lf 95662612267036) (lf 882808888037507132)) (node (lf 12685058227) (lf 14020102025499227553852) (lf 9150449851752004452406) (lf 12685058227))) (node (node (lf 4630683653) (lf 11953940559313576148996) (lf 3318163) (lf 909834883244310596)) (node (lf 10268876947) (lf 12618104422856248573974) (lf 900799098633388048) (lf 7305793435686459179020)) (node (lf 3959808043) (lf 202317522370664) (lf 105558217064476) (lf 1062958370959196230)) (node (lf 66524279136309) (lf 3162371) (lf 7600959383852160712768) (lf 66524279136309))) (node (node (lf 5033271307) (lf 57729259987013) (lf 3277173) (lf 15838576735)) (node (lf 7896026202252887867526) (lf 1925351) (lf 9150368770466037219352) (lf 1062952873400696870)) (node (lf 11142328850567594852366) (lf 13724936101522781798452) (lf 7084387489496965791790) (lf 11142328850567594852366)) (node (lf 9224227824150620029082) (lf 3326229) (lf 963880279742267464) (lf 9224227824150620029082))) (node (node (lf 9664831620) (lf 42336231399437) (lf 837769590745808950) (lf 891816085010481160)) (node (lf 10478020867438799962124) (lf 7047274535) (lf 837753101896597528) (lf 12616958008)) (node (lf 133602945179827) (lf 66528306077753) (lf 864790090541957172) (lf 133602945179827)) (node (lf 8389107741) (lf 3522863) (lf 6980100104) (lf 8389107741)))) (node (node (node (lf 1597573) (lf 12953567420) (lf 3260743) (lf 134153237332006)) (node (lf 10134659219) (lf 12470404365078690807826) (lf 9150368766067990708240) (lf 97865930522636)) (node (lf 4362346513) (lf 15906717924) (lf 98961147199516) (lf 12617318460)) (node (lf 16443220149) (lf 115457138689183988937637950) (lf 900819989354315830) (lf 16443220149))) (node (node (lf 1220741) (lf 47834058006599) (lf 3309923) (lf 107759119622212)) (node (lf 810731505810817156) (lf 67626072694859) (lf 1116971880478883856) (lf 111060070252556)) (node (lf 102266259726474) (lf 1990771) (lf 1117002666804314140) (lf 134156257230956)) (node (lf 35737953542169) (lf 3293443) (lf 927847081589702720) (lf 35737953542169))) (node (node (lf 13624270987) (lf 13490512069) (lf 3187075) (lf 846753699786227720)) (node (lf 10268885140) (lf 1089999768121016514) (lf 7379508360984463310872) (lf 11408965674)) (node (lf 1433745) (lf 2023543) (lf 9150485876150976970798) (lf 1433745)) (node (lf 4362575931) (lf 3473693) (lf 1117005965339246668) (lf 4362575931))) (node (node (lf 9731956875) (lf 12322920488879339945998) (lf 6715299469142098378768) (lf 13153894408)) (node (lf 270351) (lf 8121032807) (lf 9150449835259330035736) (lf 1062957271447273528)) (node (lf 1089973376486105234) (lf 16712122612) (lf 900818889842688052) (lf 1089973376486105234)) (node (lf 12886450362) (lf 3424567) (lf 882810539720867852) (lf 12886450362)))) (node (node (node (lf 1597579) (lf 680003) (lf 3408207) (lf 882810542271004722)) (node (lf 12013756563) (lf 2007251) (lf 9150395787665754980368) (lf 909804095509299212)) (node (lf 1482885) (lf 909391) (lf 100060658843676) (lf 108864805060676)) (node (lf 31339772796967) (lf 2023615) (lf 7379562422871689527354) (lf 31339772796967))) (node (node (lf 2617368583) (lf 98531217785703672605851654) (lf 3375473) (lf 13557555274)) (node (lf 5838921751) (lf 778319) (lf 83567984214040) (lf 1062926485121990668)) (node (lf 1053944579064422538) (lf 16443662515) (lf 6040420380) (lf 1053944579064422538)) (node (lf 33539064487979) (lf 3326217) (lf 105561438388288) (lf 33539064487979))) (node (node (lf 1946296333) (lf 99739700883462732043010058) (lf 3473789) (lf 76972793364488)) (node (lf 3959660571) (lf 7047258181) (lf 7379517368183718068248) (lf 7305793452179133595690)) (node (lf 32439150206995) (lf 16712130803) (lf 9150512897748741242926) (lf 32439150206995)) (node (lf 8389107771) (lf 3490079) (lf 8322236492) (lf 8389107771))) (node (node (lf 13892968591) (lf 13893197967) (lf 684626313297985552) (lf 851976)) (node (lf 86441664369572614215221262) (lf 7315742763) (lf 9150485864056349065240) (lf 14093533240)) (node (lf 64325255864371) (lf 8389615675) (lf 1116991671688069172) (lf 64325255864371)) (node (lf 532543) (lf 3408193) (lf 1098983321835044876) (lf 532543)))) (node (node (node (lf 1409359877) (lf 1728707) (lf 3277139) (lf 778296)) (node (lf 29139004497941) (lf 2007189) (lf 864770298393133072) (lf 7453331359479384997900)) (node (lf 56628540137479) (lf 16040911023) (lf 102259682131996) (lf 129755526299716)) (node (lf 1107989974220161174) (lf 8658067521) (lf 900822188377571386) (lf 1107989974220161174))) (node (node (lf 9740205138888510980100) (lf 8486430125394151096454) (lf 3482023) (lf 115455701016658)) (node (lf 14429659287) (lf 1892581) (lf 6862972505321892069400) (lf 129752305074196)) (node (lf 7315365901) (lf 68727597867061) (lf 136347764326428) (lf 7315365901)) (node (lf 94905178124558541550600218) (lf 3490065) (lf 109957203198024) (lf 94905178124558541550600218))) (node (node (lf 79174300680324) (lf 113263322349706) (lf 3383707) (lf 103358120001544)) (node (lf 12550627467) (lf 1941733) (lf 819738703387082776) (lf 129753781469226)) (node (lf 92487031301390908245950482) (lf 16577880247) (lf 7379517383576880857140) (lf 92487031301390908245950482)) (node (lf 68723839311901) (lf 3391789) (lf 12818104328) (lf 68723839311901))) (node (node (lf 1224988445433233416) (lf 13893181585) (lf 783705503086903312) (lf 81373255860236)) (node (lf 1564823) (lf 16846250187) (lf 1116976278525280280) (lf 129749620686904)) (node (lf 33538930286613) (lf 70926889558125) (lf 9150422830154240180278) (lf 33538930286613)) (node (lf 1581247) (lf 3522881) (lf 9932890132) (lf 1581247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11806492703664705601592) (lf 3293509) (lf 778278)) (node (lf 1204243) (lf 50033618214931) (lf 79169937702928) (lf 93467883945996)) (node (lf 4362346525) (lf 8389501005) (lf 1116988373152940060) (lf 8707746011679214305340)) (node (lf 12148170901) (lf 1056879) (lf 864791192335286326) (lf 12148170901))) (node (node (lf 10000375941) (lf 11953940561512599404548) (lf 3514795) (lf 945863686705791044)) (node (lf 99516071190661) (lf 135804116164807) (lf 79170877620240) (lf 107761535320076)) (node (lf 102816082649227) (lf 202318730346604) (lf 1116998268757737500) (lf 129755928952906)) (node (lf 35737953558553) (lf 3187075) (lf 7896107289032050409536) (lf 35737953558553))) (node (node (lf 2885804043) (lf 40136939708425) (lf 3309941) (lf 16376127604)) (node (lf 1253401) (lf 1990887) (lf 6715425574329711493144) (lf 1098981670956531750)) (node (lf 16040452267) (lf 136905641205941) (lf 7379562416274619760686) (lf 16040452267)) (node (lf 9224227824150619963546) (lf 3424537) (lf 109959485014088) (lf 9224227824150619963546))) (node (node (lf 3154255887) (lf 59928551710733) (lf 109964249628744) (lf 12616957960)) (node (lf 10478020865789331144716) (lf 7449927719) (lf 7379562404179991855128) (lf 1062952873400696888)) (node (lf 837769598330101906) (lf 13872528070710259417144) (lf 9150449850652492824628) (lf 837769598330101906)) (node (lf 106115557187765) (lf 3162419) (lf 105012756004876) (lf 106115557187765)))) (node (node (node (lf 1138823) (lf 565315) (lf 3293511) (lf 882810541734133802)) (node (lf 10403094675) (lf 12470512451469747699730) (lf 6715425569931664982032) (lf 8707664920497642422284)) (node (lf 319523) (lf 15906717924) (lf 1116991671687872540) (lf 129754989428796)) (node (lf 16443154581) (lf 2056439) (lf 1116992771199696950) (lf 16443154581))) (node (node (lf 1613957) (lf 47834057990151) (lf 3178857) (lf 1098986074036666436)) (node (lf 1237015) (lf 12765696389844703002650) (lf 1116971880747565072) (lf 9396092940)) (node (lf 128655344124075) (lf 7852679251) (lf 109959484866588) (lf 128655344124075)) (node (lf 66524816023605) (lf 3326211) (lf 963875879145537600) (lf 66524816023605))) (node (node (lf 13624369291) (lf 13490503876) (lf 3219847) (lf 882782497342062600)) (node (lf 10268885140) (lf 1876069) (lf 9150395792063801491480) (lf 1062942977796014122)) (node (lf 1581201) (lf 8121147479) (lf 900815591307804718) (lf 1581201)) (node (lf 35738222026781) (lf 3490077) (lf 113258019799116) (lf 35738222026781))) (node (node (lf 9731956871) (lf 12322920488879339913230) (lf 6862873421732043227152) (lf 1062957271447273480)) (node (lf 221199) (lf 8121032777) (lf 864774699660869656) (lf 13288128568)) (node (lf 1089973376620322962) (lf 2040054) (lf 927840484519936052) (lf 1089973376620322962)) (node (lf 12685099188) (lf 3359035) (lf 12818939916) (lf 12685099188)))) (node (node (node (lf 873778601320824964) (lf 1614019) (lf 3490127) (lf 12819251250)) (node (lf 14161240211) (lf 1728661) (lf 7084369458605781860368) (lf 9395699724)) (node (lf 1876149) (lf 909359) (lf 1116992771199516700) (lf 8707755023276515573828)) (node (lf 93696104730989123407855638) (lf 137455464202430) (lf 864793388137316410) (lf 93696104730989123407855638))) (node (node (lf 13355835527) (lf 98531217821732469624815622) (lf 3408241) (lf 13556768842)) (node (lf 10268893331) (lf 942183) (lf 1116976278524887064) (lf 9003074034455920082956)) (node (lf 4093992973) (lf 16309182643) (lf 136347495530524) (lf 4093992973)) (node (lf 67623924949035) (lf 3375377) (lf 9150512907644345892928) (lf 67623924949035))) (node (node (lf 42333143965709) (lf 99740291179273090748661770) (lf 3506557) (lf 882798990016725000)) (node (lf 6107144219) (lf 7852630117) (lf 819738700165857304) (lf 882798992432857130)) (node (lf 63225878437907) (lf 16712130791) (lf 1116988373153300526) (lf 63225878437907)) (node (lf 4362575925) (lf 3162407) (lf 136347764326476) (lf 4362575925))) (node (node (lf 7600842263877932630150) (lf 13893165199) (lf 684626314237509648) (lf 15838576648)) (node (lf 1269911) (lf 15906726091) (lf 900803496679899160) (lf 852024)) (node (lf 33538661834773) (lf 8255135803) (lf 98964368621620) (lf 33538661834773)) (node (lf 516155) (lf 3440961) (lf 105013292875796) (lf 516155)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 3424599) (lf 882810542942093372)) (node (lf 10182836929063844724740) (lf 134154513055892) (lf 9150449830861283524624) (lf 103363488743436)) (node (lf 10847144907794593103878) (lf 16040714415) (lf 1116994970222805020) (lf 134153572876356)) (node (lf 135252682399894) (lf 1056889) (lf 102262903504954) (lf 135252682399894))) (node (node (lf 9740205143286557491204) (lf 8486466154191170060422) (lf 3506545) (lf 1564776)) (node (lf 12282159251) (lf 1925349) (lf 7084333434206809341976) (lf 134150351650836)) (node (lf 164930771042316) (lf 13724936103172250681444) (lf 9150395804158429397038) (lf 164930771042316)) (node (lf 103916399648939) (lf 3522833) (lf 1117002666804346952) (lf 103916399648939))) (node (node (lf 79174300680324) (lf 1053955576127045770) (lf 3506559) (lf 458760)) (node (lf 102264984453258) (lf 2007269) (lf 7084387477402337886232) (lf 9003074050948594499626)) (node (lf 92487031319405306755432466) (lf 16577781943) (lf 9150404814656219037748) (lf 92487031319405306755432466)) (node (lf 4094074909) (lf 3457325) (lf 107764957872136) (lf 4094074909))) (node (node (lf 1224996691971784716) (lf 1695889) (lf 810727101253779472) (lf 846753699786440716)) (node (lf 1564815) (lf 15772246187) (lf 83571205832728) (lf 7305793462074738245692)) (node (lf 64325524332597) (lf 68727329366077) (lf 7379562420672666271798) (lf 64325524332597)) (node (lf 1564859) (lf 3547567) (lf 105014769303590) (lf 1564859))))) (node (node (node (node (lf 1106053) (lf 11806492703664705601568) (lf 3342661) (lf 12818645030)) (node (lf 3422724115) (lf 63227757748243) (lf 1116971880478375952) (lf 9002776796880513089548)) (node (lf 2214797329) (lf 1024109) (lf 837768490630152220) (lf 891816087292264508)) (node (lf 16443154611) (lf 1007727) (lf 900819986133090358) (lf 16443154611))) (node (node (lf 1155205) (lf 1026930679425286276) (lf 3162467) (lf 13154115652)) (node (lf 10268876933) (lf 135804116066455) (lf 1116971880478769168) (lf 882782499758440460)) (node (lf 129205167055019) (lf 202318730346600) (lf 105561438289948) (lf 15838576744)) (node (lf 66524816023607) (lf 3219847) (lf 9150485886046581620800) (lf 66524816023607))) (node (node (lf 11476770955) (lf 57729259986953) (lf 3424633) (lf 16375513183)) (node (lf 31337759285257) (lf 1990891) (lf 6862999526919656341528) (lf 6936777505910978658346)) (node (lf 1071961176664260750) (lf 16712114357) (lf 864786791067549742) (lf 1071961176664260750)) (node (lf 9224227823600260169882) (lf 3490073) (lf 1117002667073142856) (lf 9224227823600260169882))) (node (node (lf 5301739535) (lf 59928551661581) (lf 684626310076760080) (lf 103361072824328)) (node (lf 10478020867438799912972) (lf 16040911047) (lf 864774696439644184) (lf 909834881834975288)) (node (lf 1089973376620331187) (lf 16712122612) (lf 864790092823658548) (lf 1089973376620331187)) (node (lf 105565801365684) (lf 3277107) (lf 105012756152332) (lf 105565801365684)))) (node (node (node (lf 1204359) (lf 581699) (lf 3162443) (lf 882798991828877354)) (node (lf 12013707411) (lf 1089988771729391762) (lf 7084360451406527102992) (lf 846753699786588172)) (node (lf 352291) (lf 1941738) (lf 98964368424988) (lf 134153036005436)) (node (lf 1098981675319574676) (lf 2056431) (lf 9150512902146787754038) (lf 1098981675319574676))) (node (node (lf 2617319431) (lf 98531217821735768226848834) (lf 3211625) (lf 13288333382)) (node (lf 3691192343) (lf 778331) (lf 819738698689249304) (lf 129751768203276)) (node (lf 128654538793098) (lf 7852679219) (lf 113254932774940) (lf 128654538793098)) (node (lf 66524279119897) (lf 3178761) (lf 105559156686912) (lf 66524279119897))) (node (node (lf 13624500363) (lf 1663051) (lf 3391869) (lf 891789696731021320)) (node (lf 1253526) (lf 7315726437) (lf 6863008534118911098904) (lf 103365502009386)) (node (lf 12886327440) (lf 8121147447) (lf 963865983540887598) (lf 12886327440)) (node (lf 68723839311931) (lf 3522845) (lf 1117010363385823308) (lf 68723839311931))) (node (node (lf 11745222795) (lf 13893198023) (lf 7084234350616960499728) (lf 13288128520)) (node (lf 188431) (lf 13282196222757368004680) (lf 900803493458673688) (lf 13556596792)) (node (lf 1482805) (lf 2040052) (lf 963869282075770932) (lf 1482805)) (node (lf 12886450356) (lf 3350935) (lf 9396019212) (lf 12886450356)))) (node (node (node (lf 1089541) (lf 1630403) (lf 3539279) (lf 107764957872184)) (node (lf 14161436819) (lf 2007237) (lf 9150404794865009737744) (lf 1062926485121597452)) (node (lf 1876101) (lf 7449731119) (lf 864793387331960860) (lf 111063828348996)) (node (lf 104465887019158) (lf 8658067577) (lf 9150449853951027707962) (lf 104465887019158))) (node (node (lf 13355901063) (lf 8486466157489772093634) (lf 3441009) (lf 14094426194)) (node (lf 10268893319) (lf 942115) (lf 83571205439512) (lf 9932570644)) (node (lf 7315365931) (lf 2007157) (lf 8322121756) (lf 7315365931)) (node (lf 94905178124558541550665770) (lf 3408145) (lf 1116998269026631744) (lf 94905178124558541550665770))) (node (node (lf 5167521805) (lf 99740291233316286277107722) (lf 3539325) (lf 891806189405683720)) (node (lf 6107389979) (lf 7315693637) (lf 7600878297068635340824) (lf 891806191687614506)) (node (lf 92484965266054652776169490) (lf 16712130775) (lf 1116988373421981742) (lf 92484965266054652776169490)) (node (lf 4362575901) (lf 3260711) (lf 1564767) (lf 4362575901))) (node (node (lf 1187857) (lf 1071970524325265550) (lf 9150269686876188377104) (lf 16375513096)) (node (lf 1564827) (lf 15906726059) (lf 927825091357147160) (lf 15838576696)) (node (lf 64325524299827) (lf 16846250171) (lf 9150512901047276126260) (lf 64325524299827)) (node (lf 516151) (lf 3473729) (lf 882810540257738772) (lf 516151)))) (node (node (node (lf 1409392645) (lf 11953832472922519257092) (lf 3490135) (lf 12819333180)) (node (lf 10182836931262867980292) (lf 1761367) (lf 900799095412162576) (lf 8707709956493916209164)) (node (lf 10847144912192639614982) (lf 8657936489) (lf 102262903357468) (lf 1062957271447568452)) (node (lf 35737953558581) (lf 8658034753) (lf 1116994970491748410) (lf 35737953558581))) (node (node (lf 9740205143287027277828) (lf 8486466157489704943750) (lf 3539313) (lf 852063)) (node (lf 12282159239) (lf 1990885) (lf 7379481339386699038744) (lf 846774590507466790)) (node (lf 164933992415244) (lf 112434676557187077582389300) (lf 6863008546213539004462) (lf 164933992415244)) (node (lf 7010609527555859234970) (lf 3178773) (lf 109959484899400) (lf 7010609527555859234970))) (node (node (lf 9664831626) (lf 128656485138570) (lf 5100560412) (lf 129749620293640)) (node (lf 33537050976269) (lf 1876165) (lf 7379535382582227583000) (lf 11945836594)) (node (lf 102816619602099) (lf 16577650871) (lf 837768495059386420) (lf 102816619602099)) (node (lf 8389107765) (lf 3359023) (lf 1564680) (lf 8389107765))) (node (node (lf 1224996691971784712) (lf 1646737) (lf 837748699420655632) (lf 9395552268)) (node (lf 104463940632718) (lf 1941613) (lf 9150512885654113337368) (lf 7453367414664683094076)) (node (lf 64325255864341) (lf 114852675792889672658419772) (lf 864791189114060854) (lf 64325255864341)) (node (lf 1564855) (lf 3178821) (lf 105015306240038) (lf 1564855))))) (node (node (node (node (lf 1138821) (lf 11806492703664705568800) (lf 3162439) (lf 129755190755366)) (node (lf 5570207763) (lf 12470512453668972421186) (lf 79173158928400) (lf 6936777489418304241676)) (node (lf 4362346521) (lf 893005) (lf 864790088797028380) (lf 8707773033276978577468)) (node (lf 12685058197) (lf 909407) (lf 9150485880549023481910) (lf 12685058197))) (node (node (lf 13221601413) (lf 1630279) (lf 3195235) (lf 107764958167108)) (node (lf 12147957909) (lf 135254360244374) (lf 79173159321616) (lf 891789699013197836)) (node (lf 129204361715851) (lf 202318730330216) (lf 109956263641116) (lf 16375513192)) (node (lf 66524279136281) (lf 3285391) (lf 900825486912454720) (lf 66524279136281))) (node (node (lf 13624254603) (lf 57729259970569) (lf 3449251) (lf 129749620686943)) (node (lf 10330428900450345598984) (lf 1925315) (lf 7084360455804573614104) (lf 846770192461004842)) (node (lf 1581231) (lf 1117027414004498612) (lf 900815588086579246) (lf 1581231)) (node (lf 1548349) (lf 3391773) (lf 113255738097740) (lf 1548349))) (node (node (lf 5301985295) (lf 1695823) (lf 6420151563962208682000) (lf 1062952873400696840)) (node (lf 270363) (lf 16577781959) (lf 7600923333064909127704) (lf 13153894456)) (node (lf 1089971177462849682) (lf 16712122612) (lf 900818886621462580) (lf 1089971177462849682)) (node (lf 105565801365684) (lf 3309875) (lf 860290892316508172) (lf 105565801365684)))) (node (node (node (lf 1204363) (lf 614467) (lf 3359055) (lf 12819185706)) (node (lf 14161207443) (lf 1728709) (lf 810727102864588816) (lf 882782497342423052)) (node (lf 417827) (lf 1941732) (lf 864791188308672540) (lf 9003074060844199149628)) (node (lf 1499191) (lf 2023663) (lf 1116992771468492854) (lf 1499191))) (node (node (lf 4764803079) (lf 98530627489893313900199942) (lf 3285391) (lf 108858631249990)) (node (lf 5838675991) (lf 778327) (lf 864774695634042904) (lf 134149814779916)) (node (lf 128655344099466) (lf 7718199347) (lf 117653516156956) (lf 128655344099466)) (node (lf 66524816023577) (lf 3211529) (lf 1116998268757835840) (lf 66524816023577))) (node (node (lf 1155085) (lf 99740291233317385855918146) (lf 3416479) (lf 9395339272)) (node (lf 1253524) (lf 7852597349) (lf 7084369463003828371480) (lf 9002857878166480322602)) (node (lf 1466419) (lf 7986667575) (lf 1116988373153185838) (lf 1466419)) (node (lf 4094124061) (lf 3473695) (lf 136347495645260) (lf 4094124061))) (node (node (lf 11745222791) (lf 16040714443) (lf 7379382255796850196496) (lf 1062958370958917640)) (node (lf 778255) (lf 7315742795) (lf 7600959361861928157208) (lf 1062960569982206008)) (node (lf 31339638579221) (lf 8389615707) (lf 98962086920244) (lf 31339638579221)) (node (lf 1564735) (lf 3375425) (lf 105012756545548) (lf 1564735)))) (node (node (node (lf 872488965) (lf 1663171) (lf 3162451) (lf 1564728)) (node (lf 1220629) (lf 1613973) (lf 7379562399781945344016) (lf 7231970430594467725324)) (node (lf 15302295684) (lf 16040943791) (lf 900822184887795740) (lf 13154189380)) (node (lf 135252682399922) (lf 1056893) (lf 864793391358541882) (lf 135252682399922))) (node (node (lf 40133852274697) (lf 7896134315035445444742) (lf 3457393) (lf 14093639762)) (node (lf 12282175639) (lf 106994141370981130044981282) (lf 6715398552731947221016) (lf 103364025614356)) (node (lf 7315218445) (lf 68727597867123) (lf 136347495645212) (lf 7315218445)) (node (lf 94905178124558541550665754) (lf 3457297) (lf 927851479636213832) (lf 94905178124558541550665754))) (node (node (lf 5167620109) (lf 128656686538946) (lf 3359103) (lf 93465468026888)) (node (lf 12550627475) (lf 7852564549) (lf 9150404799263056248856) (lf 11409358890)) (node (lf 92487031319406406334308386) (lf 16712130743) (lf 7084369478396991160372) (lf 92487031319406406334308386)) (node (lf 8389140541) (lf 3309863) (lf 105012755791880) (lf 8389140541))) (node (node (lf 10035172900632860393480) (lf 1695945) (lf 684626316519211024) (lf 129749620686856)) (node (lf 1237135) (lf 16040943819) (lf 83568924131352) (lf 16375513144)) (node (lf 64324987412501) (lf 138004951548090) (lf 1116991671956865076) (lf 64324987412501)) (node (lf 516143) (lf 3506497) (lf 12819005460) (lf 516143)))) (node (node (node (lf 4630618117) (lf 97926681079912863791333380) (lf 3391835) (lf 909834889686761540)) (node (lf 99516071190675) (lf 12618104422856248672278) (lf 9150485859658302554128) (lf 9002857861673805905932)) (node (lf 1400875) (lf 1657395038999380072) (lf 900825483422728220) (lf 13288407110)) (node (lf 31339772813337) (lf 1056833) (lf 900825483691229248) (lf 31339772813337))) (node (node (lf 2885787659) (lf 1646665) (lf 3178869) (lf 15839256684)) (node (lf 14429905047) (lf 1876163) (lf 783709903146827800) (lf 458790)) (node (lf 1433647) (lf 13724918087124272316468) (lf 7084369475098456277038) (lf 1433647)) (node (lf 9224227824150620029098) (lf 3293461) (lf 9150512912042392404040) (lf 9224227824150620029098))) (node (node (lf 9463480452) (lf 59928551710789) (lf 5100822556) (lf 882808885621522440)) (node (lf 10478020867438799962132) (lf 7047274567) (lf 9150422813661565763608) (lf 8707709977384637136946)) (node (lf 100617462112403) (lf 2039929) (lf 7379562419573154644020) (lf 100617462112403)) (node (lf 68723570810909) (lf 3506479) (lf 778248) (lf 68723570810909))) (node (node (lf 1224996691971768328) (lf 13826064528) (lf 864770297587531792) (lf 1062926485121449996)) (node (lf 2214830105) (lf 8389501035) (lf 1116976278794076184) (lf 107764756545596)) (node (lf 64325524299797) (lf 14020102025499227619388) (lf 7600923349557583544374) (lf 64325524299797)) (node (lf 1564847) (lf 3195205) (lf 12818251814) (lf 1564847))))))
set_option maxRecDepth 524288 in
private def p11588 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x64e05881928797060c24841b7833a1252052c10107720f2c0db40a181420294009430f861e01ea2b8c02d0239158e01b80c68a170dbc1c04163811a058a153c0bf054d064e1a781928167033406780a50165115e1cb8101060a01441f140e1837e038215bc33b056d10f61e183f3040d107e173823a882b0b6408b4411840a03841e583f68757104422b83ab0ac60e7c13d8575062215c41838323087a0fe421181d50a1510461d585630206142a1f0c0ad018d0eae0a58456861f0c3c1d543c7883e10421ddc31300c6105420783bb07c210c41e3857700f509a618a826882830c540a04577826e0c8a248c029022d115e2bb857106061244285805308ae017418681e10d391ce6031831307c50e0e0ec83828e6f0bd4095453b873208141c0842907e10dce028837288830e7c220437380c6048403d83c706e60eca22dc4d703351166033826a88af142c2bb81ed0296051c248853b020201440318313072e113e18283e2889b0d3c05882a08893019413582450649111e10283db00f5110621b841388260c8a0dfc1bf08a90f2607083c900f510e605b819a87070e641024077879201da193c371074e0c4c09081b988620dcc1f581b902810c861938383064110de0818423873e0812210c381070a0c8a1edc3b907ed04f6102813d07b60fd21dec3a1077a026a02fc42f0649011e023805e88270fe421e43c5878a0fda0dcc0eb03710f2618783c887f7106420043af875e0e020dbc1b701c103c6078838887c701ec19183bb08790e9e1cb83a6824b07fc09243a584ca0f8a111c20b0445055610583a4813b008404e410f821e0552103c1f1040d05060fb8140845b08341164233841a08ca08ec10b0239046e085811a84a7083c12941b583e606d20adc10f02b5055e0878156840707c4101421f8416087a145c211051508be106822e84630834118428784220a1a144c211051109a6158826887f30fec1fc43e187f60f821ddc3fb077503c621180f08797108c1e543ed8846104a1dcc42307710f1621183c480070fb400143b187da0ec21d4c421075110be21c843687b710e41ed441b888e106a214c44f0899107e227841e87b3113c1ec442588b21092207c459081d0fae22c83ea884f10bc22043d188920f421d0c4490741105e22484168713116c1c4442588ae0e2215bc427056d0f4621282b6879f10a415b40f187a203c21d5c3cf01e1000e1d5800287530ea400143a18742000a0dcc1f303710aae15682aa853f0abc14f42a1855e0a82135c2b104d50946107825084ab083c12a424f841e093a1d1c21707450a36105873681ab07cc06a40278426009a0a2c1ff02890896109822484b3085c12c4257842e095a0cbc1fd032d066e0fe819a838b07ec0e241bd83f606f210cc219051908ee10a823a832b07f40ca419983fa066211ec215047908e610a8238846b085411a4237842a08da12dc21704b5097610b825c8787111c1e1472f8042088220ec42308390fa622383e8879b0efc221406f80de01b40094221841608820dfc3fb0799049609281be8b2b07f405b8194888b111c222451b8b2a148c0e4851a838307ec0e0471f81e603220acc10f02b116560e781d50b29070e0fd81c28e230bec026812e8ab70e5419c837e8aaf0b6c0c28116899f0b44176431986320c5c164449d893a014429344cb89961c5c12287108997091c121871e89871a4c06286788897133c22584c30aae06bc2ad44c38346069c2b1444b899e132c26181a5098d10b601480a888070e2c1b543e3803e088e16a822287bb108420143d381e603321dfc421077d0f06012811686ef0fb41e042c385820b0c1bb420983f208221e3c31303ee018c0a043af889a113c21943a786260c1419141f588920f8a0c9c1f503250ace15983fe874b006c10f43a3808e09621b9c45907b90cde22783c685d302e406640618e5e103a02ec05d000e01820dbc0eb00f503561b980d5036d02760bb808501390ace22583ae831f063c379405b8102016a0c7c18f05960b6c37b865b0e921ce437682d90dea0b743738247041e097c10f83fd074610941ff83a5085a1afc08582e10e820cdc176418f874e0b6437a865b05ba1b9c12387490e721bb410782cb04be087c1fe83a3084a0f4c16d86f7057a044c15986bf05d200b408e8741031e0cb439f81670db90e9e08586be85670b2c32d87490e721bb410782dd0dce091c16c86f504be087c20083a708820ffc1d2842d05b60acc37b474980360b743734747865a1b7239cc739057e0aec12e4745880e0ff23a1c1370d911d0610782ef056d1cfe195832d0de2025436e473d8416088a39dc37b06811ce602680470d921a4c09b82d90de91036206844907f91cde16b802104451cd6043809c804f009c1124059808a0162045c21705f6013412d40898116022407e473387c6112421f4731816e0322205c3d70842102a397c45908611cb6224840c8e57062c377c2db022d101e1d184068b03101c224842a88330e9c20c433b874a10b2159c2ed05660cea1f2c3a707c90ede22483d2861f10e41db430d861e0aec18644d7817a02ec00940b3816a02cc009420583e20812267c4d70b0206b40d084ce8b03135c2c0819f09d1135e0d5819d0352135a372c72b0dde0994372472b84c6098437446fd84ca1bf2336c241048e19b210ec20b0439) (ReplayFast.packedGroup 6 0xa22141c2e1005a0ff414183b70ae11b4601582dd022d1a9e0fe83570725110e02684428ca71b4436982450ca519c607f810108e1185e08481d7040910f630b80fc86a30d4c1a882c887c304240d1843d07c10f6e1c2837c80fb04241ed807c8cbb0d5c21c426b815e09aa2b1c1050ac50f161e282068ca306242f24435846a1c0c11bc2e7072500ce019823687730424102432582120e7c1dc820481db0c441cd82eb064a10d421d841b07da03b2326c3110845038608081e100a203821efc2f904ad019e033826907da0f7a209c39f0826080a1dfc01d077d11fe082847e8bb3060c2ec445986b219c21aec31508b102fe1ae80be84570834115459385ee095a259c4b3040d108e25984228a2f1934120865086c7041c1b144d586560d020aac1a509a900f60aa801b007910de28b851f039e164202fc39f00be10da28bc1d50392145a2bfc111002512b60d3857e891712b4245458f839e164a256c1af0959134e0d281af09a5144e12186a689670fd42178495873e0c8a103c39f040d124e10a821304950aae1b780d30555122e28981a3096509be27f81a30b1d077e17b826f04ad037e0ef80de88ff041c07f847e88eb1c5c27141b7836e197424d41b7836e06ac0d2848a836f06dc1d5441588ea10540d781a7092511d624d84750346125238bc1ad0abd12b625781a509591c1e38486ff048e198a381c2e5046913260d781ab09911be60d5858680730b5401c40ed869608a407682a08dd306040e246e5848e193a06fc36f01a6037a347c305060e15ca02cc02500b1156e1f683f6837f029c06740df81be06fc2ad41998d1e0662348c34506d11a3e07981c48c0f1c1c30387028cef1bd437382650d2519c60b0819689970dbc069837f037e037a0dac371036906ee0dd812a853f02c414f426b86960a82076c0ed04d50d36265834c8cdb1b9434a868f04be1a42111c25f044502fe05f819a81cf19dc38e82430e41039639286ab04ca1c5a070c0d301c2142a071c0e301ce0392334c4ed0b3e06bc2dd465d8926068424643958df2197412386e885670c1418385bc807b0acc01e434d8ce219b433440f1872a0d3405680f08e27097c0aa408d811a059a377c245048e1c4a34cc3610e5100e600d80390d2f0acc0aa46098d32097c34b460784c21a72302c0850be1137e16784de877f0b4c1df43e1820a0f82193c1d1064d179e00f85e6898f0b442634383817a066a1bac103070504961ba8124874b082c1d242f585a20bd2153c35d054d180601a82368bff00cc07e444982060424083846487730c4403283f707ea0ee41f6842f089201f22fec305072e0c8a2fdc065062209aa2f9c34506d917c61968158898f0904397434786620d1a1d6c3b70759043608682cd098d02a600780a88677023405442f5848e0552141c247067504be17a812e84570a0c11583a08bdf0b6c0c481168bcf098439e45e585b60f020a0c1bb03cd019e0338140805300a439545e3840e017e02f83f48bb3023421645d785b212422aec2d9088b061c2484363869602bc1ce81af040e0fcc1e1841b088a031c150824506c511a6234828689c30bd4185444385f6097208dc2e1005a046a129c04105de094a118c2df048a00bc11843bf82fe138406e8443077e1cd228dc2df048a0bb2129c26304a51046132821e84b70aec15c826d0472002c12d43e783f607e40f4404382061042018c08100b9000e08580430062000a116c18507ce08b42f843e7845a0f9c2f2416383f607f40c1816287cf07ec0fc83e70302079a1f3c5e7066a07ec1c881f90bde0d9c1f3418583f607f4198818502c91386195873a89bf0d8419f44cf899e006c00b85e8899f176c00f85d687ff15ec0d385a4876300fc020860b083a187a19dc01b080a0ffc1d8833b0076069c26744db858a0d1a20ec1fb03fe04c617d804d02610e2620e8388856f0adc17644c785e20f42262c4f9097712ec2c544c18582096a25dc1a3034e16ba234c4190811105623481a508d90cce30b864306c218ea116c1ff03f202040a641cb85be08b20b5c1fb03fa025604a833302d505d62ff817503f60e440fc8605039617cc0c581870c120d9c30083e786c2146a0e5c1cb079a17ec2ff817501f207ec04b83e7082a06140c485fd0c0206c42ec80c9018a075c2704415812e18140e583cd0bf617fc07c81fb072207fc304836706c2176406480c50982048426f43e7812e072c1e685fb0bfe03e40fd81ff03f2176406480c509b6048425d43cd83f607fc39f41cb8bfe05d407c839103f20f340c381890be618240e5860506ce0d842ec80c9018a13a20e5c6050bc605d41e681870be600740c48609030217f42ff816d059e072a1e6c5e30c0204e409986070bf60dee0fd81ff0e6d072e1968085039605641f381f5077e10fc04d81af067d072e0d281a301360f3419f417582ea17cc3a08601039603e40fd81f90bb203242ff80c5098e072426241cb83f607f40bf81730c1217f4198816482eb00a40ba84150c0d05d6377860903fa07ec0b185fd03f21d04300817506f6159428681cb0ab91bbe01486ee8e8307ec0fc81e68e7f01140944233848a0b7c01782328e47156426481a30abd15de0f983710849111e084844684d3019c13443db87b6081a049c3110645023e049808f01f915d639186ad04c21c621f0c03707c1)) (q (ReplayFast.packedGroup 6 0x19ba0bac65304b605d432a425b8482090c32b422b80ae0154240417782ee08ac37d42558d561b94351400186c20b3c00042378b06069c27540e981d2033a116c0c50d71037606280dc845308b4114851e845b075c0ea852a84571c141238660845307842d342258a8612f40d78548843f16cc0d1858c843706bc2774217854a107a10ac1a3035e162a0fec1fd016e03f2037c06f0289084e16b872e84230d541b54191865a064430287330525081e0328311089d07fe1a7829e82d705ac11941fb820201441e440a5806a17fa029c053014907e6028844683eb0b9411b400980120d420f7c00908b5079e004857e8143002405041e580120c62059c0090165073600484d68027002400941c180120b220c5c39903150476130821e816b02d406640bb81760472043c249010d01be004806e8377080424541b980aa0c1c1f141b38732185a0d8c0f702890636084864c831707341dc41858622019422b412182420c4c0dc831e82ff0e7c2f1417782ee197c122870082ef090c120866482eb091c36a417382ba04c207dc01b01f505b6083820682d7160428d4163848a0a820adc22906b905461b7839906fd010e028804282630d5c0cb40f38e5a0ff42f3407781c6040403b405b8aea016c38a82630d45016e12f82650d5100261098215069a0022008c15d032e06541c580f28013054400880090426085c098830700b615d2098c49308c504b60f1820882330b5438940fb8d2e00ea070c39701c103e61a1836c81eb0aec26d40f18d321c92074c02906d903760c581890d6d000619681710001026e09f809a819700bc108840707420a14119409d88d208ca04dc2310816046a026c04d05f604b204ac04904e20962043c25b04da08940028007098208e201fc0b70199008e0d184b28007008c00186d10129008e0118613007e060430e403f807e0c3431f83cd026a183a01fc5eb007e18fc1bd81330c1d00fe01f86430046184c0b58635000602541df82970bed008e0018095052e008c0a7818d007f000c14a8094804705b40ba80f901f603d40c481870c8617dc21e832d010a06442f881f5087e0a4c31d400382ea03e407d80f50416000c31f837b0c1e008c00f803f010e17dc04d816d013a184c042843d05da177204ec0870436027204dc0870436026c309809d830a05ac14d409b800618fc3a0861d06f6183c0d880870bee008c0fd80dd0c39021e01180030c7e0dec307855d02661872011c0030c7e0dec307817501f207ec07d80f503fa0e44116861307ce18740d88023005210f41b48191066615e2011c0030c7e0dec307822d0c260f9c30e81b102ea03e40fd80fb01ea07f42fb843d0196064426680c50bb9000e04380230c1e000c32182db026a18740c483c0810f008c30781370bd5008e011861d079a04e42f540238006190c0fd81f90312079a001c2d5041607ec0fe81ff0006183c098863105de097c1e685eb003e0e9402083fd080a10043968377084e095412980230bee021c0b6817702fe184c30e8165058a06ea043c41705de05d408585d503de0274309816b0c6a0cac043828b09aa0aa411583d1067e026c1a5826b06f20b8c1c4409d83ea042c196808507a20e8408c85f0804705d408581630c260cb40b9400380060704132825f0bd618c4011804680070bc416a85d502ea07bc2fb809d074a000c0748612813b17dc17882d50baa05d40f785eb045a0094309800303ca0a32001c177010a0cb4010820b02160ff4202840103ea0f441bb8003084e17c40ad82e3013a026c19f834101a206cc07f80f083cb097c0238630838303a4309832d05aa070439e801b0bb9070617882d5041605d408583fd02e70f44170863a81d304dc116407f860e125203cc07901d201fa079c0f30381038618280e082bf1c3c09b86ce82b30d5c1b5415782020dca0a9c1d70392166a0a8c2c7057e0c2208ec15f0329043e01582dd044902560ba80950c22189c2ed861505c200b40c8811d07aa0f940a88153021e055c042832d0bea00a4315415382a6185404a861102da05c42f2862a82a3054c1e6860b02ea189c17080950c2218540c885db005a04741ea83e502a206c430d86510c5605c42f8415382ea189c17080950c2218540c885db005a04741eb8159021617a426783b102e605441d4820f0c3e048420e860a82a305d431382e1012a184430a81910bb600b408e83d5084e05640a88153010a17d4014862b06c20b3c193833c82e717a41d884cf02ea189c17080950c2218540c885db005a04741eb810b03f607f41c88461075202142fa80290c560d9c1b0857881bb05cc06e8504812b025430a415982ea07ec0fe81ff03f218540ac80950c22064429f81c90c360ef40c381e4877b176c30a80f903fa07fc2fa80c9018a12da04ac17503f607f404a822d030a058c31183b10c5617d41088087003a05f42ed82ed821600b406283bc82b318540ba80f903f607f40ff81f90a7a15040c881a30c2212e40b180c880030b840c882ed08560edc0fa811d000205621edc399060a0f6c20943fb80c60c3a1bec37d07f311541fc820484430b5c110421f803e0944206821e852705f426f425185620ab41284289852618da110c22107f60a1e19582ad055e0a1a127c2b1055a0bbc12741cb85620abc0e542518082094210ec021043a0fec15682af010e) (ReplayFast.packedGroup 6 0x10a00fc09d003e177c31e86190c0600941868247050618cc08c8640803f0274077801f0c5a17e4010863c803f007c148863701e609b41ef804b014a087c186823f01de02742f685f90c82099410e40f38bda027431980f305a218f204ec09d0c4904760c486d081df0a6400f409d852a007a010c2410396131a00fc01f0bda008414785df0c7a008432282ad055e18dc195809d0c5a09240b240218c4a03bc32285df023a17e4010816b04260ff420383a3047a09b4316411d8bbe006c08e816b848e18f208ec64504420a22010c30d0c8217e431980210386103411140ef8bda007e08e801f02d609941c382ad01de093c13d853108ae128a0b5c265055a174200fc16b003e043a0b5c16b0c42047422181370c1905ae08e8263055a0c142e8411d861a190200fc30d0c82007c11f864505620abc08e816b0c4a18bc2f0802f045e102420c8287051e18e20b5c2490c510476322801f05a60abc31282490c5a177c0b58618803f08fc186801f023a0944320862d0396090a128c30d04a20994323425184ee093e15882ad0b8d047611f864505ae047418682b1055a1904319826504da171a079c26101e609420e5c7450395090e16a8410847b0ac4157802f048608ba0e1c25f049d06ce0e181b28377047c09d419183761052091c6930cf21aac357867d03221a22001c0030245036e00180da8477000c14240898006022211cc0030541087e0018238814b000c05241f5800607d2103c003086907f6001839281fb000c07e41d3830e0822046c27b011906d60a384be8333047c0da41038202040c2728035093104ce0cc86db02661aca035c36f07e210a4182806a837b13dc258847101c213ea0d3c105078a158a0b2c2dd004d05560b2815509f9011e023847f034d06de2258035036d066609a81390d0905de179830a82eb17f41828397075d05160c3842c80db0c5c03640ff87360e5c2e2404781fe0404081846c804b009402341298ace06a42764033858e00cc0a240bd817a0652091c2a5072503e619a836c81ef0334091815d071e0e340cc40cd801e001c091806e819319d438d82470e4d030618883130aa100261b580f90011028635380c0811b08d4153406180c209a2035c399070101a624f80510a5100f610385b503c2148a01ac081006a03dc034806b0142032201ac035019e029c2eb4035819e0a6406780a7054600f413c80cf09220ae401a403d8292052c06780a7043e0f4c0fe82e9016a0a8c01e836d092204a415c823b011a0d3421b408d8e0e06740ba403d86da033c053814907a607f410f814b019a0ba415180c300ea02340de804d04f6180401e83ab00b615b42b380ed0ad500f60e9821503a6124437f8177059600f40ce8658811b023415e83ca843f06fc0a581ec83a3002c0e84145828a0b1c3814215842a181a103c1d703aa14e206dc0db047907a60eb853a8363014429c41a7889212ba0aac15509cd05960b2821e824f0e5c103406d80da049a0b3c1e9034d05860b081c1033607940d84165835e12b2054c007015102460b3809102c90a9615280fc85e3015423d42ed849609dc11e42e784ee00d601a80cc85cb0e6c19141f783ee0fea095c05102550ad60a9858f0a41023e15a808e8457061c0f6419d833a0eac2ac81a50abd067e115849c81471c8c05184e3033e15ea000c6b10d6619fc000868a85c7169c27981a30b1109ae1cc837c84bb0974264826b07550b6624f81af08dd06ee02881a78376143c25781a70a45097623a85a48093012412e41e983c2075411b40d783d2035c0f642cf868a1792151c297019d0a161518284806b00d41254127824e051211ac0bf046a1804173819a858f0c6c1634217832e085c0ca42c985920b3c36c81330e150b3e09c81370d990b2634186ad026a1a6a163c07102890b1616c84e081b7002c00680db01490b060e08196839f0c1427f417582ea073c34a42bf860a13ca090c3710241024e04980610bf5070e1fa842f060a0c82048c09103850a1612b82f705090ad60e981e103aa15920f7c1c103dd06460be819083f307540fc4023820e008a065c2b50195008e18980228527075c1ed404383aa010a06fc5670b7a16ec29384ed0b7203fc06f426b835213c2101c5c509e606bc2d3419d84d6067437c40b9835e069426c40a38e4606740d484d08097012c12c409f873a080a009c0a3013e004a047c1d30a0e075c2864035806a02e411e40898112023c14d41d1858208f20e7c681026a1a320e4c1cf039214540e88524842b182413186fc82eb05d409c81330d9505d637181370d8d039e1498175026e039a0e4c1c903ae14720e7c1d503c2073c2cb41dd842a13c426881a509c5074e0e981db03ba1492060c355018108561ff81a3035e161a0e2c4c5038a134c27241c5842a12ea0d0c1e90dd207b2095c5230a0e068428740d9845a1bd206bc181038a036406b81e681bf026406f4129825204ac00382bb022d0aa635583610d5d0a86052823a85270a4c28b82470a250a7e3398719048e1c92149c6a10d4a0914325428d8ad213cc0cf8588846f08dc2da403b875a00ea0b5c36102d508b611686728517130c3274215842a069c2be423983ea08e20e0c35b06b20702142c2f9072509c614a836c84d715ec0d085a4842f00d410b425b8dc21c241b0870c81cf039c377866b0482))) (q (q (ReplayFast.packedGroup 6 0x10405d8045009b079c0c080bc808b01040138459000e044c0f240078082012c07b8007017601bc388804500da01340cb8181086e19a408782c50429013608981c0809716540c18730804f010412e84390b2a0e3c1ac8027016501260e38011086d00861cf8020808307740df819c8073013407140358202042428f402383020502007c5bf04361682005c27d021e0c34007800b010209f4020400f801609f413d802304e2003a011c14b006a005c0e2802f0016052413d8023009200e40ea807c8093005c01a814b017e0712011c5af017e017a007c211069a100c103400b829609f40a4800b0a8e09ec2db83150566167c01a802f020e008c25984230b0a04a40e3801102a5002e186800f001609f40a5803502b217cc051400b801e09f4087808104f600d4005866c801f005c13e810f029202040a5827b006a089412e805b049a022c00782c903120122007c5a50b7e0304030807e80170f7c025825903be025407e800b001e021201cc035005e017c01c85cd0b5e1724083839f040a156c0ad405f835e16ac07685a88093005c072808706c2012202bc34701ea0b04225404f809e04cc34f404f8266057a026c097019d012635782650e3500e62a6802f0a8a0d8c2a74025804a017c033400d81de10c2001c209061a00c40a58003019e111414b80b305720ba41e9800b05da08e41a6804e8007052c1048031061a051c0018145005211140e98297001e0034044836d057601cc026804904ee016c06f4003829600c41868003021e00e4020804f8566067c3564041869a013c02d40398006043c0a58031061a00bc145807d0106067c11683948007051c0a5820900620c340e38003023a1b440f18181007200bc03e828b0106036201cc0390d761bdc35780550082031433a404188ee11ac193846680730db4091805d00ae0d8400b40038082092c13b814b00620c34001809b0516016c03280f900e9000e001803880eb019403e807500cd0106125822704ee052c1048031061a078c0c4836d0536010414080db0476026c02d828b00fa02dc04180868137016c017408d823e0b1a021c17b02e21b140218686810f03c400b4045800e0112042c0a103f9020e0288305094d015e02a805708f211f42438303072e048203ac051094a0ce4253406780a2123a02fc0570049017602a8057090900be03e802f09da13ec13e827708e2061427a402f89f60234017847109f60e5c03e8671060a014439c81b4805f017403e806703e2080413d84f5062213ec1cb810306ea017c1f782eb09f213dc1b7802f013a0cd41a4836480cf075c27d405d82961392022c00f008a01ba027c26d00960f7c052821e809b09cc1a64041858602aa01cc25703a20962017c39907f20542015c0a70da1009e00780cd02d10096178807c803705ec0bc86ba802f196c37986bf002e006c18686f4802f1bb40c7801702ee1bd200bc6ed002e0094349401b85de006a00bc0170dda009c015802f07fa090c37380870dd6026c3a1402f8dda0b8420383b7023604fc01786e7010e1bac1068231021a019a017c20b021a00ba015c6ed009e0bf401586e70cee0bd41fe83b7023604dc09f802f809a1b22015c28f052a1bc419586f6804f091412386eb010e1b9a00dc08501060b34016810b004e1b9c00d824705ea00e407d83fd00ea041418e83b702360eec015805d0d2500ae396804104a600bc2fd40278056009c368869302721b842f781810e8e1bda042c083041e0b34170802d0216063c1e783dd05ea1b9c01386d10d26005c020813907521b8422281810d6a021436e408384c61a4c12f80270dcd00be194802f041a101c1d080cb0466020c378829d0431026e045804d04ce026a013c18f004e09f402e40b78ba6173c2e484a505560f1c2fd400387be012c2c980950005019603e8671037a01942b9856f01c2123a032c09903b602dc2e885cb094e034c03240b7816e0e5c265406580ca07ea05bc4a30b8e014409340ab83ea092a00ec01d00321922046c30500fa040c27281e10a760e14220407d80fa14d418683050de901f603e80f30a4101f603e81a5035e06ac28884b10a1202340ae8594811b00d4241810900fa0e741008519056a08141f783eb016e06540a780d50a6101f6299807d015602340a7827d0a4e03cc2908119096205ac06381310a21031e057810703460d3c0b683f30786106c0b180c682d702340a78119096203cc2908107026214440d1817f0626064a046c119096203cc290818b04fa149c08c84b101e614840b683f707da05ac288808d0a5e052413d850102b614b20c9c1490a0105ae08c84b101e614840b683f307d2064c055c2110a5d01f6299848300fa046425880f30a42117422f821102b214bc28881a302da0fcc20d83e9032614d418686f303fe113437a82df065e0c0417f82b680fb14d408c84b101e614841cf807d0a0202ac1f08510815714841ab819b02d602ac28481a9034d01f608c84b1006e03cc290839f00c601f40c5c1a302b214420b5c5210262053c0ae8519056a062c19283ef0a5a0fac0cc82c6823300d424180f30a42042429a83050232075c1c2842281e703cc29a4119860a07a2079c209028e140418985fd086610a418281c7072e142c298401f803e07da077c01f0aed03ae00f830e813b007c2124043826e1b7a010c1f901d6) (ReplayFast.packedGroup 5 0xf2024c05f0072022c02482c7063601c404e40498092005a028c305039e00dc03740498072022c02480bf0066008c10b4049844e071c01c8035012e0254045804900f200dc274839f02120c94102815507e20b1c1ec81ba8093025404583b3076a103c1ec85fb027602340aa402f844e08d40418095005e055201cc147006a00e410481c700920144281831302ea0dbc29b404980e60c4c0ba836f0091014618283970202014407087390aa500e610481c70aaa14e4051806f0202018c02a807b076a0cdc03380370071019e2aa806f0202018c03d83b5066e04b40128209038e019c01cc03909fd019e04c8076806b000c11482b3061a1c2c00f83970566019403f85a5006a01a409e406583da06241b640558aaa14e42ce815700dd014e04a8155024e020a017c397060a024a010c021005d012e1cb81e100a610ec229842080430c1c018802100aa026a010c08500420194025806700d60dd2010c08500420e5c03381e10096142c228842f074e051c03a4025804a000c0444025861a080404781ed0d1e0094018869c8077000c0454013816a004a016c11b005a00ea041c237017209ba03ec02100a20c1425a4021860a021200fc0830a56007c01085a6803f020c0a3854b00c60c4c295805102020294041807d09e614ac080865d042216242e080b10156007a03ec0c3002e01f4056820903c615a414681ad02b21712056c07d002e030c2d3820305c606a40b9856880fb005c061807d0b4e080c17181a906ae1a442b4407d841207ac0a3807d0a9502ae06985c2814b03fc0dc85bc80fb020c031820903c601f2051c1b100dd02860e68194808307b4020407d820a14ac2cc805103e6034407580af015a170405f858880b701f402d85ad01c216c204ec44304e9026e18686ac811315842b2808901c2141a035c1d900d502060b082c080bb0aa4349400b801601f402880808017002c02e40258016009204bc00b0321011e005804680d3002c03440598016016204ac00b0829022e005814c8113002c2464085801611da041c00b0941020600584a480ff002c24f40758016119a039c00b091101be00584aa80cf002c2324065801611b2030c00b0935017e005827e80b7002c24c404b801611ca024c00b095101060478662801b002c24b40078082116400681130222079400381ee801b010405d806d001a01160f381830179003e089818305810036020805b002201140258149017e080c006804909e2138c23784dd057e04240d9837106c209aa006c0ff040601040088049060a1adc062800d001e0b1c0978666801b00340c682d8801b0c442d285a30b220b941a5800c80b7)) (q (ReplayFast.packedGroup 4 0x176405480a0802b00c4003823f027e0c341c7838d0286005c1b5801f002a0af416d81150226013c012804300320cec01f8090802b0e3c1b5801702860c5c18d8015010206fc00d401583ca005c003823f027e009408b804103da023c24880150e121adc00c80c502de0cc401686bc803f050c18d838d071e068411580d70e3e0e0c00dc047012e014a00cc01b0e12198c35b8019018a05f401686c2801b060400f40078062005c0a38027000e060436880230019001e0a3802700560d7c003802f030e044c0c480cf003e025c02e402f80560d7c01286d103560d3412a8217025606da013c007004e00c414a8038804f005c015825b061a021c09c805d000e009c0b280c8804f04d41b080590dad007e05d804d00da0b02006c017000e0c340738033058e051c015835f05d200ba003c147003e0acc003800d0a3e012c02d4007803e0acc015835f000e009a006c2b300560d7c003800d003e009e0eb809f07e210a41868293066a021a003c007004d00460e4801102cd00ae001803500ca00aa01ac037005600d41388039861a09543838139053d00de01582cf06d900ae01e8037007200d406780a703da00ac3834037807200d402a804900a200dc03081d700dd014627481d709fd01261868049006a0154028870a80ab0124331803d8072) (q (ReplayFast.packedGroup 3 0x6c0008005001a0004002800902b2006c00580110e12001c35b40098176003c0368044800f198c0188007047e04fc186801d018a00b400a86c0800b001c00081590036002c11f813f004a07b424880570031000600d800b000e00043688117089600141b5821106a60bb2000c01b001600c4003823f061a00240c4818106da025c041830500010026088801b001600c4009836d0012155c09281c90cc60374010401580fa19ea009c30d012e020c00883050d39002e00a8031019e03a401484450922004c06681c90d36096c005401b800e08fc09f82b905b6045408982dd06da00940f6801900360b9c225401b807e) (ReplayFast.packedGroup 0 0x180170076)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11588 : (runProg 5 (evenMask 217) (s11588,get4 s11588 0) p11588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h56 h82 h84 h86 h88 h104 h106 h110 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u126 := (R u112 (R u110 (R u106 Z2386 106) 110) 112)
  have u78 := (R u112 (R u110 (R u106 Z2387 106) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2494 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s11588 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1606,Z3637,(R Z6250 u83 83)⟩,⟨(R u104 (R u88 Z395 88) 104),Z2083,(R Z4758 u78 78),(R Z6934 u92 92)⟩,⟨(R u15 Z760 15),(R u56 Z2764 56),(R (R Z5093 u78 78) u102 102),(R Z7694 u116 116)⟩,⟨(R u82 Z1319 82),(R Z3201 u46 46),Z5606,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1736 u42 42),Z3756,Z6539⟩,⟨(R u106 Z489 106),(R Z2214 u44 44),(R Z4867 u126 126),Z6992⟩,⟨(R u22 Z1025 22),(R u56 (R (R Z2882 u24 24) u40 40) 56),(R (R Z5139 u78 78) u102 102),(R Z7794 u116 116)⟩,⟨Z1398,Z3317,Z5709,Z1398⟩⟩,⟨⟨(R u1 Z201 1),Z1821,Z3847,(R (R Z6683 u44 44) u108 108)⟩,⟨Z562,(R u113 Z2530 113),Z4964,(R Z7351 u83 83)⟩,⟨(R Z1153 u24 24),(R Z2990 u42 42),Z5443,(R Z1153 u24 24)⟩,⟨Z1496,Z3420,(R Z5778 u126 126),Z1496⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z1931,Z4423,(R Z6830 u68 68)⟩,⟨(R Z695 u46 46),(R u49 Z2598 49),(R Z5001 u126 126),(R (R (R Z7638 u44 44) u92 92) u108 108)⟩,⟨Z1265,Z3086,(R Z5537 u109 109),Z1265⟩,⟨(R u22 Z1520 22),Z3543,(R (R Z6019 u68 68) u116 116),(R u22 Z1520 22)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1655 u80 80) u92 92) u128 128),Z3647,(R Z6290 u83 83)⟩,⟨(R u65 Z434 65),(R Z2105 u42 42),Z4811,(R (R Z6966 u44 44) u108 108)⟩,⟨(R u15 Z766 15),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z5106 u78 78) u102 102),(R (R (R Z7724 u44 44) u108 108) u116 116)⟩,⟨(R u82 Z1332 82),(R u63 Z3247 63),(R Z5616 u126 126),(R u82 Z1332 82)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),Z1770,Z3773,(R Z6559 u116 116)⟩,⟨(R Z506 u78 78),Z2312,(R Z4896 u109 109),(R (R Z7011 u44 44) u108 108)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2912,(R Z5155 u78 78),(R (R Z7848 u44 44) u108 108)⟩,⟨Z1406,Z3325,(R Z5717 u102 102),Z1406⟩⟩,⟨⟨(R u65 Z233 65),(R u104 Z1845 104),Z3866,(R Z6720 u68 68)⟩,⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R u113 (R Z2540 u81 81) 113),Z4969,(R (R (R Z7429 u44 44) u92 92) u108 108)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z3018,Z5471,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u22 Z1502 22),Z3455,(R Z5794 u102 102),(R u22 Z1502 22)⟩⟩,⟨⟨(R u79 Z328 79),(R Z2001 u40 40),Z4738,(R (R (R Z6843 u44 44) u68 68) u108 108)⟩,⟨(R u15 Z728 15),(R u56 Z2652 56),Z5010,(R Z7650 u92 92)⟩,⟨(R Z1286 u81 81),(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z5550 u126 126),(R Z1286 u81 81)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),Z3575,Z6062,(R (R (R Z1550 u78 78) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 (R u1 Z1679 1) 49),Z3682,Z6410⟩,⟨(R u65 Z449 65),(R u110 (R u106 Z2168 106) 110),Z4824,(R Z6974 u92 92)⟩,⟨(R u84 (R u82 Z904 82) 84),(R u63 (R u56 Z2814 56) 63),(R (R Z5118 u78 78) u102 102),(R (R Z7736 u44 44) u108 108)⟩,⟨Z1343,(R u127 Z3259 127),Z5653,Z1343⟩⟩,⟨⟨(R u1 Z100 1),Z1788,Z3826,(R (R Z6610 u44 44) u108 108)⟩,⟨(R u15 Z531 15),(R u63 (R u15 Z2421 15) 63),(R (R Z4912 u78 78) u102 102),(R Z7034 u116 116)⟩,⟨(R Z1075 u81 81),(R u113 Z2947 113),(R (R (R Z5160 u78 78) u102 102) u109 109),(R Z1075 u81 81)⟩,⟨Z1452,Z3359,(R (R Z5724 u102 102) u126 126),Z1452⟩⟩,⟨⟨(R u22 Z261 22),Z1893,Z3877,(R (R Z6728 u68 68) u116 116)⟩,⟨(R u15 Z621 15),(R u49 Z2544 49),Z4981,Z7444⟩,⟨Z1241,(R u127 Z3045 127),Z5486,Z1241⟩,⟨(R u22 Z1509 22),Z3465,(R (R (R Z5810 u102 102) u109 109) u126 126),(R u22 Z1509 22)⟩⟩,⟨⟨(R u79 Z346 79),(R u104 Z2007 104),(R Z4742 u102 102),(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116)⟩,⟨(R u15 Z741 15),(R u49 Z2707 49),Z5019,(R (R (R Z7673 u44 44) u92 92) u108 108)⟩,⟨Z1292,(R u63 Z3128 63),(R Z5557 u102 102),Z1292⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3615,Z6098,(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 (R u65 Z1705 65) 113),Z3703,(R (R (R Z6475 u44 44) u92 92) u108 108)⟩,⟨Z471,(R u110 (R u106 Z2181 106) 110),(R Z4850 u102 102),Z6984⟩,⟨Z937,(R u127 Z2850 127),(R (R Z5129 u78 78) u102 102),(R (R Z7761 u44 44) u108 108)⟩,⟨(R Z1390 u92 92),(R u63 Z3268 63),(R Z5671 u126 126),(R Z1390 u92 92)⟩⟩,⟨⟨(R Z164 u20 20),Z1814,Z3830,(R Z6663 u116 116)⟩,⟨(R u79 Z545 79),(R u113 Z2525 113),Z4954,(R (R Z7165 u44 44) u108 108)⟩,⟨(R u22 Z1096 22),Z2978,(R (R Z5192 u78 78) u126 126),(R u22 Z1096 22)⟩,⟨Z1471,Z3397,(R (R Z5756 u102 102) u109 109),Z1471⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z1919 u102 102) u109 109),Z3881,(R (R Z6818 u68 68) u92 92)⟩,⟨(R u79 Z658 79),(R u113 (R u82 Z2574 82) 113),(R Z4990 u126 126),(R (R Z7481 u44 44) u108 108)⟩,⟨Z1259,(R u127 Z3057 127),Z5511,Z1259⟩,⟨Z1516,Z3528,(R (R Z5966 u68 68) u83 83),Z1516⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u104 Z2063 104),(R Z4753 u78 78),(R (R Z6896 u44 44) u108 108)⟩,⟨(R u79 Z752 79),(R u113 Z2743 113),(R Z5027 u102 102),(R (R Z7685 u92 92) u116 116)⟩,⟨Z1300,Z3188,Z5596,Z1300⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3619,(R (R Z6151 u44 44) u108 108),(R u127 (R u79 Z1589 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z1628 u24 24),Z3639,(R (R (R Z6275 u44 44) u83 83) u108 108)⟩,⟨Z406,Z2096,(R (R Z4759 u78 78) u102 102),(R (R Z6941 u44 44) u108 108)⟩,⟨(R u15 Z761 15),(R u56 Z2767 56),(R Z5100 u78 78),Z7695⟩,⟨(R u82 Z1322 82),(R u63 Z3234 63),(R Z5607 u126 126),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1737 u42 42),Z3763,Z6546⟩,⟨Z499,Z2229,(R (R Z4871 u102 102) u109 109),(R (R Z6996 u44 44) u108 108)⟩,⟨Z1063,(R u56 (R (R Z2883 u24 24) u40 40) 56),(R Z5146 u78 78),(R (R Z7810 u44 44) u108 108)⟩,⟨Z1400,Z3318,Z5711,Z1400⟩⟩,⟨⟨(R u1 Z206 1),Z1822,Z3848,(R (R Z6686 u44 44) u108 108)⟩,⟨Z565,(R u113 Z2531 113),Z4966,(R Z7352 u83 83)⟩,⟨(R u88 Z1159 88),Z3006,Z5454,(R u88 Z1159 88)⟩,⟨Z1497,Z3434,(R (R Z5782 u109 109) u126 126),Z1497⟩⟩,⟨⟨(R u15 Z308 15),Z1934,(R Z4556 u102 102),(R (R (R Z6834 u44 44) u68 68) u108 108)⟩,⟨(R Z696 u46 46),(R u49 Z2607 49),Z5002,(R Z7641 u92 92)⟩,⟨(R Z1282 u81 81),(R Z3096 u44 44),Z5540,(R Z1282 u81 81)⟩,⟨Z1527,Z3553,(R Z6038 u83 83),Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u49 (R u1 Z1669 1) 49),Z3649,Z6310⟩,⟨(R u65 Z437 65),(R Z2107 u42 42),Z4813,Z6969⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z5113 u78 78),(R (R Z7725 u44 44) u108 108)⟩,⟨(R u82 Z1334 82),(R u127 Z3253 127),(R Z5623 u102 102),(R u82 Z1334 82)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),Z1783,Z3793,Z6566⟩,⟨Z512,(R Z2318 u46 46),(R Z4903 u126 126),(R (R (R Z7028 u44 44) u108 108) u116 116)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u49 Z2920 49),(R (R Z5156 u78 78) u126 126),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1407,Z3327,(R Z5719 u102 102),Z1407⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1868 u68 68) u108 108) u116 116),Z3868,(R Z6721 u68 68)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z2541,Z4977,(R Z7432 u92 92)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u63 Z3024 63),(R Z5472 u126 126),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1503,Z3456,(R (R Z5795 u102 102) u126 126),Z1503⟩⟩,⟨⟨(R u79 Z331 79),(R Z2002 u40 40),Z4739,(R Z6846 u68 68)⟩,⟨(R u15 Z732 15),(R u56 Z2664 56),(R Z5011 u126 126),(R (R (R Z7655 u44 44) u92 92) u108 108)⟩,⟨(R Z1287 u81 81),(R (R (R (R Z3122 u92 92) u108 108) u116 116) u128 128),(R Z5551 u102 102),(R Z1287 u81 81)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z3589,(R (R Z6082 u44 44) u108 108),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u113 (R u65 Z1695 65) 113),Z3686,(R (R Z6430 u44 44) u108 108)⟩,⟨(R u65 Z450 65),(R u110 (R u106 Z2169 106) 110),Z4827,(R (R (R Z6977 u44 44) u92 92) u108 108)⟩,⟨(R u84 (R u82 Z905 82) 84),(R u63 (R u56 Z2815 56) 63),(R Z5125 u78 78),Z7739⟩,⟨Z1364,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z5654 u102 102),Z1364⟩⟩,⟨⟨(R u65 Z127 65),Z1789,Z3827,(R (R Z6611 u44 44) u108 108)⟩,⟨(R u79 Z539 79),(R u49 Z2515 49),(R Z4919 u78 78),Z7036⟩,⟨(R u22 Z1084 22),(R u113 Z2958 113),(R (R Z5163 u78 78) u102 102),(R u22 Z1084 22)⟩,⟨Z1465,Z3392,Z5730,Z1465⟩⟩,⟨⟨Z262,Z1894,Z3878,(R Z6783 u68 68)⟩,⟨(R u15 Z622 15),(R u49 Z2546 49),(R Z4982 u102 102),(R Z7450 u116 116)⟩,⟨Z1254,(R u127 Z3049 127),(R Z5501 u109 109),Z1254⟩,⟨(R u22 Z1511 22),Z3498,(R (R Z5816 u102 102) u126 126),(R u22 Z1511 22)⟩⟩,⟨⟨Z349,(R u104 Z2010 104),(R Z4746 u109 109),(R (R (R Z6876 u44 44) u68 68) u108 108)⟩,⟨(R u79 Z747 79),(R u113 Z2732 113),(R Z5020 u126 126),(R (R (R (R Z7679 u44 44) u92 92) u108 108) u116 116)⟩,⟨Z1294,(R u63 Z3140 63),(R (R Z5558 u102 102) u126 126),Z1294⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3616,(R Z6106 u83 83),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z3719,Z6494⟩,⟨(R Z483 u42 42),(R (R u106 Z2186 106) u108 108),Z4857,(R (R Z6987 u44 44) u108 108)⟩,⟨(R Z940 u20 20),(R u127 Z2852 127),(R Z5136 u78 78),(R (R Z7762 u44 44) u108 108)⟩,⟨(R (R Z1392 u83 83) u92 92),(R u63 (R u56 Z3269 56) 63),(R (R Z5679 u102 102) u126 126),(R (R Z1392 u83 83) u92 92)⟩⟩,⟨⟨(R Z165 u20 20),Z1815,Z3831,(R (R (R Z6678 u44 44) u108 108) u116 116)⟩,⟨(R u79 Z550 79),(R u113 Z2526 113),Z4955,(R (R Z7166 u44 44) u108 108)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R Z2986 u42 42),Z5429,(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z1478,Z3399,(R Z5759 u102 102),Z1478⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z1920 u102 102),Z3885,(R (R (R (R Z6824 u44 44) u68 68) u92 92) u108 108)⟩,⟨(R (R Z669 u78 78) u109 109),(R u113 (R u82 Z2576 82) 113),Z4991,Z7488⟩,⟨Z1260,(R u127 Z3062 127),Z5519,Z1260⟩,⟨(R u22 Z1517 22),Z3531,(R Z5990 u68 68),(R u22 Z1517 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u112 (R u104 Z2065 104) 112),(R Z4754 u78 78),(R Z6921 u83 83)⟩,⟨(R u79 Z754 79),(R u113 Z2745 113),(R (R Z5028 u102 102) u126 126),Z7688⟩,⟨Z1301,Z3195,Z5598,Z1301⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3620,(R Z6234 u83 83),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1630 u24 24),Z3641,(R (R Z6282 u83 83) u116 116)⟩,⟨(R u1 Z414 1),Z2099,(R Z4766 u78 78),Z6945⟩,⟨(R u15 Z763 15),(R u56 (R u22 Z2768 22) 56),(R Z5103 u78 78),(R Z7702 u116 116)⟩,⟨(R u82 Z1323 82),(R u63 Z3238 63),(R Z5608 u102 102),(R u82 Z1323 82)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R Z1761 u102 102),Z3765,(R (R Z6551 u44 44) u108 108)⟩,⟨(R u106 Z500 106),Z2235,(R Z4874 u102 102),(R Z6998 u116 116)⟩,⟨Z1064,(R u56 (R (R Z2884 u24 24) u40 40) 56),(R (R Z5147 u78 78) u126 126),(R (R (R Z7846 u44 44) u108 108) u116 116)⟩,⟨Z1401,Z3320,Z5715,Z1401⟩⟩,⟨⟨(R u65 Z226 65),Z1828,Z3860,(R (R Z6687 u44 44) u108 108)⟩,⟨Z579,(R u113 Z2534 113),Z4967,Z7412⟩,⟨(R Z1181 u83 83),(R u106 Z3007 106),(R Z5455 u102 102),(R Z1181 u83 83)⟩,⟨Z1499,Z3437,(R Z5788 u126 126),Z1499⟩⟩,⟨⟨(R u15 Z309 15),Z1943,(R Z4733 u78 78),(R (R Z6836 u68 68) u116 116)⟩,⟨(R Z697 u46 46),(R u113 Z2632 113),(R Z5003 u102 102),(R Z7644 u92 92)⟩,⟨(R Z1283 u81 81),(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z5541 u126 126),(R Z1283 u81 81)⟩,⟨(R (R Z1547 u78 78) u86 86),Z3559,(R Z6054 u92 92),(R (R Z1547 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u49 (R u1 Z1675 1) 49),Z3661,Z6311⟩,⟨(R u65 Z440 65),(R Z2135 u109 109),Z4815,(R Z6971 u92 92)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R Z5114 u78 78) u126 126),(R (R Z7726 u44 44) u108 108)⟩,⟨(R Z1337 u92 92),(R u127 Z3254 127),Z5630,(R Z1337 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),Z1786,Z3794,(R (R Z6583 u44 44) u108 108)⟩,⟨(R u15 Z518 15),(R u63 (R u15 Z2417 15) 63),(R Z4908 u78 78),(R (R Z7029 u44 44) u108 108)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u49 Z2921 49),(R (R Z5157 u78 78) u102 102),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1410,Z3351,(R (R Z5720 u102 102) u109 109),Z1410⟩⟩,⟨⟨(R u65 Z239 65),Z1871,Z3874,(R Z6722 u68 68)⟩,⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R u49 Z2542 49),Z4979,(R (R Z7439 u44 44) u108 108)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R u63 Z3025 63),(R Z5475 u102 102),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z1504,Z3458,(R Z5805 u102 102),Z1504⟩⟩,⟨⟨(R u79 Z340 79),(R u104 Z2004 104),Z4740,(R (R (R Z6851 u44 44) u68 68) u108 108)⟩,⟨(R u15 Z735 15),(R Z2671 u20 20),(R Z5012 u102 102),(R (R (R Z7662 u44 44) u92 92) u108 108)⟩,⟨Z1288,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R Z5553 u102 102),Z1288⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),Z3613,(R (R Z6083 u44 44) u108 108),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R u113 (R u65 Z1701 65) 113),Z3688,(R Z6454 u92 92)⟩,⟨(R u65 Z452 65),(R u110 (R u106 Z2179 106) 110),Z4836,(R Z6980 u92 92)⟩,⟨(R u84 (R u82 Z906 82) 84),(R u63 Z2826 63),(R Z5127 u78 78),(R (R Z7743 u44 44) u108 108)⟩,⟨(R (R Z1388 u83 83) u92 92),(R u63 Z3265 63),Z5661,(R (R Z1388 u83 83) u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1812,Z3828,(R (R Z6654 u44 44) u108 108)⟩,⟨(R u79 Z543 79),(R u49 Z2522 49),(R (R Z4920 u78 78) u126 126),(R (R (R Z7113 u44 44) u92 92) u108 108)⟩,⟨(R u22 Z1085 22),Z2965,(R (R (R Z5164 u78 78) u102 102) u126 126),(R u22 Z1085 22)⟩,⟨Z1469,Z3393,(R Z5752 u126 126),Z1469⟩⟩,⟨⟨(R u22 Z263 22),Z1896,Z3879,(R Z6784 u68 68)⟩,⟨(R u15 Z634 15),(R u49 Z2547 49),Z4983,(R Z7458 u116 116)⟩,⟨Z1256,(R u127 Z3050 127),(R Z5508 u126 126),Z1256⟩,⟨(R u22 Z1514 22),Z3503,(R (R Z5935 u44 44) u108 108),(R u22 Z1514 22)⟩⟩,⟨⟨Z353,(R Z2029 u111 111),Z4749,(R (R (R Z6877 u44 44) u68 68) u108 108)⟩,⟨(R u79 Z749 79),(R u113 Z2733 113),(R Z5021 u102 102),(R (R (R Z7680 u44 44) u92 92) u108 108)⟩,⟨Z1295,(R u127 Z3165 127),Z5564,Z1295⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3617,Z6130,(R u63 (R u15 Z1572 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1734 u42 42),Z3722,(R (R Z6514 u44 44) u108 108)⟩,⟨(R Z484 u42 42),Z2189,(R Z4859 u102 102),Z6990⟩,⟨(R Z941 u20 20),(R u56 Z2870 56),(R (R Z5137 u78 78) u126 126),(R Z7766 u116 116)⟩,⟨Z1395,(R u63 Z3271 63),(R Z5707 u126 126),Z1395⟩⟩,⟨⟨(R Z167 u20 20),Z1817,Z3832,(R (R (R Z6679 u44 44) u108 108) u116 116)⟩,⟨(R u79 Z555 79),(R u113 Z2527 113),Z4956,(R Z7321 u83 83)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z2987,Z5431,(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z1494,Z3412,(R (R Z5760 u102 102) u126 126),Z1494⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z1922 u102 102) u109 109),(R (R Z4153 u78 78) u102 102),(R (R Z6827 u68 68) u92 92)⟩,⟨Z688,(R u113 (R u82 Z2577 82) 113),Z4992,(R (R (R Z7573 u44 44) u92 92) u108 108)⟩,⟨Z1262,(R u127 Z3063 127),(R Z5531 u126 126),Z1262⟩,⟨(R u22 Z1518 22),Z3536,(R (R (R Z6010 u44 44) u68 68) u108 108),(R u22 Z1518 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u112 (R u104 Z2074 104) 112),(R Z4756 u78 78),(R (R (R Z6927 u44 44) u83 83) u108 108)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z2753,Z5034,Z7689⟩,⟨Z1304,Z3199,(R Z5599 u102 102),Z1304⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3632,(R Z6242 u83 83),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1631 u24 24),Z3642,(R Z6286 u83 83)⟩,⟨(R u1 Z415 1),(R Z2104 u42 42),(R (R Z4767 u78 78) u126 126),Z6960⟩,⟨(R u15 Z764 15),(R u56 (R u22 Z2769 22) 56),(R Z5104 u78 78),Z7710⟩,⟨(R u82 Z1331 82),(R u63 Z3244 63),Z5615,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z68 65),Z1765,Z3767,(R Z6558 u116 116)⟩,⟨(R u106 Z501 106),(R (R Z2240 u108 108) u111 111),(R (R Z4875 u102 102) u126 126),(R Z7006 u116 116)⟩,⟨Z1065,(R u56 (R (R Z2885 u24 24) u40 40) 56),(R (R Z5148 u78 78) u102 102),(R (R (R Z7847 u44 44) u108 108) u116 116)⟩,⟨Z1404,Z3324,(R Z5716 u126 126),Z1404⟩⟩,⟨⟨(R u65 Z227 65),Z1834,Z3861,(R Z6703 u116 116)⟩,⟨(R Z590 u44 44),(R u113 Z2535 113),Z4968,(R Z7423 u92 92)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z3013 u126 126),(R Z5464 u102 102),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1500,Z3452,(R (R Z5791 u102 102) u109 109),Z1500⟩⟩,⟨⟨(R u15 Z320 15),Z1977,Z4736,(R Z6837 u68 68)⟩,⟨(R u15 Z726 15),(R u113 Z2634 113),Z5004,(R (R (R Z7647 u44 44) u92 92) u108 108)⟩,⟨(R Z1285 u81 81),(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5542 u102 102),(R Z1285 u81 81)⟩,⟨(R (R Z1548 u86 86) u126 126),Z3560,Z6058,(R (R Z1548 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 (R u1 Z1678 1) 49),Z3680,(R (R Z6330 u44 44) u108 108)⟩,⟨(R u65 Z447 65),(R u110 (R u106 Z2167 106) 110),(R Z4817 u102 102),(R Z6972 u92 92)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R Z5116 u78 78),Z7732⟩,⟨Z1341,(R u127 Z3257 127),(R Z5652 u126 126),Z1341⟩⟩,⟨⟨(R u1 Z92 1),Z1787,Z3823,(R Z6591 u116 116)⟩,⟨(R u15 Z519 15),(R u63 (R u15 Z2420 15) 63),(R Z4910 u78 78),(R (R Z7030 u44 44) u108 108)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u49 Z2932 49),(R (R Z5159 u78 78) u102 102),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1413,Z3352,(R Z5723 u102 102),Z1413⟩⟩,⟨⟨Z247,Z1892,Z3875,(R (R (R Z6726 u44 44) u68 68) u108 108)⟩,⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R u49 Z2543 49),Z4980,Z7443⟩,⟨Z1235,(R u63 Z3037 63),(R Z5479 u102 102),Z1235⟩,⟨(R u22 Z1508 22),Z3464,(R (R Z5809 u102 102) u109 109),(R u22 Z1508 22)⟩⟩,⟨⟨(R u79 Z343 79),(R u104 Z2006 104),Z4741,(R Z6854 u68 68)⟩,⟨(R u15 Z739 15),(R u49 Z2706 49),Z5013,(R Z7665 u92 92)⟩,⟨Z1291,(R u63 Z3127 63),(R (R Z5554 u102 102) u109 109),Z1291⟩,⟨Z1553,Z3614,(R Z6090 u116 116),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 (R u65 Z1704 65) 113),Z3697,(R (R (R Z6474 u44 44) u92 92) u108 108)⟩,⟨Z459,(R u110 (R u106 Z2180 106) 110),Z4849,Z6982⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R u127 Z2847 127),(R Z5128 u78 78),(R (R (R Z7760 u44 44) u108 108) u116 116)⟩,⟨(R (R Z1389 u83 83) u92 92),(R u63 (R u56 Z3266 56) 63),(R Z5662 u126 126),(R (R Z1389 u83 83) u92 92)⟩⟩,⟨⟨Z159,Z1813,Z3829,(R (R Z6655 u44 44) u108 108)⟩,⟨(R u79 Z544 79),(R u49 Z2524 49),Z4953,(R (R Z7123 u44 44) u108 108)⟩,⟨(R u22 Z1086 22),Z2966,(R (R Z5185 u78 78) u109 109),(R u22 Z1086 22)⟩,⟨Z1470,Z3395,(R Z5753 u102 102),Z1470⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z1918 u102 102) u109 109),Z3880,(R (R Z6790 u68 68) u116 116)⟩,⟨(R u79 Z656 79),(R u49 Z2549 49),Z4989,(R (R (R Z7480 u44 44) u108 108) u116 116)⟩,⟨Z1257,(R u127 Z3051 127),Z5510,Z1257⟩,⟨(R u22 Z1515 22),Z3505,(R Z5954 u68 68),(R u22 Z1515 22)⟩⟩,⟨⟨(R Z374 u24 24),(R u112 (R u104 Z2061 104) 112),(R Z4750 u126 126),(R (R Z6881 u68 68) u116 116)⟩,⟨(R u79 Z751 79),(R u113 Z2738 113),(R (R Z5024 u102 102) u109 109),(R (R (R Z7681 u44 44) u92 92) u108 108)⟩,⟨Z1298,(R (R Z3175 u109 109) u126 126),(R Z5586 u126 126),Z1298⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3618,(R (R Z6150 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1735,Z3735,Z6538⟩,⟨Z488,(R Z2212 u44 44),Z4866,Z6991⟩,⟨Z1023,(R u56 (R Z2881 u24 24) 56),(R Z5138 u78 78),(R (R (R Z7788 u44 44) u108 108) u116 116)⟩,⟨Z1397,(R u63 (R u56 Z3273 56) 63),(R Z5708 u102 102),Z1397⟩⟩,⟨⟨(R u1 Z200 1),Z1818,Z3842,(R (R Z6682 u44 44) u108 108)⟩,⟨(R u79 Z557 79),(R u113 Z2528 113),(R Z4957 u102 102),(R (R (R (R Z7338 u44 44) u83 83) u92 92) u108 108)⟩,⟨Z1129,(R Z2989 u42 42),Z5432,Z1129⟩,⟨Z1495,Z3418,Z5766,Z1495⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z1930,(R (R Z4155 u78 78) u102 102),(R Z6829 u68 68)⟩,⟨(R Z694 u46 46),(R u49 Z2597 49),Z5000,Z7586⟩,⟨Z1264,Z3071,Z5532,Z1264⟩,⟨Z1519,Z3542,(R (R (R Z6011 u44 44) u68 68) u108 108),Z1519⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z4757 u78 78),(R Z6930 u83 83)⟩,⟨(R u15 Z759 15),(R u56 Z2755 56),(R Z5056 u126 126),(R (R Z7692 u44 44) u108 108)⟩,⟨Z1307,(R Z3200 u46 46),Z5600,Z1307⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3633,(R (R Z6246 u83 83) u92 92),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11588 ok11588)
