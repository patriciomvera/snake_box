import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s26030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 6346436651858344083484) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 860280996711710732) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 120957688315946) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 102265856147496) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 107758515585092) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130803) (lf 990889780730855474) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 819749701120606252) (lf 14161240211) (lf 14161240211)) (node (lf 1532077) (lf 7822284274044454305838) (lf 1532077) (lf 1532077)) (node (lf 1876163) (lf 8560090967907697573900) (lf 1876163) (lf 1876163)) (lf 1056879)) (node (node (lf 1319063) (lf 16644333688) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 9298122889031309770816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803241) (lf 765702100364902436) (lf 136905372803241) (lf 136905372803241)) (lf 3408145))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 7084369465202851627036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327403610133) (lf 1062926485121916940) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 115460666966066) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 3506559) (lf 9731940491) (lf 9731940491)) (node (lf 16443138213) (lf 9150539916047970631720) (lf 16443138213) (lf 16443138213)) (node (lf 53332555767837) (lf 882780298318872584) (lf 53332555767837) (lf 53332555767837)) (node (lf 66527500640313) (lf 990907372917112888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1499287) (lf 11678277678) (lf 1499287) (lf 1499287)) (node (lf 532543) (lf 9150593962542034059310) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 882795691481792532) (lf 7852630117) (lf 7852630117)) (lf 2056383)) (node (node (lf 6510092321) (lf 1008922877850550356) (lf 6510092321) (lf 6510092321)) (node (lf 13624713357) (lf 119860995244116) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 1062939679261130788) (lf 16040943819) (lf 16040943819)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022219) (lf 136349911810076) (lf 129205167022219) (lf 129205167022219)) (node (lf 48934106587207) (lf 945860936114782244) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415253) (lf 111063828348996) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 3154239495) (lf 3154239495)) (node (lf 855784546461073558) (lf 100067101294636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 7231862344203410636812) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 8707854102468317904964) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 954865386523361338) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 7822284280641524072506) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 14764703764) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 8657838145)) (node (node (lf 1368227) (lf 7822176171160722800656) (lf 1368227) (lf 1368227)) (node (lf 13893165199) (lf 136355548954736) (lf 13893165199) (lf 13893165199)) (node (lf 16175177963) (lf 765703199876530214) (lf 16175177963) (lf 16175177963)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 7084324435803647606824) (lf 15906218149) (lf 15906218149)) (node (lf 9076798001593970114710) (lf 13557555274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 120960372670546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 954852741669879836) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957909034) (lf 131952938975276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12987084341976450695256) (lf 7231889365801174908940) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 114852675792889672658419804)) (node (node (lf 10477894764999764770828) (lf 1116998271643877440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834057990151) (lf 119859653066816) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 115454627168276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260675)) (node (node (lf 88859811120685952419553314) (lf 8265006115321614434320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 9150593986731289870426) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211047) (lf 909818389160460326) (lf 7584211047) (lf 7584211047)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 7822176177757792567324) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369429) (lf 801717705861644300) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 801734195918815274) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 7822284270745919422504) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 945866985240674378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 8707854092572713254962) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509573) (lf 13087637548) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980074669) (lf 9298023799943902789678) (lf 16980074669) (lf 16980074669)) (node (lf 1892547) (lf 1098955282677432332) (lf 1892547) (lf 1892547)) (lf 1007711)) (node (node (lf 1269911) (lf 16912449603) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 8855446067257749012544) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 11006312484) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 105563585773596) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 97862910623764) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 129754318340146) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537279629) (lf 105564055560256) (lf 10537279629) (lf 10537279629)) (node (lf 31339772796967) (lf 9298122875837170237480) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 93467615510536) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775554793) (lf 1044956066809086008) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 954870335063883822) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 8265006136212335362102) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1044925280483049492) (lf 7852564517) (lf 7852564517)) (lf 1958079)) (node (node (lf 1319057) (lf 1135026963804553306) (lf 1319057) (lf 1319057)) (node (lf 1941725) (lf 138552693194836) (lf 1941725) (lf 1941725)) (node (lf 15772246187) (lf 8560172045895129923620) (lf 15772246187) (lf 15772246187)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8043735265026314502172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426781003847) (lf 12819152934) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389332) (lf 127556503011396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 91268860657676) (lf 14832803997) (lf 14832803997)) (node (lf 16980598971) (lf 9003074065242245660740) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1135009371618508858) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 119859250413626) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 882803388063301652) (lf 7449927751) (lf 7449927751)) (lf 17249018097)) (node (node (lf 10773096719422698307588) (lf 6715389541134645952528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695889) (lf 9150539936938691559502) (lf 1695889) (lf 1695889)) (node (lf 139104396091621) (lf 11140530214) (lf 139104396091621) (lf 139104396091621)) (lf 3309875))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 8043555127638289121320) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769429) (lf 778328) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114405) (lf 14764703832) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 12550824107) (lf 8265069181109560524844) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450662432) (lf 9395699724) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 139105067245805)) (node (node (lf 10537361549) (lf 13825761358) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 138551351017536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 120952453791764) (lf 66528037642341) (lf 66528037642341)) (lf 3326211)) (node (node (lf 96218610196615) (lf 117657408552976) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 9298240000213807661152) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449927759) (lf 8707773021182350671910) (lf 7449927759) (lf 7449927759)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 909804096918732812) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 8707746001783609655338) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 116559507521576) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1062960569982378058) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 990899676335603768) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 963864889196724268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2072769) (lf 119858445107246) (lf 2072769) (lf 2072769)) (node (lf 1925283) (lf 7748524300655548481548) (lf 1925283) (lf 1925283)) (lf 115457138689183988937637950)) (node (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 116562057658446) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 115459727441956) (lf 7315742795) (lf 7315742795)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704470319301) (lf 6376062996) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 13556596792) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611119757) (lf 774708755769425936) (lf 11611119757) (lf 11611119757)) (node (lf 30239992635415) (lf 9298167911833444024360) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 9395404812) (lf 14832853205) (lf 14832853205)) (node (lf 136905708437736) (lf 891820484265033796) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10738647176) (lf 13087719478) (lf 10738647176) (lf 10738647176)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1062940778772611092) (lf 15638241477) (lf 15638241477)) (lf 8658067569)) (node (node (lf 15100813457) (lf 1135039058432458864) (lf 15100813457) (lf 15100813457)) (node (lf 1062970471896088716) (lf 138552827412566) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930661) (lf 8117513238520078680100) (lf 68727060930661) (lf 68727060930661)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 8265123215508996046876) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 11409285162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798484) (lf 129755660517446) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 7896071249239915102252) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 7748380185467472363532) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 990907372917162066) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 138550948364346) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577798375) (lf 5906038804) (lf 16577798375) (lf 16577798375)) (lf 17248952513)) (node (node (lf 10773348923200854310916) (lf 9150359758868735950864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1974417) (lf 8265123242996786741326) (lf 1974417) (lf 1974417)) (node (lf 139104396091565) (lf 115459861659686) (lf 139104396091565) (lf 139104396091565)) (lf 3277113))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956297300) (lf 15839256684) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16980549845) (lf 127558113624156) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 864783498371137576) (lf 1543675923) (lf 1543675923)) (node (lf 16845856939) (lf 8265123224305089069100) (lf 16845856939) (lf 16845856939)) (node (lf 942181) (lf 115458116829196) (lf 942181) (lf 942181)) (lf 141304224719085)) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 9150512907644345892928) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282160193960349040680) (lf 1098999263142838292) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326217)) (node (node (lf 127005875364007) (lf 138548129792016) (lf 127005875364007) (lf 127005875364007)) (node (lf 133604958691475) (lf 860280996443275272) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194343) (lf 1062940778773020710) (lf 16175194343) (lf 16175194343)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 8264916049926136627228) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327672078421) (lf 990896930777956364) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952553) (lf 11945836594) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957888517) (lf 3359103) (lf 24740957888517) (lf 24740957888517)) (node (lf 133603213598867) (lf 131952670539816) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 129749620613208) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077785) (lf 111056580591672) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175943) (lf 1116987276527599660) (lf 3691175943) (lf 3691175943)) (node (lf 2072749) (lf 138550143057966) (lf 2072749) (lf 2072749)) (node (lf 7315726437) (lf 8707908114877520871436) (lf 7315726437) (lf 7315726437)) (lf 2105567)) (node (node (lf 4362346525) (lf 1135020368882270286) (lf 4362346525) (lf 4362346525)) (node (lf 1810635) (lf 131955220676686) (lf 1810635) (lf 1810635)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3342685) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498123) (lf 117658213859356) (lf 129204227498123) (lf 129204227498123)) (node (lf 134154714497220) (lf 12819136548) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846315699) (lf 15570108472) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 13087408144) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 7822203208151649861676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 6125057699778824273932) (lf 14832853149) (lf 14832853149)) (node (lf 8389615707) (lf 8707809066472044118084) (lf 8389615707) (lf 8389615707))) (node (node (lf 1310856) (lf 864793393975787578) (lf 1310856) (lf 1310856)) (node (lf 1441222253865320480) (lf 8265096208204882935862) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676901) (lf 13153894420) (lf 15906676901) (lf 15906676901)) (lf 8658034785)) (node (node (lf 319523) (lf 8264843985735028801552) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 138553095848026) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314407980) (lf 8707908128071660404772) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9150593952646429409308) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108007568553951430) (lf 1564728) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114419) (lf 127556905664586) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035172900632860393480) (lf 10940022812) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 116559775957036) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 9002758782482003574796) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 9003002015344788996178) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 963875884313002048) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 9150593969139103825978) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 990899676335603732) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 9150404794865009737744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 50033618231379) (lf 9298167936022699835476) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484269) (lf 129753513033766) (lf 16980484269) (lf 16980484269)) (lf 3473723))) (node (node (node (lf 11342585993) (lf 3178869) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260750) (lf 7822239234749645635624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398212635) (lf 120952655151160) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147479) (lf 134155988795496) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 954855490918711336) (lf 5570453523) (lf 5570453523)) (node (lf 1581243) (lf 9298167914032467279916) (lf 1581243) (lf 1581243)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 16980549853)) (node (node (lf 188431) (lf 16107044899) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 8855392024062220468288) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915945) (lf 747687704002871332) (lf 136904835915945) (lf 136904835915945)) (lf 3260685)) (node (node (lf 8486322021408760414342) (lf 8265105194513416765456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 891817738707189768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 11408965674) (lf 16040943791) (lf 16040943791)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 6715371533333206204444) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076883) (lf 765688908842614796) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946281) (lf 127554758180906) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 7822257249148155150376) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 990899676537126980) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 1062947375842525234) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 14161436819) (lf 14161436819)) (node (lf 1532061) (lf 7896071250339426730030) (lf 1532061) (lf 1532061)) (node (lf 1876131) (lf 76971719983116) (lf 1876131) (lf 1876131)) (lf 1056863)) (node (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 7231889378995314442276) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457297))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 127554691580040) (lf 100066027552796) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 11946098738) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3539327) (lf 10537246859) (lf 10537246859)) (node (lf 2007205) (lf 9298113868637915480104) (lf 2007205) (lf 2007205)) (node (lf 68725987057693) (lf 90169080578056) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943320) (lf 1062964968028782648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1761431) (lf 11677491246) (lf 1761431) (lf 1761431)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 945846087204503572) (lf 7315693637) (lf 7315693637)) (lf 2023663)) (node (node (lf 1319069) (lf 1080980471888609364) (lf 1319069) (lf 1319069)) (node (lf 1810629) (lf 123159530176596) (lf 1810629) (lf 1810629)) (node (lf 16040943787) (lf 7748515306650433257508) (lf 16040943787) (lf 16040943787)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 138548935098396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106587159) (lf 990896932388569124) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867109) (lf 115461874925636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 981874338628845584) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 8560027917512914272268) (lf 15101304989) (lf 15101304989)) (node (lf 16980599027) (lf 9003002007648207601732) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127827) (lf 981886984287633466) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 7896071256936496496698) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 15570108436) (lf 1892455) (lf 1892455)) (lf 17249050873)) (node (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 8117333095634495160358) (lf 132507057873069) (lf 132507057873069)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3260781) (lf 11208417415) (lf 11208417415)) (node (lf 15906218125) (lf 94569274638376) (lf 15906218125) (lf 15906218125)) (node (lf 53332287348821) (lf 13556768842) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028053) (lf 127557442535506) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957909018) (lf 136350985551916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517664) (lf 8560054939110678544396) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 14020102025499227619436)) (node (node (lf 85837127537679366701088780) (lf 1135012667535654947) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 123158187999296) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 990907372917112852) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 9150449830861283524624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 9298167939321234718810) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211023) (lf 990883183661088806) (lf 7584211023) (lf 7584211023)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 7895963154052764991516) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 882782499154460684) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 8117369126630537445418) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 8265006128515753967656) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 111057050468426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 8707908135768241799218) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891726479364) (lf 927836092177694764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980074653) (lf 113261375242286) (lf 16980074653) (lf 16980074653)) (node (lf 1892515) (lf 882782498684698636) (lf 1892515) (lf 1892515)) (lf 974959)) (node (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 9150593972437638709312) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621449384) (lf 107763145932836) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 7822284264148849655836) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726248130400632900) (lf 107758515421204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611021453) (lf 116561319460899) (lf 11611021453) (lf 11611021453)) (node (lf 31339772796951) (lf 8265123222106065813544) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890978005) (lf 9127264264) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283625) (lf 1062970465587003448) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 837769597188259894) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 113261912113206) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 11140382740) (lf 6778560549) (lf 6778560549)) (lf 9445859000902036996286)) (node (node (lf 1581217) (lf 1080987066810892384) (lf 1581217) (lf 1581217)) (node (lf 1810573) (lf 123159664394326) (lf 1810573) (lf 1810573)) (node (lf 9224444023324234301610) (lf 8707745998485074772004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834326425623) (lf 882796792805621798) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681444) (lf 129755526299716) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 105564659515436) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 6567788564747913576460) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 909835982286176326) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 12885426211) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 945853783786012692) (lf 7986798663) (lf 7986798663)) (lf 17249018081)) (node (node (lf 10773348923201055662114) (lf 7084324422609508073488) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 16175079631) (lf 9298113889528636407886) (lf 16175079631) (lf 16175079631)) (node (lf 16175177957) (lf 107763280150566) (lf 16175177957) (lf 16175177957)) (lf 3326259))) (node (node (node (lf 22541129293831) (lf 3408241) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594852390) (lf 8264916056523206393896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12691900407449987498068) (lf 14765514844) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712114389) (lf 15570108504) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805715081) (lf 1134996726765027356) (lf 10805715081) (lf 10805715081)) (node (lf 12550824091) (lf 8265096202707324796972) (lf 12550824091) (lf 12550824091)) (node (lf 1153045214564941984) (lf 107761535320076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139105067245789)) (node (node (lf 10805813389) (lf 13826023502) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 7822347334334842257472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 129749620555796) (lf 62129454227497) (lf 62129454227497)) (lf 3350935)) (node (node (lf 127005338443943) (lf 123154966773776) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 9298276029010826690656) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927727) (lf 9002920926362240368678) (lf 7449927727) (lf 7449927727)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 9297915703657241051164) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 46734814781461) (lf 945832893065191436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 8117513241818613563434) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944059559947) (lf 3473789) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308986035) (lf 117659019165736) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817045) (lf 990907379560972370) (lf 53332555817045) (lf 53332555817045)) (node (lf 9150697582724241866934) (lf 1098986069003108408) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243039678521843716) (lf 981879287706239020) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953428125) (lf 123156980039726) (lf 12953428125) (lf 12953428125)) (node (lf 1990851) (lf 891789697939456012) (lf 1990851) (lf 1990851)) (lf 2105595)) (node (node (lf 8191210140627507527822) (lf 981897979403911246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 117661569302606) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 11006574628) (lf 7315742763) (lf 7315742763)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 9298023790048298139676) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206597) (lf 120952655151124) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 14093533240) (lf 16577880275) (lf 16577880275))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 9298275998224501112872) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766869) (lf 801717702841499660) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754200477928) (lf 909834882774548548) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1310870) (lf 954870335600754742) (lf 1310870) (lf 1310870)) (node (lf 1441187619047669792) (lf 131953610063926) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241445) (lf 11408850964) (lf 15638241445) (lf 15638241445)) (lf 8658067553)) (node (node (lf 15101075617) (lf 1135043456478969976) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 990882084149723172) (lf 68727060930605) (lf 68727060930605)) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 9150566931048665137180) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164807) (lf 801734198536060970) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566740) (lf 115462277578826) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 13892968591) (lf 13892968591)) (node (lf 1405158271937331240) (lf 8265006130714777223212) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778327) (lf 747674509863337996) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 1062964968028831826) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 927847087293972544) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 8265105217603160948794) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257863) (lf 120952453529620) (lf 15638257863) (lf 15638257863)) (lf 17248821441)) (node (node (lf 11611218085) (lf 95667175669776) (lf 11611218085) (lf 11611218085)) (node (lf 16175079569) (lf 8265123246295321624660) (lf 16175079569) (lf 16175079569)) (node (lf 16175177901) (lf 11140792358) (lf 16175177901) (lf 16175177901)) (lf 3326265))) (node (node (node (lf 11342520455) (lf 3506545) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971431) (lf 7895990182247599030312) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 15838576735) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 11275624488) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 9298140892434703007788) (lf 102816351084699) (lf 102816351084699)) (node (lf 827427) (lf 9395961868) (lf 827427) (lf 827427)) (lf 17249050869)) (node (node (lf 221207) (lf 14631329882) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 9298086860234290741312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196222757368004648) (lf 1062977062656868372) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 8265069165716397735952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 12818907144) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 8560280133385698639910) (lf 16175194319) (lf 16175194319)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 9297933718055750565916) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133264076821) (lf 990868890211549196) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731837160) (lf 107764085456946) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 136350717116456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1062970465587028060) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 1062960569982206008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1116999921515298860) (lf 5838921751) (lf 5838921751)) (node (lf 2072733) (lf 9150512897748741242926) (lf 2072733) (lf 2072733)) (node (lf 7852597349) (lf 747687700647411732) (lf 7852597349) (lf 7852597349)) (lf 2105535)) (node (node (lf 6509830173) (lf 963886881576763476) (lf 6509830173) (lf 6509830173)) (node (lf 1941707) (lf 136353267253326) (lf 1941707) (lf 1941707)) (node (lf 16846266603) (lf 134151425392676) (lf 16846266603) (lf 16846266603)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 119857237147676) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098999269653364932) (lf 11006631972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 15838576696) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730988573316399126) (lf 8264925065921484406828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766813) (lf 6272631652368769122316) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 9002956971651933814852) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 12483584058) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 9150539923744552026166) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443547845) (lf 13556596756) (lf 16443547845) (lf 16443547845)) (lf 8658034753)) (node (node (lf 352291) (lf 6715371526736136437776) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 131956428636256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788191944845590572) (lf 9003074047650059616292) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 11611234445) (lf 9298167905236374257692) (lf 11611234445) (lf 11611234445)) (node (lf 999917328870719638) (lf 13154902084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 129755928952906) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1224988445433233416) (lf 13087506460) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 117659287601196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 93467883945996) (lf 1827031) (lf 1827031)) (node (lf 68727732019293) (lf 1044956066809086040) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369674949) (lf 113262583201856) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1044942872669356052) (lf 16577781959) (lf 16577781959)) (lf 3195139)) (node (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (node (lf 50033483997203) (lf 9150666041026793046100) (lf 50033483997203) (lf 50033483997203)) (node (lf 9298240007368016167084) (lf 134151559610406) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506491))) (node (node (node (lf 756683911430455428) (lf 3277173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 8264961092519480180776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104575551798932480008470554) (lf 129749620613176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147447) (lf 134156257230956) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 954855485616971816) (lf 12013723795) (lf 12013723795)) (node (lf 12953542829) (lf 100067235512366) (lf 12953542829) (lf 12953542829)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (lf 16980484317)) (node (node (lf 778263) (lf 16107462768) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 9150539929242110165056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803301) (lf 8117315080136474017828) (lf 136905372803301) (lf 136905372803301)) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 8265123208911926280208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 909801897895477256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 107763548586026) (lf 16040911055) (lf 16040911055)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 7084306414808068325404) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972369477) (lf 12818939916) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186217) (lf 129753781469226) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 11289668611578869858322) (lf 9150422822457658785832) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 1044942872669577284) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 7748515314347014651954) (lf 16712130775) (lf 16712130775))) (node (node (lf 945853788618670227) (lf 864785697394393132) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2072763) (lf 8855301942174068244526) (lf 2072763) (lf 2072763)) (node (lf 1925351) (lf 990868890009927692) (lf 1925351) (lf 1925351)) (lf 1007735)) (node (node (lf 1564833) (lf 16912449571) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 8855419045659984740416) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 8560054952304818077732) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490065))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 9150404801462079504412) (lf 127554691563656) (lf 127554691563656)) (node (lf 51132995510293) (lf 90166329114644) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896947) (lf 120958225186866) (lf 7986896947) (lf 7986896947))) (node (node (lf 11610988683) (lf 89619861889040) (lf 11610988683) (lf 11610988683)) (node (lf 16376021156) (lf 8265105207707556298792) (lf 16376021156) (lf 16376021156)) (node (lf 68725718556701) (lf 7231862342004387381256) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950812216) (lf 1098993765584617528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 13087653934) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 90165859352596) (lf 7315693605) (lf 7315693605)) (lf 2023615)) (node (node (lf 10805813393) (lf 1135023665269669972) (lf 10805813393) (lf 10805813393)) (node (lf 1941701) (lf 131955623329876) (lf 1941701) (lf 1941701)) (node (lf 16846250187) (lf 882795692824231972) (lf 16846250187) (lf 16846250187)) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 7822347314543632957468) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 65426915254343) (lf 990882084351082532) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867093) (lf 13154058308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161174) (lf 8264961094718503436332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218653) (lf 8707601870102859120652) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 8707908145663846449220) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127819) (lf 1008908582051905594) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 116560715481146) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 15838576660) (lf 7047274567) (lf 7047274567)) (lf 17249050865)) (node (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 138555109113976) (lf 1843407) (lf 1843407)) (node (lf 16980484331) (lf 8707628905994274553894) (lf 16980484331) (lf 16980484331)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 7822194198753371848744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 720959) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 129756465823826) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 1008895937198424092) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 138550008840236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095537184) (lf 8707628891700623392780) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 14020102025499227619420)) (node (node (lf 10478164982626875818004) (lf 1135012670153392192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027664488512300269574) (lf 131954281152576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 1062964968028782612) (lf 66528037642343) (lf 66528037642343)) (lf 3293443)) (node (node (lf 88859811120682653817520134) (lf 9298023783451228373008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 9298276025712291807322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584210991) (lf 1062940778772758566) (lf 7584210991) (lf 7584210991)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 8043537106642709839900) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045651) (lf 891817738975625228) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 909820588183715882) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 9298023796645367906344) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 990902975072010314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 945863679390810168) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243039678521843730) (lf 954857689941966892) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1581229) (lf 116559910174766) (lf 1581229) (lf 1581229)) (node (lf 1990891) (lf 8560172032700990390284) (lf 1990891) (lf 1990891)) (lf 909407)) (node (node (lf 1237135) (lf 954876381639639118) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 9298167925027583557696) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 108862657576996) (lf 1925227) (lf 1925227)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8043645193033766928412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 111057050353684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 13153894456) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 9298140890235679752232) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 127552476479496) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284712) (lf 1098999263142838328) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 864791194952532022) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 116560447045686) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 909818389160312852) (lf 15906709733) (lf 15906709733)) (lf 2105473)) (node (node (lf 1843361) (lf 1117015863829921888) (lf 1843361) (lf 1843361)) (node (lf 1941645) (lf 131955757547606) (lf 1941645) (lf 1941645)) (node (lf 1941613) (lf 9002893903664964468772) (lf 1941613) (lf 1941613)) (lf 3211559))) (node (node (node (lf 882795696314450053) (lf 3228003) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1417261) (lf 8855392004271011168284) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 909818390569893926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250681428) (lf 134153572876356) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 774708756574732316) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 7600923344060025405484) (lf 66524816023607) (lf 66524816023607)) (node (lf 9298167940976811344028) (lf 7231871351402665394188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846315707) (lf 990900775847395398) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 12886237248) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 107756703383572) (lf 6912794663) (lf 6912794663)) (lf 17249018049)) (node (node (lf 88255274378863047984037892) (lf 94567664025616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1974497) (lf 8265105228598277226574) (lf 1974497) (lf 1974497)) (node (lf 132507057823917) (lf 108862791794726) (lf 132507057823917) (lf 132507057823917)) (lf 3424567))) (node (node (node (lf 22541129293829) (lf 3441009) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142328850567594852366) (lf 9150359772062875484200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054346977364) (lf 14764728412) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664461525) (lf 15838576728) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16845856947) (lf 9298113870836938735660) (lf 16845856947) (lf 16845856947)) (node (lf 843877) (lf 108861046964236) (lf 843877) (lf 843877)) (lf 16980599029)) (node (node (lf 990879889489084556) (lf 14228676692) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 7896134310629814681664) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 134148203937812) (lf 66528037642281) (lf 66528037642281)) (lf 3178761)) (node (node (lf 127005875314855) (lf 131951059927056) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 9298276037806919712880) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 8707809049979369701414) (lf 7449731119) (lf 7449731119)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 94568469331996) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135158293) (lf 945860934504169484) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 8707854088174666743850) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308920467) (lf 119858042454056) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 120952655151192) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 909835981346619448) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 131953073193006) (lf 16980123805) (lf 16980123805)) (node (lf 1990819) (lf 8117513225325939146764) (lf 1990819) (lf 1990819)) (lf 2105591)) (node (node (lf 1318945) (lf 1008919577168183374) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 120957285662756) (lf 8255266891) (lf 8255266891)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 113260167282716) (lf 129204361732267) (lf 129204361732267)) (node (lf 120960574963908) (lf 127550328922132) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577880243) (lf 720952) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 7084333445201925619756) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733455517) (lf 882782497342128140) (lf 121510733455517) (lf 121510733455517)) (node (lf 140754200461544) (lf 945863679793578052) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1228936) (lf 981884785264377910) (lf 1228936) (lf 1228936)) (node (lf 1441222253865320504) (lf 136351656640566) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443613413) (lf 11945787412) (lf 16443613413) (lf 16443613413)) (lf 8658067521)) (node (node (lf 1335331) (lf 85771570872336) (lf 1335331) (lf 1335331)) (node (lf 61028197556295) (lf 131956025983066) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408036) (lf 1044925280483475492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 9298140883638609985564) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 93464864161834) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 13556711498) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 878304192388087836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405189058262908968) (lf 8855301941074556616748) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778319) (lf 8560036924712169029644) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 1098993765584666706) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 954868685058244672) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 8855419042361449857082) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257831) (lf 945863679390810132) (lf 15638257831) (lf 15638257831)) (lf 9482761497348356702400)) (node (node (lf 11342749829) (lf 9150368766067990708240) (lf 11342749829) (lf 11342749829)) (node (lf 131956429406352) (lf 9298140914424935563348) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980484325) (lf 120957419880486) (lf 16980484325) (lf 16980484325)) (lf 3359035))) (node (node (node (lf 9731907717) (lf 3539313) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 6863008542915004121128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 16375513183) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 134155183489116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 13087604776) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 8855446056262632734764) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 120955675049996) (lf 942183) (lf 942183)) (lf 17249050861)) (node (node (lf 221199) (lf 15033720928) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 8043735284817523802176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 6272640672762163413028) (lf 136905372803303) (lf 136905372803303)) (lf 3195149)) (node (node (lf 8486322024707362447522) (lf 9150512881256066826256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 882810539452432392) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 8707908129171172032550) (lf 16175194287) (lf 16175194287)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 7084333436405832597532) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327403610181) (lf 1044912086343999500) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 108863597101106) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466533) (lf 138549740404776) (lf 1466533) (lf 1466533)) (node (lf 68725718605853) (lf 1062977062656868447) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528305946681) (lf 1098989367538040888) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237139) (lf 1135001675037114412) (lf 1237139) (lf 1237139)) (node (lf 16979959965) (lf 8265096203806836424750) (lf 16979959965) (lf 16979959965)) (node (lf 7047258181) (lf 11006148628) (lf 7047258181) (lf 7047258181)) (lf 2056439)) (node (node (lf 4362346513) (lf 981901277938794580) (lf 4362346513) (lf 4362346513)) (node (lf 1663117) (lf 138552290541646) (lf 1663117) (lf 1663117)) (node (lf 15906726091) (lf 90165859516452) (lf 15906726091) (lf 15906726091)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 123155772080156) (lf 129205167055019) (lf 129205167055019)) (node (lf 134155184283844) (lf 882795693293994020) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007157) (lf 16375513144) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 954852740864573456) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 9297942734051098345516) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 90169349013516) (lf 15101305045) (lf 15101305045)) (node (lf 8255332443) (lf 1062957271447437380) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 14093533204) (lf 16443547813) (lf 16443547813)) (lf 8657969249)) (node (node (lf 417827) (lf 7084306408210998558736) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314358828) (lf 93469628776486) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408175))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 9298275991627431346204) (lf 15906218155) (lf 15906218155)) (node (lf 1108007568553951382) (lf 13154115652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549875) (lf 134153975529546) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784716) (lf 927831143905607708) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 119858310889516) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 6567806579146423091212) (lf 1827023) (lf 1827023)) (node (lf 70926889492573) (lf 1099008059235991640) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 116561118134336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1062957271447273492) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 63227623530515) (lf 8855446079352376918102) (lf 63227623530515) (lf 63227623530515)) (node (lf 1957999) (lf 7453286337776762372134) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 9297978760649094119464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 909834883244310596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 909824986230226994) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 14161207443) (lf 14161207443)) (node (lf 12953542813) (lf 102266258800686) (lf 12953542813) (lf 12953542813)) (node (lf 1925349) (lf 7231925394598193938444) (lf 1925349) (lf 1925349)) (lf 9445872513900345131228)) (node (node (lf 86441664369572614215221262) (lf 16107044931) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 9298113881832055013440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789388457) (lf 8707610890496253411364) (lf 132506789388457) (lf 132506789388457)) (lf 3326221)) (node (node (lf 1384489) (lf 8855446040869469945872) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 1062954524547579912) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 111062083518506) (lf 16040911023) (lf 16040911023)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 92369446043676) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610195) (lf 9396019212) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 134151828045866) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 105564391079976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 1062957271447494724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 1062947375842787378) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 11544059948) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550774941) (lf 9150449847353957941294) (lf 12550774941) (lf 12550774941)) (node (lf 1990887) (lf 1062926485121597452) (lf 1990887) (lf 1990887)) (lf 1007727)) (node (node (lf 1826977) (lf 16912769148) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 9298140903429819285568) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 97867541135396) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522833))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 778260) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 127555295051826) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 94568939282476) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 8855401018067335692328) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 91268592222216) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445145505848) (lf 129749620555832) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 927848737299611694) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 7822284278442500816950) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 990882084149297172) (lf 7852564549) (lf 7852564549)) (lf 1958111)) (node (node (lf 15100813469) (lf 1008926174237950042) (lf 15100813469) (lf 15100813469)) (node (lf 1613965) (lf 136353669906516) (lf 1613965) (lf 1613965)) (node (lf 16846250155) (lf 8117450188125295378468) (lf 16846250155) (lf 16846250155)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 8265069172313467502620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 765703202493775910) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329300565) (lf 120959433146436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220062870) (lf 9150404810258172526636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 6272640659568023879692) (lf 16980353237) (lf 16980353237)) (node (lf 16980599003) (lf 9003056050843736145988) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 117660227125306) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 16375513108) (lf 7047274535) (lf 7047274535)) (lf 17249050849)) (node (node (lf 1351717) (lf 6420241635954756255760) (lf 1351717) (lf 1351717)) (node (lf 1974479) (lf 8265096221399022469198) (lf 1974479) (lf 1974479)) (node (lf 15906726061) (lf 97867675353126) (lf 15906726061) (lf 15906726061)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 1564760) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205973) (lf 134154512400466) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417976457) (lf 1080953531236483100) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124557991190806554) (lf 7822347323339725979692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695200) (lf 97865930522636) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 14020102025499227553884)) (node (node (lf 10478164982626875817996) (lf 1135012667535679552) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106338197510) (lf 136352327729216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 1098993765584617492) (lf 62129454243881) (lf 62129454243881)) (lf 3318163)) (node (node (lf 100617059377319) (lf 116557896908816) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 9150666047623862812768) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449960527) (lf 8707745999584586399782) (lf 7449960527) (lf 7449960527)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 8264898035527627112476) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995624981) (lf 909832137485139980) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 1062942977796014122) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 113260972589096) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 1044946171204460618) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 107758045659192) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678052057092) (lf 954870334929666092) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581213) (lf 117659421818926) (lf 1581213) (lf 1581213)) (node (lf 1925315) (lf 8707745985290935238668) (lf 1925315) (lf 1925315)) (lf 909375)) (node (node (lf 1564823) (lf 954876383787122766) (lf 1564823) (lf 1564823)) (node (lf 15772246155) (lf 9298239982621621616704) (lf 15772246155) (lf 15772246155)) (node (lf 8255283307) (lf 111061680865316) (lf 8255283307) (lf 8255283307)) (lf 3326229))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 8265006121918684200988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206611) (lf 115455096930324) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 13288128568) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988677) (lf 756694357259911184) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 9150593959243499175976) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218715) (lf 747674506507747340) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200477940) (lf 1062977062656868408) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10738647176) (lf 12215148598) (lf 10738647176) (lf 10738647176)) (node (lf 1564847) (lf 117659958689846) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1044926379994693652) (lf 16443580645) (lf 16443580645)) (lf 8658067577)) (node (node (lf 12953329809) (lf 1135030262339436640) (lf 12953329809) (lf 12953329809)) (node (lf 15906414733) (lf 136353804124246) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930667) (lf 945846087607533604) (lf 68727060930667) (lf 68727060930667)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9298113862040845713436) (lf 24741897609229) (lf 24741897609229)) (node (lf 103366625961301253300994070) (lf 12819185706) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724918087124272316500) (lf 13288276038) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 7822284272944942678060) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 7453232280287582666764) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 1062958370959065158) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 12885450816) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 115454224302100) (lf 16040927463) (lf 16040927463)) (lf 17248952545)) (node (node (lf 10773348921001831055364) (lf 8264916043329066860560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843345) (lf 9298122896727891165262) (lf 1843345) (lf 1843345)) (node (lf 16980517101) (lf 111061815083046) (lf 16980517101) (lf 16980517101)) (lf 3211577))) (node (node (node (lf 1188972292462395396) (lf 3457393) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142328850567594819598) (lf 9297933724652820332584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248486510676) (lf 15570821224) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980549861) (lf 16375513176) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 8265105209906579554348) (lf 12550758555) (lf 12550758555)) (node (lf 876645) (lf 111060070252556) (lf 876645) (lf 876645)) (lf 16980599021)) (node (node (lf 270363) (lf 14362632278) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 8855365002464456196160) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 1062970465587003412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293449)) (node (node (lf 100617059360903) (lf 136349106503696) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 860264503768612872) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 1044926379995103270) (lf 16175194347) (lf 16175194347)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 8043555121041219354652) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076869) (lf 945832893937762316) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952557) (lf 8707908131370195288106) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 123156577386536) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 127550328922200) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295513) (lf 990900775847247928) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691175955) (lf 1080958479508570156) (lf 3691175955) (lf 3691175955)) (node (lf 1417373) (lf 136351119769646) (lf 1417373) (lf 1417373)) (node (lf 8929278100447367282850) (lf 8707809035685718540300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2105583)) (node (node (lf 2214830097) (lf 1135020366734786638) (lf 2214830097) (lf 2214830097)) (node (lf 1663173) (lf 123159127523406) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 127554355527716) (lf 7181262891) (lf 7181262891)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431499) (lf 116558702215196) (lf 102815948431499) (lf 102815948431499)) (node (lf 134155184283858) (lf 129749620613140) (lf 134155184283858) (lf 134155184283858)) (node (lf 16846315731) (lf 14764703800) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 864780748316999696) (lf 1140973579) (lf 1140973579)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353243) (lf 1044912086343385100) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 8117513256112264724548) (lf 2056315) (lf 2056315))) (node (node (lf 10738647176) (lf 1135007172595253302) (lf 10738647176) (lf 10738647176)) (node (lf 11806492703664705568800) (lf 138550679928886) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 458772) (lf 15906676933) (lf 15906676933)) (lf 8658034801)) (node (node (lf 303139) (lf 7822122127965194256400) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 136354072559706) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144620) (lf 8560280132286187012132) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 8855446047466539712540) (lf 11611234469) (lf 11611234469)) (node (lf 135804116066455) (lf 882798991828877354) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320661) (lf 120959835799626) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 1405189058732695592) (lf 9150449846254446313516) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1843423) (lf 8707610877302113878028) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 8707854110164899299410) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 963875879145439267) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 9150566947541339553850) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 107758045659156) (lf 16040911047) (lf 16040911047)) (lf 3162371)) (node (node (lf 15369314469) (lf 100065222246416) (lf 15369314469) (lf 15369314469)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 127554489745446) (lf 15906676909) (lf 15906676909)) (lf 3391803))) (node (node (node (lf 11342520453) (lf 3391859) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 100066832859176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626206978123) (lf 990889780932476978) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023543) (lf 129757942218856) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 954855485616750627) (lf 3422773267) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 127552744914956) (lf 942187) (lf 942187)) (lf 16980549869)) (node (node (lf 778267) (lf 15033983072) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 91270471270436) (lf 132506789404841) (lf 132506789404841)) (lf 3244301)) (node (node (lf 8486285992611741450374) (lf 8265096187314162008080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 882780300131205128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 97867943788586) (lf 16040943823) (lf 16040943823)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 95667980976156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 1062954524816015372) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255348851) (lf 111062620389426) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007219) (lf 8265096200508301541416) (lf 2007219) (lf 2007219)) (node (lf 68725987057749) (lf 738665108095533064) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621024313) (lf 115454627168312) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237127) (lf 11677319203) (lf 1237127) (lf 1237127)) (node (lf 1135012671697289372) (lf 8265105211006091182126) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7047258149) (lf 801730896981164052) (lf 7047258149) (lf 7047258149)) (lf 2056431)) (node (node (lf 6509830161) (lf 1008922875703066708) (lf 6509830161) (lf 6509830161)) (node (lf 15906463941) (lf 117661971955796) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 990882084149461028) (lf 15906726059) (lf 15906726059)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715851) (lf 131951865233436) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 909832139095752740) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 108864805060676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 954870333050617872) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418983) (lf 7084369473998944649260) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 738667308461096972) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255332411) (lf 1098986069003272260) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 105565599039546) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 720916) (lf 15369543845) (lf 15369543845)) (lf 8657969217)) (node (node (lf 1351843) (lf 92368640737296) (lf 1351843) (lf 1351843)) (node (lf 16040714439) (lf 138553498501216) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 6567806593440074252326) (lf 139104396091627) (lf 139104396091627)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 6715389554328785485864) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553853078) (lf 13288333382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662549) (lf 14093582418) (lf 16443662549) (lf 16443662549))) (node (node (lf 1224996691971784712) (lf 927848736091652124) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11584834533905444192282) (lf 123156845821996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 765688906225369100) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 9003074085033454960744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1098986069003108372) (lf 15503777959) (lf 15503777959)) (lf 3227907)) (node (node (lf 56628540137479) (lf 7822284257551779889168) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026183699) (lf 8855446081551400173658) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211051) (lf 8707664934791293583398) (lf 7584211051) (lf 7584211051)) (lf 3350935))) (node (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 7084387486198430908456) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 945863680263340100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 97862440910898) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1116985077504344104) (lf 12013756563) (lf 12013756563)) (node (lf 16980123835) (lf 105564793733166) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 801717705391882252) (lf 1990885) (lf 1990885)) (lf 1056891)) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 8855401031261475225664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899561) (lf 93469494558756) (lf 136904835899561) (lf 136904835899561)) (lf 3375377)) (node (node (lf 31338833174565) (lf 9150593946049359642640) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 76972189450252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 11409227818) (lf 16040714415) (lf 16040714415)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p26030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1132227c4d3089d11462698450877713541dd437d86860df21c0c34307010dee1a1837a87cb0d141f244e5899e1392270c4cf09c1138e26784e29dcb107c7724fb5842a3f2a1aec34706b90cee0d9833a9f2b07047da4f7989b63e527acc19f1efd3b863a08ee09e8f18ec7bc4f27867e3c9a797c5251e5d3c561a08f4689d713647ac44dd865e3c5213bc32f04ed09f6197827c878713741e142438386090a123c1c3048d09160e18244890f1364243439586960e52161c32d05850b1e19682c685930cb416443f7869a0fda17bc32b05ed07e60e081f883eb07040fa41fb838207ea124c1c304910ffe1a683fe87f30d341fc41f3838207ca1bac34906e9118626d846088bf136c22f445d89b61172160c32d05810b1619682c48537071414d424b8386092a1b9c34906e50dbe1a4836e86e30d241b843fd869a0ff222cc4db08b1116e26d845a89af135c275448f89b2123a245c4d90915122626c8488891b13642464fa783863e9a791c4db1e453cb61968f2c84f307cc0fc855904f13f866cd86df1b293f7e01f83569fbb04447c7cf8f06ad3f6e77a81328f67220c3d947cd91061f327ecc5f50c353f5e32783571fab1fdc43e4fd381e63ef27e8c78d10f93f3e2df85c90a2d3ad606780cb00550d5e19f83569ac3005c28081d89aaf0cb434381210589101e6ab8407084210746aa4d579ac210542088d569ac335842148eb487f70d341fd4fcd8942214a7e5c1bf008a3ed427d81d89f9304f40b24fc7882a3ada7e2c157018a064a3cbc7ed0f2d214e0d088529ebf051c36083d908f9369e7af81629a4f349c6d18d21081e369a274c4cf09d10d76023835c9f8715542c34fc18be217bc28b4f89865a04841604b85899e1ce47c486a316ff2104440c88311012de65bc8b7f07b22e127c6c53f1f193b666af8ebf08123aea761cd711d86104c76c4fbf8e2a1c7437e4fbd867e00fc0878f8f06ad0fee31d83fa9f770d341a384389f73136c7788fb50d1a117a733ce4d1a8e104c73343fb82060fea429c4cf0e8213947aa833888f704fc1ec847a8f73164c03f84f9045a214c3ef87b89f6f3ecc7dac05b03f13ece2ae85590e550a1e0de82869b63068c0974d279b62348c2058d269b6310942098db09ea31d147a84fb1869a0fea3b7c54500a615cc037885d10761dba7d7c1a9026d3eb609082c69f570d242a983729e1707042aa81f48f773c2c3dd4fa9817609ba7d3c5a9011a092213dc32f04f53e9628e85729f4709dc7d0c5fd0bf2145a7cfc44108dd0d4e19f83528f6b094c3da433b8ea60cea7cecf090ee53e6e38e87130d653e6639886e49f2b048c22e47678686165c3b38f949f2f00ec1ac4f958376020c11743598a460d623dac5230b260cfc0dd807f007608bc3da83588fef20ec3fb4f9382fe062409b4f919e3a043a3c6c83b0f193d2e19f815f1e4e3d2c7c7c7f90f1f1f7c3c74f8d809607627c5c5050a0e1b52778c55f1de13e2623484e49f0f179419380bb04d93e16447889110d53e0e2f285b30c113e0639a83369eff133c39e84e69efb188c21080f3021e0a1c7bdc7c50f1136b67b287430e551f1644487c4827304e429485251d9104e66d585211b5904d609a818102713de608183fe9eef14cc0ec4ee186423b827bac04903b13dce3f08f7191361eea7b7c83f0f2322443c84f6d824604da7b5c73d099e178c1dd8f698c163d9e78588129ecb1b14361851683b306fc0ec41f7838207da778c1c11de13d8e194874d06753d86194833a9ebf05d406e4f5d8bca182a7adc5e503ba09ba7acc6cb07da122a7abc4cf03423b842738f558fd2211642388449ea70cac3688f518bde1caa7a7c4d906561b4c3954f4d819206bc0764f3b89f23cec2dd4f4b885203cc0884f498a3e073a7a3c54d00aa0da27a2c0e900f51ad6364872a8d631ad438a86b09e871d1437e4f4190c21e8a79fc6df0b753cf63ac87ee9e77217c444884a9e5f06dc01c8f2e9e7316442db4f37835604ca79ac1a302653cce1aa8f318b763cae3f9886190fe2182073c16b01ce02ca3dacf2b0f691d8e3b1887b0ca13cbe12a81d09e5b1a4409682c4900f201c795c8890fdd3ca640388890f3d3c9e293803f08520d62792c52903a13c8e348812d08b93c860cd817d09ca1e6444d883c9e3f044478ec7a50f17219c3c54f1b900e22243b94f198d521aac3954f178306060413d8723058d3c562fa827a8b7b021c05945b98b7a13bc2dc4f138b2216ea3fec7c5111221e23d8c7b10ff93c4619782789e1f13742ff83c29e1b01940154f03824204ba3d8c3a71e051dae3b587b0900720ec4014f0b913621a23fdc889100d1d663ac87fa9e1322243da4f078246064a3e9c76b0fa520763b1881c9e0b15141b348578ae61d763ae88569e0700d40188d388ffb00bc0188cb08f8f1d743fe47ad8f5a222c3e3476786fe1d9c3db4f018b763bfe403888910bd203e398860a84eb0cbc13a47678ece203a3d5c8890f553bf61a3835c9df7038477cc8430f0721c43c1412b824e04ac0154ef7825204940154ef5823e04740154ef38176037a778c06703f13bbe3ea889b11190ce619083389ddb025c06c4e0599b609547024eeb997a36641298d7e9dd3095467d4ea58846102c75241cd836e0732773c05f00c6064a772c405082e358a771c33f083e0d4a770c1a1066d) (q (ReplayFast.packedGroup 6 0x2d5a869cf6121971c5438b90caa09f413c0b350d1896240a2867c7d70f7943361198f10a197079c13d818d058d43261f38f22a18f157c0338374a18b050417150c384623fe60698ff8a1831d943db50bf8702202c3af50bd8eba1fc285dcfe709c942e62ad8374a06b1b1c81a50b78f22059a85ac121026542ce0d09014a163208442050af905a20fa856c33902ce42ae3ca87e8a15302f406e50a7a0d20d5a852c149029600aa84dc5e5017620f44218f710f0621bc7c3909b01b921963be8864a1471cd482b50a18d121caa84fc5ed077118d631a872aa13b17b4136509b84a6182284cc573212f1d743d050958fd2211427450938b4e092a848c7570f3e0742847c0bb0bca3ea2846c7350671422e0cb85eb210d422605d80dca10f128c842c73309cd420e421886f0f0620f47b880bb0bca3d74447820901bd420609e86bb05c93c1e26d8f06a0ff1cd483ec3390dce21ec3f1507b84520b923bac09d0ae61d743ba5079829e40d2805d00b0c1141de3898717091a122c7d383ef1d6a3c4283ac0ad02d93fa639e8fe91eb141ce04b9064a0a31cfc828507184ea09ec2fc8248a0df14ac836c04106a241ae0e790698f521fe2833cef909d1419605d822901ba3e1c831cf710efd418606183baa0bf128c33e50178da6123a33ec19b012e3d6480b884302ea1e0c06e45cd8b9a145a2f5c6bb027a0c8c25187330336133c41e883f0faa1e4443d82e505c605940b386e70dca3cfc03f85930c4603cc2db885f1e121f143ce822d050e19f42f5884ca0bb01e40d480eca0b7048416250138bc6404a82cc0bb20af0ce481080dc85331b340a8829905ed41562f29050a0a708c47885051a04a21d4304504f8f2e225a826c1470d820b92825c20101b141260b38ff101b904de0c18136a08f016c0fb5045870a1222821cfe909cd41062aa81f6a07f408419c503d829e123281dc3e7090d40e62f183b8a06f04fc24e86b908fd40d61c2848ca0671bdc21e50318a4a0954797902f9e8216ea80bc19b202d40b60d1816ca0570e2404750098d76228c2f2822910d23dc43ea900904d940a61c2902782b21b4c246460d8e46117a303c60d0e02181a812c19920471cfc19c50218f0a1fa280fc0c91e2140763a08338a037175433686fca033057c6a150179eb23dbc0b350158e820ce47aa84e6a02702f41dc501190de182a807c13d02cd3f567ea8652a01b1bfc19c48758fd621d2805c87309d140260ba82e4a00f3ee403d5005827e1ae4801c3d908f940062f1860a9fff139c439c84510e53ff6409877e9ff717d47884ff98bfe3c427fbc1ad09ad3fd62f6826e9ccf101c7334ff381be1e1e3c3860a9fe31e0c3c94fef8d7211f27f6c0bd0ed13e167c286e6826f063409b4feb89ca3fa63738fe790f620fa7f2cf591fc73be406f4fd78412365a19dc32906753f2e3fb879a8f6b38ec6fc8e2d0f6a33a27e2c84d10793ee602b805903253ede0d58f609df73bec7ac4fad82fa213a7d4c0dd0c121e1e3c388749f47149c7eb4f83814600aa7c0c0bd01bd3df66c585271b353d7e39984a309c9380e67b8e7704a6380a7abc86f0c113d462fa82769e971f744244f49844e0b9279fc6e50a421b9a3dcc1bb0f713c862678f209e670cfc7994279838209e25c2c46917093c961968fac9e2f0cbc7d14f0583823eda776c1bd1ef93b8e0e08fb89db3101c76c447b89a211ea451c7311f0522862908f3e913f0c847ab489d832e3bb244dc4d91f8922662688f5e91231b147a8476781061d9a447c3271f51222e1908f8086b30cfc1ac4889807e3d2a441c1851e2d21fe1a08f0490e300f47924847836e3d22073c04301cd20ee0218f44850b06f414241c9836e0722136c32704d908be0dd822e845b06ec116438386860e0a417c19d1de5139e26784e686c70d041b1436986820da215cc325057107960dc81e483c306e40f041e38372078a137c32704dd09a6193826886ff0d0c1bf42bb864a0aea170c32305c109ae193826a839f06dc0e741cb836e072a0e8c1b703a10a260de8288866f0c8419b433586420cd2199c32106650d5619f83548fdb00fc7714351867e0d421f1c34507c50d961a0836486cf0d041b3436b86820daa1f0c34507c111fe268847e877313541dc47998fda1e623f5c7ed0fd51f763f687dc8f871fb43e147878fda1e1a0bec84702f91e564238794902f211c40b47df908e20ba3c2c8470f0900363ef800c8f531f7c3d4477d8fbe1df23b8c7df0ee11f2e3ef87ca8ecb20ec3b24829907620a23bdc83b0ef521be438886e902b21c440a47bf90e21efa40fc883103d208644188208c532244314487b9122223a416c89110591f5e44887d6909b226c426476991361da2415c89b1055204e44d88128fab226c3ea486790ce21ea41bc867106d209e43388268fa3219c3e8483590fe20d2405c87f10151dde43f8776904b222c41247cf91161f3a3cec8890f391d5e44487569033222440c4711913e1c4243bc8a30e21214644e8710909f2284388484d91321c42314c8770c5113e642784f89097213427c479d909613e23cdc85109f105f63cd817c8f331e740be47698f3205f2006c76900191d963b2800c8ec31d84006475f8ebe00323adc75b00191d5e3ab800c85cf0c8c17342df86460b7a171c32305c50b9619182e488fb134423e444d89a6) (ReplayFast.packedGroup 6 0x31bc107884697df4654020803917de30045fc8c5a98033124126917f232a3004128919a97f346540208c4917eb0ebc1d0919323352fbe6248c6f232a00cc5fc80390082147c5f7914b03fa072c3d0875d180a31646334befa32a00cc01c804117ea0e9c5f7519781020dfa633cc5b075e31c262cc5190ae631643508c6698df465c63751959892465461c519b989209348bf8c5b18e2313c1d7824f180946663178fb0a32f0cb4624832f1e16085c8cb506ba0d60d52401d17103991e6e401879aa2ff0cac196832f048a45fc1215195a32a465e0c78185025d465610a914aa28f451c3dd888e96770b2c59d4fd388523f4a84bd0970add460e029806e97f3460c196832f0a8615140fd805b17f1464e390832b0e520cb4197824d232614142d581fb0032090a8c9c32b065e09341288245189d464628281faa31f1fe43d48846a31b16a4046824aa317425c2b851898b2e0dfa8bac51b22e9426628f9099108d461e29481cea30b1354061817c8eb71f1c3ad515781e6455a8bac62322e9460e196832f2303157c03381faa2ff141400c81faa2e714940e88f411e254436040910d013942ae295804122e505968558164a2db02048b650a7a14e07428bec54506c545ee02e8374a2f3020c2cb8380a2ef020404e51758d321084327517383a245c63d3916f8fee0d528b6c7a70ef602728b5c7a510ce192a8b4c1030c760a6a8b3c7c310ed012e025853f1df9459631180f322ca0b348af51618c4603cc8b09165850e1f248b1c78d021d4586167915f821e3f44327486590ca02728aec07f0139456e0438242a2b300f48abc10f1e3a211a8aac54500a60da28a9c03d021e3c740e74fa58a8a3e921f1c62701f20f8a8a8c53b06b9453e311864ea29b14c41ae514b865a0cbc8a4c05b03e5451e2f28608a28b0c8c35d884ca2871cfc82bc19d20ad4506020835120d207321fac50706e60fd289fc1c3038209da1fac3f508c144f63a88fb68c731d242c0861a8c6b18e431a513b8d761b9a89cc295020a18bc15250cd80563ad48665137807a072289acf1104f608d40f58516a26706b409184d70e2a117a898c789021d427e061909ea25f1c54391861a9e1b064c88c8f0ca25b1d0c33186aea1c71ccc871414b8e961aba063c0c5018e00aa0a4c14b029244ae03a8071005544a68108336a24f04f4171c6bb05c54496399849509cd444e0d384d6a1531d2c82ec4bd09ad40060cf90a8835f06bc7b14fb58452420238cc1af01921c648894b858946059a5acc4a315452d5e1058d968e331c640e1808716b206bc0648b851ec21c5418682f9049214142878fb52002003c5ab50019e0607e27dac04300b62f647ca4f4d9c7636641068e769def32ac71c820f1b112f6677b802b051a0b125c2c2f9061a41c25acc1af0e32021c18682f9049201e428781c3014e2d5e77a812e968f127424d8bd88e33032482e871895e719ec15c4719835e03247a6911306220ca488a872d0e2a1c4c38b87190e9a1d443a9827b0b122bcc18782f9061a2d1c02d822700ea2d5c8008193024204747ca8fb509f6141428385db05360a9431e8b8517ce2fac57b85b316b12e1656f9123170a4424350911799ee09546cb510999d209546c44b859cee1a8471d4b5996b22fac52c86bb027a0b9477786e295e73d3488a80c90e2e09ec0d79113168e2bca5a4c64517092d1e19481af0e3244641a6805b0e261c540e1830f05f20c345a480750056436c44d84b1024604845a38fb09693446402d90010326048c09083ff168f141c7ca4af387923d3488a874d0ea2032438b827b00b61c6438987150e5a06bc8898311065201d418782f9061a2d5c80081930246016c800819302423e5428284fb0bb63ed45a38b492246285e50b8af3092e286a50bc4950946285a800c08b0492056c28280ff20b607e25abcfa70386123c04581530492143c0154b4989c2210c437883f10f620f43ea822716ae2d2454e8b9d17862d562b6900096932d545a48add142a2b2435c813f05c92d565a68b55222e28fa5a4c5b322121b9c35d8b48968f3e9c85a8f950a0a0924045848f224e2d5c2338b4715b62eb451c8bb10d7644925abcae314822f145e08b572249449e8938467176e12545e251279472128c5d85125833616cc82151239b2639b412a8cf2a243364c1068e6aa23f04b4230511d8d72410a774cd9b1dd239ea88dc6790d49446608080fd0325445e09e82e4a22b06bc7b04b558d761ae45aa51139e221c5c7b05111835e443e3a88f60a21b12741c0510b865605340c951098e7a16cc35c84950dcd40760d087e12039441e0a5902b819a40aa882c2292099440e11486c1028e4074880c2e521ff1f5c3f150fd8b3e091a7b9cf7304d943ee0d0901ca1f306747c3873f1ee21f8419b458b812e32f22c4c58909f6162a87bc0bd032e43d684390f39df20372878c043016543be1f3845ca1db17fc86e50eb8b4e0922874c6b90dcd3f9e24f8fe6902b205442150e7825a117a7f3cf991fce3d62872c12308bd438e2728fe70dc92c6e05e80bb1635410e3999042a1c33ad413d50df869a0d2c24450dd81a609ea867c2291f0e433c1724f838992062408f811d205a41d47c150db871a055c2464fdb826a01dc7ed50d98e62065c2d980971f51435e0a98192a1ab01a406f4ffd9ffa037a5abc6bb0d72))) (q (q (ReplayFast.packedGroup 6 0xfb4901428f83ce0a3a3b9c77301390a3e14782c2a4e30d341a48458a4df07141a6863b0a2d434e86981e71105246e48c891b0a2d49b614782c4a4d70a3c82d41478d82051c23e526983860704911412b8256117a1f4c3e91ef1499e32286e4a4cb12dc2465263824643ba170c6bb05c142ee85d913aa4c3053c25c848c897712ec81e47778eee027292fc2e90489497639c84e8a4b70a2c7965259825a0b2210fc069043d495e7b784e4a4ab0be4929c29b054949460bf848aa49f1c8c38b86aca49b079c10e524b8e7a13a2924c73d09c112fe25f84d685e70bcc0c952478ce61502922c0ff03251b6636c884c86d715341b55243825a0b1a401c0411005078e2a681e2a4830664445523f905a1f8a91ec4c920593ca67948380a4771a542c452398852429a91bc373019e09d291ac2e90549018e03181f8a45f0214917523382b20bda918c06703ed470e00791c2a45f05a405950959e560d62652c1a121290efe1df806706e500c60188ca4a45b0bbc12440ed831a03b284ac741212a3b82915c021016548a626386fca44f079c7924fab80ba3eaa912cb7f09d1488e0648274a44300fc21486231f45487e02e83728513188c0798288a43b15c41aa521b877e47e290cc111001602723b0c0f323c906f60de876097e714945f94f1f80723c7a780c0391e01433689f90cca26b3e8489a47b984a61ee2799c5231e652ff628d8bfc89c7124c27146498a42192290bc03b06a9447624a911ca28314ac8a05157807a455a8a3c5e5228d445e88b8e76970b066c5c24f8383023e0a82ac73f20a941660ce90589e0b452c78251fd8a9e47f28f3c49723cd2fe601c8bf8a42b00f40e752138a3a3f7a35ac32b0d69484601d8356a30b0c9c8c24b47892e2d1a83ac4c920e9406e263901aa02b067c80a50058936401223dc49b08f53d6e1938f5aa417094c90551f5808a47d28d7c53b235d483e0cc908ca10f066c8435035896e40d2906c1ad1ed941e625c90789f2f0cfc7cb4871836e21c2902c045240905360a682f6a41701fc2c9822ca413149c1ab5071a0e2090a873c69121cd481e2a785510e5545fe0ff917e9fd3128c7f4520584323dda901c14f091548060328370a3ff06240c0816c87eb006c09383f4a3fb16642968516a3f7132425c83fca3f3155c1b951f780c2064a5abc21116ad47d610c83171eed3b9e7d98ee703f1446e233911aa3e720d440d51f18bee145a44fc741113d44ae2d987310c110eee05e85e3077506ce0d9875309ad435e8cf8591076647442db489b8e2e1c7c37e44d98352226c89584d921ad47be3a68fb6a3db19ac35851eb8bc645ba8f3c13f23cd138e2318899215e138a8f4c19f2249479e0cd8166a2371ce488d51e58c460a1a524ca49149546a610a807a97eb11d48d48bf4a3c700041ab51e19e3a06428efc0f50812043a8eec4150c9d476e78881fa832300f408741878322061c09951d9815601ea8ebc087048d41ae020906a9df7067c77d46498dbe19228eac7fb233d474e2cf824887bf1d5c1ef879ca3a318041ea51cf9482125c5de51c9817a067c833d06701bd1d861a191c901f21d828e6c59f0bb5472e1068846a39311d48c74761903a1d828e3c80706b1471629183508ec71d8c3fa48a181e6043a225c09d0ef21e2c089444984a622821dbc5231f790e5604685a907290ed62258449076e0ed47d651c3803202ca328cfd10ca1470616282c7051e46fe0f68516a37b03d488fc7ed223e1fe284ec0c3213946ee2e783d4a373066c8dbd11309cd46d62368825904a1fc27b9c0c30bda3dca8d9c73f0bc606748c1d011066d45be39e8f59222721cc30547778eee1d7a808d0110fcd1dc63b8918290bb45bc42e4f47869a3d1a527c05d06e113163a384c5222529265278495149141f639a86b920f946c62c88c018a4630028d7c43106b946b63a486b28d6b1d1435a4f7b81e6188c0878f7b051115c685e8570a3571a84103857283c701540f151a989ee0f928d2c59f23493c7e78f8f2ea34f1ea479751a585d209228d1c6c7090d468613283010495467e040859106fd46762a28572a23f1e3c0874f019f223cba62dc691223d1eb604085911e020dfa0f0cc5b0f3e073c27884ed050e1eb40f04c5b8f561f1462d519ba11a1da43f05195a05e073a856c1992159463e07c918ea32714ac02081d0a14f14ac02090a6a31f189c1f2517f85520b528b8c52b00820d52886c5930b75221e3f58886a1471cec19b4c6f8a1a19d2635cf7b050d319e0ce90a298b7078462cc4f5050d313e338831e989321e43254c0186ae3cac2db4bfd8d36193a5fcc255039922862c988a097eb020423a838097e7072c5f8cf410b6d2fbe5f883a717de31bc8ca8c4903fa083c5f94bef98de2fd45f791950a3e07343cf87a70f461fec3bd886117f22fd45f88bef232a31bc28f8c05072e0e8c6308c6b1e2616448864bf998e20e945f84bf597e20d3c8ca8c4917fa2fd46004bf197e22fe46028bfd989209348bf9195049e313a5fccbef232a31bc28f81d117de4654637851f0f4e1fdc1aa8c5a97e3316c5f88bef17f12fce8a58bf297f34654637851f22e24654637851f03a12fc65f78c4918b62fc48a581fd232a31bc28f918f06a92fc65f78c5b189209348bf919518de147c1aa8bf917e209441d68bfc97f31fe43d48bef232a) (ReplayFast.packedGroup 6 0x398e7318e490826350a979c71f0e26186a972d09d213e4b8e40b87c082273dcc87d410d8a56104c07a9152800b044c002810ca5bb154c2c251b98e7a46e2963c0f501e63a1280cd01919ed3f561a48fd4a56709cc98952b18e7a1ccc5c745598632156290bc523242d440e0d09102a4d714ac97f52438b5a4b92918c739256541de39b92b0851f1a2c14744bf835a12fa830c5ed20c10fd634483f497f314945fc50698d1649aa1f6c6cb07d912ee36384ba87d31a241f44f0d8d22490a5d7c55f24610f7e86f9076868b0d141ef43b589aa0ed2337c3491e19156695c92c70ab2184c2c445598ab204d438f87170cde4b8c1d192dc973f2e7c9798bbd08c62eba337c1a9216a4b1c18892b914ee04d403a8def0ab24ae436b866f20d14b7697b835ca5934b74925521b9bae07fc6cb4a7794ee1c9e98e82cf05a22c922acc3cf2572183c96481351dd60c4439180e901d601c490d90e50ab21c9c7928a77262e4c7498c867125e54c7659a82cb16cd1c9e38f87270e2e42d478245598c1e4b2490d872321ca3bac71a8d891c7233a454982030ab2372297dc1ff14c54bd637b82a48c1f183c97a517197762ed424b8a3e8ab33bac6c485990e3e1c9c38b87231e0a156497d827324d637e412785d5251537be07481349b6b080c6e44d799b6a08341038d789b6b36d40ff8dee9fab155c28b466f83b219bc7ea50699c7638b46748d890a4645c48348f2e9b0309546c0517186aa45c401d8cbe9fab38f471c8e2d1c6a33a428d8699083a00ec7ea4d7b840e08346bd531b9bc63aa41018d9ea6334b2c34e86a11cf13bae022930c9c0b3bac5948e05049e33e2979cb9f08d24bca6c1c54f0a6216125cfcba3174e119c5cf4ce19946330620e841f1a8d1ece3d9825504a6360a3d9cce104a23302109c2130f661f9270bcdb91c2e346276cced9080e107c2028d66a62f364c73582031ba54c5624b8b60a627016c97d53118312122a41ac8350fe541ae295906aa61f149c01f84291fa94c3629c81d8a6134c246a384231a714c2621384251c992cf69848e0e94f30b3453c4a8b95160b2c1688b3c83eb15640fa4fff8e7a3ffc3044a77950e2a6c1668a7690eb21d4969530b995638e41048dc89c1b16442c98e0ca61336041298cbe8c9713dc32553079596227c56f4a6194c229b41668a5e9c1f3684683824f1c1d2ca677582511c092abe43a902295172e2c1678b2894f72a2c53d82cd155d4b360d0819b145121d643a92cca313020c8c44fd59faa0d52982c423214d2afe16882cf157d082e1058ca6a60709446fb4fbd81ea104c7de53018a5239ea97fc5230a3a36e297ec51f0a4a14ac76252fb8ab207da84cc547040642627becf7d0a5214ac7264d3384a234ca7ebcdff04a239b277bce6f085234fa651ce4d1c8a108469c420f841e3f5c6bb420f841e08046eb4b579dee2d5c656820d19454be62b68bbca5ef19bc37e52f58a9e14b42c252f388ca2eaa978ce49214e365a977ca6b2166298247cc66f0cba3f02465c8f911fa23fc23488f911fa23c47e688caa36f1cf48db4a9395362a5c2338a92a5db2a6c5488469152d385e1278e169bfb16446fe52c78e2e1c8c96341bd807a06f2975c0ed1f5d4ae603c8134a05f0954817463b8c764ae2650c03d19414ba629281cea5cf1be415252e58a4604e2971c71f0e2e48a63389228a5c319bc2a052df9bf609446c552dd8e7a444a808c73f2022409296dcbc1059a2cca96cc1bf03aa00aa3ecc7d90f7e427296bd11907f14b56114909c9ac7358c2088d58a5a71cfc19b52d19c8a200c6c952cf99ee1a6c67d52cd8e7e1822439c8730c0d4b2e71a8e6b0d3639ba805c73d20153d560d0874109d23d5487d52c98e2e1c8c33286aca58f1994357526d90ea408a8e0d281238146fe940812d248649b48df52c5820610e293bc6b9027e127423e4f4ba10e3d2c840522587d249da88dc73908ce489488d52c3831206340478ef4896712cc37e52c1829e40b295fc64508d2127c87152bd80aa0792959c73b256528b624a8a2c8dc321ec37052bb844a087403981faa573040c1fe52b7895e1bf2929c30124a5200e295880286d701541b552b589620ffc21c52858e3e1c5c94252b38e5e2e3285dc4a3217508de11b808ea5631ce439d8b88a55f0fac22e52ad8b46092a5d0c49709422e82955c52f24f94a562ab836e81db060407652719466125c5c3412ba4e204aa318c63125294aa60e181bf04c94a9e4c1897708ce25c2952c1d304494a8e39d873f17814a865af8b6708ca2d7294fc467161d4a6e2338b5e8cdb19b444d47298e521c7c3938717253501860308372a53b022c0c9524990e6492294dcfb303f54a665e0846717594a5e14e82f6a52b49bc21c5293838607144ad923312714a46129913aa51f04541645257827e05f25c2c4a324ae2e12946c5a304890fb625a83eca51724244838516877f155c1df52898a9e161282ec1ad20b949e60e081bf0435222e0cf84e8910f0664445888724f104a616282c3025207da943c5cf0df94a1632d86fca50716642ed52818382071416151d78b46475a446d1450d762234372527f89a6401435c882d905a214293ec54f0b0547c62fd91f0a4f71c5c39186570d5d49e639786450d4949de93885169acb35942028d5ca4eb19640a5527395b62b8c2328ad887db)) (q (ReplayFast.packedGroup 6 0xf0c4c74f0fa002316e831909c9337034c78749339266316c4cd53eb89f6141c2ba8d0ea217068c88553e9877a0ec29f3c3c726b94f965148b691e962cfa8fdd1fb02d94f8e87f92408877131c21d51f9a1da47e413d53e18cd21ac29dfc13d277d4f7e31983fc846f156c348917a82ab055411b53dd861a0762821c4a30336410a9edc3c9149d4f662ad868522f54f5e2d382f104954f561518264a7a716642cd872aa5fb175c2e3851685e73e8428b859f1e210af615e82f2a03f19a42a04daf847e17e480f4da5897a10d2692cda51b5e104c69252af883e41ba935c62f07f936ae34292ae9b531c8c38b86b28cc34bf49358dab0a3236a232ac6550cc2145a9e8c3870b5515c61a885470ae14f362cf93cca1fb097487e53b78a1a4eda9e7c51d0a8e487295ad2b5087926ee4de82cd1375447e01f80f3083e447a9e6d1d3048a022413d53cb807e10947ee53c9819209ea9e3c123278b1a1422e53c3827e3dfa9e0c19b092e139a9dfc6c11efd49760cf925ca77b1d147ec53bb8242018a2b9c6230ae53e3e7c78004a4b31a4492c53b98da20bda9dbc2351e2d46ae2a391aaa76b14f40ec536f8af64d3a400d36f10014ece28384ff0b05495e0f3827a877302f40cc832109aa4b4c8d987e924ae0ee29d8c6871e490ee63f3886f0fd2205c3c2873f033a18242f180bd0a320ee406e8591012e024c2dd8eff26c94c8e0ce80972645457e1458d569eff066c24b8f7f215e11f2850c53b0cd63bf20efc7c50372188c079879d0eae077c8f244db89b642821f7c50709fe161a175c635053505c631080f522bd054e0a983ef09110386175829a81b7036c0b880e08833106c20c8d46a75f1cd409f849d21594eb605e91429ffb02f47fe83ba88ff139c857847ea203409409e91009ed702f47b553ab8192488c78881930bfa018a439c8731eb14a76121808925394ea61688ee08417082c6e453a78cca1ac29d2c6870d654e8e2f291138e7a444c7ad509b8e7a426c7ad5073832e41ca241c0f909054e8628f81caa66b1c8c98982c6a48b15e42bf85169dbf148c28e85271dbd3a3e7478e9f08263542708c1c326690b161968125248a1a1c162428d851a0b02687cfc10c351ece3d98e111b56093c6874eb9877a3eaa6b5c52517e22fe26b2cd651ad63af42098ed29acb359420f84091d714e26332938890ab0b2c0ee8dc88ae7151c15482070ae621543d587c503ca002414343e58c420f9268fc041007e347a9cfc7510c35438e251819b21c5199e33386570a2d4e7614f8f2ca73718bc7bc538b82ae4e2a9ccc75906c5413e82786e4a72f085c2c4539582461d4a1c8d3850a2e0e4424652038c5a18bc9015393912e4e463f58338a71f154c8bd538d8a5e19d22cec34b0a6a16729c5c15300554e263a186aea02f056480b5387896e121a9c2c6cb0d9e145a943c745250d4e0e26884cf17654e062a886890a2d4dfe4038382800713542688002a6fb057c406937b906e12a22cec59d0a2d4de601d936b100e0d521c1c4d509a2020c2cb838290674dc441991f2a6ef134426784b909862eca001c7ff0eb2202c3f7837d00060d529b5c4d509a24daa9bac423085230ca8f9c4d1099e4dd21f0c4d109a61884206937723e60f829bbc4d1099e1b7c20684a6a6eb1b7c2535373904e20029b8c4d509a216441bd517d89aa134c8be536f904e11b29b6c20d24294dae040837ca6d3057c25448338ff620ca9b3c4cf09aa2e5a313c05306c9120e313828687f3120c1fe83f90d1243927d7c0711f5d4d962c88380a373178c25091b8a163492c8588450a6c7128c80a52e381864b8a8d4c04500b646a22e6c32d0d0e1caa2e1c5c30b994d76033935ca6c315ec2ba8516a6bf12ac0d9535d8abe0dca9adc68d08bd43ae17890ea8197032c13b53598a0a13f42c346338c6e18cc39544618d121cac31b84609d833574760840f1d71032e06582489ddf3bbc17253578c5a18ac3955355832e025c0b34ff581863fd29a9c5ed03ba223a9a8c52d0b054d3e34186810a2d18262f186089ebb06747ae512982421d4e0d68132836306c43a98f609ebb44a406f4f5b8e7a222a1c9c39307851eee2b6873701763d743dd8f5aa69b1cdc44588411086220443786a30e16182a9a5c68508bd4d260918132a4372b2c1688ae29b6b36d490d820d040e35da9a3c55b0e554d169038582a5b34b642c453438aaa086a9a0c5e30bca2c2a99fce371c761b7c71e533da18e09ec2ff9294a6771d2c26b5339a27e00ac75a805b04f5131626281a709864cde8ff8132a66b070413e53339f4e09f2998c19d155d4cbe1a5834707614cb60ce8338a5c717b484f92e304dd459e26a83270bda459c137532b9212249449e900913154ca689480dca27301cc2899138a64f067481f80d8a273145489c802a98df14d463785daa64b0f145cc531d878a2d6a96cc21b0aaa160a670c5070b05131698e84c3079a069c26b84c50e960e9c96c4ca399c23bdc65152d98e2e028c0568135026601cc0c6811d02424c9477a92d90386142c0e0850304fa160c95d5325869a140428984350cea399c4b65323a07e0382990c907121200aa98ec1a726394c7e2838060a63b02a4056813500f601640995317887a10d432f83fea6134c247238e750852350297fc4fb0a0a176a6dace391b6a362297bc05d00f5) (ReplayFast.packedGroup 6 0x236c4b990051315026e09a806901be02f46b6401f917206741a5874109d20ed4421896b0f064fc44178924802f026c00f801700f604d204dc09b004a23d449882cb080d026e01285010a121a1c04d874b07a61614359409b81360d2c7aa89768137026c4a84407835e25420efc5e503bd0ed605e90668693025c1a3c22919b50cf64179063111d0c8e3e787a083bf076c13741b1864204fc8cd417b8d0e0b1a0b7c73309c9026e0d780258136009449e409b860a10ec4b685130a0210ec20340258136131401288da81e305bc777409b92ee03c421d896d1306026c28985010876209433a8347069a191424f8ec281e310ec4b68983013625dc24886bb0c8a1cbc1a586e5112a2114270409b904a262a012c825131610ec01284a512d90096416843b004a066c0cc8197134225440d888be804b03c44c8882d0876263c1a489830e5e026c494802502f6178c2f385e9272210ec41689a3004a22ac4c1872f0d7604f41a5833d1092225c27286e51e7e44ec4d0863f10960f4c43088bf1a3e16da0bdc72f0d7604f41918877111a1e5c3f587dd0c86059c7e49241076a449a04dc6bb06460d2c2f688770fba3ed404d40f1905a0d244c1872f0d7604f4191843b067a4fc41e483c7125222fc4d181970176179444c817b10ee22343cb87c30fba190c0b38fc91f0e09bc893807f006e03c411581df226122661a58f21078a2682416c43b0a26140441284078cea0d2c2034825a70e10ec4b6893312e620944c18da5079a126c46a86c109a20c8c4bf89710e6e178c33c882d1131369649984c511b535b61e2896a904b25ac1e289328693260c21d8349069a2092499c977087625b418d88db21ee0d2c7e648258cf219ec49944bf8e8e12fa21dc825068e0d34338843a9ac337e46c482511c75352e0cf909a933337e46c4824f19d120c60cf8fe2904b0d1c1a68da512ee262c412834b10a6124424a84a312e6437c46d482592a244f401282f9061a4cac4bf46e18dc220fa1a5c8d510620d2c41293f312ed20964cc882512e120c626f92a712e2118c4184999869a0d2c76a492788123ada487c5e3155d100e2018d54909f160411048319ada25b2412c98308ca25b23ccc8031b11130e6c488031c590d2e46a84c309be4a9c6b6834a88e311c4387c82506a5130e1a584bd12ed0d2e4b6834b068e0d341518ed8869735843cc84630696130c269843f121e09fc953896d1aae131c26484b11262262c46d8973064a046c399813f03360f1c1e893c112d61c3c45c4799898625da1a5c4c312fe25dc2618d61121e09fc39e846309a610fc953896d1aae131c26484b11262262c46d8973064a19fc843819b0d7220f43cc834b10991c3e7f6883c88871cfc305434b8bca1774387870708c6134c2488349069604fc7bf84430ed202d49f683c3098e26644938d4b00491e6639e85e3109d130e6b0890f04fe134c26084bd098612b44c5896d11b625cc8028465027e20c44c18d5712620f3c1e28325023622e44b58197017a1e62427c84f108a4f026ffc189026535b61a3834d0cd610e26b0c8d512e105960b2932c9a971d040cd84e7107e3eec43d863d18cb1ae439a86e4921f31944874d49a1fe449a487cfbb121d347e04b90ac921f243c4b64c65921e0a7c1a38e1b18ca347c8de8d3498cb0d34710490f869a243c202841f18ca0a7c6a54c65868e0d3476c490f868e0d3476c8347069a0a7c6a484091d091fce3f98d9292133f5c6c947f39bfe093c67944f39b2607fc6e942c38d0e0b0a04dc09b1ad90ed601b9164813742441da809b1d7e101c7dd8261121d0ed61518ebe86c3174c2c2409b9212020401d8ebf067a0d1c1a4834d013613bc27985270a463b747678ed3054235941b08e86813739b42c88909010200ec75f813500d20d5479987ef0ff21fcc3ac87fb0efa21841bf93650136027479c86b9027e065c39883b51ac2065c05e80df0f061f9c907830d12a10ed609a8349069a08547278e5f18ca374c1da8f14a15f201c8cf49099212007c09a8cf31d7e358400b91d892133afc0e98908a1230d2c72a4ff3836e00e404090909dab0d1c21a43e3a3de25421b0c0f906a61fbc3fd88190eae0dfc1b083e29d7f35b48558d929adb0d1c7224b858e662e12594c71d0e261aba476c54d2579101e1a3834d080e3afc6b684131da923a60e9821a91bf16b459448d582464fea467c4a303361ccc2319005215e1392012c0250e322542435c0b31c09143e39b80bd0bc615b47f9402592a20c444a8932f004a12449f893ff11be23b40d5910f11d2178c287830d119d143e398912b10d621ec17c850f11a94ffe1878950a65f254401290f7265d4ff6048900ea65f0c34997499186920d3426984d51dae26429fdc349069a116a997c909067622e44bb81971316025c2489087107e1e4480791e706960d3449e901712e543de18889509fe33fc48f3450f8b6644ea012c8b912a20c3c01240299c0a4c82012c9510052009400b830d016500a646d8311265e4fc4287833b0ba600a400f8025002e262c990896b12ee025c87b450f86224cbc280850f061a176a9fcc5eb210d4fde3ab876d00dd3b5e091845a9d833b046b784131dad4fd60d690a8a7e706b499d538786960d343639386a7e317fc1a4834b01a60f0a9f7c2291e1d437e0a790dea7db0d241a585dd0bc6)))) (q (q (ReplayFast.packedGroup 6 0x451210fc8b906160c7425d88b51162440c461414d91720534107821f135e2654185831d128a245411492e5213a0ddc3de84bb0fae44144d3421f917206fc0e1874120b2024410f8997063a268c485421f91721d0482c90fb0fd21e14417802f0fc23dc440b90b31eaa05742f6909f20c242747fa8081043e11dc041c2b50105087e029834321f61fac3a0819f099e22e405d8327036a21dc2228f15100a1ffc006880b22f2050c4b88977125d083e45c895312ca0c2c18e8939120a08a4972909d06ee1ef425d87d7220a256a0a6c14d12ea2534399815d117243ec85990590fd21f8424f849501221e1440b8f71105e020c4c9898d029e48f2041c02f012222e40df81c10386427c830909d1fea020c8bc88110ed61df4476809d041e1854702414d91720c9c10f895d132a1cd426a85ed20b24cb43f487e10fc61e1440b8f7110f620bc84f909d26a601a447e82db128a0c1c0a68159122a1adc4d38253109a43a423c897685b706fc0e091450cf6213c4d6421f91721ccc10f90fb216641643f487e1092a1e1440b8f71105e00bc4b482b5a13e418484e935322f21dc4408421f833e22e44a9821f12720c1c0ac890512b6449488e883d10863dc43c1909d04a6400210fc8b90bda25fc399819f099e02ec19381c50382070c4aa8961043e23c40ee93531b7a371c16d82b492ab22e42f6897f0e66133c193867b10ee0c5c3e192d51209087e399819f038a06fc2c0821f09ce127c4aa866b0549087e0df81c110861e0c10f8f8092a322e419381c5038249644a8895912c2119c33c8fc524b9470604b93eea37f0f344bd51bda01222d28cdd0091289460e29685daa2cb01948fb5135812e415a0d2c1a501521324898cfdb02d9443e04685a9048d43fe068802aa1ef067c95f50f380ba179a7f2c19f1fc91e6e3cd8366a1c3493c30d416f8d721254426883d02dd437e25584d7030243ba2abc4631ea9026e2aa809a85e7155c9a34017802e0bca32ac0170ca9433600b92fca177005c9f550ad802e4382852c01726dd426e00b93b6a123005c9224667802e199a1c8c017072141f600b9384a0cf005c9c04d0f802e343a7f6c01727153f8e00b93389fb7005c8524fd7802e4d3a2e1c0170b8523e600b88f89f9f005c9614fc1802e47027ddc017237d3ebe00b91f089b3005c26c4fa1802e47f20a4c01702913e5600b90cc818f005c0634f83802e44d25ecc01717b13dfe00b8fa09ecb005c7c14f45802e3f6a79fc0171f9d3cce00b8fc09e2f005c78b4dad802e36b2790c0171ec93bd600b8ef48057005c0154517802e145a31bc63709020ffa777c6df0b713b76184831d11a53b6618688b69dab0c4448e4eb593020c644998936930324cc480496f930225d4233896e9d0b22e4114892b1d6a0c0c0ac82f911a224d4742892c9da7094412a8cc69d6f32e475b8d7c9d7f32e475bc2531ae93ad64958305126d335e6e2824f19ad3a160cc849d275e094c83e4b3d837e070c59e49a583362692318c4ff0c612e160cd8b849c231cd499644438bca110a1a9c03b06a537960238f4489671b1c2594da58bea495a070c0ff01c135b6363926499b7147c9b6428d823e3eba092c125051932a63a092b093c3005c13388b91d69269639990ba8c63141c318491b8d0249d2488c30f120914560e281c124b2244448a85150a06144428584671235268e2e78e049343148c2da499f9afe36f4100807b195126760df81c31afd0d3639e834c932306fc0e08db4856b1f043df817d056a1c424c7c939027a235a3afc8610ebd25c626788b9064e07140e0874121f61fa43f0817d12e2213249dc2291275262e46b84a312b903c635d8735227603c483f49839316128c4c1498b91c612544724983893a269a4bfc6b70d721aec94949778fc23dc43f483270176067444782b702f925ce39a932d241e22b248dd3b1123525c633b928e92db43cc273496b833241fa4a8c1c503820b0a49ec8d3012e22d2490c5030a161612455c091115522e649081c10386488c45c4933838a07047c4492982464d2a3c3c73d0bc61e1c800486b849a06fc01181c3002a21aa46ac445118122e649088d5117224a41ea4931862e22b216ec5db1c090ace16e82b105663eb2494c1c103863d42492c0bd1eb9243e25190b2921b379475782031b4105360e281c30299238647089a711ca126c4cf48e1921a238c24988e0921b125c250899c91eb2674470890d12aa269404b93ae91b7067448748d581a617fc70848b9924244fc38b81c3038209d40c188b909ad22fe28a85030a22142c94548b9875614540df85030a22142c0e183a91c0a4aa494548ab8b5a4aa244cc49d18c9225604892a8887707140df82a482b3056421d488d8e763d72416c555042e3e52412c03f0a4e45823e7cbbf147a12745d94797846e3c92373cd9308123642321c52b0a3a365a31fcd3f083235022f4c6830ac1179e023807a8a27005c36686d126c1142624d84a509422f8a280c19b0332065c4f0443b838a070c36982f6880f06640cb88b687c7128c37343d3831a04ca1dac73f23050d360cf908e86971f9c1994017802e0d2c71a409b842e1612012c3c307a9007e0d684c12675005e00b92b9003e0f8c012401f826a01a4012834d278e25c445c819d003e25dc3a581ad2676026c3bf882b20ba131425684c112da) (q (ReplayFast.packedGroup 6 0x1f043ed84bb84da1c1c83d42df91720c9c0e281c103860b7c6df87db095f05f41568e08888f00a4006831706320f8c4758445088e26c2222d025010722e42f283c5135e020c80a43e3861a0c644b242ff9daa241215ac3171221053600684a302990ace35d800d07c605361e288c48283062c0c1816c8053003445c83c7078a00a446388c50bca05040d08aaf216616cc2518931116100a636b8029033e06740cb82ff056a1112014c8b901761b5c0df85030a22070c0a689ab0e660acc2ed891708f2239c187895f0052416223cc09721e90ace18b830d11ce243c4af414d8e6211e40a6884512ea421c27388b90bca1b5c18b830d11ae25cc041c083266105363f49023029a1fa481188b9017617943e0826f1f0e1f6c39884cf117202ec1938317061a0c0446b897f1272263c4a89127056624b223cc9070a06144436b85db0e6222e40df81c30b6600a48474477917222bc0ee88b2888f0f1c0064445833e13144ae43698d0a1aba184c5db10d50bfe0cf819711c90b766b48ee51ab1020e45c87e710de110c4c384a301050b6e0d19336856b0ad44d542c9833e037215bc73d0c15009e05d8fe4801b009c00684df23a1087e8868eff22f1083e1f3845a828322e445b8141115a421c421886f11463b6445840838b6216cc2f2819f01761cf426783270fd21f8442287851ee23d6c27380df01ba3e1c13786db005e082403f8547109a1a5c3ba4027841e009c45c821f0176003404185e5056e235c4759331228616b42d980912552233215bc317041e009c45c821f0176003430081bf0a0614440e185db117e381404891431299083e0138083001a083c15ac8b9135e239418982fd23362452107c027001a020c262830d0c0206fc28180230a22070c00a80b305ba2332013c083004e0c5446c402981223812013c21f0106236436b88b9017600342f28027003a06fc01181c3002a0c741079331228616b40488028843f020c45684c51189050645c831305fa46f44584083917200342f28083043e22ec46288b5056a22c416d88c90e62050409e88b9018613540e281c1080e22dc19c87e90fc246147b89145022a09bc33b82b7059222ca16dc31911610ad609e88b9201208a4464909d0f7a3dc43eb87e105ca409436088b7118612bc0d9421f801a020c10f8197117202ec15a80dd0efe3dc47c388b9127622fa15ac027003a008c00a80972641087e186894d001a22e405d85e5266222ac8a140838106087c1848986843f009c00e8023002a4c840068083043e22e405d809722860c1417c8964843f057445c81bf0046070c00a88c906120bfc05988b1116e237c82a408382b2003410f83010105087e45c800d0bca02ec86c8301117d020e39888b9118622c435c849d0b663e14451400da37e25ec041800d043e0ad416d830112890b6e16d8369061a0c0449c436991721d0485990fb20b21244251849709421fa4048881706d224fc4a489431282427c3a285d10d8e12cc1bb83b10862121a1b4c159061226a216dc8d31dba056417d88eb11ae260c85942b5843e0034041897b237e0b6c1b488d9033e22e415a8307012e42243c188430fce421c87d896512721b2494942b5892e0ad4859890486d322e405d8915128a23944ae809702b2065c89a9089134e1cb439a873b0f0204fc4d789ad0f221b240b385cf0922238433186fc85b7087c0068083237e22e416d8915128a239404b815905fe065c84489a7135e1e0409f898306171e449aa42db8046020c00a80b3043e00340df81c3033e0b6c46688d302b20bfc47188eb11be447216dc19f11720b6c183809721121e0c421908706160c444a4430b82b20bfc4d443079206056448942db856a0be448142b5833e22e404b8ff12111087e0068083237e22b446288b502b2230c24b82f9216622da006c083237e22e4193800d043e22b445d88c5033604f40a084d5018622dc7aa90fb21661fa424884a3092e128440b817d1192230c45e909f20c2111c36383772076230210fc00d061a087c006824d010625ec16d83070ba60ad2183c1b511ae22a4845896485b70c6400642b591721d0444a9058843f46fc4ba414d861a25720a0c3311db100360118083002a02cc4bd91bf1172087c0a68141001a245447282290fb23ed2006c8b9036a003411488cd114e422a006c8b91e96427400687c0843f020c8df88b9115a22ec46288b1033604f411492e5213a0ddc3e087bd108a205c8c287d720c241ec37f86b70d82139c27488c3092212842238487117a0f9c460414d810646fc45c814d132a24544728229032e025c84e90632111053645c80bb0046020c00a80b3237e053410f88dd12a6242c3a09134843f22e410f88cd120a1d047aa90fb2166416428a87e90fc2125c04a89010f0a205c7b882b5105d087e45c82291e1e427404b8f71203a235a0a6c8b90622050447591c11239050645c81c311ba0d244854083861e0532006c8b90bda1aec399819f099e02ec19388450f0a205c8f4888b20023e0484f9061005e014c0068141088a21dc3e1808282833c541b4854b22cd00361a18081117206d440287ff0efa0034405809d028245e43ec907a829b25ec8df88b9029a22ec46288b709aa17b43a08f5521f642cc3f487e10922205c84f906106ee087c464849f092a22f4461814f02b2122445a83e711aa) (ReplayFast.packedGroup 6 0xaa424141d78aaa16120ead1cf176d06d624a8a0c82fb00fc7c7416788823c520b2c59f0dee09742ed400ba6ca002c1f2416188ce2ec20acc2d11675053605e85e30b663ea209dc8430f060b22078c62910a1036600c807a817f1c8c38b85fb0bee026600e86ae810749340f3828f03aa075c0928f7f215900a62e085cb0a2d008e2e285d51fad007633486590a2d005629384230dbe1d8c1ac400d805222e40e08099001a0c341808082801b026401480bf037e008c0e081c3002a003400e80d905f20c3c46980b3127a03c42c5401d805207f400e81bf0382070c00a899e81b3003401488b9037e070406c824f1aee07744998e8481b3003404c8029037e008c0e081c3002a036418180b3197a03c666481ff1331036645c81c1010724e449988551255003604c80bf010600341d981c503862474481830706060be44668167120a4ebc24e813f0e6a25cc04a81650fd21f8c3ef887b206e3fbc44c8767082a3dec6fb4099838622e401480bf0132008c09d801502ba02cc1a4808305b20c7c0e080d903ba47bc6e482cf123103660e188b9017e0264011813b002a057405983491301026609d8029117206fc0e081c3013203641148dbd1afe07fc6fc40d9856a233204cc029017e04ec0a688b901760674078809101b21e0c3c287e70612384404c414d917206fc0e1806902b20774100814c82b306fc0e0820b1aed03c609d8029117207040e180f11b7a08a442a898081e304ec01488b9037e070c0ee80f1029b35fc114898081e300a445c81dd017e067409d808303fe0ccc3f087d505b20cc418f88b9037e070c4998981126e08a446f910501e224d424892c0827700a418683170276235c45c81c112662154468413b817e0c3418b8167117202ec006813d02760f8c0a6809120920f144c5414d82764aa42d6830d07c625fc05f800d0ba6257c7f483c512b904ee01481fd0a06142c09d92a906c2264209dc0bf0106003409d8445078e26c209dc091117202fc05d8c66817f020c46480bf1db20c0418b873512e622d445687e90fc606643ca887b056616b49548091029a403a05fc0bf0106232445c81bf0046070c00a88b1045222d40ac830305f2230c45680b3116e1ae424e88df12d502fe01481fd0382070c09d40838632020c01488b90382070c182831b119a234c1148dbd03ba24cc4684083805206fc01181c1002a057418c8311060a02cc2038083027a263c45a8903127a02fc2c58cc90f0607fc1a54083805207f445c81c103860c641828083116222d4114813b9b7a24cc23b40838dae0c64188830501061e14011815d002a02cc01488b9037e07040e180bb017e0d2409d817d02c235da0bec3190dae02643f08f71117202ec0e0817d04d2223c11585e52062245c2e78dd882fb22e40b0c1dd130104ee65e904b199102fe45c80bb0046057400a80b3005206fc0e08903127a162c44e82011991020e011815d002a02cc01488b9037e07043f48083017602642c580970a2a332449c81ff0665026617f833305963ad2041c7e90fb622e445888b7017e22d2014c8b90052020c4648311060a0c6c18c88b7116a22b44588199027a02643ed87e9017f403483d4099810600a44648305116a1e5405f8099050224cc45940bf810600a44648319116222e418288b5045207140e18df6813306d4041802911920c64458831b115a070c0df81c5114a008c00a80b3062222dc0cc88b9060a22d4114813d0276030405f816101321d943e487af0eae1e7c0e0817d0562461c0e784f1050e0b7c70782a91b890b7e041802911920c6445888b9060a22d411481c30dee381a158c0830052232418c88b111720c1445a8229133905f60df81c1038616b412a8d75167a0aa462c81e482c332ec66e8161007a03cc97a875719ca1e7c974413b810600a4464831b115a0c1445a813d06220c644588515117208a445b8199064e07140e081c3027622cc0be8dbf18a612ba0bec8b9064e07040e182b10a9605f2158c1c10386311c1548c548277020c01488c9063622b418288b5027a0c4418c88b10a2a22dc0cc88b9064e07140e092590582230408a84d302f9020e2238029117202ec0068023002a020c1888305063602cc15882df119a234c1148347265a1f847b887d504da441438388e320f604ec81a434786361cfc3a088e707962392184c22901761f043f485d085bf111c45f88f30052111c0418311060a0c6c011801501660ac40b3800d05be0d1c18487e8868f43ec81189450796251a184c8b901761e1444e806924f10b7e04b844701060c6c0118015016622e40e183468563059c45c80bb064e07140e081c305fe263c46b8939012e08a428a8c0319ba331c0be82b1022a0b044964167833a065c46b40838052020c0ce819712ca0c3c4754083888e00a448e88f3001a140c28880831292056418182f9061226a4475813f123a025c4b288b901760b7c44e80690cc61fa43ca816723ce126c4d788f50e9e4172331c1bf03824cb439d884f13650b7e4d488eb123a025c3c0879123ce0f2c4d74083888e00a448e800d05be04f4475830f078e020a2e8c26d0e024cb2041c965001a26c4041902285bf22e411480bb0a2a0b7c2678709135e433c1e589b085bf22e419381c5038205f408a82df058224da16fc1c103860b7c2a5c2ab0562370228ac8b90452))) (q (q (ReplayFast.packedGroup 6 0x1004298866b053e160c28291a100fa031c67a8cf1199233b465e8ce719de01540de40c788ea39cc6ca80c71cc111d6225815f1cb6394c23a8d8e8ee733cc734844b1ca9165e0bd82c70aa2160a04ec09d03fa013a04ec39709f20e8c04e83091b1238c41d2803d1c6e38ec36f83a7221245ca2acc5292429027604e84f98432013a04ec345072e027223ac0f51e3d0d1602d8555042e1f0204ec309229a10047d583a31c7a10c41d383a51c623624674809d0457442471d409d810200f404e8ea31d5603d40af822b0ee50276040803d036e14942c88bf90f3e1e9c3fd877b26ca02740af8e971bc63a8402a854d068906e64308eee801706e42a6800a8613013c03c830888e71c9438d86ae861311cc1e6830888e7013c0fe8219072e0e941d383d50c0234746588d451a7609542c88d6a870338bc6e48e3b0372153471e884b1c6d0c26027914d097a003410c8fab0a6244cc82e81ad27e60e9c1d283970e263d142c1807d0042436c28383ff1a3a35046588d451a7634f4797847505db164479442df8a0e00343ed421f8ab20c7a109c4dd1b0609ea0ddc2a50ba20ba414d41a5a762161c2a88f2480b3084c19b404f872e0e941d183a7034a016c02c8057003600647d5914d0a62207442883d50c32137430982df061221ac2c385fb113206941d2881d074621441ea86190c260b7c300805b00ae13741848531229a3eac00d8059072e21ac2c385510bf61df410f82ed0686006402784f901020c0418c93d707023e2c70a8e891ade11cc0dd859701e600dc85f43818b220204126830106323e2c23983810ff6217c2db85211ce91df602d801b1e4a0c0417544f9843e0e8c1d38cf4843f087c176914d05be09341d283a7080233e42258d44843f0bb40d2881d074621441ea86010c32016c02b84dd05be0c248a6824d1f6e184c1cb83a5074e016400d80191f561004298877d09f2161c2a885fb1116112c44c935907de016c02c801b003210dc1ff8473204e092c1638a771a12337c29086df043d222e1d38cb107de09341d283a3074e006c00c914d111622669eb93d4911702042c8843707fe11cc1c087fb10be3bbc6a3444b8102057c01b844a85db222c0d2881d074621441ea861900b6015c26e82df061245343098397074a0e9c02c801b00323eac20085310efa13e418085870aa2150c9ac824b058e4f541758e5515260bb46f48ccf1bd637746f08d2d006e14848b042ed83720bb46778e5d1c3e34ec44ac03711230aa477642ed9d3a3a6c74a8e0d1cfa0d04176488b87460e5c72b4879a0fa1232184c059030b061409942ed8c460c2216fc81d074621441ea8601072e0e941d3920505da30e46028c7118c23cbc29282de85db20748a683a310a20f543098619072e069402c801b1f560bb4435c92909f304cc335817f086e2ca4246863307fd0bb690283a7074a069402d8057103a0e8c42883d509ba00649ac82471c0a186429885870bf615441f78fb7229a0e5c02c801b009e3eac43582ed054a10c43be87d91cda393c6798e551b26388c72f8525068213e2435c2c705360a9416d8c4e90a30f349f985888a270cac28983e2909738c40058e32903b01c40d2464981ea057c01b822b0f12044227cc0f91fe50c2629086df10961e7443088790b6a0c24324400b8a4216441a184750c42212c27c880b103a002a063c0f51e010286063802b07fe0284427cfed071a023a3edc437026603f41ff81891dea0e3424645e7871a12220d2c5e7034a453433587da900b02843fecef502651f6e1e885888f933a040798d52834b179c8a680470f82142c0d285510aaa141c0d487c90b124ec4099912d0d5e3bd43a680a10ffa4814152831f05d21f6a3fecef501420474180829b054a095c3edc3971f9d1f665718adb08ce2b7a3ebc4a3092a28ea3e4c3d10bcd1f062f3853107a216121f8c3f1086d034629887c1008e0e5c1e483c301a201ea3e0c5f325111df69ad934b0ef9115e22b90b881c7068c0a4819301c605b23dec32d0242064a062c0cd018a0f523d7c32f0246068c783812f00ee3f6a3cac1a90192064a3c0d06702551df629885868eeb14b496e4361894a0d823b8c9e104f915ce28d85728ed710a483742c5808a4ed215ec2bd058a359c2118d54858b102c2068d5e857b358c6b8415b81d603940908d570326136416282bd0292022c0ad47678116064a3b2c6bb21c518b613992ac8c5719d43b2862b0c5a184c30c83e28ecb338433a41cb8a4a072a0c3c18722c90bce0c382f28ec7061c9e94761830e4f7a395c18722150af60c382bc8d83061c94e42eb830e0baa35ac18727550b160c382c48d2f061c96b4461830e1182337c187268918ce0c386328cc7061c9ab4635830e401a2e6c1870b9918a60c38ee68bf7061c90345f7830e1ad22e8c1870c69172e0c3866e8a97061c88c4515830e3ee2257c187112111de0c38fb2888f061c7824445830e36b2203c1871e310f960c38f5287c7061c3954193830e064a1b0c72f24cd0d2e09e86bb209d0d267eb86ae868f0ba414591da86670c1433a43098c0248ea183c05b042e410217fc1dd25c50b7e12a8f411e710ad628384ff0b090ace233929f03ba2cba158c62305521d843fe8bfc851f149c7e94287886645420b2c53502c909a60b393731f3d08ae3fd881917e9082e128910c8403) (ReplayFast.packedGroup 6 0x77459a454b9d861e547e382bc886b10d42a593168c6f18dc21e46e18e661b84273494195c62b2c1668ac089b717243a28f3f1e42136a075c0eb01ca064a3c5c78b07c524fe3a490ba927b0a94182829a90ab2b0c5678855157124ee0d48132927339148538d92926f2b6456f846915c524d66528af6914f1c7445349318a960ff2497cabf15ae0b2c563492d95963d5456f45ef95962b7c56d855715b1084e2f785f1042524ae336892a88ef2fbc23b492ba50a3cca3ebcacb194a2b7a3e7c7cf0fae290c24b8bb8923b2a7454b84a3140d24667f684888c93103c324491796b2282248ac3fb1ccd244e29a86748187030c8b34911894628da485c7331fd5211e84b8846920f0c7c482c28b20b5240e250849f14251186230935b0a2d0fae09383ea9203284450182cd140923f62498a5491eb335c6be48f18a9610e2475c25104aa338a473c4fb0a0e19d2472ca8f05a22e6a471c5a7048923865438f55152d1ab63a490bb225e186c35688dd8bde007246cccc304a6361246bc32b05d2101c15246d3853a1b4a46ac245048613f400881d891a729f454682cd1565234670788d104a63602468ccbf04a2337a466d2df1c9518de31b84389193374c73782b11c45231e9ad81fa918b150c2a3854506e63732461cdf91c76094c67448c1807e347245fc525260122f61d493f2917746041e148b78d16416a45ad297063d022e045922c9167481409a4347854a0d1c18f48b18042090a457c5ab0a2d0fae1f5845a8da314cc7ba46a78e6e1a9a295c5270a56490c6dd46cd85ee1b3436848ad859a2bea337c52d26a24bfc37a86ef0cdd22ae145831e91531c8c38b86ae914f16ac83348a5894628b244ec6f70a6a22663b185da90bf169c42f46d38da648ca445c7450c35221634181fa8a23144428185da90d73cb4863485f85e20912425c74921c1061e0c38374903b060c78142ef80be07e2076ca87194a2a5a053c1a901920cbc177823b0326029c03a80ec9033099c45c832f07c609ec345855d03f106ce1d481b28fb711dc0fc42978a560a5a3e0c42505791e5615e84291d851e2e26d868d0a2d1e2632a924e8da31b4428b477d8a963ec23b9c4c707611a2e347868b0a2d08ee13388b9065e08ec1778ef503251cae83e87059fda1232380c50d053516962d283e28dbb099c45c82e9047a007415245a98b523e9c00e9234868b099c45c827104760d1236dd3cd04ed194637786f507c5115e1978ef50f290196032845682231944088467797462e8451b45b79fae1ab22b9c097145102ce34d8572810b021405944f98a724732227c1db17de174415f87630a2d113638e87130d59112e0d18f06888b3f5c22243459dea1caa1a1c6f10cc50c262a282df8a3a487214bc42520d9084e00e924e83c746b435885351fad07267ed819282e7210441e882110561134227870502e611f20ddc13f0d72413a027c04f198a1464661404f8a3e149468c400b809e01e4027800b0b020e8c9f983d480170e9c005411396c62cc41668bbc81e33bd479a409d93ae27bc16689dc801703c489e8345009e03c403c800d00163d4426e818301123d12005c0f10c260f3430c839707460d14005804f074a01e40068577229a14c42b1804700e606ec1968f0d1f12048479285d10cee1c7428b85ab03c6090c360802121b606541ff84370ce2027431e87d915c648c43518885108a13a456f409d86120d1404e800b009e0e940788079001a06ec7c485310aee184c30c832d0ba2145c1cb8f250e3a16ac1d1914d044e0f340fe920500d2072408941e3852e090401541bb81e2184c1e68619072e0e8c184800b009e0e9403c8577240a3eac03481bb1c0a089c0f181138226278c5c58b0716e2067c62d8ef28227044c0ce8b1b01be1dfc3c18f710fce4cb487d870104da2c82089c9d513ea044c4ff41e3874a013c0fe800b240a027418481e32299072620081c9224646bc34e8ee883c71004891869d1dd210c40e4c2130392078a0ddc00d03750abe8f09136837748148a684010a621dcc3ec8ed707d243948d783eb0a2e1c7439281bb0b5506464e589c9059a2742078c3a70a62160c1d2804f03fa002c902809d068a0c248a684011f56011c03c83a3072e0f54899905d035a1c4c16f863d0862078c10981c9032203c2109cd8f1b2a36443248cbc83c739cc72d8cf90c9239920e4c52504aa454c07a8cf0837b3fb424541b7a1ca1f620d7c1af22221622005c4f9074e002a0c8c03d03921e9c3c680f5032103c601e81c90f4621843cf87ab036e06f46778d171a2a34446688c13182e0d0c8b985250b2215340f188ed0dba1b6c2db879d0bca0aa415780f0837b00f40e487a70ef61e3490c815f1cc1002e1d18397037a0e941a283091f56013c30c86130aee01cc0fe830125520994126914d080214c43c480210472145c32f906903761df4005821301ea32242258c928f13011c0158ef5024a1df43c4817f1e891e268a68105053e10da109c037021e1e243c587fb10321e940e48c3f18822fd462141bd837a01e4027400b981e2fbc6118c1f182a30640058c0c837b0c041a2853108ea1df41cb8309068a0e94006914d04263eac3e0843303791f061d18436842714c4023826504663bd4099817f0306084c89c8f828efb46bc2cbd169054911d60908596837b453421b824d229a)) (q (ReplayFast.packedGroup 6 0x25ce2e4897292f700341e8897a8b53070c2d443df8b920f7a0adc15b2761229e0cb904882df13440b7479b86821e6a227c723114d06ee24e81ba838b0714227462b8a5e18aa4afc95f1e1923f65458a7a8933292447e849894b32be4578849d1431294e81386c721b6474a270c4e114b2297424a8a52845b01fc8ae8f9d0459005e97f898f002d1dc60f3877089c31384251849717c92cc67528e92964f3dfc78847258e2a1c92580c0051fa21932345c1210c7f1a2c7e04419883218fc73784271cd107d6778899b03e92a8e13881f283d307a47ca4a9f932223ca541cd952282391a52dce491a8639e41478e2694132e942b68ba6911b02ec446437186e246024b4cd1d214e34e21b8cff91411033e99e80cf01a60dc214cc969053209d2504ca0926ba13ec91b4a51a0ce4392481c903122d09d64f0827489c32cc45f5413b82761382526cba7152215b45d24035806a00fc64f49b796d22d8c4db8a2894133fe49ae8969263e09d2401c7cf1b2a200c72341f5975e07cc0fa805f0785033606690fe85ff2c0459382ff16d526de4d28b3e84f3293451589b711b629120fbc27903ed245e48b8a9e92a3048c22e871512a127060a784888933296c24c8a50804b0e6c01249518e3a1c8c3c54949833e420a392c71d0e461c943c548fb950a3bc44cd48f787a2180450488fb138223dc54f8aa321162a0a480c949120105660ac895091f3186c47c8f4297eb44bc7924bf1894a283a4a4c94905a20b2c5124bef94460b345204479833e11e2540c57321662a0255fcabf14c52b165698af7059a2b125f3c1ad1e052f8642f8e0497b31a2c79245b9a12a16e25d0cef51b611d9e0448766971716e47a081ca96e3004c91540ad815a028c77a4b598d0a1aca5aac4230dbe268259ec0bb22692a263418a888ae715cc4ee4a8d8d062a3259dd10f076126864d08358967341ac65e45bf8b2630021a1c3430dd20bcc2df49a19e56268259ad229063d2cc624e8be0836b128c0da4b2f8df640ca590c52517e2074258dc63307ed2c1e1e382c6958f2d8c1688bbc94c324bc530432385ae0c8c0e74ac38aea23744544ac1937e2a1c54788db15312afe4df8097140d235617c88d49573169c36a4ab3953216cc54e42c7a6ba0b1a230c1230f161184391939b1fa9019603283c2955f048c873935b03f12a862a983c29477070c51d4a8d8e3a1a043ca49c59526448c53149bb937627121cfc39f1d4d0dbe2ff899b01a64cca163cf0d06de48042ad82c6950b17fc5424a898d0a0dd2542c0d304f92a064f58097147929fe264843c94fb10e421e84b11e8d29e617c871922b529d621f870f8e1e11ba52ace4d1a723dec70d4a3b8ca60072094c1291e1528c628e85231d5d28b669b8e2d144338f41478e188ca7168c2d3840681f703ec14d464d8ca613c4326455da18e11667918ef108b2116c2ae8062942317948054337a5a60cdc83b8be691fb142424f88fc924f2df42518a2a85bb3b9416e84038836100a16ecee5124e0b724c7c50d131d28365b3856d16c9152e2a58374940b2da45b1849516c1267654f8b39163a0bfc5e345f1871a10d22b0c99d03a1152e7c582f282d719ac21e416982d605a40c940ff807e3f7207dc0fb01fd103e2f88560857b152c15e8427081d280e3a593a493ff298c571856d15c127d629a87630dd2176a064c0c92445278e80c8e7093af0ba4702485d8a3a3e9401d885c93ab38d471685a5883e34da2d0c5a10b49262e4c5803f007632c247fc05b25661f6e2e687da8c1b1a6447f44618c1a11824cec041133916de3a185b693a3060c1e149ad9f62399a412c9ad1c9239e46a188251c4d07c611a81f093933fe47d3899a93671a1c4b049b1930e33ac01c8d8a930f01044c349af8d1e411a4d6c2071357371c6e58d2b104a376a4d4ca9d15022a5c3b28a06934f141427e85849347007445448ab91560a924cfc4a1093e290a4cec039007a32d24cbc4bd0879265671e8d37085238b2209cd2b1b96104c6e846e78dce347220cc4190c7e108473a4993807232c24c7c4ff0bb5080e1018e488d334c649658e390d3238f24c6cf7f04f5262e67580371a71261e01d8cbc84f33e2c23b42039b96080c6c540c9a296016c8a480c904f107c60f88516930738cc6748e311c6e192469b4981a156362248ac4011229144e3a4851292ff060c1e941b1833206c200bc5c9002d082e292820a904b10a44124977a27e42b24b9c4fd213525c63488fba8c631434318496b8b923e0a4b4c5c91e2d179e0cd8f5e81a3034400544f984b213e20abc1570bcd00a64b48028824f049c6d5496987a200322e4d269001916fe2e485bf07a2003428b447783b611da0d8c4d1036105c620a81708d6b0cbc35a49658e6e2d521fcc04527b9040608083f892c34a045ec495f9e5a07c4937495d9b16392c12a8cea92b734746a28255196125664ac8d4d08123a323cac3d1001a1e52167cdcb03fe362a0acc159164e0b3c5bd4959880a107c6a747c1994624e2070c0e10549036600880d8881f103c3e08eba92ab0ba4132495383e213724a8caa114f22a224a6c23904c903fe07f8192813315d43a490a50131252651882cf1441251e09190e50e4a11824a2ca7f14ea0b345424943977e28f45b193e3147a42045a548af96ce11a45ae47959e6622ba159c2b3162e) (ReplayFast.packedGroup 6 0x13ec0fc8db525da448c71a832b06222982031c1a9216a04d407480e501f2018c03c809f035204cc08e81d9233203247cd8f630cca06a4099818900f201d41e8829f063e029c17b914902ca36d4086c1f70219032604f813500f203a407c80e500c606a4099811d03b203241e8833b06221c6463791491b6a4bb489189ff0a562992064c09f026a01e407480f901ca018c0d48133023a07640c48075051a0f4411c80c9014e172422b8daf02ca0c7c10f92e10de61bb440c423987a20f3c15941d987a21ac4152891509d60cec38c8ad9173e10cc3f9406380f201d404f81a9037e0b1477581d90ffa13ec27f80210efa04cc85a80630d6206a40998e670312027c1e88239014e25dc38c821e8473293428588d51c062b6207cc1a926921a5c09a8075013e06a409990b5023a03e477e84ff0a76494a07cc1a90266047485a8697026a03a403c8075051a1dcc4028da91f2a45246da85e911e619643fe801d047203e41324805826a1a5c3b981a9216a04cc03c809f06020c6447380631b6a0f3c09a8079013e18f497689a88ee706a485a830d00f2027c1e886b10ee60a9234bc13501ca06fc34b812321ca3b5c34484728d2f04d407480e5013e012c34b4773922a142a34bc30d03520a3403a81bf0ffa01e404f83d10546095c85a86b10a16399c42786968e37282c5398bfd154d1ad652d8ca31499040689981011dad1a9e5bf86a68be32d8c2f88b5a8d272cb41658b5c8c93281c520856d147d17c651491b916c916761fd82a48a231444702452b871a29b45008a6b14be29bc0cd867b1691142e2c484eb82b22a445048e3889b323441d08207041a3ada239c09f03521364498408b874a3bf470284fd01150e361c684a1093e286a1efcb5d165a0b345d343d3978a2da41668b36827314ac09c438d95f2129450c435b96ee2f1c5eb8a4b163a3dcc812432d96ca3d545dd432b94de29945358a0114ce233c5344329853e1b32050c0a1147905564a087d681433d54514409f81420ca403c807507a20cac04f815501e10cae1ad80a086534bac05480a084773b7c11d8ec70a423b1211dc5190a363b220fbcab314c502866f780a0821b39946cc8e4b021a35120aac50b0a06161454f40f98b3a3f3a076c4b1071a0ec2050c3cf0141029e0d487bd04761ad2050d2eb01ca028405392eb00ea192407c81a904c2097412680ed03263c1c20083a907363f3c0b5896f1271029e32481a902aa1ef40508155061a029a0aac1a907a5029e0d480a701db063c09940a78352028495492eb00f201d4038864901f203ac78387fd014e0ca40aa83b11f9e12c41138257046620141e885890eaa07dc6da8a9301d90ca61cc85f0814f131c2f8877281434bac03a864901f20f4405380a11276063408e8123165e4bfc4c78511256a3bd40b28be4814f06a485a40a1814e1c6432480a706524bac075807500f247bc0d480e51e0e047403880f903e606bc0508db51389028615188d5014210e2053d2eb0c92029c196812101d5029e07c80a7075205ac1e880a707524bac03c807500e2192407c839b1276063c08e8123262e10f459782b3204e13ac1ef8692814f4bac03c864901f206a41e880e5014e19ac358847311e20ad478392b4814f4bac072807900ea01c432480f903520f4419580eb1e0e0acc2e486b51dea029c046843b8ee60c7a159c58903e629dc71a8e391b922a4c1598bf086571c6c195843a900b19ac3e4ca7d05491c066008bba814306fc0ec84ff01411b6636c8a968c93062449d460da18e09f45429294873f1c7438989f486b7132416d40f98c9201d403c835b01f214fc05581d881f303e41e8864900f20e7c1ad80750352201435881c11b6a183221dc72116690d6e324835b00f210ec03a81d9037e06a41cb813304ae3f3a076c0ed128a234c4808f4b11f910ee324807501f20e8c1cb893b024210dc21d82a51f9e0ba48b44649874e4baa219c2e90e02497a1d7c99111dd0e8670b88d911d6385a1cfc53114b103e621980f901520b6a07cc66b07a214ec09a807914b20f3c0d481330242048c0c48075051a10cc2188401073e0a7c33882a3061a1c640f98649181e0e8407c8d79074a0e5c891848917d50e8618683af074229e46da848912122faa349c89d25fe1a4a324cc05181a35ec6db81ff1be50e7e33583d10a7604d403c8a59079e06a4099812100ea10cc2188401053e19c415187c9181e0e7c07c88fd1202128c89088d2873f06241d084890f9d03e66818d9d1d3e39fc6a880f90c923c041cf8e98981f048c4b787cf02ae3bd23e4c1a90266048409a8079051a37941d28a770f9130165498c048f93367c3e48eab1aa63c046824c0d9b3e3a047548d532636455a52cd2dd01a1285e50b8a58980b35a47688db31db603d48ac4c01947a2c4c5b18bfd8bca40425f8ca930db34be45dd46038c061b62555c49d09462aaa5f5ca6914d6125453748a5914a49c25f2c59d011d190e3218d8b0a3e392259ccb3919d52f367228b6ba0de364a177ce4720de365213bcffb05de09da5acc4cf09a613545e64aa38962436a45bc8b717b1240e4818bf115612a2e082817f026510162028d22916f071445b414d8e62053253dc7252449235612b88d494f3096c53c498d8b922632041c5c901052976051910680bf017c5514a498e962d6249fc50b127d))))) (q (q (q (ReplayFast.packedGroup 6 0xbc446b416f8e6605ba25ac4b714a50d0e3a2834287db452c47f41f1838607c20a9c3ed029e12d44bd9079070a1c7c39089c102a61b0c1e181a312f641d42e580a323f51b0e0c1907501991afe36392b68bd71d2c3598a0311090ebe2519087075e3d2c41f85ad044e1e449fe82648bcf17ac2f346b586022cfa2f5c5eb167d18e631c858104251a5e1818b3e8cb70c94397867b0e2118a697983d1001a1d1437e865b1a1d116e22e845b0ab60dca310d3e123da3bf21c6ca15071a2bb42518aea8c1b068c89845f18be21ce439d8b628be32ef43a08b668bd310044d642ed9f3636a42d54157854a48d48b4409b81022fe4176859104aa055c24e809a8b93011c03d4247a342091a2d3c399133516661e3800a8a87014c3ad91548a73087423b92ba8a6f1ae424a890a838b3cb40e28f0c882349f45508582881b4604463440b88162cc4756440b88163a842088e9088173a942068e8c8807102c2018e448817102c20b8e5e8a571d24357424ba322092a141c6bf0506431228cc5170a2307b45ec450b800a3f448a74503826a086435844ff89fe109420f8e6889ff34fc20b8d4085bf0b7c69244f980c600347b244eb93ee42cc4ef44db80c6135e00680ac8967020443244859c0a032206ac0d5026d03ee0fc850701f50ff603183fd07ee05247b644738c42477222bcf9b1b521f6a226c9ef13d2119c4f5432b8072083419584f72061110e03192f68883085c21bc05b1075102602d807a81a343cc0684405808648bc06c80e70c690ebe35d9042872b18344cd432f8dfa0cbc36286c321210e4e1e2839486b720d41ab432f889a1bf20abc03922da055a195c52922d6073a0c6c7511fb101960c6806485ff0ea429a852d0d6214dc17f9309087a2e9a17fc5350a5a1a6211bc723046e0f0a16fc2df083e101216fcda308123482162c063008a086497b42999286227c9f24279827e400a0a8ce371a6e33a47168e19111238f2071c5390b92038c36d8f7f058a197418d83110bea17f42cc85dd21da04d49028789074a1bec98485ad165e1a6413c8b7b20a22f6a071c0e3020b011409a40e38a72038c18282c481c714e414c832f12ee09ec0a880e3031a0c1427c810505be00a430b863285bf25dc29c829901c6054413d818d261a041418284f90b3e0bc415181fd0a8615dc29c860105b20eb42e4832f07520e941cd8617204e1e2c58d84011316295416f8a5a858b17d494142b383b643b214dc1e71b4a049440e829180ee2782088c62301e60442146c5ad11b508be2c9822e84bb35249074239a4da110a10fc25d2399076633884b2839b240c48b41b5836a283c5588aa507ce2aaa0dac1b50946125c55483e7155906d65058a1307ce06d20dfcef901b506be00c801100f7018c03d41a989560f9c86f84d70e3a494207ecfb101fa04ca0adc2190269055e01c81cc829727bc04b8a408293004c00d807a821b184426d40d580ae035207cc32506422c92075c36d14f503962d3824681c7008414891d2815324d456b409f886e0e8c21c408b9ada4bfc43c40798a42146473c40758a8e0792038c5931bf9018e045806301524ae4038806303520f4449082b5134e1624975807501ca0524075902d0f7a20b40a580f906060c6c297801d0d521aac944898d07c609147c584851f9d01c603180a902ae039403c807500e2018c04f81a907a2038c18b830f0636056c0a491310f7a3c1c1d481af0202466416281bf1f3604346da86290e9617bc4ad91230456257420f8692837f04048cc8a7701d213aa0d7c1a90202039403183d100f20c5c18d815b02921ef404f86b1035e07620decef123f106be03c809f07a20a7435a415b838606fc28883ae81c7018c04f835d0746140c8ff80e282af37bc975414b862e018a080c11d026503a64ac8e8e814f0b044d7905a813714948178bf880c7018c045c18f1275018e04f81a907a204d403a807901d203940318563229a162415a89a7124206bc34a80a7271e1df40458f77020214bc35486ab01364a245ec898d07c627d40a58be10191052e4c586e713aa104c6b281ff25d21e943e882d722fe0a7c38d8e211c3a11047114101826a01e403180e507a2162415a8921014e4e3c04580e9115203e4183882d02b63c4207cc8a900f206bc0d4807507a224843fe8f77013e0ad4053877d0042269c8a693b127920a9449e8e670536460c4eb80c990aa2992053c12308e64f12045c13501ca06a403a83d100f2018c49087fd134e0ad42c48929011614bc35486ab01364a244c683e30cca0c0436a8393079e027c0d4813500f20f4403182b501ca1df4146807512421ff40d7856301d2213c0ab82270922029c1ad90b314562da47a58b40811704d403c83d100c6162404581a9051a01d449087fd00420ad44548f95060e4ec4929408b8546022a053c5f121661c02045c3d1026a018c299809b00f224844d38bd901ca06a41468075056a16245948fd70296027c96e89290efa4e244c681af229a03a40998e6704ae3f3c1bb8399037a2a441e4899d05fe1f3c859406383524d2409a93db026a039403c809f0352018c091934b1e0e04048728ed70e2a1a2488a84731322232a031c0f9026a0394074807900ea0a3404f81a907a2018c02583a51dfa0f3c1d1839709fe140c29d877d0d62246405387bd011627fc9398e6a814f) (q (ReplayFast.packedGroup 6 0x96463a835b1816321c641890310660e7463e435b87c231d49ba85cb07c20d6c619825907c2326c01f84490dcd0d6e12c8c75184e00fc1ad846b1931172e63a83e10512306c21185cb007e2ffa373c39d19190d6e293835a8b9731d4293828904b2308460d835b86b647ca253c4d509a6133c2368823104e1d643fa84a68893471c9b843e185120eac603439389aa133c5d183c517210a2663a88ef11d60a2401d852106ae1fd441b91f3104e0e4c63a88ef11d60a2429088570732318a1c9c4d3099e11b464a428991d623bc63a890505120e5c1d18c8d23e620e43c786e7120a0a241cb8c2c8513241463a88ef18fa0a244828c7d11d623bc12c8c7509aa134c1f08c830dbe47cc41b88630892315c48583930b960e145e783e71795242e9c1838509aa133c5ac83e7178d0f86482890a851331fc1f08288920b23ac63a88ef18ba0e8c26a919f101a20dc8f988670a4232544828c45053a31dc63c869d229d241626a890492170e6463e4905a33e469c40848eb91d6240e62e8c750852309a1b5c4d509a60daa195c69b065523fe26884cf26ce23f61c28bb291e316cc04b89fc91d723c420088ef00960e8c26a8c451e5e1e7c3fd919f11d523c62008c750846109c4778c750dbe148462e8397009613546128c2d0f5b09543d648ef84b231ca235c25918ea107426984cf24121fd4413846b0d3a31ea475c39719190a261cc8c8284b30e94144825918550a261448c750a4e4de41d68c06894f478c1b2428984b20e6c6164259874a0e6c12c83ad18ea13442678289094e31f421488ee894f31d41d6825907360e9414484a70a3623ac47f84a70a360a2447588f0870713442679368851313542688c0b18223c9c3f787c50ff60e0c1be837b180601f42c6824905b20ba41448c08894f240c47e8c0b18223074296861507523c9c60d87ef0fea1fec41b8383094e300c36b91cc91fb240c26884cf11fa31f4477c3a91e4e323447787f4920710a447fc4270752320a47ec8f10a4e215a478c4d1099e0ea49b5937d190523be0af937a91d710a442bd36b100e48423f8c52724123e8c3f884f510ad09661d68c7511d609646038c51074a31744778423075231b2477c52711de23c2479cf3d22f923c61cd8c6291df4dfc90848eb98ea093461d83a9074a31b49828c5c894f134426784a68c4f1354269862691c71a6c84b91ca91b30674994474f8e9e186a0e4c063001a01dc03981c891af018c00683c100ba07220ddc19703751a0615a86810a552356021813491a742447cd478982463cd2222c789088923462d98ffe919f154c0db48cb8a4a4652463c4c10e8f1d1c7fb40cb83d6032a44eca150332065c4e548999a8e1a6c6a14889911207fc1068df4830b06140ff820d19a922266dc82071af906166618207197101960c2806481f7061407d4767830a1d9a22bc18508ad10160c28404821b06140864885830a25421a1c1850685152e0c2854a88c306142304879830a28ea329c1850ca521960c28898873f06141cf4169830a05a22d0c1850b4110d60c284348ca306143284187830a061a337c1850cdd112e0c2844a888b0614222462b830a18aa179c18505e51d8e0c287628ec306143b042eb830a0baa319c1850c65198e0c286628c6b061431a45fb830a17ea2e8c1850ba114560c28514895f06142574407830a101a1f1c18507c5064e0c2819290ab43bc1f39310909f017441d482587de4e32284c2cd1445070e12d81c2893312645a3850917aa128c5e941c3838620940d18835815a04ca412c063010e43c409a481d8946066c8438f6f201d20168ad8b3a8ffb2b8404b8a3e8197032c4c647f3826a355c14f93b10fe60c1c35847f39aae0a7c35887f30d0e489c482912900c6269c06c82491ff21d6a3f9c6871aae0a7c29547db870a266a2fcc5f913451ef65068a868f17004401081e8839306140d181c88efb06b47a241e983d225da148d22703ce1c8c474827b024a0a423a8c4a3113d1c4634290ee8a7f011c2214205840a36d2270cef50ea508163be820503fa1d4429f82a30d623e3418c831704ae097c1fc80450886018c00683970b920e8c7e780570d32018c099817f035a1d6c1e1871f091a1384388477d840a07f43a882a30d623e3418c831704ae097c3be804500c600349798397079a0e8c7e781330d3205fc24684e11ce238dc1038dd48efb0e943a8c2a3053a1d423b9c38507851d6e03183d48ea32094516472192fe1372102c721261608441028dd68e43329c6568207261519560c2852d0d561aa42bc87630caa2262194c329063d1c6e286809907dd1c668ea879e825f01cc09746c780c6279a0a5c9ff0c92025c55f86c702951c464f78bbd202a2d9a380c5250a3e39da239c7a510ce11ca37ec0930ead1b9e0af8004831f002c1cb83c2830b063c0c246db80e601dc015410b81e6042a094c55502510a663e7829882771cf409d450b82be142a2b8c51d0ae11b1e2b689ec8d8344ac2d987311f09019688786c111c64a3403283e284df179413746c592fe09ea361c50720d207e2204c04708111afe10c80d08d17018c8d440138036004c03d41e38c2a078a04dc5250135126e499868a84f3126c13c439581a60e5225ac5d90969172e3a386be80cb1c8c03240d180c603420f9c1f90a0e070427d8b2703e50cde770833685e3) (ReplayFast.packedGroup 6 0x16045cf87c903fa0f4400686150aee15f40ad8581173e45ec10b80550802073c0b3906f1c95073e32f8b9e82cf14941e8800d0c02145c2c68bf3049a073a02ac365080236646c58d8d1a3a35dc1ac854d00aa1fbc88f87590f56361c0b381e50c6229f46c882a70a2e10bc7a391690716409a2e5ce7b04a2381a019c0331941158624a8bb689df0a9418182ea839f0d940e78f1d20de34e44ae88cd000a057425444ed9c5a362471e876b1a6d13564aa82ea89a741ac71f44d195ca1d9456444cf9b3e429c74842019376277416582d113b1072e6938ec103962fcc3cf85930f8a382c6e182011c2512ce2c0862a8953021c87844a7905e121e810902288db14bc2fd858488d72e7c96841c9839236c2224cef91eb5109605d88d8882f099c45c8f7e8003000432d43e18002180a1cac0011f590e4e0009144870700043b4437d800221da1bdc00110990db637986ed07c50abe4659141055e35721b5cd991342362a1b2c3651182362a1b2c041007a34e2197c743065d05b68ff81a3026205b40c581c886c712cc789435b8a022a048598b6913ba421c23c883f02ea42da179c3d105e62efc4f58a3d16c62b7c04b873520ae02f41e38b9685e70f4417984a315ca27c45b480970e82415c05e83c717390bce96683d1148626d4514908d0fd21e14179835381be0c4e034813485e70f444da80bd078e28d20d3cbbf13d628f45b18adf0e6a05de89a81751a3d053e0a78bbf147a12945d1414f933e24445d4408b82d20c7a003c52f0cc6145a000c00118d1000e4358370800304d4000808b184e000c20f803f073a001c6138003083e00fc26984cf236a166a003cc8f08920eb464e40018002022c0218c270006107c162844303fa41bc61d40018002317a001c1a718b900060008177186a45f4003808b029e0eac1ce800282ef001c000808b05e6325c1ad842502ed0bce00384d509a6133c20f846d0b96129a003c001034e3214189917c8003069c04583ab0002320464182f310121f1c1b58c4b185611ac2208bf68003022c1ce83ab029e0004001c7590fde000c0038c8a80071ffc40584d509a2000c277837a800f32446468523082e0d42000c08b073a135426884d30c4e0dac1b28363000e000427683550fde1fec1be8bfb08823132144cfa10a5e4d44144851686271ffc40582f381160eb41ce83e1190d096621b8204834f0e9c0454177875632520a7c3ad011705dc1cc808b034e053c12c81a9072509661b6808a834f069c12c82f3084a3252179cc3104b30c4c0d34177834e096417981770627107c20b8c3282ef301c0bb936b0ff61fbc1a981a682ef0bcc12c81a7180e13442678c8d185a05dc0af84a9106e1fd43f642f399160964603936b101a20dc0d38c07192a30c4212838284b3022c256814e82ef069c2b08c2c829f209c045c4d1099e2ecc0a786e7011612dc24882590c7a1c3438484d50e06133c5cb8bbf078e2eec37286c1112e2b7c3f5920f061a2d8a045c1a7069e022c26a83c7099e053c5238c0707a227cc04b8ae90ba623fc1d8408b829e069c1a78259062609342ed9029070a0f241d8800d0a6a0e7c04590db090e062c8e9862f1f5e0f0c179817707ce114c63788650e9a0c7a0bbc70902ee134c2678b5313f22f741ca90cf163d0bce29a86f10b8a0bcc28b45db8626053c60384d5099e291c04b806313e50c4e03181a7069e096426984cf06260f541c283b10a6a1b8c577839f090e18bc1f386f71226176c342874d0ec51b8e1868313834e0d3c38684d5099e0c4c5748af515a6273c1c283b10b5a4cc2189c313070a0f52189c14f034e0d3c12c863d0e121c0c26783b10b5a176418987ad17d22e2437188970fd6483a3d6c70d20a2096431e870d0e121c0c2678b8d0dc63d5c44943138e1a133c4dc8a57266228ba0a7cc07034e00ec12c815d10020f241e3800d103614d41cd83a90626053c045824d0f5a318a189c25910361bdc2d68801078e0f2431e870d0e12134438184cf17be27ec5f193310dc62e0c449831310de44ac578481ba6ee20040d3834f09a2133c47e83b09003134426784d517a21ea625c92c08ac3107c64541a983521c542b0436d89aa134c1b645618e262152218c52f0c32101c2fd858686db0f145c941a786da30ac60381a708622004641443189aa134421883c5095a2e52218c1a7099e09641b68c07147a1be45df84d5172e0e6463e83a9078e0f249b58c8717760a8c40888f10b6230f43d48560834f4ddc26a84d10862069c0b6814f104510c626884cf25822eca1b6c25909aa134426984cf0a7610c440d8491072e20cc5d98b97175625d4901814f07223ebc0b6836d13a120ce21881a702da053c413c4d509a2208e1e28b9490370e8c218815d180e0964619881b0546311240dc037074a0e5c64d8c8d04aa1eb69b58f1b22ed10c660383a308621b9c0af8c6c88630e8c1cb83a509aa30cc61b8c2d0dce10c41c9804b094a309429287ac886309642008431185e206c14f8c2888d7106c235481b89a2463c40d880b072e4dac616480182be1b9e26a84cf146a0f1451e45cb89da4e64411459b8a3a0d5a1adc8f324250a262cd840684b30a241ad85cb04b20e8c60d42598512172c5ff825918420d6c63a842710660e5c60845cb874e0d6a235c4d3099e200431343e1a6e231f21adc3e10512))) (q (q (ReplayFast.packedGroup 6 0x29e09080a685e34a645dd42eb80c61012174c28b05810b662a282d8840f34dc174820d040e346a174cd2903fe34ba16cc20d2316336a124d2cf19d1088623c908702ea0c2c41f419b8336128c2d988d10e0e410a0f6c6b90dc1077e2d28e3483bb028c07841a58a3a115a0b8c0bb033a1cfc99682390fc2158c7b881df044103a643582c281cb015411240c980c60264072874b07aa1aac3a1871701a21a544bf80e908724f1c9c783c307320e1416d8499019103a603180e502fe25fc04c874b07aa0ecc355874d0e861c5c15a814901a20dcc494844b00ba154c3ba82c5077a328c0a880e9049a0d1a0a8c2f512d205446cc90a71c9505460a890a710e2390438c8cea82a332f46c78d8b215e3e5a074c0d106e624a41de83b10922110c01682c5087e1a549d8859702ae0b641c587b481cb026415a806302920344072866b08720da41b940e580c6026415a89a701b205240a8866908da4a240eb92dd276224a47d8897f02e247bc07482a304f6039420340e988da0a8c06882df01d23594031897f134e03640d286c501cb468407241a5934e09f420991a111be4bea0b8c8bd0049054603188a916521734416800d0132269c1a485330a5a0ad40a480d102a225fc152925505d60ba413d840682a30da42f440c99cea35047308e471316149c0b840998c2a018c02a814901a200340bf80c9058a22cc3458045053a0a8c8fa80990e360c641808929049a095c31a838f165222a42f481ad0b564ad41b98399161a23dc0a8848b131626ac24c81dd1cea38946a08eed1cd103260318055034a1fcc416803702fe25fc30a80d9029203443a48601001a47bc1c78ac301321c6c2c682491c0a0bc417582a503da19ac36780c924d6359459082de85e318542bd80550aea003428986cd0d0a1aa448a92b5080d09261789070834b1854132857b00aa09240d28063029215d443c868124a5103e3418575081d101e1328484856f0e1c1e140238e86008c1f14037856e00dc68e42b7807a264a01bc0371979039e7b887d5056d006632b8faf080d003e00c800f01ce018c91785148a23266415188c3133214441d2829d02a114461d488c289fb2b541e889ca89e71cec39b8ad489bb1cd49c98c6488e711cc2ac40098f8a1eac154820723ca002403a44cf8a5e0f9211bc23720b5073e02e81ce89770f541c483c289674d243ec426d8bca02ec779906304d912ae29792d888b71a6c3f84403973e39a4201867688af46ac85e859a889f053c4f38ba3202a2d72222c52d07c910ee2f28ab484eb052413a424980b609240eb44318e96115a1fbc3f726a109261249040884f1f6c1ea4035808200d2018c03f007a00c20d4c4ab0351109628284fd07c9106e1fd8f0d22d1102636f8d4087ef4d0c2c443f58e761cd45f643f3806e041c37e43eba02e114c7a743e58b0e01542c142498c32092217acd9b214e3932124c055049214cc1c78fc30e41092612482a500aa0e3c2fa852f1f861b12124c3e50bea174402a838f07a2003409a81af01a204849ac81490266060c0d688831ff6254c15f800707c60bd41248319049a1b541f592630c6d0fae02a83d1029203441f593e721c90fae2f48b9f12710e3e1c7857507d61a1c295887912fe3fea1f5c38f07cb17d409a882d0d890e3e3a48fd90b820f4400681e287170a942cb925313ae328c49c92ef0e1e0b3a1b9d2b51f610d8e76988f48223044471e83a3235e0e9c1cb898282230e8c31e83a7074a34dc1b1822b19d238dc71d829d006e109c36f815f0a42044470c4363872e0e9c1d28e3d1a6e0d8c6838e9b006e0e8c755815f22ee1de43bd88670f4e21c46d086bf1d5e3a9c8ba829d1d050d8e1d18e3d0a420e9c69b8ce91c6e38c401b815f0dbe0d8a1b5c40904090b76031800d09f6141428841ed80aa10c20e2cf0d03da071215bc13d045212ea157c0550b9e222c336862882ff05fc6ff427780c6003453d855314a107be2ea85c50889079629086df0ade216c42c886710c2192c2da41cb99823bda0dfc5a707a904ae92482b6825306fc92e40af825202bc1574129815e0eb442540af815e0f4402a8405026902be1e683ab074e07941d6874907a2003405880af014a24fc19980550c260dac00388790d5210c433184af07ca1b3c09581ef0cd60fdc24c82a300aa0934300829f025209dc07482dd09e6072a13bc8f7099e37540ff8d9483df24fc4b981ef04ed0dae199839d0e921abc2bd83ad04b62a320f7c1ef13650cce1d6884b055f0f4400683ad127e1d2446e861a848313fc69c841b1c8907961e381351f5646b49ec8134839f015c1e1415b962610944f5405583fa01540f28401039e056c5e641e58afa07940ad805503fa39145b58ca309fe1be425941e586ba04d202ac055039f166409a4055879a056c89e857d0aee18542c083d1001a18040fe8055024604d410b807300ee04cc0bf8183034613740f281cf01de00841e3837308b60fd4528810307e6163412086d7055e328c19992e70632201427f893701ce1eca157c36506d60abc837824d01ce2572120c62b099a126465182ee839f0f44006802b039e00348728a511dae1c5438e8723071e059c3b085ab1ada090418f41e587a2003453d81e500560e3c0b383c706e6439422784a9048210ea0f2c3eb039f0f1c90f4167814a253202ac13502b6) (ReplayFast.packedGroup 6 0x18047fb82db23760bcc72393091ce215c46ea4029875200a42e785c1075a0b6c1e8800d03c6185c7fb913d0ba60bfc30881a714ee22dc347890680530eb430a85d3074a00a42e783cd030e07f4300898b052e05b409382f31a810176374847680032d6c5b38b6915fe2cfc39786bb1fea17b406187bf000219e4592897116bd00a60148135078e293a014c05d00524f9c0718f7880531a34344802880bb185409a805d020a2a248d641058c2e184430a83d1001a01742e4844301b2048c89e810507364e54099817f12fe068c086853506860a7c33186751e5a100477881bd040a43f42e98535024610fc18f832927720fac2ad888508ba06d4177410d8c2e184430a83d1001a1a641528a9b0ba208142af85c3021a0d1a071c61108a6185c1f185cf1e1a18548d6845507a208741d282610546038c9ca913d0266217c0d183a903664c2421e849907be38da16cc51f108d0a5e7178e39061238b2093c12709a63632093c127061239c414b8d96824f190c72482d91b15006e00d812706e914a66c1924e831f04d44bf80472142063a239c52908e5063e09981350d6222a4091938f031d165e4a585e7145116461d590268b0f2da45e281611949160e59f8b4f059a2c8a2c0c06321ad0b0e78683fb058515f693686068af719ac53f408f818a023a219c2a5246a22c42194577a1da4682279c73f09e62b5a1b1c8f506c63afa2bac53107c915661128a9a8a8703cc2a1454f8a4a07422a6d09307c5150e03f90c1241500263118009189114ae80988151eb112366a08dd51cea0ac4712445d899a10bc22e40238e86008a21dd2c91eaa10ea055c0ab07564fca222cd331a390d6e05e85e31ed240e2018c0311a410c1e5de8b671f9a290217ac5e50e6e182a055c0ab07a90af62aa8055277509d67a081d084c7015405780c9026907b686183d4804722a43578b2900463efa0f4c57f27c1075e0cf896c838308849fc41b98192010c221851282f71bfc383860a811b0eac04641398802106c15e408d84be098c12d81c102f618041d38139049a4c241b2896905ea02340e892390f46391c0dc8e4a82f70c1c031800d0086029477a81490b120ad40bd92528383010c0eb80a50381075e021806304e90706416805b12c20afc152408d849a36646bf85bf1b1501363c581e90db623540264007800e1aac2674089811202341e141a785e6069c983835b113e28a20d9c6d3063d03ae07583ad0366171c2eb81ed03820814042860f00c622f422241c181d606cc2e385d703da07040eb8fd71b521acc3a583c980c614aa0f6c7750a4e0812075c1870b5a03ac3ad83cf158103ae0d985d907360ea40c385ad078a0f2407581ed0eea183c222c137004907b63588f9b0c7a2a1c4df8a97153a06749b18a07207a2a5424a81ec81d70f2400683c50366175c2e385d9049a0e6c1d683a9010a052406c8f9b1b52073c015804502fe25fc12082db091a0094541849901d64c5a0d9c3ad0752061c17f8135010a018c3588f9b1b52003401192ff239a05fc16d8328830f0c4422281b300c644f40d58f610e2e4d240c3852b92fe00920c3d17b1f26061a293cbaf1de2431c4af8f2289ff3ebc0124445861a44f497f424189fe090472341cb807e1e3c0858005083e388c14f878f0396001210dc0550dee146422285530a9e14bc10f821b00c60e6c1d680771f9e25fc3a98024888b149c222421b85461464297805504364b642aa85278cb20a2228cc0630019144e1ce83c28443128c1104487849a3c448d291168523018c4f38b5d033a01a439f8291090e037a148c4c507be01a405d80bd161a0f145e48a4505a24c8c548829115cd129624890b28917015495244858e7e0c4c9914479a0021e1c3c186a110863d6a22bc7e902e21e1486a43cb96d21cec572932d07961f9403484790f9a2a7422b80b502f202f405d8b9d163217cc6d2827b166e076c1668af287972da439d932d0fd21e140ce80df16d21cec05e8b9d07962efc5b48ae5265a1fa43c2932301b642cc521809109220b6a23ccb6905a22b940348457017a2e741e58bbf02c2227c0918db105e5115e39d8479177e131422b44798e7605840918db108af44d4521444ba742464c89b8d5a869712941a54407919e133a202c6cb0d9e234a1f0d1990b390ef618684b28543055c1b8427d8aa61112108c06901b508261088209057108ee907923f206d079637584cc839302b40e4416980c6068c006883481ff0f5c9e340d5898a2d8a051c0b502ea3d2413e408581921622024c3bd00920f4406a80a30b7a02141d683e125e64e7c45a40a382ba01241e8800d075a0f1c05183ab17420a74151868b0c020f4402483bd074e0e74150800d04764c24007802b01de079407f81691c9107961028d431a82351c6a28899118a0792150ce2d1c6238ec69b8e37007e28c42c893cb16aa03cc71e82a11c310fd67248d3902d339346e582b11c3503562fa91d70e3e01241e8922f02d2173c06a83f482d3101406ac0a30bea17cc1e8800d015a03540b444058bea475c1de92f300920f4491783e107eb44f445a43e1877a222c15183ab11350ef602a86d0871f172c6cd41678b8e059a097c11f025d0e2e499851886e71cfc1fa4033808200ca1b4c097032e369a1a0c3410a8506d60da81cc869318141f0433786620cda185c8891219)) (q (ReplayFast.packedGroup 6 0x18c056810516ce2a1c4ee8b6516b6030c287410580c602b404592a3033a0ce43f487851f02239207cc3c50bfe034c008806301b20004092868b086e02b42c480f91e5a04a409d90c9020a1ef45b389dd16ca22bc5ae8487269a043432281b4820b000486481290f12049c08292ed21660b442508ba68277004407c87890252000492d8069015a3c8c1eb813b16ca28a45b093bf167d04ee09485f100c6022c09393232166043418c87ce82532b1c54b412580023c9439186c4802300040f3806304ce02b409480011172079c0928121244e06b4391813b00221d9c3b8413b83ce049436d8be68213042400081e709be02b409bc063025343b41ea410989be17c40568001162a2bfc58b806313a64cb47aa87e702761a84234886f1e461e240bd8b0d07ae0f9c50f93c3162102b600080ad021204a409b8029029a04ec7aa8afe829b01548658fd882774a7c58b413782520f34056800105362c4a094c129079a17c4000812102120f4405d8137027606740a68069207e3bca0a6c129079a17c409b80bb07a204240008121027644d46d88a41147228f42338f54827717c45b38b5f16c6119c0cf84e910861e0c06f80dd00d236c42b9413782520f342f88001021202b402a8029026e2d9c5af8b6308ce067c274912f107a3c947b881db1fea0f1c5ad413782520f3408480ad033a02ec2f8932d0fd21e1406f806909161f644964129879a04241e889dd13d611347aa411380aa3f62084c113000104160828108815b000405681138d222c1c87240ad87a2044c04583cd0be204d403480ad05a22a5c5498128815b0004090813500d20f342f883d10226022c5de81330346049c0569323178a0c640864129a3920f1c5474127940e0b445204113879a2d9c00085f116c60f1c1638b5b0226439c94d411387a2277405e819f129e048430084e92392210c03487831b6203742b98acb0602165c0da410da436298a084c307174d03e600080f9024204d48348f3500c604840848149078a25fc1e1839707320e1498b83ff080504262ff9334820b0b4447040f9858e431c1e38589078a081404eca9311c1022e4df82d113dd00060458001013a0c6c5f7409d81160004031809d14ee03e405d8105020e4b6c18c8485128103e6045800100c6027408485f101f10426045800100c602741e692a301f344d418c89408117018c04e8001033a0f4c04580f917de483c3f48785020a02ec1a94105915a2c5a07cc001021a29dc031800d03920244000873500c6027405a813700d24c9a045c08b1e6a022c000806309ae0432045c00101164b6c031809d0e4e03e40898105148204241e28b9a82131cd40ce83390fd2205c3c285e3275a236c7c083bb202202542d8876e820b000404592db01f2044c031809d14ee0b340938a230122041490789410fc2074c18087d50b0642041e2822716560a3413240f981f20002045c00114ee00a402a85f50e9e044c04580f9815a0b344878a22815b243c520408b94ee01542fa80290e9e044c000873500c602740868091024e0f1c5cd80bd037a15840eb400180c6027453b800115fe02b41e980f916ca00a402a85f50e9e044c084808b145104264a5894f0442070435a8aca81f329dc031809d00022bfc05683d302de030c514810916c62d9c07c8301128204140a6931c81f329dc031809d00022bfc05683d302de030c514810916c62d9c3978b250cf603e42c1813d0d760f145ad85e3017a0e541be82ab0fba0b8a084c60109be066c56581d3075e07b459f40ad8636000457f8a77015a2d94083c02900aa4ef2056c06300022bfc0838b67164a02743938601015a042487681db078a044c09488af0ce204d49cb8698825328a4061867b1296253c92e8129108220fc42187cd0f221e0c06e817502f202dc05c87b105764fdc14080f3167e058c81493148213180403188c707a9041e2b98319159502b6260811300c62d9c04e8319128204142488a291eb220fc42187910f060da42638063013a3bec4a5894f0e4e0f7c457813b0212041c05b80b927ed022e031809d033e2d9c1e9800115fe29dc04581b316c1022e031800d09724b0418181bd062e0244056808b16ca11e40698b5a837b00a402a92f3073a4982000c00102df06f425c8169258100060b78b650052018c04e80bb16ce28a400087450632250408281e30be2044c0eb849709422d840ec83de83c705bc1e68b64800305bc5b28001079a2d8a000ca2907a629dc0b78b6500aa099c0f181d3043a4aec1e381db060213ec282800083c7018c04e8221128106f65b08063013a2d9c53b80d5033e0c6c1e981b38d7205a40b692bf09920f7a0b7c5e50366035426281bd06362d84031809d033e2d9c592867b01f20f4c502816f0d4245ba0dec063013a067c25c92c106060c5c048858320ca25020d9c1b3167e06f41808aca837b28a4031809d01862d9c08281bd07a6053482f8b5b078a2d8a0dec1b3060a2cfa0d9ca2900c602740d99073128106ce07c8063013a2c945b3867b0e6e17940618a29027a06cc35d81b586322da20d9c0bb06fa0e543e182ad111d049e39d8063013a067419c87e90f0a0c4c06d410d94ee13140b684a5022504162b980970a11038e4a38b9e8187065c0ce8a2880530f1c0c3802905460ea42e9813500523bac0fe821500920e9430b861507a2) (ReplayFast.packedGroup 6 0x131451f819901ae2ed424e920f09ba1fa431e87df24ee0f5c04f4117861e035c1868bb5147e049c1888bc281af035c08b8119897e2f0a08bc117023228fc0cb80d7078a2e6405e815316ca0c8439a932d0fd21f843c281ad20ae3e043fe806906022d3409e8383022a04c20a9d35f01ad046626280d7822e035c1ea84b102322f0c08b8bbb12f225f40a99029147e07045a6411982320c445b2415586322b8208ccbbb1eaa42cc248811902aa2f0c1c291a307ce04a417841558232045c5dd819f0e820ce43f48845210e054c51f4119822e035c1ea411780c627b2049cbb5147e127435c813f173225e44be8063225227b45998197017a229c0498097012a47bc5b2823b09ba06c483f86470232045c3af8f38829b0e6c0fa402580520f1401241219bb2376c36f8dd4822739dc73c86df1ce102ce6958d43016634d2087c28f1c59042e5dd8a3f170a2f0a073c67122a1030654b8a87123a42ca054c9cf158a2b4c55d888d15ed02668d88e30809f00e404c8317061e0f3402781a3015242d456240a9879a026418783170072013c57b8ad30e760f4403483c702c5013e18b83d1007202640278601061e13f40d180a9216a0642054c1a30072026418b83cd09663292027c099061e02b41e6809903460c5c01c84b3033e013c1878069015232940aa873924ba1e5c18191c910862b343c1836f01be02ec55a4099862e0c3c1e683d1001a00e40d1934901320154039807706663f6c91e85ee81330c5c17583d1001a00a404c86ac809f00e40d18317061e0f341e8800d005204cc09182bd218e44bc356814d009d01d64bf90b503e5013e05687d6807306dc01c81b50052212a01cc0750182072412682a3006e06d40d989290226103c1e8814901b207640d083cd005200e4334866b0cca0f841ae804f21d616a41d8817f05be123c54884cd061e1a4a027c1c9022606d401484d9009d030615181c90052381401c83d100ea036415181d9039206d40d080290182063407c40c1849a090c17c83030402162c48040758546044c0da821c809f072408981b5033500e601c81c7039200a44ad4039838e07240da8029222e071c0898029036a013c12a830b049e00f40ec81a10c02147c01c8e7b0d36238c23985471bda055c6e240398342336c3d0875d0f4a1f443d3878d0f3e1f143d5851f038e044c01481b5009e09541858601053e00e406085470ade1a7c03a8e86818300a412a8df0809f071c0ec81c9022606d40d08029030a013c66a8363018200e466940c1838e33640ab869b08e63342027c029036a07240e3804f0342044c0c292150f421d7430080c10a8e15bc073829f259d039e90a879f0f561f143d3878d0f4a1f443d0875d0c02151c2b7869f00ea1a8467f40c1805206d40e481c7222d01d601e80f302160aa40f08075050a0b4c06080e70fc2048201cc29f0392044c0da81a1005200e401e810f0802107c8a88661040648543d287d103c609540f38de703ba3b120f1cccd1a1a33f40eec6a122fd00e60148601040e00e40278caf196632dc2a382a90d420b542b787d110b500e6014860104aa00e469881dd1ae5043e014803d03c6095418581e722ae03cc6fa9153021e0aa42788c6a83cf00a43008ddf03ba3a2a0f1c03d005218040c2804f22a603cc6658d0103bb151c35082d883b3044c0da802917e907261268049022606d410e82ea822706d40d08113227a0ccc05641138d1600a40db8e05049a1fcc3a4868b036a00a4979811307d906de0db81a0836b06840da8099036f44f405641b580aa093417541a1849a068402183d1001a0774254824d005201246b041b3a7b246b20d0c1a1022234dc71682a3053a28820d0c0290455066e01483a1005218043d993cf06c5044e014811300aa4bcc29c417180ee13820b7c4230b71058e56989cf124a2ba20a6d1ad036d04ee4de90b3138504a6031800d025228fc5dd90b30922128c5e18665004504a65dd81a32692063c5d685570af62e92093c127079e27b2093cae1093a04fc0ae819726aa1ff43c9878301ba02f49924125824a1cbc19d8b66824b0cec5b4412183320ce2086c6bb06c1022e07c80ad0002018c09081270116043455b8ae1139a2b2c2798105833a02ec22b83388117018c07c80ad011604a40828aff16ca277459f85e501760c1486c8b68820b04a40ae808b00020484031812701f202b4951812505a2041416e813b15fa2cf44ed413ba546066419c87e710de0a2c1528305099e0894034932313da274c45189f08253022c000812100c603e4056813b02524a8c0a68a3f136a289c17481db060a451c2d98a42829b04a42628303029a2d2a094c6971451022e0008121024e03e4056808b027604a45b28a2920120c6c5b4412981f202b403180010242049c045813b045205340948be7098a01a451f89b5033a09b2094c0ad025227ac5dd8171033a01a4136414d80c6068487d87e9026a42d43c2806903463bcc4da413b95fe2c5c50f82d1098a29c40848b128117018c056808b162a2bfc24289d28117018c056808b16ca27b49518b3c8117018c045907313b9022e2f282290332409411c90730fc2158c0458f71043a076c135412780020a74160868b026904964f78b17167a2902082ca9b137e2a1c55f8a710e76416207cc1350022018c056806901f2041426283d4820b)))) (q (q (ReplayFast.packedGroup 6 0x4e3c93d83c2822f15e41c383890232045c1f881d683bb037408382b6806b45441d8403384e225aa018c035006600c2031c5190bf1009603180248153018c054413b80c604ea0ecc063089d038e28c80e282e314640b841d78a321b6a003c519000d070603181ec809b146402641bf80c6146427f40238a32008a0dec5190809006628c80188377018c25d41b780c606fa0dac063084d06ce03184a8836314640f741a780c622720d2c5190511068628c832e8337146432a41998a323d120a5c0630295065e28c877c83231464306418d8a3216da0c2c5190e09058e28c863e819b1464066415b8a3222120acc5190e4905560318b7082a7018c55f41498a322f6209fc063238504f628c82128263146439541298a321eba078c51901e1007628c801c817f146405f412780c61402092c5192199046628c9090822f1464333410f8a320e42086c5191fad042e28c8fce820f14647d740e580c643c2015c5190055037628c851681b3018c4e340d780c6277206ac06313e102ce03189cc80f3018c4e9404b80c627ba022c06313c900fe12882750415009e0318069161a2e945d1802709d5003669b8e2d1c76386407983b68013002415185030d62481412f80c880131a2c14e8f8905460114031800d0012328c01f82c5043214cc9028589084a0fbc06c8149011a0fe4126825704c218043c0898b00964ad40ac404b9c5a37e42df8e3a807f1a6401f8d371c5a38649108e3c807f328c1fa804b007e02cc6a3404b840a012c6a18dd71cd639e44488e26809703740d2845b1bb500263458f8902fe044435f83a500964c641d383a3080248f406a80d701ca35146a38d2b1a6a01e436f800881cb03946ec8dc71992376c03c850a81cb039467d8e2b02be0aa451240e5856238a467386df02be2c0206ec8c91a7d035e6a18cf71bae39ac73c88951c4d03562468e7081434e3c863821c813f4e3c2a993c70ae90126024801e81270cfc7e59216809f012418c813507a2013c06c90f080930f3402a80a1005244bc9798093013e0cc4056860112f60354652889f092201243a282af1e8612bc5cf853d08c1012604f8093066202b405083d101ae024c04f80a101aa0cc4056889f0922074c024816c81ab0354050831b01ba027c0498331015a0a741518e191c7a34dc1d1810e81bb0284049809f066202b40148bbf05464cfa06ac09f01260cc405683d1014228f406a80d783a6069a06ac09f01260cc42f880ad07a227ac050810702b6025c0e98ade8143035436b80a10126027c19880ad01ba035c26281a309661f5a06ec03901c903561e680a10126027c19880ad07a2035406e831b13e22f145df83cb1949037602a802925e6024c04f8331015a18044bd83d1034e0eac3a288f881ab024c04f8331015a07f401486011c7608ac5c58d888143024c04f8331015a015401483d1063244bc05089f1178a067485187e10faa0354048831704ca0c041138b51209a2ee41e68bbf113e161c931814e81ab0c640498bc5013e0cc405683d113e2067406e90a281430f3406a809f0e6a02840488093013e0cc405683d1062e0cd44da80dd8fd21e14108848a814300a402a912f0632024c04f8331015a0c5c13283010142290451e82272166119c14c814f24c628e206ac09f0e6a024c19880ad07a21d441e689eb078e2e5c492806901c9027e04f913d01aa28a41e889dd01862da406e8acb03a60f345b183af0d69037604f913d01aa024c056824d01af0f441e681a681ab0f1c18b83d1013e44f44ee8b5b017a0f345b180c301262d9c5b4872f159603545028b61210a075c41e883f0faa21ec1818b3f2522413206ac4b9037a05b2061c19f01aa030a04fc31106322b2c1e6810715fe0f444ee80bb01262d9c5b1819f013e22bc92e88430f06037418d8572813f041c57f809307a227745b185f1078e2d6c2f6819f064e2d9c05684c7013e4a6c5af925d0cf2446c41e837b0c7a1adc943409f820e2bfc1e88b63098e0f1c5ad83e9013e02440b68572813f00a4300897b098e24ac1e889dd0e8a4004787877f044e08a44098b3f213e1b242fb837720361a343ca40938c02007c014897b0c71007e08580d7098a4fcc04f8ba5003e2f0c1e284ad0125007e085801f01ad042e06b91ef01ae04a45b240d7813e2e945e0810b147e04345b280d7177611a47e640d7821628fc0868b651782027c5d2811701160c645e1920f0fc621ec18080d6822f042c51f810d16ca2f0404f8ba5272a2eb433c8465110e231c5e1410d821628fc086830d00c627b43fe819706622f0404f8ba506220be45e18125169a19141a5410d813e2e945e0810b147e2eec2348311178619143b282f91699042e04f8ba5178213145dd846902162f0c18a832c8217027c5d28bc1098a2eec234806313da127c87b88530d762d9417e8b4c81af04345a6409f824e046403189ed026204640d5806313da035c5da8127147e04fc08b809f17760c445e1810b26921ccc0dd82f10c7a063c21e4131861a1ff2093c30f0233049c04f8bbb01ae2ed45e184950231049e18d806313da027c5dd8b650e82035c5da8a3f22e204fc68f8154822f018c08b4119a1662d9208bc09f177627b40cf80d7176a131c5e1849112f225f489284c9107e212451f87910fd604fc9aa81c1241e2b845a682fb16c9027e08c811716ca) (q (ReplayFast.packedGroup 6 0x7c06a84970cfa007c39e93c110921fac5729025061a2da20f3c5630073076c02a40278072009a0f2c0390955078e01c81f6803f00e400f408f8072023a0f0c03907ed077e01c8528826f00e409b40ab807202aa0eac0391749070601c81c0839300e454c4085807202120e2c03915c1018601c8060837f00e41b941b7807206da0dac039036906f601c846c837700e420841b180724eca0d2c0390c91066e01c87bc831b00e44ff418b80720cda0c2c039056905be01c89a682cb00e49cb4163807232a20afc0392555056e01c8b78822700e42c2410f80721d52075c0391609026e01c8b6e807b00e45c74005874e1a640af80e100d201bc0878163074a22fc90a87a510ce1e9c3c6803d06460c8409e83a30136106432780050c9a13d430e8113241e03ac1a487e08137057c07083a5027a043c67d8e750136056a0b1c15f074a04f4034806f021e350c6a38cb107461024195415f821e071c358869916ae1562087c163029a364c6cd8d1d021e36240af83a71979057e210869b02be00143c6887d0c9a1b7c1d2813c82c705346cb415b872e39720a5c0390b11050601c875a827f148c7988358827b04d4027ce6d007204f40fe80091b32013c7258d45083e38ec7a681ff0b12376441690a7049a1fca09ec0091b32013c7258d45255e39b2027c04f1cd902b61538000809f00246cc800b1cee351471d8cdb0f421d743d287d10f4e1e340708701007a1a848ef919d05aa399472882a7235e14fc15080548073053409a913d027a02b401c8069009d04f63a482630282098c09e410f87463652071c1df0221001e2a98425000d02e605c80de815f0e742c84099849a0264296810f018a0f9204cc3ad0d62061c12682ff0296022c288404f9302044200cccab003202c417540199956006441d813f049a10dc08882050f3100666558019079a056a00cccab0032013c06480850c2618641e38fab015e005c11581111b12026485340af884a14bc0718e34813304441a78994809f006400b8cab002604441a784411076213c02b804f0eb6162415a839d0756144c49487170e3e3ec4236840b0701013e6558019002e044430081c9015e013c6c488250756010471e933f1c7605bc71b4019802e32ac088840102c6362402080190c0207241ce80991c75006641d8057109e1d6c2c485130e3e006445441639b12005c1158401214e04420adc08507562142088c06f1c5903860fe800b06d501fe152828b01c101be0888caa80a301442c9807f005e01bc9fb876d1e121e74141822e82b3444c925870b0d4d054e2338679216205e402e411d823a2a2a0a6c009026903ae10680ea8187067406140298052087a0a5c02923990506014861a824b00a41cf411780520592087c02925fd032e06580dc81d7146c47140198a5e0062068c4f91b61033e06789c8818f046c10440c5917a005a030c0c50375017622482c8807747bc567402590623d6a011ccbd1b2e362c42e8d8c802f031c01183a50052263c97f8017034a0ea498483ad2306167c3ad8ff9030e14b42c2856302da10f401485ad174a2e8c58692cd0bca15f449391b6802f005c0638029004600ec29a83a5026a009497f917b239a03ac02a939d06e100ee3588017804a031c011802925fe005c1e08060802f00940638023005200ec0c3875500aa00a41df82ff002e034201dc0c7004600a401d82ff002d00ee0128023175e04d43cb8116804b031c0118029131e4bfc012875b07520eb40a082ff03b900961d283ad00521d6c1d980c700460ea41cd80251ce233d472b8e470a3a00ec1aa87ef0ff6462470082ff23990096063802300520ea43ad898f25fe1f3c17f8029037e062c08740238046031c014866f024a04d400480290eb6017401286f70b8a175401180c70dde1bd429c83a5029606040b1414b9ec200240fe808b09d901762e285d5024a0154863815900521d6c328805500ce431c4b881c4804704943a1802300aa17542e281b100ba0632011c125018e00a40cd83a90045052609392cd147904961d481250dee008a092c0290b12031c0928e390622022a092c029018e0eb41cd801f024a0ea43ad831b0b5a1b642b6814b009633d41a681d5162e12d47fc412580521624063831b15360eb40a986f70491034602a81bd2301031e063824d00521d6c2e385d70bb204d4004812501a2002c0fe821b00ee01cc59483a907360eb4984816d030a2a0c24c897f03c104961d280c71b523e6c09a8009005217643ad824d07520e6c1d680eb02da073c0fe8077030a200a063c1490052031c2c485d9022f045c102818707520eb416d80c0822f00a40a6875a818f175c092805504fa00a49d981170052031a092c149005217640c38755024a045c012815b0e3e49f40e9853882b700a42ec81870eaa05241e481258b8e4d7486380670abe056c0e28633024907162ff87288293171c2eb849b0052175c2e381490eb604d42eb85c70a4e00940149313079106f602a81c5218d045e014875a81a314b40148775056a1d6c063c97f037d018e2fe806280ab08740048222804b17fc0698024803706f40f2400b872e006c00580d100aa14c44bf8410813f35040638cf4803703440398055008e085c29884750d7e002c8a683a30af205fc4bf811703c214340ee83a7013e006c8d7802b02ae40aa0f0c2770232) (ReplayFast.packedGroup 6 0x70459f4093894626947e48f4b224e150c40e404582c600f40228b0912923d6a048c0931452035c0cd8163033e13a4421878301b602443d4409381ae018c08a812702b2066c0b184e910861e0c06f80bb01b62a1c007809300a205040b1812709d220f43ea801f15962bfc2b585670bfe06d404d8b5d0962434408b8b3f218e1aec051409b929e05741808b3f136e3d2c07587648127066c251815902c6045409384e910861e0c06f80bb150e02e48e4800f01362d6c251812709d2210c3c180df016e02ec0bc80b501b6210440f8821070a1dcc1af801f15964b24439870b0bbe17842288b5f012606a45ae84b1022d06a600f85b1129e128c9e3830107ae2cfc2158f4b01d719043dc4093803e16c44a7894b012a02441a79217012602f43f78b5d07e61d5c32083dd0859026e2ee916f013617fc07540bd802e12c405e41a18cd604d40dc86b0819b060c08080cc833704545b1412587b2124c7ac88430f0602e4437883d10561cf47c090010a5618240368081024a09e423e81430eed05665b381150342052406b819b150e007c5b18a2902b24a6c0d48b250f762bfc09181351dc604da0acc01f02b24e8c07c8afe8353007c457929b2192496c7918b61167e0f5c9df41a1801e0c5c56541158352079c034801f16ba06848948b2527e6231c0318731098a28a41e284ad16b62d842f18115241a2d7a0d0c8c700c606a45ae8b670c8a066c00f873101ae2a1c1e28b5b036e25941af886d034222045af92a10cf21a8a0d4c4c5003e231c54381ef09224fcc7fb819b0e5a035c0318a2916ce12745b083c503522d6c5af85e306b6259433c837710d2409c1c98b3e83df4fd40a5819b097a39c20f3c1e7003e07bc46380630e62035c06181f716ba4fcc89483c5095a2c945ad8b610bc63ff408a835f12522d7a0fbd3f503df007c54383c501ae030c5b3850f16b503269f983ab019107b60a58e4883cf131451441b78bc60eec7b3880e834306b4091845f22663b5c34484ad097a0ff20c9c807232d062e9f48140825313140a081b70996034c25c810f0252152a0c4c4c5028217fc069851309b6235a0bbc6630cb2043a0b9c4d115bd058631287b882ab02c496041539eb220fc43d8791107a1f540cf873d201e44ec7e48f4b224e0254079920b22c61eda0a7c665034102e603580b8824b163c35c86bd1e75046e1ec8172822f0f9c388818909110456192867f24fd04260078a15031a278a078c63b24d60a9204cc111146234dc0718fde810f0a440ea400f81320e9c1268099075a04f409a8043001e03c40158087022a05346b0890906ca233420f852306ae1fe43c788a1022e1b5c08d838f053e042208dc69d261d045e04c83ad023503c601080f102a904560a684448133045c0928099022904b609a897f086620b413d4115827a0454092c125029a04b44ae8117000a002e0058134825b049409e8117029a3ba429091230dae10744c383570fea219c3268125027a053408b8ee922461a748844125802e1bec3a34117829a0a7c09a824d022e3814092830525ce19c47d38034824b093408d8117802e061c37b8125022e0a7c262831f02fe0bda08dc13d022b018c2d9801e82134c0c6c341058676022a06ad12704fe0a92026c18f0099018e00f80d500722efc26281ad148604245b4873f022a046c89493f3031e2cdc24882cb02ee2a7457281d30202041458c804d80c6013208dc10916d2045400f873f01aa2f141688a9d011603e40e98105163104560848b6901aa007c01c8bbf022a46cc1e28b9c822b158c0848b6900722efc2628a4301aa007c08a8bc5225229241e28b3717622e7408d83b8822b007c2b6831302122da406a801f0e7e00e45df84c5148604446559323069e0024261410980720cec5df40979ff2050201cc109007247bc04b4109826a00e426f84910212053c8f6800b02d50426248816905b502f602883b0812f42cc5b44051870a050201ccbc500a200e40b08469025a3c8c5d483e7177207b479a8a4280a32f140288001061a2b940d580d5003e0c3c17c8a4316a219f483980971631014659b8bc501aa007c0cf805103fa15b43dd8159163205842348123175202f40348ee30a1e43b45ce40bd8246035400f8db1148607b45dc90ef041e1c8c1af8ef121ba3dac5ce4051978a03540cf84df00a22c6405e8b690282034c0d5810924ba07dc4218179022a1e0c06f819300d23e4a084d34902c102f60288b19178a19ec06a819f09be062c3f287cd021205e405e82b905662e72084c0d5003e1cf41898f5c80a32f1400f873d01aa067c26f8989130a179405d810916d2062c7ae83b511b221d487c87e10aca15a41298f710faa01441374109978a04240b081231e6d042600f85e50cf60c9439e80d5033e26244c2925d02b2352c5088841107a15942b4888106f61a942c7861f1e7500e606a801f178a497442487eb107a3dc40cf81091dc205645b485630ada2a748698b19017600e4137410981aa007c5e2925d10921fac39e819f0212420c9d48b1916d20c34572815303de0c3c521410981aa007c5e2925d108621bc41e8f71153a042405d826f03ce0bd2084cb1921a604220fbc67b01aa497442087cd09be0ae40ed813682a706ac187809781aa067c26f801f14861f3c04b93491762054c1af81b483df035433e801e83db))) (q (q (ReplayFast.packedGroup 6 0x16c0fe807b005a071c02e8029008a009400780e1003201a409e85250a9e1e9c3fb88290072100405e835912d200f408880f301ea0b4470d8e43053e3d1c3e0843f08dd00e600c81fd010a01ac0c0805300b607f403d802d008a003c0e3805d0052006409e854f0f4e1fdc00686c3035e010400992b301c201a402f84591dc62abc0788453007212dc24083e3021e1fcc80f81f080bf071c1f0805e80d7014c02d81fd00f600b400781c700ba00a400c813d0a9e1e9c3fb86c301c201a40428133024603f402fc059041a0262006d1290019016673192f0808307f401490470a0a091a006c05300b607f400c8085035a131402e8029008a0384034914903fa07e428384fb00be231c0ed8025086206fc020823101f60032020c1fd004a003c0d38059008100360e382a50cea1004000800c8053016c00b88c7035a42d40fc84fb00510176029805b03fa017400b81ad00e90176029805b03fa003c0708019038e099402e806b0fe625fc0f9406b80b242ac724405d83fa099441687f30295011607081fd001e0c348f7805903da014c007830d23de01640fe8187027a149419d830f0032464c3cf87a30ff621840b28cf702121604022405983fa0632029c1fd003202141024041925e016201ec1c706ca003c0e88f9112d1006601e81fd00d2071c00c403d83fa09640fe800b038e10dc16780410296031421b883b001e07fc1d5839d019205040e787170e3e06f4090813d22e6373a017c02f0676014a017cb13005e024c051805d060200f202ec02f012602d2029c02f15fd00f6007803c805f00bc007807900a6017450f4053805e003c55b831d016d00be589806d0602026c0178063118e2c4a024c1d311d2059c0eb402f80f22bf435d8735001e067470887e90fc21f9c3c288170faa21bc04885e311b64eb4809806b1f020eec1c9891f124616bc040802f00a61514024822d0eee0b8407b82e4809316c435d825d02c2440201ec063012a00f453880b70092024c57e86bb007a29c403c80b9143a128c843883d107e074c3ea887b01aa18f47cc40b9a6c6287a05bc317012b024c01e8a71157a036405190b3012a124450a816902d902d618c80a3801e2ad204dc03d009229c204ac00f26c62ad201ec1fd007a024e186806d801e2ada01ec079003e00f40128a711626231c58c806d00d2131450f920f0fca1f341e2920d22524d045878afb202219fc063406d807a2c4c4638b19004a06740368a1f241e1fa43c28f8101230f14585406d807a1314589403d804a003c01e807900bb4d8c02e8ab6807b287c03c803d004901ae2f1880e80cf099c8c6405d8632018a001c00300ce157c074803303f501161cc8e58807b00f42489014807b04d479a82db023e20ea01cc017031500960228b5d0336035c0ac8025007a00e400f849308c63d6441e882b00ba018c5148b5f01fe49da02ec19b01ae05640128039003e124c7ac883d1056118c181805d028e2cfa02ec3d7278e2d7a01cc01f008a0564007803900ba00ec0498b7480bb00e45b081590346063c25c82408073066c01e80390336035c0228025001e017441f879116ba127c0cf8acb14520c0459f86bb1f9210847f3405d9eb2421c24f8a2a808b056402e866b0089017608a8140808b0564022818f03be060c0d04045808a066c06b803d087a10e424884c907ae2d840cf816309ce20f4415803924ee28a2022c045034613e409940459452035c01e819b022a2a1c0a0840121a200e484384a3033e058c00f8b3f2106054a012c025007b0c640078aca804b01b400f8115004a0ecc0a0402580ba01140cd8163022a00940a4806b114a13944218783150e035c05c80950ffe1d6440587ef150e066c0b18115004a052403588a509ca210c4378091007a1004734801707460eac1cc83511d663af48cf91c51a1502561b3887f0a9204aa02ec045022a00940a4819b02c601ac45284e501ae00f4200883d1026005c1dd805d1d9a3b3c1d183ab0b5e0e647588d131d96064c8e2405d950e066c08a80250292035c0b1806b114a139441e881307760114841882b16b628a457f927707ae157487640458072066a01ec0d70336058c08a8025029201ac45284e5107a204c0ac8a87001e017401e896712c628cc0228b8716fa02545c093c7125218ec1af8d5707763bc48768b72812b210c3c180b910de20f4415827908f6046c0bd86bd0b2a15ac2b381250f35017602e806d80d62d8202ec0251452035c0cd8163022a00940a4806b114a13944218783107e1e4441e882b10260564543800f206e49dc1bb83d7278e056c8418b5d200a0f6c5688957160601745b6806d16861d9420a8fc880db457c11888fa80bb40048e491eb07760de404a8340804b04540ae806b0336058c0ac8a87001e035c00f894b129e030c5658039140a2d847ad86b9107a210c84187d510561e0c57f80b902820ecc2ff80d3013616bc02e802508fe3fbc09b809720a60ddc8cb81f5044e2cfc40882a705ce1f2c241405d81ae007c7ad883d1056030c02e8efb02ea01a47f783d7060603449e38b3f16ba138c5af402582ea05140a1802500da1dda04dc0d70336030c29b40918ad616c4303406b83360454543800f0122035c565806b012712e40aa406b833e058c00f84e921062bfc41f8791107a1f5401c894f129601ac0368a290126) (ReplayFast.packedGroup 6 0x1e2aa852f0225001609a802900d200340378005000e006c0824029800e003400d830d00d201bc00091290009009e0d68101009a17aa006c029000a4e54013800d001e00cc0158a628067003c00681c724e64b42015d395035a12f482e8197020200ac98b4029800a131401388c7000e00340e386950676018c9f980c5001e069c3588491095a0eac330863d005226c419184dd15b900a6006806920d60442013c005035a0c3412680690602009c0198029216a00040714033800a06b4186824d001a01a42009141216a00040884027800a4e540d683c5049a001c00681c70d2a1d2c0559129018a42a49f0817f02021acc4d8802707c214540868167046a06641258a9100b242642094029801a01a48a08087022100869ca8197097a00840769316804f1d2c80f93f30d660e64176810c800b005c00381c7001e00cc0138141000a45448d780e7050e0e9c1cb840102fe41148168a17013d009e019800f002e001c00681c70cc2112c3d188610052009c36b92e1009e16ec2c6831b012e06cc0a085ff0766003c00b830514c63e9c065865d00a5009e0148033012e009c02181890365009e01480330282009c0d582f92692033a013c0290066071c006800f026e016c04b803514c601dc013834502520642013c033000e005c0e38661001a003c0148137028217fc069805b006a043c531808303d600ec04b831f047a009a01dc1c7054a0d1c02084ee806b04dc04b8141001e298c0f586dd063e1e240674029806600a400393a7001e0c4400b813d038e1b5c006844b0f46218433085bb0b1a0d9401f92e1060a298c122849b000237e2014c00d001e001c225879f0ff600cc00b8029009e05041d983ab073a05a4007800d01ca06cc03e824100e20dfc8a08e40805300a40d18303061e00cc0a0803b038e26c4006800f000e112c3d3877b006a043c0328a5d007900d618781a3001e00cc33593490bdd00a6019803b0c7a003c01491ef03560ef401a40298066050401d81c7000e003c006802914c60154039892d0fb2048c9ce840c8053003c00b87f3203e19643358107071a00a44bf824114c60e6445d8054807b057400781c70606090c59c915d20d637ea01dc00f000e071c019803b03461ac425987c08077071c1528007002e19840068033001e112c02084ed02821e943e8803b06624c6416b403b854a003c455831f08660a4c03f902b03ae298a019c033074e00ec01981c3012d00ee18c8033061a02c400680c10066029400381d701de00ec0238017038e1984007800d007a100447392bb273a11aa01dc02f008e001c0e38033061a02c40068069274e19ac14f803b1aae08740398729000e00cc0e38069001a02c41868017274e011c335803b043a196480f829f0006010c024c141019a144a023c1c706320a9400380170cc200cc058830d014a003402081d701810106077810300a100ee0a481cd009100ce00b8007038e09940198047007608cc00291510a7646bc14f865f023a105c7f1403b802e0c0418b831904ca003c8c68141000a45448d78287080205fc04f90450f9d00ce00b81c706320c34020810f060209940078007001a015c11a8033004e04dc02d92b304e21b0c01d92ed25a100ee00b9247017a2ae440c4027801e001c0348055010607ac139817701ba19cc013801101c500ce00b826504660c3418c810f060215041528033002600ec09b4033846601540eb82950065015e0038017038e1984020830d062e0524180831904ca0034034802f231a0ec40a0849107660124029829f12fe015c47382372575015e00781c7080210bc8a08969258e00f2029c00f19460542020c1c7061a005c18b830106320994003800d0036407c020829f0cb2014c20b86c500660302029cd570292005c1328069005e46341d881410922041c0e78049043a000c044824a8093072401284a70275010600386b0807709943168541054a13542e881f1057e153201ac30f05f205cc50a4029974642cc01d4027a14e0f7c088401b808e1882003c1c7005201dc0398217000e15e42bf802d00821aa4355866b003a19644bf86530b42009c32c801d0cd6031403b8141075602fc0ee93d10216235c00d402792fe263433291ef018a002c01a813102d2126412080268083071c0148077042e001c01691ef018a002c022814f261201040b581a303b101162488077042e00b48f78073001605fc45486c5008a328c0134041842e22a403b802d269206640508060805b4ec40d6933b123604cc08083ab0732046408580490ca6168c09640078052002c0d88007118e06b49ca802d271a25fc0b884bd1fee10d4015c7131545001e00b8041038e00a40d88425001e085c2b18069028200ac29784cf02be001c4bf838b0aa2018428981990aee06540d581c50152101c21d40519cce00f2015c1c70052003c10b807300ee002c0bf804500562e7c3e0402b838e002c014807700e6085c0bf8045001e3c340918f370056399c85383df1c5900ae152810301e2055c20d802b00a202bc0474045854a4b1453e843d087200ac78683ab0732055c04740418052085c87681410052085c016803982be1b12016d3950676002c4cb81c7054a003c00583fb1cce429c0ea82911c5900a60a58019810a00640648140803320ec02b884f0a261c5c38f81bd011a0baa006c00d00a6)) (q (ReplayFast.packedGroup 5 0xc00781350012013c00d8003026a231c0628a030e963e6c09e8447040a0002001c1350016001c004803b0006002403b82170059002e0a681350076000c0078021000e085c02e85e5002e04f400580470a461a54003800b008e010401d800f0042158c0fe803f06ca107c1ab87f90fa6072c80882d6800f04d40078005035a040400481d70076013c02086a1002a06b409780550d6201646d4897f009a00a4028801c800b04d4004803b00060024020800f23da4e9c003800d0026118c00f878900090036007800d0022001c9b18062800300040f140218002071200fc0011429006e000818c802b0004571401380022b62008c001016500360008aca800f000456f400580022b6a001c08b0003001c001800502960a8c14f830d0076016c0008057273a2d5c5f3809c800f053400180050296013c01a803b054a0c5c18c8301061a1a6c13f81a500c6009412e8b4e800b074c0038003002200140f2852f014a0e74001897f02e2004a002c00700160054018800303c200441d5824d008e00d409e9309007a0014006401580220eb41d5839d000e096c152800302ca002c1808139049a011c1b2813d00e2001409f4011826a000c00381b100160594008815f099e086c297855104ca0db433a8301005e25fc0108067002706ec0a04011861a00440018007001609f47d58eb90766014a008c0070006059400581fd007e011c019803b006a00ac79387ef0f5602b4476400d802a13dc09f4007809e000c01d8055044a076c034830d003e00442f280410d42012c19e8b66800705340098003030a008c297816f01ba154c003800b0d2a00fc023803b00660104015841f04d200340018023000e0c343358a9105861a4a009c0230546000c8f78041007e008c33581350026006c01d80470c863ef420f800d15221a4c9ce919880470534011831900c6000c1868025007e00d415286b1060209fc00580471efa10a40be825d1689008e0018695080204d48f68009002602340058185256a010401b8a75008d000e18c80630006002c0e98047061a1a5401f83650082107c0118b5d0d8e0c5c51b936308e1008e0e98003001619ac0b580450269000e0e9800303d247b41ae8224800707f434a80551b52089400180230086009c02440038d62196402a81e9053e000a013c1ad025e009a017c039005d00160028fe0802300440174023800a008a02ec137005d016e07c802e80b3099c2f5405784ce029a028c23f005d013e0028d96809b07ac0174047800a362a020c0051b2500fe0028d1c807b00146ca403b800a362201ac0051b3500ce0028d76805700146c640299e2200ba006c0051b21) (ReplayFast.packedGroup 1 0x306760002001c003029a0102001c001001e06ac8f783bc80030004001814b0006006409a4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26030 : (runProg 6 (evenMask 217) (s26030,get4 s26030 0) p26030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5057,Z973,Z973⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z2859,(R (R Z7407 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R (R Z5248 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2327,(R Z6551 u108 108),Z2327,Z2327⟩,⟨(R u127 Z3045 127),(R Z7574 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5457,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2528 113),Z6968,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z743 79),(R (R Z4582 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z5742,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2691,(R Z7190 u92 92),Z2691,Z2691⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1020 u92 92),Z5116,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2152,Z6095,Z2152,Z2152⟩,⟨(R u49 Z2920 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3885,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1323 90),Z5296,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2361,(R Z6738 u74 74),Z2361,Z2361⟩,⟨Z3091,(R Z7674 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4330 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5504,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7043 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z768 15),Z4660,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1957 102),(R (R Z5769 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2738 113),(R Z7236 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1069,(R (R Z5155 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨Z2971,(R (R Z7523 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1388 u92 92),(R (R Z5342 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2388 102),Z6907,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3140 63),Z7764,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4486,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5656,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2593,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2593,Z2593⟩,(R u63 Z3274 63)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4777,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2010 104),(R (R Z5786 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2782 102),(R Z7295 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1120 94),Z5197,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2241,(R (R Z6370 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3002,(R (R Z7553 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4162,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),(R (R Z5379 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2475 u40 40),Z6936,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3198⟩,⟨⟨(R Z692 u30 30),Z4546,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1783,(R (R Z5712 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2645,(R (R Z7158 u74 74) u108 108),Z2645,Z2645⟩,Z3323⟩,⟨⟨Z939,Z4855,Z939,Z939⟩,⟨Z2104,Z5864,Z2104,Z2104⟩,⟨(R u63 Z2811 63),(R Z7335 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5066,Z980,Z980⟩,⟨Z2140,Z6051,Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7411 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),Z5261,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6606,Z2343,Z2343⟩,⟨(R u127 Z3056 127),Z7628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z477,(R (R Z4276 u36 36) u100 100),Z477,Z477⟩,⟨(R u94 Z1535 94),Z5463,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2532 113),(R Z6981 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z4587 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z5747,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2698 u100 100),(R (R (R Z7203 u24 24) u88 88) u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5138 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2156,(R Z6119 u74 74),Z2156,Z2156⟩,⟨Z2935,(R (R Z7499 u24 24) u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u102 Z288 102),Z3931,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1343,Z5302,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R (R Z6779 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3099,(R Z7682 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),Z4344,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5604,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7050 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4706,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5773 u36 36) u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2745 113),Z7254,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5173,Z1074,Z1074⟩,⟨Z2203,(R (R Z6238 u24 24) u88 88),Z2203,Z2203⟩,⟨Z2986,(R (R Z7528 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R (R Z5353 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u102 Z2392 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3154 127),Z7768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4510,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5667 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2606 49),(R Z7097 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z885 u26 26),Z4786,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5821,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2790,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2790,Z2790⟩,Z3560⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R Z1150 u24 24),Z5203,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2254,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2254,Z2254⟩,⟨(R u90 Z3006 90),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u104 Z392 104),Z4180,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 Z1478 94),Z5393,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2479 u40 40),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3208⟩,⟨⟨(R u94 Z705 94),(R (R Z4558 u36 36) u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),(R (R Z5716 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,(R (R Z7163 u74 74) u108 108),Z2658,Z2658⟩,Z3327⟩,⟨⟨Z949,(R (R Z4862 u36 36) u100 100),Z949,Z949⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨(R u63 Z2823 63),Z7375,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5071,Z990,Z990⟩,⟨Z2144,Z6071,Z2144,Z2144⟩,⟨(R u104 Z2888 104),Z7451,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u90 Z1267 90),(R (R Z5270 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z6623,Z2348,Z2348⟩,⟨(R u127 Z3063 127),(R Z7648 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4290,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5468 u36 36) u100 100),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2536 113),Z7003,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R (R Z5761 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,Z5146,Z1051,Z1051⟩,⟨Z2170,(R (R Z6151 u74 74) u108 108),Z2170,Z2170⟩,⟨(R u113 Z2947 113),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3986,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,Z5309,Z1355,Z1355⟩,⟨(R u102 Z2379 102),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7736 u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z4432 u36 36) u100 100),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1606,(R (R Z5613 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R Z7066 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z793 79),Z4726,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1975 102),(R (R Z5778 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2764,Z7279,Z2764,Z2764⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,Z5183,Z1083,Z1083⟩,⟨Z2214,(R (R Z6295 u24 24) u88 88),Z2214,Z2214⟩,⟨(R Z2990 u26 26),(R (R Z7537 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6926,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7833 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4516 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),(R (R (R Z7113 u74 74) u92 92) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z889 u26 26),Z4797,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5828,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2794,(R (R Z7314 u24 24) u88 88),Z2794,Z2794⟩,Z3585⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1167,(R (R Z5212 u36 36) u100 100),Z1167,Z1167⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z6394 u24 24) u88 88),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u90 Z3010 90),(R (R Z7561 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1482 94),Z5408,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2511 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3214⟩,⟨⟨(R u15 Z728 15),(R (R Z4568 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),Z5730,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2670 u36 36),(R Z7169 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3359⟩,⟨⟨Z961,(R (R Z4867 u36 36) u100 100),Z961,Z961⟩,⟨Z2119,Z5970,Z2119,Z2119⟩,⟨(R u127 Z2837 127),(R Z7390 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1012,Z5084,Z1012,Z1012⟩,⟨Z2148,Z6086,Z2148,Z2148⟩,⟨(R u104 Z2902 104),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨Z1280,(R (R Z5274 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2354,(R Z6683 u108 108),Z2354,Z2354⟩,⟨Z3085,(R (R Z7662 u92 92) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z529 15),Z4306,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z5472 u36 36) u100 100),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2542 49),Z7034,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z761 15),Z4648,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5765 u36 36) u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2727 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1059,(R (R Z5151 u36 36) u100 100),Z1059,Z1059⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6178 u24 24) u88 88),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4012 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,Z5320,Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z6901,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3127 63),Z7757,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4470,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5634,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2574 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4764,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R (R Z5782 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2777 u38 38),Z7290,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z5188,Z1109,Z1109⟩,⟨(R Z2236 u108 108),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2995 90),(R (R Z7543 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4150 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1447,(R (R Z5375 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6931,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z7839,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4530,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),Z5703,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),(R Z7133 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3318⟩,⟨⟨Z913,Z4836,Z913,Z913⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨(R u102 Z2799 102),(R (R Z7318 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3594⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3842,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1179 u88 88),Z5240,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2304,(R Z6479 u92 92),Z2304,Z2304⟩,⟨(R u63 Z3024 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4226,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5414,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2524 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u94 Z3222 94)⟩,⟨⟨(R u15 Z735 15),(R (R Z4577 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,Z5735,Z1886,Z1886⟩,⟨Z2682,(R Z7183 u108 108),Z2682,Z2682⟩,Z3376⟩,⟨⟨Z967,Z4890,Z967,Z967⟩,⟨Z2131,Z5994,Z2131,Z2131⟩,⟨(R u127 Z2847 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,Z5060,Z974,Z974⟩,⟨Z2137,Z6043,Z2137,Z2137⟩,⟨Z2860,(R (R Z7408 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2328,Z6555,Z2328,Z2328⟩,⟨(R u127 Z3049 127),(R Z7576 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5458,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2529 113),(R (R Z6977 u92 92) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z4584 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z5743,Z1897,Z1897⟩,⟨(R Z2694 u100 100),Z7192,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5117 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨(R u49 Z2921 49),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3886,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5297,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2364,(R (R Z6750 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3092,(R Z7676 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4331 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5588 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z7047 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4664,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5770 u36 36) u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2739 113),Z7251,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5156 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2193,Z6218,Z2193,Z2193⟩,⟨Z2976,(R (R Z7525 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),Z4030,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1389 u92 92),Z5345,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2389 102),Z6914,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3151 127),Z7765,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4494,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5657,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2594,Z2594⟩,(R u127 Z3291 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4780,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R (R Z5787 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2783,Z7303,Z2783,Z2783⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1122 94),(R (R Z5198 u36 36) u100 100),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2243,(R (R Z6371 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3003,(R (R Z7554 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z380,Z4170,Z380,Z380⟩,⟨(R Z1470 u30 30),(R (R Z5380 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2476 u40 40),Z6943,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R Z3199 u30 30)⟩,⟨⟨Z693,Z4549,Z693,Z693⟩,⟨(R Z1786 u36 36),(R (R Z5713 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z7159 u74 74),Z2647,Z2647⟩,Z3324⟩,⟨⟨Z940,Z4857,Z940,Z940⟩,⟨Z2107,Z5865,Z2107,Z2107⟩,⟨(R u63 Z2814 63),(R Z7339 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,Z5067,Z984,Z984⟩,⟨Z2141,Z6063,Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z7419,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),Z5264,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,(R Z6611 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3057 127),Z7630,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4282,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u94 Z1536 94),(R (R Z5465 u36 36) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2533 113),(R Z6996 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z5748,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2699 u100 100),(R (R Z7205 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5141,Z1038,Z1038⟩,⟨Z2157,(R Z6131 u74 74),Z2157,Z2157⟩,⟨(R u113 Z2940 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3946,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨Z2375,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2375,Z2375⟩,⟨Z3108,(R Z7683 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),Z4422,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5609 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4710,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5775 u36 36) u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2750,Z7255,Z2750,Z2750⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5174,Z1075,Z1075⟩,⟨Z2204,Z6255,Z2204,Z2204⟩,⟨(R Z2987 u26 26),(R (R Z7529 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,(R (R Z5363 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6919,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),(R Z7771 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4513 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5668 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R Z7101 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z886 u26 26),Z4788,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 Z2064 104),Z5822,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2791 102),(R (R Z7310 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3561⟩⟩,⟨⟨⟨Z147,Z3827,Z147,Z147⟩,⟨(R Z1151 u24 24),Z5204,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2263 u36 36),(R (R Z6386 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u90 Z3007 90),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u104 Z397 104),Z4186,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 Z1479 94),Z5399,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2503 u108 108),(R (R Z6949 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3209⟩,⟨⟨(R u94 Z711 94),(R (R Z4560 u36 36) u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,⟨Z2660,(R (R Z7165 u74 74) u108 108),Z2660,Z2660⟩,Z3328⟩,⟨⟨Z950,(R (R Z4864 u36 36) u100 100),Z950,Z950⟩,⟨Z2113,Z5871,Z2113,Z2113⟩,⟨(R u63 Z2824 63),Z7376,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),Z5072,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2145,Z6077,Z2145,Z2145⟩,⟨(R u104 Z2891 104),Z7475,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z249,Z3877,Z249,Z249⟩,⟨(R u90 Z1268 90),(R (R Z5271 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2349,Z6658,Z2349,Z2349⟩,⟨Z3068,(R Z7651 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4294,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u94 Z1540 94),(R (R Z5469 u36 36) u100 100),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2537 113),(R Z7004 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z757 79),Z4630,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R (R Z5762 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1052,Z5147,Z1052,Z1052⟩,⟨Z2179,(R Z6155 u74 74),Z2179,Z2179⟩,⟨(R u113 Z2952 113),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z294,Z3998,Z294,Z294⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨Z2380,(R Z6888 u74 74),Z2380,Z2380⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7743 u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4444,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5614 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2571 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z794 79),Z4730,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R (R Z5779 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2768,(R Z7283 u108 108),Z2768,Z2768⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,Z5185,Z1086,Z1086⟩,⟨Z2229,Z6299,Z2229,Z2229⟩,⟨(R Z2991 u26 26),(R (R Z7540 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5369,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6927 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7835 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4522,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5694,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z7114 u74 74) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u90 Z901 90),(R (R Z4803 u36 36) u100 100),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u104 Z2076 104),Z5843,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2795 102),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3587⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3831,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1168,Z5216,Z1168,Z1168⟩,⟨Z2295,(R (R Z6395 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u90 Z3011 90),(R (R Z7562 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4214 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨(R u49 Z2513 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u15 Z731 15),(R (R Z4572 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),Z5731,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2671 u36 36),(R Z7170 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3372⟩,⟨⟨Z964,Z4879,Z964,Z964⟩,⟨Z2122,(R (R Z5974 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u127 Z2840 127),Z7392,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5087,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2149,Z6087,Z2149,Z2149⟩,⟨(R Z2907 u88 88),(R (R Z7491 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1287,(R (R Z5275 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2355,Z6695,Z2355,Z2355⟩,⟨Z3086,(R Z7665 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4308,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5486,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2543 49),(R Z7037 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z762 15),Z4652,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5766 u36 36) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2731 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R (R Z5152 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2187 u74 74),(R (R Z6179 u24 24) u88 88),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2958 113),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1367,Z5323,Z1367,Z1367⟩,⟨Z2384,Z6902,Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z7758,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R (R Z4474 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1657 u88 88) u92 92),Z5636,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2575 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4771,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5783 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2778 u38 38),Z7292,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1110 94),Z5189,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2237 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,(R (R Z7544 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4152 u36 36) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5376 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3185,(R Z7843 u108 108),Z3185,Z3185⟩⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨(R u102 Z1755 102),(R (R Z5709 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),(R Z7134 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3319⟩,⟨⟨Z917,(R (R Z4839 u36 36) u100 100),Z917,Z917⟩,⟨Z2090,Z5850,Z2090,Z2090⟩,⟨Z2801,(R (R Z7319 u24 24) u88 88),Z2801,Z2801⟩,Z3595⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3847,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1180 u88 88),Z5243,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2317,(R Z6487 u92 92),Z2317,Z2317⟩,⟨(R u63 Z3025 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4227,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1528 94),(R (R Z5433 u36 36) u100 100),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2525 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u15 Z737 15),(R (R Z4578 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),Z5736,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2684,Z7184,Z2684,Z2684⟩,Z3378⟩,⟨⟨Z969,Z4894,Z969,Z969⟩,⟨Z2133,Z5999,Z2133,Z2133⟩,⟨(R u127 Z2849 127),(R (R Z7401 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,Z5062,Z978,Z978⟩,⟨Z2138,(R (R Z6046 u24 24) u88 88),Z2138,Z2138⟩,⟨Z2870,(R (R Z7409 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1256 u26 26),Z5256,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,Z6559,Z2329,Z2329⟩,⟨(R u127 Z3050 127),Z7591,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4270,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5461,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2530 113),(R Z6978 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z4585 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),Z5744,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),Z7199,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5125,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2154,(R Z6103 u74 74),Z2154,Z2154⟩,⟨(R u49 Z2927 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3895,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5299,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2367,Z6754,Z2367,Z2367⟩,⟨Z3094,(R Z7677 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4332 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5598 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z7048 u74 74) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z786 79),Z4670,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5771 u36 36) u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2743 113),(R Z7252 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1071,Z5165,Z1071,Z1071⟩,⟨Z2197,Z6219,Z2197,Z2197⟩,⟨Z2977,(R (R (R Z7526 u24 24) u88 88) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u92 92),Z5348,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2390,Z6915,Z2390,Z2390⟩,⟨(R u127 Z3152 127),Z7766,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4498,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5665 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4782,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5788 u36 36) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2787 102),Z7305,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1125 u88 88),Z5201,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2245,(R (R (R Z6381 u24 24) u88 88) u108 108),Z2245,Z2245⟩,⟨(R u90 Z3004 90),(R (R Z7555 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u104 Z386 104),Z4174,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1471 u30 30),(R (R Z5381 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2477,Z6944,Z2477,Z2477⟩,(R Z3200 u30 30)⟩,⟨⟨(R Z694 u30 30),Z4550,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1787 u36 36),(R (R Z5714 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z7161 u74 74),Z2652,Z2652⟩,Z3325⟩,⟨⟨Z941,Z4858,Z941,Z941⟩,⟨Z2108,Z5868,Z2108,Z2108⟩,⟨(R u63 Z2815 63),(R Z7341 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5068,Z985,Z985⟩,⟨Z2142,Z6066,Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7426 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),Z5267,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z6615,Z2345,Z2345⟩,⟨(R u127 Z3061 127),(R Z7646 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4286,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R Z5466 u36 36) u100 100),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2534 113),Z6998,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z751 79),Z4622,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),Z5749,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,(R (R Z7206 u24 24) u88 88),Z2700,Z2700⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z1046,Z5143,Z1046,Z1046⟩,⟨Z2159,(R Z6139 u74 74),Z2159,Z2159⟩,⟨(R u113 Z2943 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3978,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1349,Z5306,Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R (R Z6803 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3119 u92 92),(R Z7684 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4426,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5610 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R Z7060 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3264⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4714,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5776 u36 36) u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2753,Z7256,Z2753,Z2753⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3769,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1076,Z5175,Z1076,Z1076⟩,⟨Z2210,Z6263,Z2210,Z2210⟩,⟨(R Z2988 u26 26),(R (R Z7530 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4126,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,Z5365,Z1401,Z1401⟩,⟨Z2397,Z6922,Z2397,Z2397⟩,⟨(R u127 Z3163 127),(R Z7787 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4514 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5669 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7108 u74 74) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z887,(R (R Z4789 u36 36) u100 100),Z887,Z887⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5824,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2792,(R (R Z7311 u24 24) u88 88),Z2792,Z2792⟩,Z3575⟩⟩,⟨⟨⟨Z153,Z3828,Z153,Z153⟩,⟨(R Z1153 u24 24),Z5206,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z6387 u24 24) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3008,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R Z400 u88 88),Z4188,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1480 94),Z5402,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2509 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u94 Z3210 94)⟩,⟨⟨(R Z719 u74 74),(R (R Z4564 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1808,Z5726,Z1808,Z1808⟩,⟨Z2665,(R (R Z7166 u74 74) u108 108),Z2665,Z2665⟩,Z3351⟩,⟨⟨Z952,(R (R Z4865 u36 36) u100 100),Z952,Z952⟩,⟨Z2115,Z5872,Z2115,Z2115⟩,⟨(R u63 Z2826 63),Z7386,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R Z5078 u36 36) u100 100),Z999,Z999⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨(R u104 Z2897 104),Z7484,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,⟨(R u90 Z1271 90),(R (R Z5272 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,(R Z6675 u108 108),Z2351,Z2351⟩,⟨Z3071,(R Z7652 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z512,Z4298,Z512,Z512⟩,⟨(R u94 Z1542 94),(R (R Z5470 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2538 113),Z7023,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z758,Z4634,Z758,Z758⟩,⟨Z1923,(R (R Z5763 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2717 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z5149 u36 36) u100 100),Z1053,Z1053⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6159 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2953 113),(R (R (R (R Z7507 u24 24) u88 88) u92 92) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1357,Z5316,Z1357,Z1357⟩,⟨Z2381,(R Z6891 u74 74),Z2381,Z2381⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7754 u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4450,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5615 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z811,(R (R Z4758 u36 36) u100 100),Z811,Z811⟩,⟨Z1989,(R (R Z5780 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2774 u38 38),(R Z7284 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨Z2230,(R Z6303 u92 92),Z2230,Z2230⟩,⟨Z2992,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,⟨(R (R Z1418 u12 12) u26 26),Z5370,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6929,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R Z7836 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4526,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5699,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z7131 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3316⟩,⟨⟨(R u90 Z904 90),Z4811,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5846,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2796 102),(R (R Z7316 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3832,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1176 u88 88),Z5235,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R (R Z6399 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3012,(R (R Z7563 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4216 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,Z5412,Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u15 Z732 15),(R (R Z4574 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),Z5733,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z7173,Z2678,Z2678⟩,Z3373⟩,⟨⟨Z965,Z4881,Z965,Z965⟩,⟨Z2125,Z5990,Z2125,Z2125⟩,⟨(R u127 Z2841 127),Z7395,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5091,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2150,Z6091,Z2150,Z2150⟩,⟨(R u49 Z2914 49),(R (R Z7492 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3882,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5276 u36 36) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2358,Z6703,Z2358,Z2358⟩,⟨Z3087,(R Z7666 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4310,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1546 94),Z5490,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2544 49),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z766 15),Z4654,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5767 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2732 113),(R (R Z7233 u92 92) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R (R Z5153 u36 36) u100 100),Z1064,Z1064⟩,⟨(R (R Z2188 u74 74) u108 108),Z6195,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2965,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4022,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,Z5326,Z1381,Z1381⟩,⟨(R u102 Z2385 102),(R (R Z6903 u24 24) u88 88),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3136 63),(R Z7761 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4476 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨(R u113 Z2576 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4773,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z5784 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2779 u38 38),(R (R Z7293 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1111 94),Z5192,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2238 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z7545 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4158,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5377 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6933,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3191,(R Z7848 u108 108),Z3191,Z3191⟩⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨(R Z1762 u100 100),(R (R Z5710 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),(R Z7135 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3320⟩,⟨⟨Z922,(R (R Z4849 u36 36) u100 100),Z922,Z922⟩,⟨Z2093,Z5857,Z2093,Z2093⟩,⟨Z2806,Z7324,Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,⟨Z1181,Z5246,Z1181,Z1181⟩,⟨Z2318,Z6539,Z2318,Z2318⟩,⟨(R u63 Z3036 63),(R Z7570 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4238,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1529 94),(R (R Z5444 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2526 113),Z6961,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3224⟩,⟨⟨(R u15 Z741 15),(R (R Z4579 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),Z5737,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2686,Z7186,Z2686,Z2686⟩,Z3380⟩,⟨⟨Z970,Z4898,Z970,Z970⟩,⟨Z2134,Z6022,Z2134,Z2134⟩,⟨(R u127 Z2850 127),(R (R Z7403 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z5063 u36 36) u100 100),Z979,Z979⟩,⟨Z2139,(R (R Z6047 u24 24) u88 88),Z2139,Z2139⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7410 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R (R Z5258 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6563,Z2342,Z2342⟩,⟨(R u127 Z3051 127),(R Z7625 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z466,(R (R Z4274 u36 36) u100 100),Z466,Z466⟩,⟨(R u94 Z1534 94),Z5462,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2531 113),(R Z6980 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z4586 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z5746,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),(R (R Z7202 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5128 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2155,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2155,Z2155⟩,⟨(R u49 Z2932 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3911,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1341,Z5300,Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R (R Z6765 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3096,(R (R Z7680 u92 92) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),Z4340,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5601,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7049 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z788 79),Z4694,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5772 u36 36) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2744 113),Z7253,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z5168,Z1072,Z1072⟩,⟨Z2198,Z6235,Z2198,Z2198⟩,⟨Z2982,(R (R Z7527 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1392 u92 92),Z5350,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2391 102),Z6917,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3153 127),Z7767,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5666 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z864,Z4784,Z864,Z864⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5819,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2789 102),(R (R Z7307 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z2248,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2248,Z2248⟩,⟨Z3005,(R (R Z7556 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z390,Z4178,Z390,Z390⟩,⟨Z1473,Z5390,Z1473,Z1473⟩,⟨(R Z2478 u40 40),(R (R Z6946 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R Z3201 u30 30)⟩,⟨⟨(R Z695 u30 30),Z4551,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1788 u36 36),(R (R Z5715 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2654,(R Z7162 u74 74),Z2654,Z2654⟩,Z3326⟩,⟨⟨Z948,(R (R Z4861 u36 36) u100 100),Z948,Z948⟩,⟨Z2110,Z5869,Z2110,Z2110⟩,⟨(R u63 Z2820 63),Z7360,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z5069,Z986,Z986⟩,⟨Z2143,Z6070,Z2143,Z2143⟩,⟨Z2886,(R Z7432 u92 92),Z2886,Z2886⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u90 Z1265 90),(R (R Z5269 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6619,Z2347,Z2347⟩,⟨(R u127 Z3062 127),(R (R Z7647 u92 92) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4288,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5467 u36 36) u100 100),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2535 113),Z6999,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z752 79),Z4624,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1907 102),Z5751,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2705 49),(R (R Z7207 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1048,Z5144,Z1048,Z1048⟩,⟨Z2168,(R Z6147 u74 74),Z2168,Z2168⟩,⟨(R u113 Z2946 113),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3982,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1350,Z5308,Z1350,Z1350⟩,⟨Z2377,(R Z6885 u74 74),Z2377,Z2377⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7685 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R Z4430 u36 36) u100 100),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5611 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z7065 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z792 79),Z4718,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1969 102),(R (R Z5777 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2755,(R Z7278 u108 108),Z2755,Z2755⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨Z1082,Z5177,Z1082,Z1082⟩,⟨Z2211,(R (R Z6294 u24 24) u88 88),Z2211,Z2211⟩,⟨(R Z2989 u26 26),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4128,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z5366,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6924,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7789 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4515 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5670 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R (R Z7112 u74 74) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z888 u26 26),Z4795,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5827,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2793 102),(R (R Z7312 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3829,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),Z5207,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6390 u24 24) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u90 Z3009 90),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,Z4190,Z406,Z406⟩,⟨(R u94 Z1481 94),Z5404,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2510 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u94 Z3212 94)⟩,⟨⟨(R u15 Z726 15),(R (R Z4566 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5729,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2669,(R Z7168 u74 74),Z2669,Z2669⟩,Z3357⟩,⟨⟨Z960,(R (R Z4866 u36 36) u100 100),Z960,Z960⟩,⟨Z2116,Z5954,Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R Z7389 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z5083,Z1006,Z1006⟩,⟨Z2147,Z6079,Z2147,Z2147⟩,⟨(R u104 Z2899 104),Z7486,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨Z1273,(R (R Z5273 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2352,(R Z6679 u108 108),Z2352,Z2352⟩,⟨Z3079,(R Z7656 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z524 15),Z4302,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5471 u36 36) u100 100),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2540 113),Z7025,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z760 15),Z4646,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5764 u36 36) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2719 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1057,(R (R Z5150 u36 36) u100 100),Z1057,Z1057⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6163 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2955 113),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4006,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1361,(R (R Z5317 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u102 Z2382 102),(R Z6898 u74 74),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3124,Z7755,Z3124,Z3124⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4466,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R Z1629 u30 30),(R (R Z5616 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2573 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4761,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,(R (R Z5781 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2776 u38 38),Z7287,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1107 94),Z5187,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2235,Z6311,Z2235,Z2235⟩,⟨Z2994,(R (R Z7542 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨(R (R Z1420 u12 12) u26 26),Z5371,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6930,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z7838,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4529,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),Z5700,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3317⟩,⟨⟨(R u90 Z905 90),(R (R Z4828 u36 36) u100 100),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2083,Z5847,Z2083,Z2083⟩,⟨(R u102 Z2798 102),(R (R Z7317 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3835,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1177 u88 88),(R (R Z5237 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2303,Z6435,Z2303,Z2303⟩,⟨Z3018,(R (R Z7564 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z4225,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1499,Z5413,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u15 Z734 15),(R (R Z4576 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,Z5734,Z1871,Z1871⟩,⟨Z2680,(R (R Z7174 u24 24) u88 88),Z2680,Z2680⟩,Z3375⟩,⟨⟨Z966,Z4885,Z966,Z966⟩,⟨Z2130,Z5991,Z2130,Z2130⟩,⟨(R u127 Z2846 127),(R (R Z7398 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1019 u88 88),(R (R Z5092 u36 36) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨(R u49 Z2917 49),(R (R Z7493 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z275,Z3884,Z275,Z275⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5294,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2360,(R Z6731 u74 74),Z2360,Z2360⟩,⟨Z3089,(R (R Z7673 u92 92) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4329 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1550 94),Z5495,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2545 49),(R Z7040 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z767 15),Z4658,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1956 102),(R (R Z5768 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2733 113),(R Z7234 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z5154 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨Z2966,(R (R Z7522 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),Z4024,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1382,Z5341,Z1382,Z1382⟩,⟨Z2386,(R Z6905 u92 92),Z2386,Z2386⟩,⟨(R u63 Z3137 63),(R Z7762 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4774 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5785 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2781,Z7294,Z2781,Z2781⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1119 94),Z5195,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2240 u108 108),(R (R Z6367 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3001 90),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4160,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1468 u30 30),(R (R Z5378 u36 36) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2454,(R Z6934 u92 92),Z2454,Z2454⟩,⟨Z3194,Z7852,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4542,Z689,Z689⟩,⟨Z1765,(R (R Z5711 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z7136 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3321⟩,⟨⟨Z937,Z4852,Z937,Z937⟩,⟨Z2102,Z5863,Z2102,Z2102⟩,⟨(R u63 Z2808 63),Z7330,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2319,Z6547,Z2319,Z2319⟩,⟨(R u63 Z3037 63),(R (R Z7573 u92 92) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4246,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1530 94),(R (R Z5454 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2527 113),(R Z6966 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5740,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2688,(R (R Z7188 u24 24) u88 88),Z2688,Z2688⟩,Z3392⟩,⟨⟨Z972,Z4899,Z972,Z972⟩,⟨Z2135,(R Z6031 u74 74),Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26030 ok26030)
