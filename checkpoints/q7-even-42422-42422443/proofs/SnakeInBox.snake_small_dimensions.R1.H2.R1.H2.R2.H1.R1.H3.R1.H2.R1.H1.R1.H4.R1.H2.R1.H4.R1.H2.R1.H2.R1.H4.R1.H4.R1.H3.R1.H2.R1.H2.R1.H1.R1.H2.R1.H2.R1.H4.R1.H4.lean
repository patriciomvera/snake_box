import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s39988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 8559955859918876213260) (lf 90117)) (node (lf 1400995) (lf 963865988708352046) (lf 8117450195821876772914) (lf 1400995)) (node (lf 68723570745373) (lf 7084333436405832597532) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 747678908379611156) (lf 7315693605) (lf 7315693605))) (node (node (lf 92368171745412) (lf 3293511) (lf 765693303332306964) (lf 92368171745412)) (node (lf 129205167055019) (lf 1135024764781297750) (lf 8707755023276515573828) (lf 129205167055019)) (node (lf 7047012361) (lf 9150539916047970631720) (lf 7047012361) (lf 7047012361)) (node (lf 139104127590573) (lf 972882534281707562) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3539321) (lf 8560235087493820203028) (lf 14161240211)) (node (lf 7583834157) (lf 963865983540641808) (lf 7583834157) (lf 7583834157)) (node (lf 14832804051) (lf 7822284274044454305838) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445145505848) (lf 1044946171204460618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569869) (lf 774708756574732316) (lf 1044943972181000228) (lf 51131384569869)) (node (lf 35737953558569) (lf 94563234840600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 138546787516494) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 7305676339897124077576) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3260711) (lf 8560036924712169029644) (lf 1204363)) (node (lf 100617059360903) (lf 107214598438966) (lf 8117414170323392626744) (lf 100617059360903)) (node (lf 532543) (lf 9150449837458353291292) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 990896931314827284) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3162451) (lf 8117315071340380995604) (lf 13624270987)) (node (lf 4094009381) (lf 100059182202896) (lf 8560262136579375169606) (lf 4094009381)) (node (lf 1941707) (lf 7084369473998944649260) (lf 1941707) (lf 1941707)) (node (lf 1990771) (lf 1062954527366152242) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 3539327) (lf 1044926379994693668) (lf 116558232961156)) (node (lf 133603213631667) (lf 102262098051088) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 864791191529979958) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956054201) (lf 1062970471157170268) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121508719763613) (lf 981891931620196380) (lf 8560090982201348735014) (lf 121508719763613)) (node (lf 106115288719529) (lf 100060793061400) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 747672311309844488) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 7305739390291907379208) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 57727112241161) (lf 954870336271843392) (lf 7969903268128231079992) (lf 57727112241161)) (node (lf 9445602264933595545760) (lf 774711500119310376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080093924) (lf 108858027065380) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 3178845) (lf 7969822183543728963604) (lf 95118293049477)) (node (lf 129753983303820) (lf 954848888546885648) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026183699) (lf 8043645201829859950636) (lf 63228026183699) (lf 63228026183699)) (node (lf 16711983317) (lf 909830485197799484) (lf 16711983317) (lf 16711983317))) (node (node (lf 48929945329673) (lf 107215269134352) (lf 945853783786012708) (lf 48929945329673)) (node (lf 4093943829) (lf 116555749425168) (lf 4093943829) (lf 4093943829)) (node (lf 1108003719927611542) (lf 9298023806540972556346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846119099) (lf 666607514057605128) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 92369916395560) (lf 7453313361573549899818) (lf 221199)) (node (lf 103916399648939) (lf 117653516173336) (lf 103916399648939) (lf 103916399648939)) (node (lf 2105561) (lf 1044940126038065160) (lf 2105561) (lf 2105561)) (node (lf 3285391) (lf 7748515291257270468616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 7969876222341210996748) (lf 11208351879)) (node (lf 127555698237606) (lf 119857706909774) (lf 7969885255928744820796) (lf 127555698237606)) (node (lf 1630279) (lf 819747498674798632) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 860290894061338662) (lf 16040943819) (lf 16040943819))) (node (node (lf 2214731789) (lf 3195245) (lf 8117450179329202356244) (lf 2214731789)) (node (lf 1071961176664227982) (lf 1134999473395925008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 6863008546213539004462) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 1062957271447494724) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 95668450738200) (lf 945859281344233508) (lf 10537361555)) (node (lf 101717107859607) (lf 1134992876326060056) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221012) (lf 9150539929242110165056) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067180221) (lf 828737101985251336) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 981879287706239020) (lf 6936804531906789441586) (lf 1318945)) (node (lf 68723839311931) (lf 6346436651858344083484) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 891789698409218060) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8560235080896750436360) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 801717702841630732) (lf 155655)) (node (lf 1368103) (lf 1116988376039227438) (lf 8560181060790966075442) (lf 1368103)) (node (lf 103916399599773) (lf 783712104586002460) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241477) (lf 860288693830090772) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3490121) (lf 882786895388770324) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1135026963804553306) (lf 8117513256112264724548) (lf 8633913990596238000266)) (node (lf 7047159817) (lf 1116985074618597416) (lf 7047159817) (lf 7047159817)) (node (lf 1957999) (lf 1044928579018416170) (lf 1957999) (lf 1957999))) (node (node (lf 1946361877) (lf 3391869) (lf 8707836061681529323540) (lf 1946361877)) (node (lf 7583637521) (lf 1135002771930857488) (lf 7583637521) (lf 7583637521)) (node (lf 121510599237829) (lf 9150449847353957941294) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 990907373118521426) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663780156267462668) (lf 878301993364799516) (lf 990902974870536228) (lf 85837127663780156267462668)) (node (lf 66524279136297) (lf 94565516541976) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 1135023662652325972) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 8707628889501600137224) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3195179) (lf 7231889365801174908940) (lf 1597587)) (node (lf 8486322024707362447522) (lf 878307492936286266) (lf 7453367412465659838520) (lf 8486322024707362447522)) (node (lf 1581247) (lf 1116978477548552220) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 8707628896098669903892) (lf 7453250302387237781643)) (node (lf 7315365933) (lf 116553869885456) (lf 8707908146763358076998) (lf 7315365933)) (node (lf 1613965) (lf 8043600165833586163756) (lf 1613965) (lf 1613965)) (node (lf 1990867) (lf 891817741928415288) (lf 1990867) (lf 1990867))) (node (node (lf 3691192343) (lf 107212852920336) (lf 882798990016725028) (lf 3691192343)) (node (lf 1089971177395601554) (lf 954868679756480528) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038389123694614) (lf 954863184077553718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615723) (lf 5460866824533992112136) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 7231970444888118886438) (lf 121508719730829)) (node (lf 105565532897448) (lf 1116992771199516696) (lf 105565532897448) (lf 105565532897448)) (node (lf 14832803997) (lf 846751503112175624) (lf 14832803997) (lf 14832803997)) (node (lf 17249050873) (lf 8117396129536604045320) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 8117396131735627300876) (lf 10000375941)) (node (lf 31338833158153) (lf 981891934036115520) (lf 8117513249515194957880) (lf 31338833158153)) (node (lf 565315) (lf 774711502401011752) (lf 565315) (lf 565315)) (node (lf 136355080093864) (lf 115455096930340) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 774704907278172292) (lf 3293533) (lf 7231970434992514236436) (lf 774704907278172292)) (node (lf 1433647) (lf 1134992876326060048) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 94565516820524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110080724) (lf 990895278490615868) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 84626873552489231146975240) (lf 117658683621392) (lf 846777889042399268) (lf 84626873552489231146975240)) (node (lf 1387139474911428628) (lf 1135024762163740688) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 48934106603545) (lf 9150548933142830039098) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727732019261) (lf 6936642379230459625480) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614215221262) (lf 783720904101576748) (lf 8560136020396645777450) (lf 86441664369572614215221262)) (node (lf 138001394393259) (lf 138546787237912) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 860268902083624972) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 8707745983091911983112) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8560181039900245147660) (lf 13356032135)) (node (lf 127555698237576) (lf 138551552344142) (lf 8117477222917199183932) (lf 127555698237576)) (node (lf 6912925767) (lf 837761897184313384) (lf 6912925767) (lf 6912925767)) (node (lf 15772246187) (lf 945847187588923430) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3285391) (lf 7748524305053594992660) (lf 3422724115)) (node (lf 3154485265) (lf 864785690750451728) (lf 3154485265) (lf 3154485265)) (node (lf 48933972369477) (lf 8043600166933097791534) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 972886383981690950) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 105564055535640) (lf 1062952873400696868) (lf 12550627475)) (node (lf 135801968418983) (lf 837761893560287256) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 9150566950839874437184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 972852292208590856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214797329) (lf 94565516730412) (lf 7969822200036403380274) (lf 2214797329)) (node (lf 33539064438813) (lf 7822176177757792567324) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 8560280116893024223240) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 891789696731217932) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 864791194952532022) (lf 8707836078174203740210) (lf 88859811120685952419553314)) (node (lf 139101174472877) (lf 9150404801462079504412) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3260747) (lf 972858889278357524) (lf 2885902347)) (node (lf 4094009387) (lf 136352529055856) (lf 8707836088069808390212) (lf 4094009387)) (node (lf 12175256455500754599946) (lf 6862972516317008347180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 882810542271004722) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704458261) (lf 3506557) (lf 765703198936973348) (lf 5704458261)) (node (lf 11216124825265393434640) (lf 954863182198259728) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311307415701) (lf 9150539919346505515054) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018089) (lf 990910678095855704) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 878307490923020316) (lf 1044953867785797668) (lf 121506572230805)) (node (lf 8120705081) (lf 837765192095219736) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 9298276025712291807322) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 7453286321284087955464) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 8707628891700623392780) (lf 1409359877)) (node (lf 1384489) (lf 963872585778118714) (lf 8560172056890246201400) (lf 1384489)) (node (lf 1581121) (lf 9150566931048665137180) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 105015306240036) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957921293) (lf 3408215) (lf 7969795161945964691476) (lf 24740957921293)) (node (lf 59926403915789) (lf 136347495104528) (lf 8707854113463434182744) (lf 59926403915789)) (node (lf 15906611397) (lf 7084387488397454164012) (lf 15906611397) (lf 15906611397)) (node (lf 16846315731) (lf 972882535221231672) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 107213926793232) (lf 990885382684229668) (lf 5838921751)) (node (lf 3825623077) (lf 1116998268757737488) (lf 3825623077) (lf 3825623077)) (node (lf 135804250415303) (lf 1116992771199991862) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 6789032397843495747592) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939724) (lf 819747502097350696) (lf 8707745999584586399782) (lf 8117414157133615939724)) (node (lf 1116998273120780456) (lf 963872580610506776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353237) (lf 891787499385962504) (lf 16980353237) (lf 16980353237)) (node (lf 17249018049) (lf 7305757404690416893960) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3424567) (lf 7305757406889440149516) (lf 1105927)) (node (lf 7046897705) (lf 107215269527616) (lf 8707836081472738623544) (lf 7046897705)) (node (lf 1614019) (lf 6862972514117985091624) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 120952655151140) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154239499) (lf 3162467) (lf 7969840197942238478356) (lf 3154239499)) (node (lf 91277957943849737030778894) (lf 837761893560287248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211795902611) (lf 9150539918246993887276) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 909834883244310596) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 13087146000) (lf 945857082320945188) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 138546787516432) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 1135009369001164858) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553852) (lf 7748299118475156291592) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1564833) (lf 878304193461829676) (lf 8707746001783609655338) (lf 1564833)) (node (lf 7010609527555859234970) (lf 117655261069336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 860278797688422412) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 8117459179931387346952) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1140924421) (lf 3227973) (lf 7969939272735994298380) (lf 1140924421)) (node (lf 90068884532267570048622626) (lf 116561319690324) (lf 8560262131081817030716) (lf 90068884532267570048622626)) (node (lf 117661100425350) (lf 8043645199630836695080) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429734148749317144620) (lf 1044926379995160614) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570453523) (lf 3252619) (lf 8707754996888236507156) (lf 5570453523)) (node (lf 7583686697) (lf 981879282806915088) (lf 7583686697) (lf 7583686697)) (node (lf 46734814781461) (lf 7084387489496965791790) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1044943972181205062) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 117658683621400) (lf 972885277557686308) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 963862685005709336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 981901273039798350) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 6789149491433807593480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329821) (lf 1135001675037114412) (lf 7231970451485188653106) (lf 12953329821)) (node (lf 4362575901) (lf 6715389547731715719196) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 990868890211549196) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 6789068428839538032652) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 990868890009763852) (lf 1138823)) (node (lf 96218610196615) (lf 954870335600754742) (lf 7231970454783723536440) (lf 96218610196615)) (node (lf 1135012671898730668) (lf 9150422815860589019164) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6912794663) (lf 945860935041040404) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3440975) (lf 6789149498030877360148) (lf 10403029131)) (node (lf 24741897609229) (lf 85763786211344) (lf 8560199086184591867974) (lf 24741897609229)) (node (lf 14698504331) (lf 8043564137036567134252) (lf 14698504331) (lf 14698504331)) (node (lf 7584211053) (lf 909832140035276850) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670533) (lf 3408255) (lf 909818389160312868) (lf 117108525670533)) (node (lf 3959840787) (lf 1116992771199516688) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 1116988373153480750) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 1062968272133914712) (lf 16712016057) (lf 16712016057))) (node (node (lf 88521223348365) (lf 954870333855924252) (lf 1062977062656868388) (lf 88521223348365)) (node (lf 35737953443865) (lf 95665028186136) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 860268901815189512) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 8560090965708674318344) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 8560090967907697573900) (lf 2483134469)) (node (lf 3825541159) (lf 107214866874426) (lf 7969885253729721565240) (lf 3825541159)) (node (lf 106115557171361) (lf 6420241649148895789096) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032745) (lf 103360468844580) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887652997286160605188) (lf 3539287) (lf 7231952420594004721684) (lf 9887652997286160605188)) (node (lf 130303739125901) (lf 783712100156669968) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 9297996777246626889772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712098005) (lf 882810542942093372) (lf 16712098005) (lf 16712098005))) (node (node (lf 14429642887) (lf 107214597963792) (lf 846774590507466788) (lf 14429642887)) (node (lf 3422855189) (lf 119852807864336) (lf 3422855189) (lf 3422855189)) (node (lf 1108004270019068102) (lf 7822284280641524072506) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315739) (lf 7969624018563054534664) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 92369916117032) (lf 8707908129171172032550) (lf 270359)) (node (lf 94902964506261946789871642) (lf 963875879145439256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 972882532000006152) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 8117414143935113560072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 8707709956493916209164) (lf 9597689991)) (node (lf 128105521160359) (lf 1135014321366990912) (lf 7969876248729490063420) (lf 128105521160359)) (node (lf 1613893) (lf 9150368779262130241576) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 129755190755364) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3228009) (lf 7305793440084505690132) (lf 95667109314694)) (node (lf 131403384938639) (lf 963862685005709328) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 9150566939844758159404) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 990899676537126980) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 138551552344080) (lf 1062950674377408548) (lf 6107144219)) (node (lf 93696104730989123407757334) (lf 783712100156669976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 981890277923471424) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498287898684) (lf 8707529810309797806088) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1237135) (lf 107213927071788) (lf 8707773023381373927466) (lf 1237135)) (node (lf 9224227823600260169882) (lf 1117012562409111576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 860288693293219852) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 8560199052099731406856) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 8560280119092047478796) (lf 2751668233)) (node (lf 96218878664843) (lf 981902379597906006) (lf 8707908141265799938108) (lf 96218878664843)) (node (lf 7047012421) (lf 954855485617061928) (lf 7047012421) (lf 7047012421)) (node (lf 16980484331) (lf 882810541734133802) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3424633) (lf 8560199058696801173524) (lf 14161191059)) (node (lf 4362444841) (lf 819750793317302288) (lf 4362444841) (lf 4362444841)) (node (lf 51132995510293) (lf 837765195719196718) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417176) (lf 972888583004946506) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51129505521677) (lf 13087146008) (lf 909835981346619428) (lf 51129505521677)) (node (lf 4362543159) (lf 783720896249823256) (lf 4362543159) (lf 4362543159)) (node (lf 990912328639266970) (lf 1117010363385823310) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056879) (lf 8707610875103090622472) (lf 1056879) (lf 1056879))) (node (node (lf 319523) (lf 864786796906020910) (lf 7305793456577180106802) (lf 319523)) (node (lf 68723839311901) (lf 9150359765465805717532) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1062926485121916940) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7453151215494289850380) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 8707529812508821061644) (lf 155653)) (node (lf 1466531) (lf 981880387217866798) (lf 8560172053591711318066) (lf 1466531)) (node (lf 106115557187757) (lf 7822203199355556839452) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778560549) (lf 860280997248581652) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368171745412) (lf 3342663) (lf 801722100888141844) (lf 92368171745412)) (node (lf 6862972516324592599178) (lf 119857707090010) (lf 7969903274725300846660) (lf 6862972516324592599178)) (node (lf 7047159877) (lf 963862686750916648) (lf 7047159877) (lf 7047159877)) (node (lf 15906676909) (lf 990896932791222314) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161436819) (lf 3187075) (lf 8707809040083765051412) (lf 14161436819)) (node (lf 7583670289) (lf 981880382318559248) (lf 7583670289) (lf 7583670289)) (node (lf 14295916741) (lf 7896071250339426730030) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070709319761976) (lf 1062960575552520266) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85835946946058649289785356) (lf 878296495806578716) (lf 1062958370958917668) (lf 85835946946058649289785356)) (node (lf 35737953558553) (lf 954857684640038936) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 963886876006727764) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 7453250292487068925960) (lf 974943) (lf 974943)))) (node (node (node (lf 1335435) (lf 3309863) (lf 8707610877302113878028) (lf 1335435)) (node (lf 127005875364007) (lf 1116999922186387510) (lf 8560136028093227171896) (lf 127005875364007)) (node (lf 516155) (lf 9298023790048298139676) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 990873288258060308) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3195219) (lf 6789167512429386874900) (lf 11476885643)) (node (lf 3020201997) (lf 102258473893904) (lf 8707836089169320017990) (lf 3020201997)) (node (lf 1663117) (lf 819749695416352812) (lf 1663117) (lf 1663117)) (node (lf 7718199347) (lf 846777891391242296) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 10938941456) (lf 1062940778772611108) (lf 954848892909928580)) (node (lf 133603213598867) (lf 1116994970222805008) (lf 133603213598867) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 9150449851752004452406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136904835801273) (lf 1062970465587028060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914386137229) (lf 107212853608476) (lf 7453313359374526644262) (lf 103914386137229)) (node (lf 136902151184567) (lf 954863182198259736) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 765686709819359240) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 7453313342881852227592) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 7453313345080875483148) (lf 9463472261)) (node (lf 3825541157) (lf 963875884313002048) (lf 8117477220718175928376) (lf 3825541157)) (node (lf 1153027620231151776) (lf 7822194198753371848744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 111063492804644) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537246853) (lf 3195229) (lf 8117396136133673811988) (lf 10537246853)) (node (lf 1062952877763674252) (lf 963856087935844368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438020456222141603906) (lf 864785693971841068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980418773) (lf 972882535489667132) (lf 16980418773) (lf 16980418773))) (node (node (lf 48932092846101) (lf 10939383824) (lf 990889780730806308) (lf 48932092846101)) (node (lf 11363464596172407341076) (lf 1117009263874179088) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1777753) (lf 1116994970222968890) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 6124985639985762959368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 107213658914856) (lf 7969822195638356869162) (lf 778267)) (node (lf 103916399648923) (lf 119852807864344) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777825) (lf 1044909887320743944) (lf 1777825) (lf 1777825)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 8560172032700990390284) (lf 13355835527)) (node (lf 127554691580040) (lf 119859854393422) (lf 8117459208518689669180) (lf 127554691580040)) (node (lf 5839118407) (lf 9150404808059149271080) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 882796792805621798) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 8560172037099036901396) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 783720896249823248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 7084369475098456277038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 909835989198389318) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 107214061027352) (lf 972880879511109668) (lf 10537361547)) (node (lf 135802102669479) (lf 774711497837576216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 963875880890449984) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 846751500763168776) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214830105) (lf 981891932693938220) (lf 7231952437086679138354) (lf 2214830105)) (node (lf 4094124077) (lf 6420223628153316507676) (lf 4094124077) (lf 4094124077)) (node (lf 1990887) (lf 909832137485139980) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8117540244724680163336) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 828739301008506892) (lf 155659)) (node (lf 30239724216359) (lf 1135002774548742190) (lf 8560199075189475590194) (lf 30239724216359)) (node (lf 139100906021037) (lf 9150368772665060474908) (lf 139100906021037) (lf 139100906021037)) (node (lf 1941733) (lf 860290892853379092) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 3162443) (lf 891794094777729044) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 136347495825443) (lf 8560235113882099269700) (lf 8633913991695749628042)) (node (lf 1477237858288320520) (lf 1134999473396514856) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7584211023) (lf 1062954526829281322) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 3416479) (lf 8560280123490093989908) (lf 46731190542357)) (node (lf 7583834129) (lf 837769590141796368) (lf 7583834129) (lf 7583834129)) (node (lf 14832836821) (lf 9298023799943902789678) (lf 14832836821) (lf 14832836821)) (node (lf 136905775456473) (lf 1044950575089516626) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736230924) (lf 837759151358033948) (lf 1044946171204288548) (lf 85837127663781805736230924)) (node (lf 66524279136281) (lf 1116987273641295896) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716436) (lf 1117010363386036310) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105583) (lf 6789203534629336137736) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7305676342096147333132) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 102265520767034) (lf 7748515317645549535288) (lf 8486285992611741450374)) (node (lf 1564859) (lf 954848890426392604) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 1062930883168428052) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342675) (lf 6936777493816350752788) (lf 1155085)) (node (lf 7315234829) (lf 117653515730960) (lf 8560280157574954451026) (lf 7315234829)) (node (lf 1941725) (lf 819749697698054188) (lf 1941725) (lf 1941725)) (node (lf 1990835) (lf 891813887665029176) (lf 1990835) (lf 1990835))) (node (node (lf 5838675991) (lf 92369915805712) (lf 891806189405683748) (lf 5838675991)) (node (lf 1089973376418857106) (lf 963875879145439248) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441748167) (lf 963870383332311094) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 630578717038575624) (lf 8389615707) (lf 8389615707))) (node (node (lf 6936696433977169445004) (lf 774711505823563816) (lf 8560136018197622521894) (lf 6936696433977169445004)) (node (lf 1116998273120780456) (lf 1135007169977434136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072797) (lf 882810539452432392) (lf 2072797) (lf 2072797)) (node (lf 2105597) (lf 8560117987306438590472) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 8560117989505461846028) (lf 13221601413)) (node (lf 57728185999397) (lf 105560632983587) (lf 8707809059874974351416) (lf 57728185999397)) (node (lf 581699) (lf 9150359772062875484200) (lf 581699) (lf 581699)) (node (lf 136355080077480) (lf 118760074313764) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 1171471) (lf 3342685) (lf 7305757411287486660628) (lf 1171471)) (node (lf 3154468903) (lf 774711497837576208) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 1116987273641574444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355684057300) (lf 891820491177246788) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 84628054144109948558278664) (lf 117660831105040) (lf 882806686598234148) (lf 84628054144109948558278664)) (node (lf 1387141674337337364) (lf 119854284357648) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8120901719) (lf 981886980865081402) (lf 8120901719) (lf 8120901719)) (node (lf 70926889492573) (lf 7231790284410349322248) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1319067) (lf 819749701120606252) (lf 8707709972986590625834) (lf 1319067)) (node (lf 138001260109995) (lf 963886874261880856) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 666609717040283660) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 7453376393276635529224) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8707754992490189996044) (lf 1122313)) (node (lf 1400875) (lf 963886879429279828) (lf 8560199080687033729084) (lf 1400875)) (node (lf 47834057990151) (lf 864783492666884136) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 972868785353195558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 3441009) (lf 7969885233938512265236) (lf 5570207763)) (node (lf 7583686701) (lf 94563234840592) (lf 7583686701) (lf 7583686701)) (node (lf 48933972369429) (lf 819750797209681966) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 972886377539240006) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 107215269134360) (lf 891820483057057828) (lf 14698111123)) (node (lf 135801968418967) (lf 864783491727163416) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 1116998268758130752) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 990866690986508296) (lf 16980484317) (lf 16980484317))) (node (node (lf 4362346521) (lf 107213927350316) (lf 8117396152626348228658) (lf 4362346521)) (node (lf 68723570860077) (lf 756690506821730332) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 972882532268441612) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 8707854069482969071624) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 909804095509135372) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 100066497511478) (lf 8560280139982768406578) (lf 88859811084653856798556166)) (node (lf 139101174472861) (lf 7084387479601361141788) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 891794096455729172) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3293515) (lf 990873288056274964) (lf 5033385995)) (node (lf 3020251149) (lf 138549404860528) (lf 8560280149878373056580) (lf 3020251149)) (node (lf 12175328513094792527882) (lf 7084333445201925619756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 882803389875388466) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704491029) (lf 3539325) (lf 828753594659684388) (lf 5704491029)) (node (lf 1466419) (lf 963870381587218448) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 9298113871936450363438) (lf 14564368533) (lf 14564368533)) (node (lf 17249018073) (lf 990910671653404760) (lf 17249018073) (lf 17249018073))) (node (node (lf 103914386186381) (lf 89620667285532) (lf 1062968266563715108) (lf 103914386186381)) (node (lf 3825541145) (lf 864786790262095896) (lf 3825541145) (lf 3825541145)) (node (lf 14832853205) (lf 1135043453861691504) (lf 14832853205) (lf 14832853205)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 6789203536828359393292) (lf 2483101701)) (node (lf 2751782949) (lf 981886984287633466) (lf 8707746009480191049784) (lf 2751782949)) (node (lf 4362575929) (lf 1116978477548830748) (lf 4362575929) (lf 4362575929)) (node (lf 8121098345) (lf 105015708942372) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 8560090972305744085012) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 138546786795536) (lf 8707908156658962727000) (lf 59927477723149)) (node (lf 15906414733) (lf 837764093925867564) (lf 15906414733) (lf 15906414733)) (node (lf 16846315699) (lf 990893079467360312) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 95668450738192) (lf 1044928579017981988) (lf 12282159251)) (node (lf 3825623061) (lf 1135012667535654928) (lf 3825623061) (lf 3825623061)) (node (lf 119311441649815) (lf 1135007169977909302) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 6936606350433440595976) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414155484147122316) (lf 878301994170105896) (lf 7969885243834116915238) (lf 8117414155484147122316)) (node (lf 136352328261800) (lf 102262098051096) (lf 136352328261800) (lf 136352328261800)) (node (lf 14832803997) (lf 909832137216704520) (lf 14832803997) (lf 14832803997)) (node (lf 2105537) (lf 7453331357280361742344) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 7453331359479384997900) (lf 2617319431)) (node (lf 7046766601) (lf 1116998271643877440) (lf 8560280143281303289912) (lf 7046766601)) (node (lf 1630403) (lf 7084333443002902364200) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 127550328660004) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3309923) (lf 8117414150532183326740) (lf 5301985295)) (node (lf 96218744414351) (lf 864783491727163408) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 963864885774172204) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 945863680263340100) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107194376) (lf 136350381572112) (lf 972878680487821348) (lf 84628054252200188107194376)) (node (lf 93694038668630720082395158) (lf 1135043453861691408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 9298276008120105762874) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 7969660047360073564168) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1269911) (lf 864785697394393132) (lf 7969885246033140170794) (lf 1269911)) (node (lf 9224227824150620029098) (lf 1117010363385823256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876611) (lf 860280996711710732) (lf 876611) (lf 876611)) (node (lf 3244301) (lf 8560181037701221892104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 8117540246923703418892) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 8707836083671761879100) (lf 90068884478223274941366282)) (node (lf 126457193447558) (lf 864783494948585512) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429788193594314407980) (lf 1062954526560845862) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10134659219) (lf 3309943) (lf 7748542319452104507412) (lf 10134659219)) (node (lf 4362461201) (lf 94565516541968) (lf 4362461201) (lf 4362461201)) (node (lf 51133264076869) (lf 7822257252446690033710) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440295513) (lf 1062958376529264710) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8043618171440365453450) (lf 117660831105048) (lf 990899676335603748) (lf 8043618171440365453450)) (node (lf 9076653869361651826838) (lf 92366493253656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 116555749425230) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513899808129212) (lf 6936723444023752441864) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 1135014320024813612) (lf 7969840214434912895026) (lf 1319069)) (node (lf 8389140541) (lf 7084324429206577840156) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 1044940126306500620) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 6936642381429482881036) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1044912086343516172) (lf 1204359)) (node (lf 127005338443943) (lf 963877534855512118) (lf 7305757431078695960632) (lf 127005338443943)) (node (lf 1135012671898730652) (lf 9297996768450533867548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 945837291984273428) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3457359) (lf 6936723450620822208532) (lf 11476770955)) (node (lf 59926403964965) (lf 92361661284368) (lf 8117513257211776352326) (lf 59926403964965)) (node (lf 1053962173196812426) (lf 783720900679024684) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194665) (lf 972882534818578482) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771907383428) (lf 3441023) (lf 945847186716147748) (lf 85771907383428)) (node (lf 7718002739) (lf 1135007169977434128) (lf 7718002739) (lf 7718002739)) (node (lf 8117540287063797563540) (lf 1135002771931398190) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16711884985) (lf 1062968266563772504) (lf 16711884985) (lf 16711884985))) (node (node (lf 103914654638229) (lf 963859940924637212) (lf 6936741474914936373286) (lf 103914654638229)) (node (lf 66524816023593) (lf 1116988373152940056) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766869) (lf 666607518017028104) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058960071049406) (lf 8707664918298619166728) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8707664920497642422284) (lf 4630618117)) (node (lf 2751782921) (lf 1135009371618508858) (lf 8117459206319666413624) (lf 2751782921)) (node (lf 141300197728441) (lf 6715389554328785485864) (lf 141300197728441) (lf 141300197728441)) (node (lf 108807751488355205487820840) (lf 107764957872164) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 95118293049483) (lf 3359067) (lf 7305739396888977145876) (lf 95118293049483)) (node (lf 130304812884109) (lf 819740897712504848) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339913230) (lf 864785691690139692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980533461) (lf 882808887433527356) (lf 16980533461) (lf 16980533461))) (node (node (lf 14429905047) (lf 102265520603152) (lf 882803388063301668) (lf 14429905047)) (node (lf 4094107685) (lf 7516831760) (lf 4094107685) (lf 4094107685)) (node (lf 972895731106496662) (lf 7896071256936496496698) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846315707) (lf 8117197971152999383048) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 954870334661230632) (lf 6936777505910978658346) (lf 270351)) (node (lf 94905178124558541550665770) (lf 105560632983576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 972852292678778888) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 8560136001704948105224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 7305793435686459179020) (lf 10134560903)) (node (lf 128104447402121) (lf 116559171977294) (lf 8117450201319434911804) (lf 128104447402121)) (node (lf 11953940565910645915652) (lf 9297942731852075089960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 860280998456541222) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973581) (lf 3260777) (lf 7453367392674450538516) (lf 1140973581)) (node (lf 855780147877691534) (lf 981877083783626768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 1116987273641852972) (lf 133605361344659) (lf 133605361344659)) (node (lf 113038991888536552793096246) (lf 1044942878508122180) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3959644179) (lf 107212852920344) (lf 882808885621522468) (lf 3959644179)) (node (lf 101717107957927) (lf 864776894657298456) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 105560633098304) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599021) (lf 747672307484622856) (lf 16980599021) (lf 16980599021))) (node (node (lf 1564823) (lf 954857689941966892) (lf 8560262121186212380714) (lf 1564823)) (node (lf 1548349) (lf 136347495825432) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 860290892316508172) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707773004689676255240) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 8707854071681992327180) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 117658683834454) (lf 7453376426261984362564) (lf 129204361732267)) (node (lf 4765294601) (lf 92366493564968) (lf 4765294601) (lf 4765294601)) (node (lf 139104127639725) (lf 882798991828877354) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3449251) (lf 8707773011286746021908) (lf 12013723795)) (node (lf 3020234769) (lf 837765192095219728) (lf 3020234769) (lf 3020234769)) (node (lf 12544200349672429731860) (lf 9150422825756193669166) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710259417144) (lf 972888576562495562) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 136352529055768) (lf 945864778902454308) (lf 33537050976269)) (node (lf 3825655849) (lf 819749693805658136) (lf 3825655849) (lf 3825655849)) (node (lf 1126020867820241050) (lf 119854284357710) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056863) (lf 6789167505832317108232) (lf 1056863) (lf 1056863))) (node (node (lf 352291) (lf 878307492130979886) (lf 7453367409167124955186) (lf 352291)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 105013292859412) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 7748299120674179547148) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 747674506507878412) (lf 286725)) (node (lf 3020234789) (lf 95668451278894) (lf 8707746006181656166450) (lf 3020234789)) (node (lf 106115557187741) (lf 7895990175650529263644) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 860285395295158292) (lf 15906709733) (lf 15906709733))) (node (node (lf 11275411590) (lf 3375433) (lf 828743699055018004) (lf 11275411590)) (node (lf 8633913991695816810658) (lf 119859854573658) (lf 8560199085085080240196) (lf 8633913991695816810658)) (node (lf 5973254153) (lf 9150548923247225389096) (lf 5973254153) (lf 5973254153)) (node (lf 16980484269) (lf 990885382885965866) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8117540251321749930004) (lf 7748434236364146507923)) (node (lf 4362412049) (lf 95665028186128) (lf 4362412049) (lf 4362412049)) (node (lf 117112149942421) (lf 8043645202929371578414) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130793) (lf 1062960569982378058) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 945866977925742628) (lf 85837127663781805736280084)) (node (lf 66524816023607) (lf 963864884028997656) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 9150548947436481200212) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 7969759126551875895304) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3326247) (lf 6789167508031340363788) (lf 1597579)) (node (lf 127005338427527) (lf 1135014320695902262) (lf 8707709980683172020280) (lf 127005338427527)) (node (lf 516151) (lf 981870486714171420) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1044940126843371540) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3227987) (lf 6936741465019331723284) (lf 13624369291)) (node (lf 7315234853) (lf 105557411430416) (lf 8560280150977884684358) (lf 7315234853)) (node (lf 1810629) (lf 7822239236948668891180) (lf 1810629) (lf 1810629)) (node (lf 2023667) (lf 882810542673657912) (lf 2023667) (lf 2023667))) (node (node (lf 116558702747780) (lf 13086425104) (lf 828755793682972708) (lf 116558702747780)) (node (lf 837769598262853778) (lf 1135009369000722448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 100063074959414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302006923448) (lf 1062977068226936936) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 7969822193439333613606) (lf 121506572181645)) (node (lf 136901614297257) (lf 963870381587218456) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810645) (lf 801715506838388744) (lf 1810645) (lf 1810645)) (node (lf 8658034753) (lf 7748461248061741924360) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 7748461250260765179916) (lf 10000343173)) (node (lf 2751766537) (lf 963877535526600768) (lf 8707773031077955321912) (lf 2751766537)) (node (lf 1153027620231119008) (lf 7895981175048344272936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108541542568) (lf 111057050353700) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11610988677) (lf 3244381) (lf 8560117993903508357140) (lf 11610988677)) (node (lf 1062952877763674252) (lf 85769423388688) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102157552558725185994768402) (lf 9150449846254446313516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461781422292) (lf 972880879981101116) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 48932092911641) (lf 13086867472) (lf 1044932977064558628) (lf 48932092911641)) (node (lf 1387141674337452068) (lf 117655261069328) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 5973401685) (lf 954865383100809274) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 6567707497755597504520) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 1116999921246863400) (lf 8560118005998136262698) (lf 188431)) (node (lf 138001394393267) (lf 7516831768) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752254075040) (lf 1062954524547579912) (lf 140752254075040) (lf 140752254075040)) (node (lf 3318163) (lf 8117450172732132589576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 8707745985290935238668) (lf 11208417415)) (node (lf 1044936279962468488) (lf 13087146062) (lf 8560181066288524214332) (lf 1044936279962468488)) (node (lf 6912860231) (lf 7084387486198430908456) (lf 6912860231) (lf 6912860231)) (node (lf 16846250187) (lf 891803992060379174) (lf 16846250187) (lf 16846250187))) (node (node (lf 1204243) (lf 3309933) (lf 8707745989688981749780) (lf 1204243)) (node (lf 3154485289) (lf 819749693805658128) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 7822239238048180518958) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 909835982755938374) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 107214597963800) (lf 990895278289027108) (lf 12550643867)) (node (lf 135802102669463) (lf 783718697226534936) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 9150548936441364922432) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 882780298319003656) (lf 17249050845) (lf 17249050845))) (node (node (lf 2214830097) (lf 94565516541987) (lf 7305739413381651562546) (lf 2214830097)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 909804096918732812) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 8560262102494514708488) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 846753699786424332) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 837769597188259894) (lf 8560235103986494619698) (lf 56628003266567)) (node (lf 139100906021021) (lf 9297942725255005323292) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 846758100181942292) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3195211) (lf 909808493555646484) (lf 2885787659)) (node (lf 1417261) (lf 136350381572208) (lf 8117540277710028996676) (lf 1417261)) (node (lf 1663051) (lf 9298275998224501112872) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 860288695843356722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677893637) (lf 3441021) (lf 8707854076080038838292) (lf 1677893637)) (node (lf 11215908652483279650832) (lf 864791188308672528) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 121510599237781) (lf 1116988373153202222) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456441) (lf 1044950569250971730) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 990907372917112868) (lf 86322065875085)) (node (lf 4362543145) (lf 1135001672419213336) (lf 4362543145) (lf 4362543145)) (node (lf 1567303803656110108) (lf 1135024762163953750) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105535) (lf 7231925392399170682888) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3260715) (lf 7969759128750899150860) (lf 1089541)) (node (lf 8486322021408760414342) (lf 107214866595898) (lf 7969876246530466807864) (lf 8486322021408760414342)) (node (lf 1564855) (lf 963856089681149980) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 105014500835364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3424597) (lf 7231925398996240449556) (lf 15944059559947)) (node (lf 33538124849165) (lf 119852807421968) (lf 8707908153360427843666) (lf 33538124849165)) (node (lf 1810573) (lf 9150404810258172526636) (lf 1810573) (lf 1810573)) (node (lf 16577880275) (lf 909828286174543928) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 107213658325008) (lf 909820588183601188) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 981890277923356688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 9150548930943806783542) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 6272523563778688778248) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 878296496611885096) (lf 8707709970787567370278) (lf 8117288054694580748428)) (node (lf 136352328261814) (lf 864793387331960856) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 882780300131205128) (lf 1810589) (lf 1810589)) (node (lf 17249050817) (lf 8707691939896383438856) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 8707691942095406694412) (lf 13221666949)) (node (lf 57727112224777) (lf 105564055928896) (lf 8117540271112959230008) (lf 57727112224777)) (node (lf 614467) (lf 9297933724652820332584) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 118753631862820) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3318163) (lf 7453331363877431509012) (lf 3154255887)) (node (lf 3154436111) (lf 783718697226534928) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 7896161321232462676012) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554707312852) (lf 891820484734795844) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 84628054252200188107210772) (lf 119859854393360) (lf 891813885987192868) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 1117012562409111568) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 9150566947541339553850) (lf 5973401625) (lf 5973401625)) (node (lf 68726792364093) (lf 7305577260705321746440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 878301994438541356) (lf 7305793452179133595690) (lf 1319063)) (node (lf 138001260109979) (lf 116555749425176) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 105012755988492) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7748524298456525225992) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 7969903243938975268876) (lf 13745036271623)) (node (lf 32438747504683) (lf 963886881576763476) (lf 8560235109484052758588) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 7822284270745919422504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 990883183862710310) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3457393) (lf 8117459186528457113620) (lf 3422773267)) (node (lf 4362461225) (lf 954857684640038928) (lf 4362461225) (lf 4362461225)) (node (lf 51132995625029) (lf 9150404811357684154414) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 990900776048754758) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 13086867480) (lf 909834881834975268) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 92364211552280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1135012667536048192) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484285) (lf 1044909887320260616) (lf 16980484285) (lf 16980484285))) (node (node (lf 4362346513) (lf 1116987276527599660) (lf 8560118010396182773810) (lf 4362346513)) (node (lf 68723570860061) (lf 9150341751067296202780) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 972854491702034444) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8707908112678497615880) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 945832893064970252) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 107214598160438) (lf 8707854092572713254962) (lf 88859811120682653817520134)) (node (lf 139100905906333) (lf 7822257242551085383708) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274535) (lf 909808493555867668) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3342667) (lf 1044916484390027284) (lf 5033517067)) (node (lf 7315234859) (lf 138551552344176) (lf 8707908145663846449220) (lf 7315234859)) (node (lf 12175328519691862294538) (lf 7822203208151649861676) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131407344877742) (lf 891817741525762098) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 846767993437601828) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 981884780365135888) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 963865985285799982) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 1044953867785797695) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230797) (lf 107212853329948) (lf 1044956066809085988) (lf 121506572230797)) (node (lf 8120639529) (lf 954858784151683096) (lf 8120639529) (lf 8120639529)) (node (lf 1810651) (lf 860264503768612872) (lf 1810651) (lf 1810651)) (node (lf 2023663) (lf 7969795155348894924808) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 6936777489418304241676) (lf 4630585349)) (node (lf 22542605918217) (lf 981891933633462330) (lf 7453376419664914595896) (lf 22542605918217)) (node (lf 4362543137) (lf 1134992876326748188) (lf 4362543137) (lf 4362543137)) (node (lf 66528037642281) (lf 103358321360932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652997286160605194) (lf 3473751) (lf 8707664924895688933396) (lf 9887652997286160605194)) (node (lf 103915460059277) (lf 756690501989793808) (lf 8707908158857985982556) (lf 103915460059277)) (node (lf 1062970471896088716) (lf 837764096207568940) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16309182643) (lf 1044940129259290680) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 107214061027344) (lf 1062942977795899428) (lf 14429642899)) (node (lf 4094058533) (lf 116553870327824) (lf 4094058533) (lf 4094058533)) (node (lf 135804250415255) (lf 9298276005921082507318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 7231754255613330292744) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615890572) (lf 878304193193394216) (lf 8707755006783841157158) (lf 8117414157133615890572)) (node (lf 1531963) (lf 1116994970222805016) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 909801897895477256) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 7748479262460251439112) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 7969840193544191967244) (lf 4764803079)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 8707854095871248138296) (lf 57728185999369)) (node (lf 1663171) (lf 7822203205952626606120) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 127556167467044) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3342691) (lf 8560136008302017871892) (lf 11745222795)) (node (lf 131403384971431) (lf 92364211552272) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 9150548925446248644652) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 972885278027612228) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 136352529055760) (lf 990893079265738788) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 756690501989793816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 954868679756595264) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672121417788) (lf 8117233999950018412552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 878307491996762156) (lf 8560181056392919564330) (lf 1269903)) (node (lf 9224227824150620029082) (lf 1135024762163740696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 860285394758287372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 8707754990291166740488) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 8560262104693537964044) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 1135023665269669972) (lf 8560280145480326545468) (lf 90068884532266470469812234)) (node (lf 1035945575395639430) (lf 9150449844055423057960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 1062940778773078054) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 3375481) (lf 7969903248337021779988) (lf 10403094675)) (node (lf 7583834159) (lf 1116987273641295888) (lf 7583834159) (lf 7583834159)) (node (lf 51133264076821) (lf 7896044228741662457902) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621024345) (lf 1062958370959122502) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1286173) (lf 119859854393368) (lf 1044942872669356068) (lf 1286173)) (node (lf 9076653868811560468630) (lf 1116985074618007576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 981902372551442510) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 7969741112153366380552) (lf 1056891) (lf 1056891))) (node (node (lf 1581217) (lf 819750800632234030) (lf 8560136024794692288562) (lf 1581217)) (node (lf 35738221912093) (lf 7822194192156302082076) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244315) (lf 7231790286609372577804) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1062926485121433612) (lf 1335431)) (node (lf 100616656707719) (lf 981884785264377910) (lf 7453331383668640809016) (lf 100616656707719)) (node (lf 1135011022429847708) (lf 7822284264148849655836) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577798375) (lf 972882532805312532) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3490127) (lf 7231871355800711905300) (lf 13624254603)) (node (lf 59927477723179) (lf 94560952975376) (lf 8560235114981610897478) (lf 59927477723179)) (node (lf 1663173) (lf 9150368781461153497132) (lf 1663173) (lf 1663173)) (node (lf 8657969261) (lf 990896933328093234) (lf 8657969261) (lf 8657969261))) (node (node (lf 954848892909928580) (lf 3473791) (lf 972868784883023908) (lf 954848892909928580)) (node (lf 92487031319406406267060242) (lf 864793387331960848) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 9298276001523035996206) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 1044956072647655516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682645) (lf 963877533110681628) (lf 6936777503711955402790) (lf 121506840682645)) (node (lf 66524816023577) (lf 1135002771930857496) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733455517) (lf 105012487553032) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 6936804508817045258248) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 6936804511016068513804) (lf 2483200005)) (node (lf 7046766631) (lf 1135014320964337722) (lf 8560181064089500958776) (lf 7046766631)) (node (lf 869299194305118368) (lf 6862963506918730334248) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835915945) (lf 107758515421220) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10537246859) (lf 3391835) (lf 7453313349478921994260) (lf 10537246859)) (node (lf 103365704237196) (lf 837755296490422288) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 16980582629) (lf 891816086688284732) (lf 16980582629) (lf 16980582629))) (node (node (lf 963870385950048390) (lf 107214866432016) (lf 891810587452260388) (lf 963870385950048390)) (node (lf 4094107669) (lf 136347495546896) (lf 4094107669) (lf 4094107669)) (node (lf 1108004270019068054) (lf 864793390553235514) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846250203) (lf 8559919828922833928200) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 963862690173468712) (lf 7231925411090868355114) (lf 778273)) (node (lf 94905178124558541550665754) (lf 1116998268757737496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810649) (lf 990896930509520904) (lf 1810649) (lf 1810649)) (node (lf 3227907) (lf 8707709954294892953608) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 7453367388276404027404) (lf 11208302727)) (node (lf 128105521160329) (lf 116561319460942) (lf 8560172059089269456956) (lf 128105521160329)) (node (lf 14295801989) (lf 7084369471799921393704) (lf 14295801989) (lf 14295801989)) (node (lf 15906726091) (lf 860285396503117862) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 3342697) (lf 7748515297854340235284) (lf 1140973577)) (node (lf 1071961176664260774) (lf 92366493253648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 1135001672419770412) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 1044942872669577284) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 94568939094040) (lf 891816085010481188) (lf 6107389979)) (node (lf 101717107957911) (lf 85769423388696) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 1116998268757852224) (lf 16711885015) (lf 16711885015)) (node (lf 16980599005) (lf 765686706262540296) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564815) (lf 954870334929666092) (lf 8707836073776157229098) (lf 1564815)) (node (lf 4362575931) (lf 138546787516440) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 882810539720867852) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 7969939270536971042824) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92368171745412) (lf 3227975) (lf 8707908114877520871436) (lf 92368171745412)) (node (lf 129205167038635) (lf 117660831318102) (lf 7969885260326791331908) (lf 129205167038635)) (node (lf 7047159879) (lf 1116985074618318888) (lf 7047159879) (lf 7047159879)) (node (lf 15906726061) (lf 891817740988891178) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 3473785) (lf 7969939277134040809492) (lf 14161207443)) (node (lf 7583670313) (lf 864786790262095888) (lf 7583670313) (lf 7583670313)) (node (lf 14564368595) (lf 9297996778346138517550) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259286072) (lf 990902975072010314) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51129237020685) (lf 138551552344088) (lf 972886377069330468) (lf 51129237020685)) (node (lf 3825655833) (lf 837764092583575576) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820175514) (lf 1135026961187029070) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007735) (lf 6936741458422261956616) (lf 1007735) (lf 1007735))) (node (node (lf 417827) (lf 954858789453594670) (lf 7748515314347014651954) (lf 417827)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 81370236092436) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 7969660049559096819724) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 765688905285795852) (lf 90119)) (node (lf 88255274378863047984037892) (lf 107214061568046) (lf 7969885250431186681906) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 8043564128240474112028) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908965) (lf 801722103908155412) (lf 1908965) (lf 1908965))) (node (node (lf 11275411588) (lf 3457353) (lf 846758097832935444) (lf 11275411588)) (node (lf 8633859947400709554314) (lf 1117012567442522202) (lf 7969939303522319876164) (lf 8633859947400709554314)) (node (lf 7046995977) (lf 981877085260431400) (lf 7046995977) (lf 7046995977)) (node (lf 1135037413930598572) (lf 1044940128319766570) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 3375485) (lf 8560262109091584475156) (lf 1220629)) (node (lf 7583834153) (lf 1116988373152940048) (lf 7583834153) (lf 7583834153)) (node (lf 14295916693) (lf 864786793483468846) (lf 14295916693) (lf 14295916693)) (node (lf 16712130777) (lf 972892981051457618) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 819744752848519196) (lf 972888576092618788) (lf 85837127663781805736280076)) (node (lf 31339772715033) (lf 981879282806915096) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 1117009263874408532) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 8560054936911655288840) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3162411) (lf 6936741460621285212172) (lf 1335443)) (node (lf 6715398561535624495238) (lf 864793393975787578) (lf 7305793459875714990136) (lf 6715398561535624495238)) (node (lf 516143) (lf 85769423798300) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1044916484390510612) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3277139) (lf 7231889370199221420052) (lf 13624500363)) (node (lf 4094009357) (lf 5234688016) (lf 8707854103567829532742) (lf 4094009357)) (node (lf 1941701) (lf 7896026213243641315372) (lf 1941701) (lf 1941701)) (node (lf 2056435) (lf 882806688410271800) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 89620666875920) (lf 846770192460890148) (lf 1237015)) (node (lf 1089973376620322978) (lf 105558351282192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 1116992771199713334) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 1062977062656868447) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 8117396146029278461990) (lf 121508719730837)) (node (lf 136902151184553) (lf 100063074762776) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980353237) (lf 828737104602660872) (lf 16980353237) (lf 16980353237)) (node (lf 8657969217) (lf 7969822176946659196936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7969822179145682452492) (lf 13221568645)) (node (lf 7046766629) (lf 981890282822516800) (lf 7969939296925250109496) (lf 7046766629)) (node (lf 1597507) (lf 8043555127638289121320) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425576) (lf 115461539381284) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11611119757) (lf 3277149) (lf 8707691946493453205524) (lf 11611119757)) (node (lf 129754989961356) (lf 1116978477548142608) (lf 129754989961356) (lf 129754989961356)) (node (lf 102158438002440724053245970) (lf 9298023798844391161900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110080740) (lf 990896933999181884) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 48932092846089) (lf 116561319460880) (lf 1062947375842476068) (lf 48932092846089)) (node (lf 1387141674337452052) (lf 1117010363385823248) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 66526426882133) (lf 963872582355566650) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727732019293) (lf 6789068426640514777096) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778263) (lf 1135014319756378152) (lf 8707691958588081111082) (lf 778263)) (node (lf 103916399583387) (lf 136347495546904) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 7969885229540465754124) (lf 13355901063)) (node (lf 1044936279962468488) (lf 136352529055822) (lf 8707755018878469062716) (lf 1044936279962468488)) (node (lf 5302181895) (lf 7822257249148155150376) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 909832139229970470) (lf 16846250155) (lf 16846250155))) (node (node (lf 1812111379) (lf 3342701) (lf 7453376399873705295892) (lf 1812111379)) (node (lf 4362461229) (lf 837764092583575568) (lf 4362461229) (lf 4362461229)) (node (lf 51133264076883) (lf 7896026214343152943150) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880247) (lf 945864779774967878) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 107214866432024) (lf 1044938474622779428) (lf 14698127515)) (node (lf 100617327796375) (lf 819747494782369816) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072629275) (lf 981890279399964736) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249050813) (lf 891787497707962376) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346525) (lf 94568939651116) (lf 7453313365971596410930) (lf 4362346525)) (node (lf 8389107771) (lf 7084306414808068325404) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8707836055084459556872) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 882782497342259212) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 878304194132918326) (lf 8560262125584258891826) (lf 88858040197222780681601030)) (node (lf 106115557073053) (lf 819740901605031964) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876165) (lf 882810540257738772) (lf 1876165) (lf 1876165))) (node (node (lf 5033271307) (lf 3244363) (lf 945837291111481364) (lf 5033271307)) (node (lf 3020251173) (lf 136347495825475) (lf 8560262135479863541828) (lf 3020251173)) (node (lf 12175328519692063694914) (lf 6715398563727063498796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 860290894866645042) (lf 7449731119) (lf 7449731119))) (node (node (lf 46730922074117) (lf 3473789) (lf 8707908119275567382548) (lf 46730922074117)) (node (lf 11216124835161132335144) (lf 100060793061392) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14564368581) (lf 954858786031042606) (lf 14564368581) (lf 14564368581)) (node (lf 136905775325369) (lf 1062964968028889170) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186389) (lf 864780749122306076) (lf 1044950569250865188) (lf 103914386186389)) (node (lf 4362543129) (lf 819750793317302296) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846287716380) (lf 1117012562409291866) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056439) (lf 7305712368694143107080) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3309867) (lf 8560054939110678544396) (lf 872488965)) (node (lf 8486322024707295297670) (lf 954865386523361338) (lf 8117450199120411656248) (lf 8486322024707295297670)) (node (lf 1564847) (lf 9150548916650155622428) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 105014769303588) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582149) (lf 3359063) (lf 7305712375291212873748) (lf 24740152582149)) (node (lf 59927477723173) (lf 7516389392) (lf 8560280160873489334360) (lf 59927477723173)) (node (lf 1941645) (lf 9297978762848117375020) (lf 1941645) (lf 1941645)) (node (lf 16577880243) (lf 945860937456959544) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 94568939094032) (lf 972870983906312228) (lf 3691175943)) (node (lf 4094107699) (lf 105560632983568) (lf 4094107699) (lf 4094107699)) (node (lf 119311441748119) (lf 981884781841825846) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 6567671468958578475016) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939732) (lf 783718705078321192) (lf 8560172046994641551398) (lf 8117414157133615939732)) (node (lf 136351858475176) (lf 102259816349720) (lf 136351858475176) (lf 136351858475176)) (node (lf 16980353181) (lf 891817738707189768) (lf 16980353181) (lf 16980353181)) (node (lf 2105593) (lf 7231970428395444469768) (lf 2105593) (lf 2105593)))) (node (node (node (lf 882786900221427845) (lf 3408183) (lf 7231970430594467725324) (lf 882786900221427845)) (node (lf 3825541129) (lf 105560633008192) (lf 8560262128882793775160) (lf 3825541129)) (node (lf 680003) (lf 6715398561528040243240) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 120959097602084) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 3514795) (lf 7748479269057321205780) (lf 5301739535)) (node (lf 7449468967) (lf 819747494782369808) (lf 7449468967) (lf 7449468967)) (node (lf 133605092925651) (lf 954857686519414828) (lf 133605092925651) (lf 133605092925651)) (node (lf 138555109966036) (lf 909834889686761540) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 84628054252196339615170568) (lf 10939662352) (lf 909828284765110308) (lf 84628054252196339615170568)) (node (lf 31339772796967) (lf 136347495825424) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 1116994970223247418) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227553884) (lf 7453151213295266594824) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319055) (lf 837764099630121004) (lf 8560172049193664806954) (lf 1319055)) (node (lf 138001260044443) (lf 1117009263874179096) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 76972189581324) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1140924423) (lf 3178821) (lf 8560199054298754662412) (lf 1140924423)) (node (lf 90067113590792198824411146) (lf 116559172206676) (lf 8117540273311982485564) (lf 90067113590792198824411146)) (node (lf 126458200121538) (lf 7896071247040891846696) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727060930605) (lf 1044940128051331110) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570256915) (lf 3482023) (lf 8560181044298291658772) (lf 5570256915)) (node (lf 3154452497) (lf 963864884028997648) (lf 3154452497) (lf 3154452497)) (node (lf 51132995624981) (lf 9297978763947629002798) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 1044943978019749958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 116561319460888) (lf 945863679390810148) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 954855485616750616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 9298276011418640646208) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980353213) (lf 1062924286098178056) (lf 16980353213) (lf 16980353213))) (node (node (lf 10625612834976674545680) (lf 1116999921515298860) (lf 8707691962986127622194) (lf 10625612834976674545680)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 990896930777956364) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 666609713080860684) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 972854491231846412) (lf 1597573)) (node (lf 100617059377319) (lf 954863187500105782) (lf 8707908135768241799218) (lf 100617059377319)) (node (lf 864795044787617948) (lf 837755300114546716) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986798663) (lf 909808494965243924) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3359055) (lf 1062930883167944724) (lf 9597722763)) (node (lf 33538124898341) (lf 1135043458626453624) (lf 7969903275824812474438) (lf 33538124898341)) (node (lf 99740291233317385788735498) (lf 7895990184446622285868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 891810589130145842) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670547) (lf 3383707) (lf 882796790993436708) (lf 117108525670547)) (node (lf 3691405331) (lf 100063074762768) (lf 3691405331) (lf 3691405331)) (node (lf 14832803989) (lf 981880383795314734) (lf 14832803989) (lf 14832803989)) (node (lf 16712016089) (lf 1044953867785855064) (lf 16712016089) (lf 16712016089))) (node (node (lf 121508719730843) (lf 954852741669879836) (lf 1062970465587003428) (lf 121508719730843)) (node (lf 8120639513) (lf 963865983540641816) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 8117369107938839773192) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 7231925394598193938444) (lf 1409392645)) (node (lf 57727112241189) (lf 102265521045562) (lf 7748524324844804292664) (lf 57727112241189)) (node (lf 96718788228421268288241696) (lf 9298275991627431346204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161833) (lf 105015977410596) (lf 7584161833) (lf 7584161833))) (node (node (lf 9887652997285959254020) (lf 3490135) (lf 6936804515414115024916) (lf 9887652997285959254020)) (node (lf 130304812884139) (lf 774704900767711248) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339946054) (lf 9150422824656682041388) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980582643) (lf 1044936275599810616) (lf 16980582643) (lf 16980582643))) (node (node (lf 12282159239) (lf 100066497314832) (lf 828760191729549348) (lf 12282159239)) (node (lf 4094058517) (lf 117653516173328) (lf 4094058517) (lf 4094058517)) (node (lf 118211661586583) (lf 864793388271534138) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 7305541231908302716936) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 864783498371137576) (lf 8560262118987189125158) (lf 270363)) (node (lf 33539064487979) (lf 954868679756480536) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 7969840191345168711688) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 8560136003903971360780) (lf 4765048839)) (node (lf 101716168335497) (lf 1135012670153392192) (lf 7305793462074738245692) (lf 101716168335497)) (node (lf 1728707) (lf 783718701655769128) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 127550328922148) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3211625) (lf 8707709960891962720276) (lf 11745222791)) (node (lf 131403384971407) (lf 954855485616750608) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 981879284283686956) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 990899682979577924) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 138549404860432) (lf 1044936275599491108) (lf 3959660571)) (node (lf 93696104730989123407855638) (lf 774704900767711256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 963875879145553984) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050138345532) (lf 8559955857719852957704) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1564827) (lf 94568939372588) (lf 8707755008982864412714) (lf 1564827)) (node (lf 9224227824150619963546) (lf 119854284357656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 801717705861644300) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 7969903241739952013320) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751602697) (lf 3342661) (lf 8707836057283482812428) (lf 2751602697)) (node (lf 102816082665643) (lf 981902377450422358) (lf 8707854098070271393852) (lf 102816082665643)) (node (lf 5973270597) (lf 9298023796645367906344) (lf 5973270597) (lf 5973270597)) (node (lf 13429788193594314358828) (lf 860285396771553322) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12013707411) (lf 3408249) (lf 8117477200926966628372) (lf 12013707411)) (node (lf 7583686673) (lf 1135001672419213328) (lf 7583686673) (lf 7583686673)) (node (lf 48933972254741) (lf 8043618181331607306286) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 945866978798223434) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069837) (lf 10939662360) (lf 1062957271447273508) (lf 51129237069837)) (node (lf 1515577) (lf 1134999473395925016) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 117655261069390) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056887) (lf 8560036922513145774088) (lf 1056887) (lf 1056887))) (node (node (lf 303139) (lf 837765199141748782) (lf 8707709977384637136946) (lf 303139)) (node (lf 68723839311917) (lf 774704905331245084) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1062954524816015372) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7305577262904345001996) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 6936723446222775697420) (lf 1597575)) (node (lf 127005875314855) (lf 100066497790006) (lf 7969840217733447778360) (lf 127005875314855)) (node (lf 1135012671898615964) (lf 864776897878818844) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15638257863) (lf 972858889748545556) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3539279) (lf 7453232284685629177876) (lf 11476787339)) (node (lf 59926403964941) (lf 95660598820880) (lf 8117540278809540624454) (lf 59926403964941)) (node (lf 1810635) (lf 9297942734051098345516) (lf 1810635) (lf 1810635)) (node (lf 13577380161132323242088) (lf 1044940128856637490) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 116558702747794) (lf 3506559) (lf 990883183660941348) (lf 116558702747794)) (node (lf 102816619585683) (lf 954865381221548048) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 7822284278442500816950) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 1044956066809110620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 981874339434151964) (lf 7231925408891845099558) (lf 103914654638221)) (node (lf 66524279021593) (lf 864791188308672536) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 74773166325768) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 7231952413996934955016) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 57728185999399) (lf 107215269249088) (lf 7748542339243313807416) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 7084324435803647606824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835899561) (lf 108864469516324) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11610988683) (lf 3490139) (lf 7748461254658811691028) (lf 11610988683)) (node (lf 129754989961386) (lf 864776894657298448) (lf 129754989961386) (lf 129754989961386)) (node (lf 50033618231379) (lf 7896071249239915102252) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582613) (lf 909832140706365500) (lf 16980582613) (lf 16980582613))) (node (node (lf 31337759285257) (lf 105564055535632) (lf 909824986230177828) (lf 31337759285257)) (node (lf 3825508373) (lf 138546787237904) (lf 3825508373) (lf 3825508373)) (node (lf 1108004270018969750) (lf 9150449853951027707962) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846250171) (lf 8707493781512778776584) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 981891932425502760) (lf 7231952432688632627242) (lf 221207)) (node (lf 94905178124558541550600218) (lf 1135012667535654936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810593) (lf 990866691188293640) (lf 1810593) (lf 1810593)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 7748515293456293724172) (lf 13355786375)) (node (lf 101166412513416) (lf 117658683621454) (lf 8707746011679214305340) (lf 101166412513416)) (node (lf 1026937276495052932) (lf 7822239234749645635624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 860288695038050342) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 3178861) (lf 7969876226739257507860) (lf 1140957193)) (node (lf 1071961176664260750) (lf 1116985074618007568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 9298276000423524368428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 1062957277017636932) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957988797898440714) (lf 107213926793240) (lf 909830483788398628) (lf 85232590957988797898440714)) (node (lf 135802102669491) (lf 1116978477548142616) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 954868681635692608) (lf 16711885013) (lf 16711885013)) (node (lf 16980598973) (lf 801715503818375176) (lf 16980598973) (lf 16980598973))) (node (node (lf 855771900466610318) (lf 963864889196724268) (lf 8707908131370195288106) (lf 855771900466610318)) (node (lf 35738222026781) (lf 1135043453861691416) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 882782499154460684) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 8117513223126915891208) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9195012228) (lf 3260743) (lf 747678904554389524) (lf 9195012228)) (node (lf 102816082649227) (lf 1117010368419266646) (lf 8560181070686570725444) (lf 102816082649227)) (node (lf 5973270537) (lf 954855487496159272) (lf 5973270537) (lf 5973270537)) (node (lf 16980484325) (lf 891806191083634730) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 3506553) (lf 8117513229723985657876) (lf 12013756563)) (node (lf 4362444817) (lf 954858784151683088) (lf 4362444817) (lf 4362444817)) (node (lf 119311307530389) (lf 864786791201767470) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543862660726840) (lf 1044946177043005514) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 51131384569877) (lf 878294296783290396) (lf 990900775847247908) (lf 51131384569877)) (node (lf 8120639543) (lf 864785690750451736) (lf 8120639543) (lf 8120639543)) (node (lf 1126020317460381850) (lf 136347495825486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007711) (lf 7231889363602151653384) (lf 1007711) (lf 1007711))) (node (node (lf 1368227) (lf 954870335063883822) (lf 7969876243231931924530) (lf 1368227)) (node (lf 8389107741) (lf 6862972507520915324956) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 860278798225293332) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 8117234002149041668108) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac1e8422d83fe08b2114c1ff045108be0ff822e85130804144432584060c92194c2030651138e22b84e2844f07fc113436d885a0db21b8c42d06e11b3e06a86cea5ab10ac96a432d84060cb2193c203064d0cae101832a85170804145447588a611d2239c45308e511be229846e88e3114c23844e188ae138221fc429087d11062148440887b10a421e53b788a64f229cac201272917ce2f993b6a6d707c49b5534784064d1a98dc42d263519de0ff8676a7b3181c36347ed91f61fb216fc227045a189416f53d781f2048a9eac2db01ae01f2402c80503914f4e303864327a3178c36348b7919e22da428c8fb10a14f3e03081dea79b07c422153cb8f360b640ef53c980d218ac23a53c781ae035401553c585f60bf4597438788ae0e1a9e1c6050c8d20064368800a7834f04565830115b94f0617f830b18914efe0ae872f097e15a29d0c73707a53cee9d0916f211213bc8b9445f808e117a47cc8fb11f10e261c48f3b16d60e145b34f3b873a0e2c62e4389873e0e241cd8b9e89bf137c79d817f03023ca279dcf5502f63cea9dec6210c85137e7a48f3302fa3ee21c3c6b509bd0e061c38380a777058c05d81aa89bf040c26f53b988aa19a42fa53b78bca007c11643d588560f52631c05d00f920c642f8830870f0e1c1cc838318c50e1e63a83871a450e065d48b7507022ef29dac0f909c14ece00b801f00f94ec69d593aca75f006c03e53ad80ba08b29d5c6290c4a1e6a9d4c4eb09e23f0a9d3c2f71a114e9622b80f909bd4e8e39b83d49fc74e8c7ef84eb1fc54e8e27a84ef1fb94e869d0908f09da424a9d0c4f909e246329cfc7ad08814e7622b84de8f9b23343e6539b88a6187c239539983fe188411443d788560f5a9cbc16503614e5633480a705114e4e3ce875285c310bc1705391885207c421e426f83f60234137538f85ba4e3634986910be94e2e0fd808d04e94a3e9c5928f090249f29c5c48708f64a82222c7b308892d365a68ac70b0e2d4a9c4c8d70f9d4e1e3c787870e494e163cf8752a70710ac35386ab07b14bbe226865725de4dfa9c0c03b26f54dfe0fd809504e94df636486a90a354dee2ff845a90eb233443a47e7919a1f9a9bcc71b0a26047c364841307654dde305876d0d8d4dd63b7850b0d914b5e31592d6a6e7044c0c2537188521ecc0fa8440a6df1eb43b9536d8f6607d4221536b88261eb422153698f4210da9b3c8d7101d4d963029176a6c74d643d4879aa6c3051c0a090b88e3f1c3438f879aa6bf02541394841920621029aec2f1060e2bf21abc42506ad4d6e229806308e920ce48b88328ff3242c3fc53598e661cc42fa53578cc21a52115c1ff04554b5e0ff92d6a6ab10a43d883a308894d4e2148444a6a3181c38c8642a69f1cd42d1877289a71ce4269857aa69b1cbc0ae83bca69716a42e2534988561d043cd53478d6a040c19441b58d4a17d436f86ca836706cc0e581b4a68b20443e4c9050f914c7698e8607249d4d0e0d1811aa6831274916533f8ce64cf69908812a67722bc48b87e8a673121c91648e3849a081a3dfc7bf11c619c299bc247051e081a99ac5dd0bae11ca999c69b0ce14cc6023807ea65f194c338532d8caa0a7c338532b819206340cc81dea65311e4916532780b60164007931f264b0f1c0ef532390e24c8647888e2a63f067c06453198326077a413d319104d4c76307922d0bba175c23c848724723e9c02f8472a6371bb409d83709117222c98cc90310dd4c5e06f8fa6a62b222c481880ea6270064008807ea6231acc3a0832aa61f1bb409d853ca61b222c48187cea6171c14388879aa61305f405c530782561b540a893058e024c0e3f888cf11fd4c06289811ea5ff073c0e682e10f2a0dca97ec42502521b5c1ac8701109a245c47a41258e6a15ea08fc1250026047a97dd2fb054a0a8c79f52fb9e560aac7b7408781360322042c087001e021297cc64125ef1c2c38e879a8cef188412c836100ca08b2339c6770b9219ca97ac0f502354bce329867481eb03d407981dea59310bc16f482584064b223e3c7c71049220646688809127224c41348799206222a3dbc7b710f1235e4818826800b0014000865504e5229e064802102351f063e088a68f771eec46b487b8f7621ea978c88f11e22292977c49325db1f1441752eb8cea222c449c90311bd2076482881c85b710bc16d47c58f8a224a974c81d120a20a2973c51125c54b9680786092035206e481881aa5c7114422f482b91e220aa970c0f909fe048a3f0c8ef0fc14b7e09a813900554b7609b81330055110e2148442a5b71cd496cc1670af54b5e034822ca5ab10140f88442a5a7215c48b8906a5a303dc19446cf8f1a1e2c13c82de8d931b3c2ed86c8a59f4b3c968839706fe2e7a968d2cf1a460df45de52cf87220de41c78ba8a0630a94151828f20614b368c982ab202d4b2e96584e709e648aa965d22d09da491a964c0f70d560ca2963c1cd03a606c2962c1cf03aa06c27e7c479090e120c7e74a0786b60eb2103c1f7040d27ee0ff85e3064208ba49ac93514a2250417b89fa926b24d450382f312a14b0e07b802b0bde0caa960c2f506162bea49ac2f5061624d295fc06100ca077a95ec2f506162c1a95dc04902454ae627484f321fd4ade95b92b9005e00cc7f752b9a56e3d0401c8f28a56f00c401b803d1e55) (q (ReplayFast.packedGroup 6 0x200a961c1e5038a033c06e9459178e4b0c3fd546b8b6e108c18a934d28d321740e4812902622f4a696cd271a5a2ea49bd880382561b6e401889e8c2f16ec2118857112e1f0c40583bf077a12e425d80950cae0c6c2908617092a1f1436d546782621b6498454658e5a1cac6a654638e5a055c3cf8315077a215c4838752a8b70e849a987890f16515aa02c801030d1f763ff885c8ef307946b58429088a1ecc9b683770ef2100c66d80b11afe033c3ee85810b8a150c5ed810900ea2a3e0a9940501c51f760f28a8f191201dc07187dd0ff2516a547c37703ca0e846988bdb0252042403a814926d2062a3bcc3770f6607943a28d4f083a108c0ab828d1afe16ec06787790b0216242e28d870a8615645ed8d8b021201d4095815315171fb43fa47798b761cb40ab842315162a3ca318d8702264dcc3fd87f70ffe211c42b889712220d2c1a383bf0eae1d4c300831b0caa19c43bc88df097611942ea54638b4a17142ac8bdb1b1604240958805030951864008752a8bf0124064545d84f24b22a2dc18b02122f6aa2ac21705ba0b6c3ca9454a8b3070406d8186a8af085c170945583b20dcaa29c327064a03fc2695451899a4c3aa09c4032825513e3ec8876a89b1e4c3b9544b814e0a1aa24c045263e00aaa23c51925c551160b385990361510e022944181ee0482a1fc5ad258950f62ec85e90d950036078800ca8331ffc4345413a83209dc22181cb039e504aa1dc16102c600aaa1cc12902a150de3c08526a86b058408b81aea8671e243c78772a8631f64473542f85160b12a16c7ab0e6e1dcaa15c6e50f3550a634784b8a84f1abc3cd54258d0a0b1aa11c03b016d508606382c2a83f017c03f541d8cce0a2aa0dc7350b2e1dcaa0cc2770f0e1e2c1eb81d527e5505e2d58772a82b09dc15f5413a7e61e441eb54118cbe0a12a07c60f25c550364748862a81722cc29353c9819607049e45409818604640d6540785b60b843488288a80b1fb43ef5403903221daa00c27b0cd54ffe21b935f02a14ff696e8372a7f71d042bf53f988c64fde36c81310a4d4fd610b92cea77f1a2c9df43238e7605a419183d8a7e709dc96453f18fda053245dc8bb0fed244e0b8857c900b1fe440248019002244a9f7c15d0e5e0efa816d02d056247729f6c28b05814fae13582c0a7d3017411553e78c4208aa9f2c12b02a14f8e9b4814aa7c3059c2be53df911224429eed33d0ce94f6e0b887410af94f2e0858184a7930efc13592c8a78b123425a53bf819e12e29d8c6070c8d4e3e39a857ca6f71a2c23184baa6d31fe43f5535f8fe221a29aec46309154cde021931f01014cae0ac872b097e15a23fec7e10ff920c63e08872901320c440453278256053298fc05900b6077a006c00d100d4c260e488d0a60f10a422252ff90ae0ef297ec1030d6a0caa977c00f0036048a961c7ed02a1248621793ca923f0124995491d80324c9a16fc1ff05bd246e217938e923307fc9d849178a9e4c1a48ac0372611242e1c592fc9213080c961490585f24f12481c5b7277d0e2604a92ee87030e241c048fb86124d72479c42126d123c6224937a91df195c9af48cf83a24bfa466c043263d22fe021808090db17f499b427183f609c213ac1fb04e909ce0fd8272892f113424b4359884a0d6210ac1f9042908460fc8210842707e4109420f83f2083a249c44d09250d56212835486a710941a943bb88460eea168c42705a10c760fe831c886f108421b445b8892116a263c44f098d11b6225846c8987113c26144cb889e132a262c44f098912e62dd84b8900721b4401486b90da21aa42ac86d10a9212e436884a906b21b441a47f390da1fca0e4c8cf03911ffe46787fe913b233c44e4889919e22fa3f1c8cf0fc5217e46788888fe3233c3f8483f90be20fa40cc85f10311f6642f87d8801b233400648c9919a23223ebc8cd0fad22a646688a891db23bc476489b91de226a443c8ef110d22b647d88ac908f23ec42348b391f622ca474c90b121122f648588bc90b3242c42c484592162112405c91710151f0e48b87c29177245c45d48af922e22ba44bc917112d215e48b8856909b245c42641ef91d207ba463c8e9118d057e478815e918b23c4462488f91e2223a41dc8f110751f4e47887d29073241441c45d5920617523dac9030f69228648188a08f0b24743c248d592421e12469c9190f09234648f8784901b246c3c2480b922a1e1236dc8f30db5175646885d4901323542ea480791a617520f7c80d03dd072640481c89007202c0e447f5900e07223e1c8030391057e3fa815e801b1f0c00647bd8f7a00323dcc7b900191ed63da800c8773108c1dc43bd88460ef21dfc423077d15a62db85688a4b16e429245298b7214a2291c5b90a45149e2dc8526896f16ec25b44bb8b7612ea248c44d092112562268494891f113424744c9889e132295cc4f725714e8621593a088bf114422f539f88524e7a222c1f508894eb60ff93aca77308049dc53a388564e8a9dac45727694d963049364a6ff195c9bf534b83e64d2a99ac05f26694c461019310a69b108c9a652e78c124b9a96dc5a325b50b7621782dc85c710bc171428384020a0a143c201050d0a1610082848937115424d52d184064b421b7c42d06dd0dce216837286eb10b41ba44dd88ae13721ecc42b07b10f4e21583d287a3) (ReplayFast.packedGroup 6 0x53a6216842f29cf017411354b78a9e52daa72c3f311e5538e211872d101553864268860a9bf44a423c912aa9bb08040ff82dca84f1acca1354db8e5a1d52a2ec02b278e5172a6cc6bb0d864e32a6bd2c905c209ec10d85f4a9ab1b542a586f8a853034ca1454d382e21d042bd54d18b52533e3d794c4a99b055ca65c72d077953262d587ab0d0a102c3b954c78dd60dd2a62c1f30b89530e3d794c18b4a1712a5fc40f088552f636c813106b152be1d394aea9770b84a03878b25a952e620083ed196952de09586d50a4952d6428885aa967216446954b19fda09148cc54af8f624d4aa56d4ad04a609148ab54ad9f56091c7b054ab995652a61c581290dae0d62a53c2ab054a406aa52c2ab054a402aa51d04d05464562a50d199054641f2a4fc17f03023ff2646c63319194b3696682a5054641daa4ec66f0eb1526e09d8540a9331b5437e5497825204ac65340fd820203f40ef5495808e020aa49c72d0e56352aa48c5870929523e0f583f30f4252361c78436a91710ac0b281dea87301d4a1c54898b665024a35802aa90f085c17146178262185aa42c19b01e9520e42c8862a903026c32f8286a8ff1aac365547d8b5e07cc9cb464b82b216149b946498c92175c325547b82621b640e4885306ad51e606b822105c151de02180c8a8eb133429e547382ae108c0f294730306036c06f87f50fda0522a39c7fb0fee1fb43e180dd029135766ae816b064951c630586c6a8df014c10a546d85b607641ba546980ea05426aed3471aba0c9aa31c66705114c4608481e3030947b639587548fbb0544291c7f110a511163ee818482c31d1429184451ad6058436451e586564c4435a857a9ad31e3c37386ed274a15ea6aec6b30af5348e022807e94a70c0c5984161966216cc0b083bf28d9215698f807e877f031c204939682c31d140b08b311a7e2ef442a83b3075a51b439693a703d2108c2d98a5314aa085c691815503aa059c17082db1ad21e2c13585b70b8a35741df8559019e2174a318d649a4710b42d99409278e077c16d827925b921563a281611a7e1cb43cf946910a905862d98161022e51ac0d780c70831215669f8d23062a2ef409492cf166216cc03a8a5314aa0c947c582f7010a34246ae868b10aa35942ac85c523d21e2c8f282e103aa50249e351e58432086c12d847323da11f48f25469966251a4a36c303198951a6a348b30a8d70584a355469818e16cc5298a5506120bdc63a8d09042e515413c946906e60db43ca86e705c20cac0ea946b822e06b2a34c5b303a6502496e546382560722a2cc18f263d514e00380b6a86f0c549a6540b862a0ef29f9c13110a911162228d2ca7e30d1c9f2c8450fd54f2607b83249af304ec29f44d586120c0c625444588524db43d984452696103c20283770ab213545a78af516462ac45a38b3d0f3e1cb4095868b10aa2c641d082fd15bd21562dc84230db20c541ab885511a913563d9934b0ab2150c214844506ee4db4202840f09aa35e2686c0cf019a34329b4c5dd0bde1b1a26ac3090606312c65b84d51716332c1d08cd903d2033c656815d28d535e65ed8d8b1afe07a4095807508c6033c0a887e91853225c457943709752d36170821904420eba3bcd3c705c11b3e22b84550af113562d98167281227b44f7842906120bdc6258c9d0742514c367811709aa15e42bd8105272a1e440ec92c88d9f4f1c0ef86cf0f221a44961802b0512019416d46cfa5920b849ca82190af2133409e46178db20d5a291c7450a4630846198ac7085211141bb86c90f6616942e28c290a8615640678b5f185e07a4a3645238e8a185c5a78b310d921ecc9a983770b4a171459e85430ab21a2c5588b470212078c0958463029a1fa43f58857112e22bc3fc937b096e148c29381c101a6123425e877d030a2c1c5a685770f221d049e48b228c2f1d143bc86170d9216946ae86cf0b0e35e46b452c3893205bc2be4d79819e16ec0f28bbd021201d49618d790b8a1e2c3c3878906120bdc1818c751a12331410b82dd05c209dc0ea81d90af6134c1ba84d506554b0e5de810903ca348c9678425025205243f487ef0f8605de3f0817701c51b3e6ae80cf03ca2ef408480750d9e17146bcc5430ab23594095937b28b2052a6a1c04500fe242600d811a8d9f1e2c3c48bbd00ea04243a2830905ee0c0c63a8d09198a1b3c6a183ad042e0b74170827703b2035c20d837521a63ee402289089a870c0c66282f71a120c2463a878b0f122ef403a810928ae348c96794631f52430c69f804527e6035c03f46178c2e34b63a286c890070e845d4461788524db422287b30b4a17142a185591006161c1bb81e50c2e07040e280cf01b603745e3810902a2349e9b481828c2f0c0c184837703ca185c2018ccb171651b466a461786ee07946a1946f0d1616ec1bb879f03ca055c3968d27069a0e8430b8b75190a1fa403a93e49a4f055c21181e51a4e34b4a3483bc9a8707946a18bc71af2108c0ab8075025605442dc8a8a90070ddc401840303ca0c0c9618ccb17164fc466a4d49a8162262693c1e502ae0c5469680cf1a4d200e1bb81e52586200c6a18bb51a924fc69bd810902564fc444c480386120794211815728c634b41d08c7d16ea200c6424d2d9a5a16ec693546f976a3524a36d37b00ea04ac0a894598fe6227a401d37b0b76))) (q (ReplayFast.packedGroup 6 0x36641148e3f001a17f404495251b5e36e41038db310264c84abc86550ca639f4a968ee29b7300341238e3e9b6700346d78d99045238fc2fe820710264c84abc869b2a12195432986730de2378c240847d0e8a089c044842d085e12746d98ef900ba08bc2eb85e30a1e1b126d9c8132642205c3eb880f10f2089c252849d1b3208a471f800d0bfa36f46d992f30ca652426d7cdaf1bee02246cc8227045238fc00685fd048e081c40b87d7093a12947818f21011e02cc05b80df02fa3714abe8e289b5f129c1134d99844e12ce22c84b31c7d089e71f80891b32089c146954f1b5e0a3c6e94daf854638fa113c00d01125494113806b1d165532113c2291c7e00342fe80892a4a089c103823129d2554c6d542279b3208a471f800d01125494113955308f2549c1988ea8844f204c99088170fae02246ee8dab2aba017405b822709563b5c0be8d231c1d36661148e3f001a17f40448d991b5e36e46d594e90462081c4099321095e089a6dcc00d01125494aba4daf9b3208a471f800d0bfa36bc6dc8dc1848e081a6dcce3f001a17f4044952510264c8423c84a31b724cca6d7c00d0112549423c84af1de5366671f800d01125494146954f1b320a3c23c8e7c9b330224ab18e3e89670a9425942299c7e00cc020802d066208a46cc94471b5508a671f8daf01121e342168797085e0174a93822f1d4a54a42eb85e329f6146439286ca844f38fc00685fd1dbe4ccc32a86532ab500366d78089001a549c75a8e3f06625542006cdaf1b82089c2548daf001a3c946e08daf1d16129c76d400d9b5e37cc71f8dc10066180415895411d0e3bfc047800d101e205c40988790fae4c8424a80b70cea161c78e84a5044f3a2c76d400d9b5e550471f82b10c020224a928eef00aa00cc22581f703b610b43cb842f040e08c41248229044e3ad42f186111d3e0ce4712951b0a7e54f478586a300193a1e6d78e3f1be60ac43008dc1006654b474395772aff09141035577811a205c3eb956181be02caaa0c6550ca63a1ca968efe9c7f0224ab0842d085e01741178e3f2a82373401b8dfb007638ec2eb851908bd55866d780892a4a55da6cacd95006a00bc6ee4d959b5600ec6ca4e3f9c7e5506aa09560aaf70ba417f8d069bc7374ca968de2aaf317e4044869b0ce20a3414a82ab2a9e374a71fd5791b5e10bc2148e551b9a39642fc8e3f1c5e195414f82c10d36326c661867105e655ec4724e3f9b5e395434d95411c7636bc72a80892a4a38fcaa7828d2a5a390c32984a51c9e023c2fc867111ca1f5c05b817d090237ec6ce957d80ba348aabdc7d72a5d55e6aa084a71c7555de72a8e3f09023672abac4811d9555ce41787d71cb555066d780892a4a5502aafc2f706162e4a745cdaf01125494243847b1ddd36be044842d085e4e6412c8daf1d1638ccaaf8dfaaac312a471d4e8b9b5e0224216842f27320964a9444b381120a34aa782a3051e558c6e984b31d1554a6a9c95291c120ce47465529867e55826ccc03d2a523662ab8c6a9273955be303850f25c555b6304956b8c4219026d7c42d011210bc310822f1b5e006c00795698a320482ab3c42b085e55626d7cdaf011210b4217939904b238ec752882506623a42ab2c7171dd3181c3204db98ca63b8a6d7cdb91b5e02226dcc60701121884a92847b090a555c7744daf885a10bc9cc825b0c0e54946d7862108ee555c6dc5563851a0a3caa78e78aac30cc4a9c8e04aabf0ccca9c8e30aabb0234047955b9cf254b47675559858e0af432f828aaaaf1c5c320555591ae09d2aa9c479090e36baaa8d5391d3d553e215842d085e548614295210505553676584811b55552e07887b4aa9304aca4c9547a6060532aa2c30b05ee3402aa1c5e90d8d550672a84791c7d54fe354953d81f2141c9ce553b801e006c090552784ae53a2113c42b085a10bc11382290036549aa9cc42b085a10bca9bc327064a178ca9ac01b045d54ce14582beaa63026c145552f811a02caa96c42b085e54ae33480a7051554a601980311bf5549e2f1832c915322a440b5525885a10bca91c62b00d208baa90c5e1003208baa48c08f292202da739c08f1ce5547e295951780be11d2a78c0950cae1252a77c08f016d504643a845aa5cf1fc40a64e73902e1f5c05b4e6f8d521b12733c04d25cd3986215842f2a1538b6215842f282102260448e2c9cbf068c20b4e5d8bf24cca72dc08d016d37fe01081209ba30edc32a938a811353bc11894ed1cba0ce419883351bfe397c7308e732a2e1c6473785fd1cb6068c6e88039040e02243e9c7d31025396e215842929e2047a044c42b085e05d40d18dd1016e0224046808f1cb6399c334828aaa2f53b472e83312a2e397a739d4ed1cba0cd473083391bfe10ac214828d082e10640d1876d1ce554760269446aa3710b421495198e360eb2a8bc42d08520eb2a8ac60925c5544e39183acaa231aa4a87c6070d95543602294feaa17026c141550990221eec40993210bfa0a9434d86710b9a18eaa83c52b2749541630f8474aa070114a80c50729ff03e409054fd8c1e143c22f54fb808a144ca0754478c1e511a739ce7305623742a7cc04d25c553de307845ea9eb1db420c54f38c12117a9dac6a9276953be71694ed1cba10b4214833129dd53c635f841aa9df0ea472f54ed885610b4a75c6ab064d) (q (ReplayFast.packedGroup 6 0x2466a748918aba703fcae9408980720222979c03b08b537462ff92f2853b0a746e854098b665022995c585265557ee14f95faabef096cafb55db826e576a4b9c6ed12e5238e01988e29d430904750445f8c1e117a6eac0411ba953361f694ccaa0f13fca8354c98e6e5322a22c1f328894e06224938091df07ec4775481857252029dac507276953462af94d0abff57fcb008a3b07be269ab00c3e107f2262aaffca2714ae0fb44c755fda95a090c1288f6cabf7023432a8272923b026c15a805900ba2474a038282abf301140904d798dda35e2afbc6070e2e4ef2afac61b0c3a1e6aa5fc1f1297d57ce36b8356aa53102413b9528abe3026c04b92c8a663076c0e681d3263e4cc2af7c5e50bba1902af6c7392bcd57ae0338470abd3074c0e681acabcf059c26b85a10af55796330849aabc7097404255e18c4611caaefc7990f2a04e429f95dd80c6077aaedc21d06e5576609081acabaf185410944b389663772aeac2330019574e0eb95d1a84e0caaa4dc1ff08a618ac9ac4973a93604ec27e853e92e325c44b985f4ab9f079c0f681eb153157362b2958d0b22231445255cbab96044c0848bb6ab972d6c0888c1ca1ff12fc2c290feab930c541a355c7819e1a2c25d55c583ea1ecc2e253458072091406f8089268a01eaae1c09b051111060f88440ab83068c04d82b528bd56fe02e807eab7b1aac6f755bb8d561b1aadcc3c106e156de45788f4a8fb1594a3e82269103220440b55b5a6ce4dfa091c1a301ee048aad9c1a328bd56c600d8328ab5f1afc20f55ad84ae4eb2ad5c09b050d525602e9494ab530d6c19355a7834e047aad2c0c72575568e1c795a1829a4d7e9af8436ab3f0084091559d908e216aacdc175016d566607b811a9b8300e42fe82a31b81565e69e82f719e1513e22d944f016d565602293af0241238e2fe88e2ab2717f410352e78cbe0a22260c7b50982175236dc6db097121269738848ab23011412b8c628c1b1834971558f8cbe1a1aac6c5651d1d562e355958981ee0caa975c6ab25d5561e47c880cab0b0e7c48b5583911623c2ac0c653114a1f044478873092a000447855798ca6159424755778026176c97155758c1e143ca7c55638bd2138aaadc0a72aa719a424d55518d560caaaa7c019019137160208dc4aa9b01342888120a9671cbca599436aa8350343a9553d8596084aa9cc05f08e154b63d585af298954a63a0817107ad374e32985ff1ba5117e281845eaa4f03f427e939caa4b0d6c4fd8328a9f7015c10954f590b20ef2a48c2991f1151f62e884c8a8df03ac0be85651cb6132445087cea88f2294462858ca8230f04144538b8e6a15da999c80f040d4c8e2f1822c81df023c059408b889e03bc04587b4a5d70f041954493811e194c2494f258caa0a7c9c54ef386b608b2750c61528dd3a7640e87b89bdf0d6c1944de78dda526a6f1c08f0ca64bac2494dd9881a51f26eac03900663cd2403c213062220ec40f44b38c0601043c981d71baa0cd41988ddb1bb238bca8d8def1bd613cc4038de70a0e4ed42be848d1bc6391c259860300823a74103829b1bed391e216842904620ea2403c4f30c06010472388071d1e37ce418845a900f0cd46ed83311bb23a746fb86a30c060104224800d03f215946f1845b10ea0a6c32a8207100e08c411b861126a237ca74ec603008200346e4828d1cef08cc1034e4789e612ca717c42b0852069c7174e0f8082180c22d4e0b8f4a10dc702ce990df93726215842929e90eae6fd94ed07563a4419c8e0e8757382c6fd94ed0756375419c8dc89c071c6c9ba43ab8756380c70284f91c8e3a72701ce030755388630386a91c131c5c3654e038672380c7238e209c0713cc70e951b066238221d5ce7d0756380c73e83391ced3a3647c885a9cfb0ad473043ab8c06010421584291cfa381422d887710320eac146829b08321db47144e7d9d1a0ce421584291cfa3a82747c0f11d1d0eae3018041001a10b42148207066208c411b8e0907561c647124e8d85360ce43018041001a10b4214845b10ee2064103833f046208dc74683ab0e323a7a723c42b0852391a747c6a30991382e6fd94ed1de63a3c19c8e0a9e17182c3664ef39bf653b47794effa9da0cd47484ef386820cd47024eef8caa19d2771c71b0d953b5e38d86c89d531c8c3204e9990d624026fdd4ed1c7637ec719951b1c9638ec2168429075a1c642418e549d0f010ca0f4e47835238be3b7841a9bf7373421584291c5e3a647548e871c8e13c46fd81a308353a1e7548e99085610a4743841b0352393a754cea91c613a667188e991d530cbc71b4e999d52391c74c8e8789f213cc6fd8e4b00923a1a754c4ed1d331dbc7274e958bb23a2e2f486c49d0f068c9704e2f9c6237341998e2e9cfb1db415d84189c5f37ec006834f085610b42178429065e38dc0d1841b082e0ad471782cb19c633941c886bf19d938fe40d82129ba7116c99186709b8b12cc1034dbd8c0a19026dcc42b085a4f226d9c00d0412097a6d7c05f1a453666021807e8f7f13c422d44b3a822205a044c2b1040d003604495390019089e047856509290036113800d0112549474a84b308f23a42259cd99044e36e471f800d0bfa12cc253849d040e3a8474c88130d36194c3df4d99844e38fc02080391d2212a46ea4229a67a19c2113c2270952) (ReplayFast.packedGroup 6 0x121c87247498e920bdc17a8ae88e93324c1858ae28da70424a39429d8da6586c14e82a92c5d0a763c586d32c360a7421f8749198658bc219860722ad1d2630387489ca704ec65cc21706e51d26b17878b053a10fc8ab84330e92331c35e96028e93455c219869d0f1610fc2ec85d70e8a1d243a69195094a12b424f91752036462c01d962304d2098499a91811972331472982c90d29394e72b8e530d12324c10b8ca10dae203447c84770df132e68ab878b087e17643608cb92c120cf4a219094ac47588c61f80ef04720bc43e7912111ae3bccafd9132ac5f181c8b35603998a58061cb8b7e853b1e2c303916705520a74b008cc3279a2fdc1ff8cdd0d86333c08f811321295806303960122cd0a769b6829c97eb04445fa429dac62580c30391670552183c8ba96352c660a7499a962f2301244e3eb80ee853b183c3039175203600ec8b382a90bb617647b6826301be244cad49607228a44cca979389053958d625696030c0e459c15496338f221e2c3b99620ac63580c303916705521e443c5961d0ee61af436183b3279a12b408f901b212a05ec5f0962d86122adab01d6030c0e459c30791752c5a4cd48c0874d232a58be23b85bd232158b6303860f22ea17642eb8f6d04c611ec34a9181043211cab01c60722ce1d348ca874505521e2cb128443279a072c256901b2c0602147b65603a2ce1e4406f8acb2c0608ec1eb8ef3224102e636b8700816b02e400080b4ac57017c9cd562985fe0bec6395627860a2bcab12d62315d20c1c565562386120c2c61f5621998e587e1858af6ac3b31341848af6ac371b4c3039198ab0f561c38056138bb2175c34a53c18dae1a7c38088eb91f223aa71cc48523251b4e2ec878b0c5e1b4c21f8e390d36584c1548295222e4524893809b04a20a1c16a8261278231cab0bd6172c330e441c78bdaac2f35ac1cb8bbaac2b31cc644839d16e5584e34d878b087e330cb0891492c030fccb008cdcac230e3c5c4560d85e6326a71cc78b0da610fc31785d91c7245a488b915905220944219913501360a1c16a826118e657361818ad29c731e2c369843f0c5e45a48ac8251086630fc71c8268a97311e48bb541785aa1a5265cd41707e60f7465c541799620f9c66353e9998a0e3c5c552d1ac263122489c5db0bb2175c3c8960906b60ca400d8169045e0b541eb48e181f60ca2449c05f08e51b4e31785d911261b4c48982a9052a445c89384a90136456c14382d511c2098a489c6d3112618bc2ec911722d212a41489177226a026c14382d527d11b4e449862f0da6244ca0b869b25a2098c99a94b90f221e2c3b98cdd0e9a45fc307847922e54b4696894b98b56583a968c5db0bb21e443c5877329723374b04874d06b6406496881b3212605ec5fb54178c5e505c1318e398c1e38e48bb541784ae44c67b784870c1e45da489c6d3046217643c8878b095a12a4251877312261a6ca5c8cdd076a1d348b991890ca6397446f88d710364dfc24391311ed6026c12b8287223e0b24aeb933500ae45fa489c4a90c5e45dc48993e984c638e623c9335230538d627286c89227095c9f4474b8902460a369c62f0da645a434d900d0e96098c470860f22b5238699a847922b91d2e12b8f6301be2bca369c23106ee17dc3c8878b0d1212b425484a30ee645a434d89e913ca337471a8e3922ca456c8af87470e96194c72e88df11c21eec2438f6304ae445430a86d30ba9224e4498913222f445c15482a72039445e80682ab22d13bce2ec85d72c19244e2ec87910f1612b4251877312260aa4148913501360a1c16a9123047a57347798c8b08022faa779c30315c2100455a49138f221e2c3b9916522d21a6c14a91270136570c14382d5222a08f4ae68c8b17d6161c4898c869127224c7799417047a448c34d91170d7a18e466d51178d3633743a6911f0c1e445c24185bd2239505eb088c490d36183c8bb84871ede505c62686bd2c2718cc62554178f16584ca0b85172b29505e80e9097282e05ec5f05613a03a465c0c08be1279a0fcc61f5417a79a4f0461f4ef3ac26224e3c8878b1126505c7795605a2ee4fa62438f6e9de7176c2ec85d70f16585c1298ef30d365854a5c4ef38bb2175c3c58f6f00ba4fa477982d52c12451c89a94b92c0a0edc1838cb0ac2f5844624869b203a585c7b780df1595585e2ec85d700ba4fa477982d52c12451c89a83b71879224eb0885d722d2403434d8c4904a63d8c9f482c905aa449c32a95fb11263972b08c7910f1612b43b996112c26585c34d8c4919ba08f43a6911eac2f448c11e95cd26da31345f083f9187d584e8b491150d3608f462456118f221e2c25687730bb617642eb96112c265856b0495b186b656c47795613a97218dcae68c4d187a0fb45f05611a2d21a6c62482531ec6010c631560f8f163374a5c83f307fe330c96a8bf68da718ec3698483101623d437e54b999ba32d4a5c83e1279a330ab06c2d50456582e00c8286ac131e441e983d505aa028c143560785aa0a12b02d3cd29720c24b01cab715ce0fb457b56018f221e2ca0b54b997ee52e466e55cda7824f346398ad3060630faa61c55f298555262a79548a8bb5374a2e54d7a71a535aa3dc5b928f52d3606b8b4c896753b4259550989da57323dfc03f0f7d53a61239508a943529ca50549d8f3e5272a1cc1e92871)))) (q (q (ReplayFast.packedGroup 6 0x8bab32c2d52d3d537ea5385d72c520b9421c96a102c244c4a6f8add0e362d3cb2e8aaea9bf59dc14a84390f320bec63d860f0e3659940ef82d729be44cab32c3af16e604ec03a966519055a862eb8ef32cfe5a7eb4d9677052a44cc240912aa94f181c2ec85d72d4210e4a5382632cfe5a7c34a56a3a9421a6cb4ed13505264072a53c5d72d420bf417583030bb22b34b4e91312cee1a6c14a866f294e44cc57084072b855a762eb8ef32cfe5a72b50c2fd05d60c0c1808ad315fa098cb3f969f85aa5a76b3b869b052a44cab29c0d52ca55a6e7b79691852a3d72b31c2ab052a401aa70c7a503d653827e7c4371d321c02424d3d5022221226c9c12b025234aa3decfe51f9e3f0a0b0c1d52cc60b6a086c1611b2501b63ce80cf0b7607a437e88ff11ea1fc444e81c929c6202c0a681510972039c049872b02120434036815f82be1ef2b46c17102ce1072172d68d15ba0b94582568d85d20bec62b5679955e0ba45cc566780ce14cc23a563787860caaabdc8470ff54cc6abd8b2f05ce2c12898d131266258da17cc2f905ca341ab14d629120a2b72425c84b1201590647c86fcac731cb49f956378f3211d49ad80192cf152ae18a95f2a6631e6429995e10032035c99853d582220d2a415c29d10564f54b49968d2c6e01ac1ed87952d22336ca55825b17121e940f5839d0aae10dc43287ed2c8152ae1ed96372d1a5a4466d806b04c201745c487a507b6175c3ca81eb073a10dc43287ed108e2144a55822f2cce58e2b48d6112d215a360429636accf0c4c1ed8344ac6f175cb46826904be18fc3048cdb2c6e59fcb33568dad1a5a4e9838cc2ad1b31245c4839900f23d829eac82b053a0ddcb46806b27aa5a4c1d083a7171232ac66d85572d3304a43c586892d2e05440a781e302222fdc6678413080a4d2c66e8cb50ab21e7439693f319a55a5e36b87e90fe2213447f8357062a32d42038cdd2d2b1e7437e569387b6330cb498cdb04ae01ac5c487a506ee1e540f58557086e21943f6884702a2049c0948cab06ea0c4c1a2569386ee5a46b498b88a7ab0214b46491d8f32010c03e891d27a95a3e8c8823d22395a36415968f0c0e0ddcb4683a1074e098c5c48cdb19560824a5488530fe2155ca1c8af2ad1b5a3466d8c492d222bcaaa7c00f2a9d5a4631c80771ed95a361d18b8918922bcc0398f6d047a3d6c96b968cad1f181c415968f04c65a442ec85d7075a085c34a56938d7a1b0466e8ccf291e0444432884706955a465c485d90bae1a5413182192bc25a366648af300ea5a347b6568f9056589e661962718915a367b3846308fa334c2ae8f68acbb01e431c8f6c905720ac303965cacb7596c6568379198959a61c78c3eaccf452cb348f60acbb4c1cb2e54b9a33252e48c1565dacba599c130968b8e92592c10b837d071e3282b2ed667260e5a2c1c9965cad1730fc1c7965cad13310c1848aecad0f064c064566facde0bc41848ae2914f0124453482b8c0e20aab42d4e311e9561e5c08b8d16f62e1c2dd84250dae1cacac3567b8f324e6c00c80d72cf3019c998d407264a0b6a898d5e108de006406b95df280e0f1c16d482b86ee44c4118967b07420e9c14e967904ae5a1434d869d087217642eb86d310561a52974d2e9042520ae98993352302448430c8057053a0f6c2ec87990592084c411881f10ea20acb43901b2bf644cc16b82892d120f1c99881dead13406c8ba84770e06464447b85bd108a46549c084f906955a1e989804328ee01fc02c94baad0b0a74b3d9131074e0e8421c8377233218cc36956798bae098cb3f96790bae098cb3f9676a2630214898568386c208b2898d1310d363db4b23965eacdf2b2c17b8c38ac8f01d4b235131a26246629b2d66f26ca3d9423b8f66a6cb11fc242916a9c734d9471c8f6eacf759ec14e568189ca047ab3fc06908e559f638d83b2acf70f6cb3d962504ba095c3a482c904620ddcb3e869b0d3a448499a91810c32015c109882310ea183c8ba8477232216f438d91952c62592c38188f7108a0d2c08684f911e159f6b12825d233218ccb189335230611f438d9192acf7181c3a4962504c60864af096772cf31a6c7b6918108f6183c8ba5677a3321d2c7b75675953a59ce17b8b78ace3323c17b8ae4acdf3da48b8847b22f959b6b369176910b118c9ae8527115e2212b36c25f1ede11ec8c1806927355386a5494e1086d59ae34e8543121658c2b34c47b2299599e8ac869b22ad5986b308c40accb118c7b353c18f464f02443c88711f9598e1e380a3280d59862318c44acbf2a741848b62acbb2d8c1838b7eacb70dfc1c88ca0acb31e641948327078603ec0ef565788f64752b2ac5a52b89594e04d82daaca301d4574564f839e067c04382daac9b118c293564b96fe0c2c54e56498a8601d45748ae503d610dc09488650abe1fb457681110299591e03c8acaac8b135457a5643ac860bd41838c38ac8730fc1788c92ac830544093812906e632aaa55c209042e52aab1fc14d2c7b06fc0c1563b8c723122b1cc3712636049c669854f02a158de1cb8b88ac6b2bb41858cbcac6712042439280ac633314b17c30b15e9586e3198cb795ea0bdc64e46d388620f6c57a8b8b195a332cb0d81290b76104c2038bf90da632dab11cc9f05ee2bdab0dc16119bd229e0d188a6ac13008406456039eb2) (q (ReplayFast.packedGroup 6 0x581c1228233048e090cb2f810903c64db4b0e8ae5074659143d181532a92150c2aa8aef2b8a2bb4280930eacdf1604ae2561d87b6078c084812902921fa43f5884d11d20d4ca5e8359062a2bbc3be8ae7080e58749c285810b0e16245788aed099a534a631c27f05fa0c241228233048e090c97285db0f164b549b581f12c3a4d4c3cf965f0c0e318c1d196450d9216a49a5946b0a860cac0a9808523430ce47cc4c6395ce1e443c58ae5064e0c548d089191f31054e38188ff0fe2053e0a981b9029d09feadc92e50f16318cb378c4905420a9481882a3123a3bcc0b0827f26a64134467969c84ff183c16b87990872077c093837718f616ec5f58add0f222dcc0849473200631a408f850704fe145c2bd96a9abca12d2b37c60f0c0e59bc15282a32942419424392fb266a5a8e23c906aacdf318c9728c41260e2b2c06785bb0f2a0ddcb038acb03ca181c5b181092d46312c1d796a90d86047cb37808501be18cc7ab56a9989658743cf86c92a92311409d85592d565712b51cb6306ee079430383a30e361b0461d95c5023e1094094966f01be05243f485950f860564623566fa0021a6c8015603837e0612631c60f2b724b942ed85d90f164f3496a8c6318920a9481882a305124e54010832b20760ce480181a70969318e3c581f126a64b549e6860f0c0e1764b0182a520620a8ca509065051200442438c6325f5580e620936b0f162b2c0f8935316c6580c3648c4b2696150c2ac8c45110b1b5409580750c662212b01c5ad2cdd247615082a50546416226ad2e5260e0a74adc92e52c4a229c26a82470466091430396a3040a580c5fb891d2d522e22b51c607048a08cc12388a705fa5a8cb03891d2cbe5aa60848f56ad47181cb01c4390bae064c969891d1eed4b4e3c8878b0f2a537c49044d5ac4a4b9445386070c1e135462482a5051e4b4c5f595b9123a2dcc0849603221d4b4e1ed85d90826101464595c318d242a439696a906720eec64488570f3a241c3a844d5ac4a4b9445383770bb21354152828f06064b4cb0396cf2d6a5b4420386c32b865a8c08990a8ada30c0c3648a9b0f46581c08481e32a9212b4b6b8ad8ad9f581c18186c10d7a2a6cb518ae102121624256910ca5a70f6c209840515c2570c568879f21521cb419c875125a60eea26ad5b92c4a4b941bb96cf2da2597c56584d50f46581c0f283db01560424aa484ad188a5b7420386c3187a310c0ab855503061fec3f6964702a55b7636496d78ab25712b68c71b2c595b3e56586070bae1e2c20981a92cde13543648acb123a597cae2855908de598403a86331fa559be38d94c4ac5b12b4ae256278d361beab12d36d25c9581eb0382fd2c59581e55a830317c156e6172966f18922bcc1778c9aa5cb5734b1296269c7311cc06b82da905701a4af0429d8f161e5414e882b1c724b94b6b96d126a60734b5e96632d9e56e413083730c7e5b72adcc5d90bae1e5402e82d52c0e56e411756ddada60c0cb5c56d190565b7471c96d72cc64cc416a860704c15b26b64807eac335b7cb0c96d0adbf0c041818a5306fe2c32b6ec29d2d7a4b92b6dc30106062ca2529c30114a55b6614a9124adaf021497256838f4a4ffa972ce3910565a0c97256d59a320ba45a756d3ada60e5c1bf8aa0ada72c641be8ab0a5cb4c1c97256b595be0c0c644566d872e3222972c5d72b9a097c134862f0c124becb3f96b508f64b94b3656d19ad60dfc69056cfa94a4562b41ce39260e5a0ab66cab902122a7ab5cd6b9072e0dfc5d356b99a620df45ed56a386060bf456b569d98c20df45b956839c7220ac2ec85d72d3a097c13486092cfe5a8cad59682ad47175cb3f860905aa5a0a998d33106020c0c1758afc873f0e7c5dd569b80ca08b2b41d69b2d0611ecb5c4f5b849e08e47ad569dab9a20aab02d60523312f2e2a585511795598eb31969c98c710e43cc8c6300fa058498f4e399c72578cb5152e585564b92b65cbd108c62f129ffc1eb27fd5ab602b95d6ad4738e4b56829d2d4620aab41d68322ed5ae6895829523055a8e99a82570bb2175cb5e96a308721a5499a879902c24c7c03f80472d715a8eb5e96b529425ae423e8047259a4c4c03f96c9050e5a8c99856c98f320584b63c5c3263d5b1604c9686ad8712b42e256c1969e0bfc6b556bfad6e45dab5ed31300865a1c989879910ab010c4668854ad77016c2a056b9ad6a528423c94b92d6f0aac80756b5a0225ace1559182923b010c631891c85cb0b9418182eb05fa2b32b58d5c52d5f16acb14c5a50d915736b14890506025732b56c0851c715aae280853cad431014a3b5683852a44a217cc2f906020bac17e8c52acef528497d848925995996240901085f30be463982e718ad593e034822aac173d6c11e8f6ca9bf0194b414e3990560a7471c960aa94f3da411d911c9c731824a5394df0bb2175cb3282592cee182431785d7266238e49b282ab273644c4007964f25f64b3424292e4accb1824a5394df0bae58a417284390c924d941d192d72261582e14e882b294e599413185d72c155996a5394df2c5210e4ae282e50bae5a842529664ad531b045b9811118fd5a9e8c98295225d5a9684a869b212d59de21c86952ccb44c49b254df8c0e537a982c6d7260a50e2a6fd4a70bae537c131960bacfe599413185d90bae4cc41d0969f2c16) (ReplayFast.packedGroup 6 0x1fc02384b5091a1c0c47f87f1113a12e45c094391945408634d933520d208c42ec85f70bae1e6434a82c926da4c1c0fa82572042058402b8619263e084c03f881b005a4cca7bcc09108ca08c42fb8f7920fa00e4103880f10364cd495482310bb2175c34a82c9260e095c7f6d4fb23713de6048863326da4c1c0fa837707420e9c36945d3ad5a46c2232c091086208c42ec85f70bae098c232869b23b6203c40988d71076174c34a82c905aa0c34afd80df1f0d174e2eb8f3d2cfe41a423d90630bb2175c34a82c905aa174a232c2630412024413483a70742175cb3f84651fda41f495480df08fe2a745728af512171e8c4854465812209a41d385f71ef2586a048c09108ca0c041818b2705460a942eb889320d6118c59591af0c0e52828d7c63308fa294c2ae92cc88cb181c3078464a0df011cadf45d3a05e1274477906e88cb174c34d85d701221d244498cbb059208c42fb9649101e205c40d8875238a595c01c826106ee1a6c34e8749059201ac11892a108ca46bc23b88f1236e1c6cb25969d2c614a861bb869b0d3a49fc47892a12c62154424588870e054a8638d964b0aa64a82b2bd02108ca41a28e2c5f704621a6cb24880f04ae4712b24c2070112010483151c58d3647143a482c911ae57ecb2451c58e920b54b4591c4ac931a6cb45904a8ba7181c30785d29c7f38fc40752a3abf24a4600d807e8ba7175c0488749112632ec16482310bee4d9c01c8207101e174c40d826125224aa48dc846588ce119410952918c6658c438d86c12c9658d42a9929108f24a8a9b3d3352689174e3a48cbb059208c4344805d042e0b54af096ed268a00e410385d3025e203a2e9d1df23a211e48eb412f91ae00e410388170fae10942dd81f711de02341378e5b2dc209cc0ab81e5019e174c36d812d025e1ed29a2d07d2d464192048c091054a40c41519331123a4bec16a82630c124194242847b259a41ac2e1967aa3b7081c04480331e79024630385f70e923de434d869d04d2098c10482192bc2085cb7682d506ee08c4048902f1f0e475406f805508fe2ba4b71934523b60fc4b24966a81231a6c131874905b20b5410b82c90462176c2fb87912df61d140488ae92dc20fcc82b841f083207cc0b2965907b10246118874905921a6c13182172dda32ec344964b019e1954212812900ea07a479e809126ce022265dccbb06162baa7bcc2c90462098c10482d504325784ac38fdb2cde3de27edc039040e203c46b96e101be3fb47ea847911de3f2424e8fdaab0f41f479f848120d51f7e13f829d0fbe17642eb9587054a0a3c34a965709525bc2ac3d6572b0e2bcc9839699971201d41bb83a1074e32ac66d85572d324db27bccf8905aa3de2b2bc78b2d7a4c4c9e69476ab0f17642eb86950952128c25696f50d361a74152878b26da4c1c0fa85c506ee0e841d386d30c0e0b2411885f70bae098c10482d52cfe561c3a296fb239e595c7c356fb8caa5be60028674ab0f150c38188ff113a1e4434493f10d92561c2ac96ef15ca328c65396f788c6571ab7ad6f5051e17642eb84a90d2a5bc6b789306adeb12a49b6930703ea0ddc1d083a70da6181c2eb82632cfe18ccb61cfed252a11ec95456278caa19c4002c8df11ce235c40c8005040d02462dd88ef04e6024436d47df8fbe4cc414e828f054a09fcb6185d709525bd412f82d52c4d5bd625496f1ade2181c13156f184b20b548ef8f89090e47423efc27f0fbe5bc46618af305e6326cb61d6c32de95bc63ef827f0e925bc4b7a54fb8c3253eab7ac0430bb61e443ca96bd00fe4c4c00d80590432576ca3b940702ca0ca41ea56f18e925b0e12b804300fe4c4c02c805b28ee501c0f9948a8fbf09fcb788cc315e60bcc64d87df04d2097c317863f0412085c66d8cab0f4a5bbc5c447df95e6330c0f68b8906ee2bcc66480cf01561a2403a80e30fbe1f6c3f68897097611842318cd32d86150cb7a56c38f161e54b6181cd0a7d5bd60a785590222333ab78c27f0e925bd4134825f0c5e18fc10496f0adeb12b425486072c961d242eb878b04c6085cb3f83ad0e361b04a629635023e04442a9928f1ea55bce10b83acade3085cb1887a32dda592cb77c55712155bb6650830b15c95bae02283392005483e8838339241d58de07f9636add3079c1fc88f2adcf03f427056e585f2590c62456e180725b84a9756e3807202d4b70c7d3040d5b7e7ac83391f355b76231863325515b4690b8339221d5b3e0ac940523d95a36b46928108fe4a42b46c47b090a4a8ab37d1d70902477ab13d67f1f12474423d91d6829304240a451a1a3423d5a9f8d68d0af94c563918648a0474c5424a4ef398c606260c481b70315318e3cf87fb0ffe23e448893930eb21df4b1344d5807a081a13fc29d09aa09fc1198c63054a40c41518ef32045318e972930718c609fc1228233048e090c9f88bf725ca2bcc664936d0b762e24084966f19b65aac3bb8557029e4c0c37f56ab8aae054ab37c10907b607941d18cab02520524a3987e90fd632d442688e9080e0d64a5e8cdd0eee1df4669855d2cde1d4a9f8c245048e090c972878b279a4b549b58cdd171232d41ed8af30f1607a49f88cdb0f3a245c669961d199e1554b4ec11102a558762ac934aa7e30e8ca688cab199e04a418a811127e20522631c27f25ca318c983830905fa))) (q (ReplayFast.packedGroup 6 0x4a661d0945b042e233a4aec95d12be17d24f6c9ed13de17d2729c3a11ca506ee0dd92e49357493c12391529233460423d9174913f1b5445788f50e011fce30082068377024434986450f161a244d580852c8a591c98381f526da0ddc89881bb29860e8c94c8553113e24642ae87f315e633246698cab26bf033c52547f386122bac57787f315c9227ea6192990aa6591c6248c4118761fcc622855d26be227a0ddd30706ee5914b2380852bfa155cb1d8fd31fca5c1c2ac96612e4e33240dd8cd2ae4f155c1848aeb03762bbab83c0851fca15841d7968f8d52379ab1dc6332c7546de122919092331e443c59707123246dcb475725822218d43d1855502a55c8e5fa8b8302262d5ab90d2df0a7d46de1238233236d1c0e35486ca8dff1c0c3bb86feae3f1dbc36449ab8d221a4c04889ab2d120c244f389eb27195a26498892f0be926ae4d589ad27195916b2f8b88abfb591466d54adabfa093ca565299ad12333a93dcfcb2532121c93d571d81b2077ab8dc84d2be55c664839392917314fc45c8538ae2f027c143570982222fa2b53d7092d4d034e0698a4b8262292ab8ac72b02b25c4e3a9880103095c4609593feade35bc4483570f82523172b86c3f7073a23cab13c8f911d2589a525c4630db2292ab85c85106ad5c2614782a523b95c1e7b482471fc93dde12382331eed5c161fc9682ac030e44b0057039126098a890c253047609148905663851e3e22818d0312cc55c0613095bf04d15bfe095814aadfb042c0c453e182ce16842be45a38b464f82b7dccbf2deb01d49a2502fa05e1bf2b79d5470df95bc636b94e2add70ddc1d086fd0dae2a82b72c5b729652a3e54783fb021207040e28d26adab0ddc1344a8f83d202c40848a8ead9304240888c0286a721341a956bd8042006c06c435390ae0d4c16583baad6b04ec1ba56ad848a4252b51c1310a495a662a193c0ad2f594ca03565facbe0bf41818a9aacb359645f5567b99160bec5a8567182120444615566f825651ca5fac10917e952ce21294b2acd75b5466d565d842e0982b2ccbf705f62b12620cad506063102b2bd64505fa5ad2b24c1571a4d52aeb2182e919d652ac67c5643962e2c84a55c1292955589e3a8877d0df9586e64482fb169d44c64159130a24b0814b2e5025a24a402c1479024a24b0a8c1499124ac232b141748c08ac1f336c6558bf702525a5c0f1960ea78318cc9e048eb8d3e23ac381560f8212053265bccb705d60c0c583560dace20bac1818af8a7eb1fc49b3c8ff017135260ab91b4949f072c2bd48b5916a2eea525cd49097522d617f8aae88cf155c2a98d868423155c68c40ed85420a9c80b40af965e033c2dd81e9149e292c6908211084a04a4a1c87e90fde213444b87c30fc257cc25c84bb01da024c071846729f602bc74e41bb88c646bc9a288b50376226c25d535f895617129a2c12b235e4cce99d8150a6070c0c5524749a6621d2245cc13509c11fce09484630db2149c45a88b911361fcc9bd81bb02a14aa686f90eb08f2441a950c02102c65762947d3f504c146be2ab812b235d4a060e98374a3b704a4af951c58afa15dc0b5939ca3732c5c17f8d20a36b04a48d8c1091a4d08465978d21177601d409494a903d208428d7c46320771b54293502f91d223da693c1e31a4e0532048c60b012140861318217075a09a27f6c5970af93f6e0e284ba8f7b4a3c3de490b8c66155c4854f83a6623de63a48f2d95e6326eb068cc285f35b9417c964319860bb464d4a8b890e12048b5491d8dae0e2c380489f9fca1a6c7f3486795160532408c1eb02120fc49af814e8fbf03fc0ef47dd8a9a3352338d30302a117deb7982628ba71864236430d82e205a4270429d82a209fe98186fc8423155c3ee4091853a09fc3ef85d90bae1a5404882a520620a8c48e82d50c0e17642eb86952942098c449906b268a11f402396c925990246303809081b704ec1b94091853a09fc3ef809115e6332406785d90bae1a5416482310bee1a2406d9627042201ac186826106ee2e240f485d30112204c41d9321061e19cc33887450ca612e444f886b11e60f6cb0745d383d2033c344969901c6330c3ed87e1112e219c25c848d291e33742d5860f09690c3611882c92c4e16ec3c586890f2a0b5410b825719564c1c2128cc3061a022440993210ce619c43d086530ca212e444d87850dae1b6466d8cd3070b1574392430d84ae58448124211846217dc2eb826305aa59fc097808901be204c7c38f812642397423c86531efe12747c1412f9e5a40ac240902e81b702445798cc90bb2175c34a82c9046217dc06d8893025e09842e98039040e203c40d82111fda4aa2108c37715e608c43448b890422183c1864211819e11e424191b50976185410888990fda50e2097c2c9046217dc34482d5042e095c65593071986174c01c8207101e204409787bb238e477c8eb83850c2618ea2e9c60f26cd036e16482310bee175c13182d52cfe561c06f8fdb1f11024630380db123a0a8c81882a50122176c2ec85d70f321a5416a82d7260e07d413181610742596498f903b2dd601fa232d36b0d910c3694085d32529036e3038091046217dc2328f790d3a1a6c8108089102620ec21882310bb2175c3cc86890d2a0b249b6930703ea0c341bb825707420e9c36980db02c25ac498f85430b7a) (q (ReplayFast.packedGroup 6 0x33743ce81112b722bcc1d081e92c6a32aa25dc10907e2078c25d8436ac1f583cb3ac10f00da3cb2b23c1eb0f4a58d2b11c10b03d60fe42c488f30977219443487ed0ffe12eab07c10f00da1e2c0fa96232c8e169c2e28543260e583c9b65647ac464db41ed930706ee07d4087878b17ee33740f1879d0212552466985590b8a16042c98cd702b21cac400c18510024e4ab22d5e10a8158d609486d72de5588e9b69307021e01b466785552c1f56e41bb83a12c1d04de1b8836f026e08aab06c1092a8d580eb429498ab571e442668de70aee188c9ab4e05873a3814a47532b87ca51ca267c4cf0a79394e0e5844299331624b894bef8aba35e24f4c15707ca4dca291c109062a053429195f293cb18cc38048998092046a40fc6590d0d1fd62d981b28da707fc101836e8acf198cad544bbac06053225cc5b926561cac45e88d288d71624222d4cd07da055c2224359a18216f4861427f8c3619020ddc8f902a318cc37f410f80da1d24adc936700da32dc3d1810f00da1e2cadc87492cea4c1c1d081bb04fe153c319815084ff325c17b8aee83771d24983936d07b60ddc0fa96752c3a15640dd85c503c604242c085a70b26588c631818502b2326417b8af0821f01b4adc874926ce043a0ddcbef05ee2ada087c06d021e1e2cadc87492cea32dc3d18555260e4db41bb83a107b6583409486d72e6a07a4b98410f992a0bdc576406d8da602440368b8913ce27ac9c6810f0d72336a087caf31992279c4f5938d0126043c669815f8a9e07a4b7a410f8d261e54073c5592c8901b63698af3199e2e2436981bb00da4d9c66181ed01ce3324088838f021e334c0958549029a1fa43f688af10ca539466e952d17ee56843bb964c821f1b4c0dd806d26ce330c3ca80e70122279c4f5938d071e04440f68cc9019e1a4cb838cab0252043c2a9814c821f10843ca8cc90b761fa43f687c310ca539466e952d17ee056466b84d7027101b63698b890da6336c66480cf037615540f4809304fe334c09586d500da043c66e8cab08d6330c3d2815e84ff1b4c04980e70122279c4f5938d03761a4c3ca972f195604a421281e90aaa332406785bb04fe50e409c8cdd0fd2135ca9687c319ae05645fb40e78da6332406786890a862e240f480e70aba334c03a8463025612ec44c87ed0222052a073c6d319b6150c0dd81e906b2334c09586d5012601b466e810f01ce11ae66d809326da4dacb07415f884a1b542dd87910d125ccc44c87f5101a12e40aa8567091a3fb466b410fa532039eb1a8cc280db1b4c03681ba81270ddc1ce969280db1e7436a812b03d2332406785bb13d22794344806d195610941c597332a9222643fa880d01ce042c08784bb0972024c395872d08d6057a036ccc913d22794344929919865804210806c86b307a42a186d31992033c04881bb04620b243448e5319560e2c36b812928721fa4426889706b212eca7d881f10760c3cb1ac7a52e61394e4f389eb271a1e5410b813b0d560dd213fc79d1ca632ac1c586d704fe50e2729c2171ca604ec06d8cc306ea0ddca4783f3062604444328847068d32ee09d972d1bcd1b4e3698cbb03764d9c348869301221ae4b234cbb83761b4c9b3964b03761b4c9b38cbb0aa658d2b76d0df21d611ec7a9568b871e568265dc1bb0da64d9cb2581bb0da64d9cb1a80910d261a44b23878b197607cc2d685c50d6e1b4c38b81bb0da64d9c34880910d0e1a4cb23879502221c6c35597392e760df4b45836f2dd95cee863869b21895ce613482610432348a65dc1bb0da64d9c04886930d22591c35b80910d261a440dd86d326ce591c65d87190e2e1aac20f811f17ea42c4860832f21a158861ff8bf2997706ec36993672c421a4404886870d2632ec20f811f17ea58c42ae85bd08de5ce434d910b0e9a4352b9cd0f121ae118c1f98cbeac63442434d9106a6cf07d4a5748fd91fa2e2c2a98cd091fb155cb9d46d38da6592c36993672c611b4e47e854303764a6498381f526da0ddc36997392caa5cee2a88b82ae734db40fa81bb25324c1c1bb86d326cf155c47ed36711fa592ab7dc1312c9923f69b396310f4618cc04886930d22591c65d864103761e54b0088fd2c6a227cb9c96fb15dd5ce62ac9497075a493a44fc89f235d5bee18581e92df5525e2ac972e91fb58043d186330f221e2c344969d0dfe01d448088fd15d221ac47681eb291e1a7c21b96210cda0f6c1f887730b5e2ada9b3c693012219040dd86910f161a2494c930703ea4db41bb83db0da618cc3d181511702257454e8b7b0b76033c36b80b9149623fc47a88f7170a1ffc44e884509721234a4b93672e6f1564b2a536796ae2e0c08f93670226441aa4bc78b0d124b549b58b7d29c62e329b3cb8316ae0794089864b2b922e1c2de8b7d0d5205c42bc4151a6da0f6c98383772e6e59542ac815115d62bbc57291af2b6e02e20a8d49700ea07a40a889170fe24d9c6535737ae6e2b9457681292e695cde03a93052d3a3292ad0c1eb2b415cd636b97310222078c37e8ab711ee4b5442295c915cd5cce47c9498ae630444b79572f842e04ec987972d8d6a0dd2b95c2172e530e9412f57278f9e02dab83c217074a036aad0c10907e25682b44c21704c559861858aeeac8f5a2418589d313aa17d2b22c4cf027314f429c813908e5516e22b84530a71) (ReplayFast.packedGroup 6 0x1d4415293d4951f1e54036884909f65b0404896852cf64e341cb86931ab62cbc36480e702be358a456c12b0daa15541cb973089f701b4181830110921a4c048879514a659ecb428b270f464e341cb84fb01ce155c319889f165513ee424806d06020c0c52980912d0a59ec9c6839709f62ca42aa8a8f157e54b445686ab0d52044442492e500da294c349809104fe1584319967f26760eb4b9c4a8f80da0c041818b290aaa0244b42967b271a1e8c972879503c6042c1cb86ab2c6a55245868b2b12ef085cb5a48ad8f461a24336863311d5212e36a812b2a8e1c0227dc4fb0122207c036830306022124349878b14a62c9c599866f1096587413f8b2b08de5b72425c06d10920c0418184fb16660244b42967b271a207c1808303165219bc529878b0b5a09fca6286330ac24ad4af68583165913ee048881f00da0c0c18088490f2a294c972967b2d0a2ccc55f87a3271a19bc20084fb2db62afc0f1841f072e04249129549075a525c59544fb83c610042aa810b0b1252744868911115a1ffc27d8185097a055c0ac8b1d165a1654a694849909621240368091151e1e2c0f8935306ee4f341ed92d526d61e44344897912ee2f6c5e28aaf17ba2ecc9c685bb05f61e743968b7325322e9c36b94b327e62f5caf38bd0951f1e2c42593cd07b64b549b5884900da1a24181965f15622a9c5598aa325321e8c2dd866f0e5a2a84b78875090972124349806d01221e54425897912ee2f145ae8aaf271a4db498381e505f602c406783db06ee2dcc94c8ba7084a2a3c2038bb302ae0c54a3d8bd1161e039c5e64b0f82ae044cae4957b03052a3e425884900da2abc17d8b7325322e9c5e280cf012225dc4bc938d0d261a243ca86c92caa039c2a18a4b17a1212e424806d0d120c0cb2f892315622a644928aa725321e8c9b693070b762a841ed83770dae2a3c2038aa329662ab42cb95c50a86212ca6c8aa890970ddc08995c910965baa547cab10d122acc33786c92d325952424c43110922a3c9b681f507b62c3c9b5810c961f2124547930726da07d46bf85bb00da30cc1bb83db08622d3cb0d92991a6204340948109080e4cac6a74a8f90922a3c3c581f126a60ddc9b592d500da0c0c344965716a62c8c94c879f0e5a2c649f98b472c3a1b22547c06d060621240489657158e4db4983929907b60ddc58c8a8f080e2c8c0ab83152e7a0d0e084812903c605348da87eb054621141a14a8f958e042409481e312a625549c68b3d0d261e54364965501ce150c5a3814d0db2326a424cb0f10921e2c0f8935306ee02449b592d504fe449489896552c3a150c54786d725a61e7437e88ff11ea1fc442694392c854b4e5a88d8102be3632898c465109144963c581f126a60ddc9e6809126d6207c349806d0f2a51b494c972d010a44c4b999125271a2b7403a815f25f6320c0c992d3197534966c98d2527ca07a45908b51168a1cb43ce93f2a7cb0534b1a87eb0f3a2114ae48d509a4b2c5c6998d2b03d21e74aa44849a60e0ddc048827f161e01b442496550a861564b2c92991a4a2b14613815f18593496b2a85591b26150c0f18109029a1fa4457960d167646bc5a24a8f962e34940af8d2a90934c1c1bb936d07b6024413f8b0f00da119cb3886c9080e596494c8849158a303c60b943927ca5722424d36d080e59c4983837707b6078cb8d8129029a21243f482a3109a590c03a8a8eae37583458b565980da0214b2c912515ba583603a80b1151d2d263ce8b4890930e5c0f1960d0aaa2122b47c2a50546400ab06cb411a8a35cc2dd932aa67701b488782a52d4931062aa97309693078c2aa810b2c692cfe0f1960c82a704240a94b0f80da1e2c3448b0f03e24dac9a9837716924a6418186c9269658742a18b3e96931e8c03686892676155c319866f11d52c3e048827f188201b45a4936d080e4c1c1bb87a306065a3cb2a85430ab22c3c36b81290d761bf447a884d06ae0c5449e893b27195a3e1ed87a30606047cb478557163f04a458f971b157a2b04af98111109e2114ae4568f87b60c0c55d8b0b0aae18cc0f1810902ae1bfc3b688ff221e1ffc155818296933104983837700da0c0c34486c92caa150c2ac8b3f961e5a3c3d18b3f2e7e2d22587c7a3161e2c4cb9fc633113d5a3e33793c098831e8c036830305fa1a4c048879528da4a64620892d0aae18cc9c6936d03ea4c1c8988377113e5a3c56c573d8a865cee2d595c4ae372c7c18a8abc963f078c09486d702125cc40a68b1f0fd20c54b8d5735a6d6256ab99c017003e270c0419124ae5f0a5489354a585aa233aa51d4a5294542a6152828f2151590636b9640ae5b31ec17d8b3aadf724e41c58924ad0b5a144a782ff14995a161808303127d59eeb3d8a5105fe2542b3dc30106062502b3ac92d0606270aa36c20103fe080ca365607ac0e5962b0dd6572c354ceeb3d82fd06062b8264dd33b2df5043e3b686cc8127186c322406d821e024c03695b915e64d9c64d560f83ce0fc421b560383fe097a796c2451ee9024e049810f1711024e049810f19b5024eb0780930f1658749a596750a861a24087936b0f164b54983837719a6337465a85b90daa1e74b014093821e024c796960eacff1e5409d8de72cfe0dd2796c10f00da5a1479657138bc617a434a56f58efa5a4e4749392ad0b333c2aa930726d6))))) (q (q (q (ReplayFast.packedGroup 6 0x478419c9148ae8b5d14599575d88225d72ba4c6590d031a042fa4b3f86160bcc59f8c08ac7f5d24185963eac7b0bd4b908ac510d20424ad083f10ffe58f29e7c6850ee5448e3cc9123279e08babafc0432b7d5d76342936e8ffb1ff4071575b85ee33b2bacc0f711315d5e18582f318120fc408490b6aeab583cba9c2f515711c06b99854f0daa04ac380973caea35d44598839715495d461c7839115615d26ba48d20ae9f1aa427e86caae9b307cba5c2f718015cfe6b682f71a152c462ab974b2e7e0bdc588574b8aae0c2c17987a5260a33aa2e9c0570ba558e65869639162d5d2617b8ce2963f0fcc1f88ac8961710c41bb83db0806104421c8b1e8e031c0458557438f4a1e8c5975659929e0bd449f563f85e633aab1cc2f515f14fd65ae8ba717ba2ecc97fc6d72d2a055c396831525fe23d2692c1091a4930366048ceb1676346a602cbfd17fe3034b1c8c0489f704246a48b3b09f535266778d4919f92c7eb8d810d05ee302c6768d4919f5054e18582f70f46054c6004b119ada4fd46904b0b958a5c345974ac3ad1a1e8c58f8abb16222c6c58581e30b12318c4f440b9ae8602e45578aab15662a8c3d1965881735a343d180b911fe1ffc3f8963f15922b0c55e96598b725962b1fc1e3021258fa0c5c2f5157e2ca4ae58b3303c616241ff8c6303155cfeb9f8d06ae8f293417b89f8ae8b2c2417a8b50a7eb50e43ce93f4ae875ce4b8d5741a74e155caaf573f86161e8c9828ce2ae1b079cb8651b995fa2c1455c87a7167f0424ad081bf23711c0617a87a3157e2cfc380573d95fa2c1455c8b010f4e4c0ab9ccb19158e2c8c094810907ca5922b99d7312de35bc45805731ae620bdc1798d62ae63340c1858d14ade32cac17a8b44a74f5bc49d38d6b05e634629d3d2bd274d5bc6b788b4eae5b2e9c17b8b8eae372f6c5cd82f71561557eb8d955f154a0bd454f5721965e583c56240b98e0202e436a8b12ae372eec55782f317315c361f88fceade34af459856dda5fa562c28d56c1ace20c2cae5569f9f6e037c82a5699a6a607341b9568d969e2b145a88b3b162d59fe0d8850d035559ee18a84448fe700e43f95329a4724ca49274d3f87ca34fa1acc1091fe206041ac566b875a0982b31c72d06a623d2b2fc7990fbf03ec3ef5213a216465419c9212acb31b54a7188f529a9595e3d38436ac8f0dc412b8374ac1b1e9421b48eb8c661e8c47555e78c4611d2a4bc6ab065144c68929496876f44c469e83e5183d0e261db83889f9f1e947e7512380ca448aabdc4d10a79551e36a86d71a5552ceb468fe6a41f483c8c854aba59e4c72a4ed49d090612247d7549da4ba12147dd54979ada0ffc60f4d85a4e249642438fb697972f2c2a685570aa636125e5cbcb179e15145e9547b8cc60a2aa25c60704fd501e304827ea7e3188c23753e59ada307c1f68d3ca677516cb904c1b87ba0fc41f98c1aa60704acad052d384020b0295ac6950cc60b028efc60504fd35360ac81571a9946e60f383f12c1e50640c151b587e20f7460c51af87e20f745ff513187e20f7460b5125a24a0bd41f883f3181944961f883f31869448e3cc87910f162f12888c6331fd24a9423d92929fb7026404b81de9f13003c00880d89aff03fc1e183249ab7018c23945278daa118c7ed85269a9f598c7b74cbb8cc60a1a65bc23b22460a548884c9bad3e0a3c15291df23ae12047c44bd78146077a5e2d3ab045d2cf630d862504cd2c9e10482d0951f146c35486c6868707541ec426d82122002108c39d151d02be0368211015e0ba41758aae815f02bc108806d153e0c0c5cc4211815e0d0c1368b27042259aa593d33100d92a3e2aa962284db02bc0369331015e0d0cb35936b068602bc036936d260e0f6c20383772b7258441d081e3021252ac429884f0ffe216454782e916422c5c1368157062a0ee2547ccf9160a055c058818284234c1c54783a100da08441748377068602bc3c58b51162e1b5c2ab8b3b2d2a584447a92d5109a52aa108c343015e01b43c58689164e084259dc10903c61e74b1a497799de20046744211a60e0ddc9b683db1a362c14675879d03d21b5c0948c411a1e0844b0892d52c3a33e4b1c8d1484231e741088976964f4c1c1d08a8f815e0b9403648018e56161c0ac880092ef04240f186fd2de623fc47b81bf0ffe21140c182a3069524168408295212d21262ab96f2868702bc1a144fbaa92339a1a1c06d06060bacadc8749196e4db498383db06ee0e8457c84fb26d6101c55c8afb02ae0c541a185430aaa57142d38afe89f701b417583030e9256e498383a115f204a436b837726da1e8c27d86fd0a861554ae285a515fd13ee584866f07b61e4447a88f7109a23a41ab949d0ea20c4c18a85810e562bec581817107b24fc4331944a815f01b442480af116a02bc424806d06024c0a057ca8f109201b4b3d968529b213ec03688492d8202bc04896852cf64e3497282ff16825b043d281eb0aae1e541cb86ab022222b4b238b4512ee46e2057c06d0aae1e5497280912d0a59ec9c68397120a1a4c16486891ab62cbc03a815f015e358c10b813b19760dd42398321161f006406b9406951f024427d88490d2601b43ca96c12cf65a149c68397151e0bfc3d281eb16762d44b8683f710ca218c459884711f223a42ab91af168a039c5a096950efa) (q (ReplayFast.packedGroup 6 0x4e9c1cb81e906161e8c17b973f2e9a0ffc084954910025cc4682846b86b21b221a9c58927950716aaf93a7021a02bc14682310d125d0c1a9975108d65c845978ac5160a219443083f1108e23e44198701168215549ea95a1102258f437f81c500d618bc2fe82632dc22c9a380d3a72abe5d0cba88b2f099e5bc44a780b8899f153c981446b83760434aaf83532ea211ac49f93a7017218cc380446b821a0d4caaf9751274e5d0cbaa82f510ca24cc47c846b01722bfc2aa8150817304ec49a80b9015e1e542ac8d79099e188cba492b488d75ccc2a7973c86a7557c0a993a72e860434ba2975106a62cbc5629131042204245a088012a922d2cb7883598ab251421a9c1532e861e541a9810907fe2004aa496f102760d64596846b18c606140df87fb029a5bccb7a87ea8ff7150c2aa9475165111ae2c085892b562ca21acc35307fe054c084880105ea08445818ef30b2656aa1a9d753157d071e3fd8abf07da2c72086c0af0d120d641ed884908061044235810d109e5cb421286d706fe0d4c5ae8bb317ba0c54396879d038d0d4e1bf82f716b22e441a98b9d062a1cb42a194cd2b8a215c2c09718909f07a442788592d72303c69981090f3a2004aa48d2f159234aa42cc1e90f460bdc5fe8ce119de04241cb815712ee55246738abd19ca16246319372909f1a24212838b0dae234c55d8c35182e1e7418a872d23b6213c4288859101a070c1de4abb871607a408487831aa21e745a488011a8a55246a58abd1a8d1e0e084812907161e0a469c1290dae0e2c0f486890f460bdc4698bff188230146018abd2dca301a469c2f7071607a44698b4902122cec40085432b8a1604631818502ae33cc2c98cf691a704a41c58cfd02121e0e18a81572656476c3bf8523a9ea213a086d71b021a5d6c698410d8862148c17b81f50219148e094837d19f6302c68e831502125334995885b0f065c2a235c6892da611ac2918aaf15422a645518ab30f46109436b83150e5a071ea66885b10b2214446981c72be5148e344846b2da6148c58b8abb16361e8c0f181091002552458a8b1315931b2455ec5932dad148e344846b0aae04a423586d72da6148c55c8ac9157a5a5418a96628a472cec0f181290a462c92235d6d32e362d3c58c8ac716462d4c0f18109062a1cb43cf844508d64fcc2c08b432dae2d1a424c35907b602bc9d3955f1d1a2124702840b0aae07a4094838b181a5d34084814d0fd221348ed83152b2d3816424955f274e3a341ac83db0aae07a48dc8c0d2e7d2126aaf8e8d274e0d641ed80af1092102c2ab815302520e2c6068abf0a462c72424ce8d2e865d142ab86d70716381459d8abe86b302e4057936d274e557c74683ad1d4621242ab936d2abe0e2c97f811f2d825d5c85b83592e994bfe3c8878b0b4e4f3a424d36d274e557c74683ad1d462124561855723731e7436b838b1c0a2cecba6484983d204a436b838b26da0c2c3d1974d021221227e7c1cd0b893a8e9b68e8d02524e9c1c584250f225d0c0a98fcf2e422cbc5628b0510ca21841f8885129c23a8c8ed9643059a1f0c189815507a93f3e9b693a71d1a155c9b6815307165d0cb2088652eaa2afc0849634981b1b5c1c58fcf0c5e3032779d76316513036094838b2d065384035820918193a36b1f96389a930f941f38c229a4b0fc41ee8abc981b0eb41334b3f87fe2002585c26906c2098a3fdc3e107f22af20ddd7132c261b2a05cc0af018e02bc05c9739015e1e2c58580b901561e44aaf81bb0b565324342877307b6155c1cb81e90fc25d340848b3f0ff634f259fc10903d20bdc67887fb82ae060c3fd87ed12e701d40a747e1872e1e9459f44fb83d21e443c585a70ee61aecaa4974909f65cc20ddd55f015e1e2c58580b901561e44ba885ab29921a143b983db0aae557c0a99743237258f45978abf163a04240ab818303761fea27dc62312e5062eaa287e11abd054e0f581e3157d02e60578b0b0172054c0c5930726da0ddc1d083db080658b42a1835305ee4fd21a9cb59173a2e4497f8b8e8317054c0578b0b017202ac0c5930726da58b41d083db0806150c27d8c0d1a4a30d460b8c0f062a1cb436b812906a623d4b4a4d25a60e0e84057936d080613ec2a1868907b63494588c5590d9113ee2a1936d07b607a434487a305ee13ec6028bfd0ab25b24b1a44fb8f46150c6a4810909f62cec77985590b1233920c5c377260d054e0578b0b017202acaaf8557072e07a40c5815322622b0c3ce8b3f2e9a0424aa488012e62359c2ca95ab0d91054e1cb815295875cfc1798d1a82a701d431981528fc30bcc687418bac7e04a40f48b1100ea50e431987ef0fc2038c0668d0718125c1468d40b9815e2c2c055818b260e4db41d084032c5a150c05c8aaf15322a845598aa30f460c54a668e8d2dd502e6057936d08061a249b683db260e0ddcb468ac30b4a18ccae2855901715d9e0f1967b821259ea0c5c0af161602acaaf97510aae062abb2d7651651062eba2955f2e8646e4b1e8b2f157e062c0f1810907fe2004aa48b2d2de21564a288b3b2c713bce1ff8ef2ac7b573cb1e576596825d8e17a8afe96174e9c585973988224db2585d3a72e3602acb9c930726da0e8458585432c595ce65638b5303c60424983936d06ee0e842018b192e722c8c2a183152b8a16042225761a16e) (ReplayFast.packedGroup 6 0x213c42188f5120e57241a296950df61d4c3a884f50bf206dc42d94cd077a0eec0ad829b0c7200f410388170fce155c08a41b78e5a1e7418a837f109e241c3a985810dae23d437d88432d2a150c1a28849036e23cc1a686f110a20d548ed82372efa082431795c52cd55df6ae28b6a836f0dfc18a81b6909f213442b884eaef70c54a66811312e725cc42d48bb8b06240a0a5c0750295192e2c2864b1176240a45ec1cd26a515a637085388a4b1ddc3ba84bf0a4a15a4458c8bd11615de636086b90be95dde21786930f355dd630f846eaee7165c0925405a80a1d4abb8c3a30881518635386a925b10d4e2c4946106a55dbe30386c4aedb3b84a7e8dc68cbb1154305865c89af135c3728138a39f0e2c8e74d718b4a35c2bb5d419086d4fee0b893faaed3167c2bb57658e721cf42fa576380ea2042badc6ad09b95d662dd85b70ab235c2acfc0112b3d5d5e023941eaeab3b44b9688951032370471e574dae5a05f444888c70b195d2602592e28cbb19742fa57478b7616dc04a8657092d5cfe32a93dcae7b068cbac572d8b7616dcb9657318b7616dc329848eae5b023c248572182fa511cb8c571b82fa1632b8cc5b70b7203ac2625707892221e44605585839a14ea73bc7ad087d125632984949013180c73b41fb83f62022982c42d0dc61e6a8e7c557260947360f480732b0924762ab891ca0eb01a4b8c5067a57e08ba7bfd1cd239e12047bf4a8ba0c2419c23c907492335c1c5458918ae3318ac23957079eda3d9423c8f66ae0b1ba429f54638792518ab75d6eb05b95bd6a138326ade73e547c784771f195bc616e92c901ae08b2356c6b10d5a1e6a41dc2a31b82091c409883b061d5bae06a8288adcb188411656e18d4e1a943cd56db84ae0212b6bc25927795b2639b83d8ad83045c08c93c69d633ac40ef46dd8dbe1b742fa46818cf61a0218bc31706ad40ee095854f207551a60f49468ad7706b405583aaad1b14dc0338474acdf1b8429f48c586f24fca2c8c8c50b2120461c7881098af012ca8a4acd959a315c56e82f318e5062e0c59764a7e311bc9f896638c4e1e6ab27d5f50c81565eacb8648ac87188412f4c538f6652fa566cc5306160bd45664c5398a60bdc569563faa7e4b6ab1ed3b727e20b82b1cd4dd00564f1c02e82e0ac6b31d456f830b1911582e22a845109694a6e2eb92e28fa71f4c72d5293897e118c94d528ba52613bc94555df8bc61b2aad5c6070c82178ca874e8b8c163a2c34355a18d521372acbd56b04bd56062f18640a9eb187c3204aed95da53d4aa2c30b05fe333a576caed165155065a782ff19b52bb65a0830115d953d665e96db1abd52766628a531ad552462f18d5aa8a3175c2f08686a82f1a2c9af53ff80be0202640cc810c6631fa291c3f30f425504a4741b98cb61a1a0dbc1b9036e148a424c86510c2214442b884906ad4fd606381b2a7ab187c32253cf84b24c529e5c245011147f632982a51cb903a607580e923f94c0e30d9556a3bb114c8ee4c3597ce31dc1f68c6487c30f8461a51218cc64482751c6031d45054e0f481529fdb1cd47f652ff8dc65c1a8edc38b23b5022630080888b471cd42d140db8dda036a95ac62b2c9d130622784c08db716ec36d503fa096410423c903ea52b017cb5d51dd8c4617d28dcc61b0c1219128d5d1ab05620a7c89451aba0520a6c80751318c361a52897c623112544960e9857a918b2314438502d8f4e4ffa697cd2f2059202632b880911dd44863129416999b2e0c2a68ccc9a5f34bc897829f202d40b68ee90770532464a79ec6230d293616a4e8d849e6f3cdc23c8f3c9eef18e431b8d869ee705f47a54ef3a2423ddcb054ea38bfe17ec8cc4e998bfa180430192949c0b18941154d67ab023a3a11ac2351f763d8c11b8f72846b08d48b38241222908d611a824d2355352e30d8c078c0a19122b6c46f2bc22c54603856d2bbd351e79f94911edd34be14d902c9a5718042fc919099770b5465d4c63a12204fc8a94c0da1be04fc9164c07abc22c5400d84e0980b0ac49ee4b59a01e11ec8084b498c062b22596cf7b05363d82593d03100d92c961c596349647415c1589166962b1e54311813927e12c4e23d906895930a64b704ac384ee059420483d6957709dc20582be92ef182cadd4973908e572249ac415269d234e8a9833923d12166419912507fe5d32291c5232be5213eaf98849837e0ef2419cac306165cfa3fdc7fb291d20062ab87bc8ff73a6437f47e19d325a52380c55712e519c6094932a89f74c4c131446b84020af21acc3ff1665071602b8214821b04ac3389498817302bc05c810d082a1e443c585b5279d0436b8996130d8d02e608680b903770e8498340b983760714057810d06b2557c3f0974d02125d1c38093a7072e11ac3bd84fb299234f405c947302565cca27dd4c9076d11aeaaf81092e8e4e9c1cb8935015e13ec05c83db08165ccc2358d3c8fc31c04aaf93a7038a04341ac83970f4a0bcc5028c09099e5cc405c8d0f0aaa204406f87e08e034e9c0e2810d06b20c2c3d182f72e9a06ecaaf81092e8e4e9c1cb8935015e13ec1ed840b017233c4b99846b8b7259ba1acd55f038a07a49d3810d072e1c0456191310f3a0d64ba68109100255246b3846b2e610d663ce839703d20bcc6048109099e084440097311a1e0d6468b4701aabe))) (q (ReplayFast.packedGroup 6 0xc1c1848b3286334df436341dd83ba12c46f5420d8a2a5c7a0eec20d1e32392c158803903ba0034215842f04660224407881711ae1f5c6098e812a5653bc77c420d8f1a074418c85c483bb0c6c761842b085205d420d841703ba1a1478c41dd88520c6c761842b02ea105c146841b0e8a00343e98e4b0c0207746f58e7d1d020b2c11996f883bb392c300820d085210ac18d8ec302ea106c3e98f11082e0a343a281db03ba07440eb842d02fa19d470e88e72792206474d80890662391c7584e5f8a32047a609c2cb2bf51f4e215842f0caa194c740952b1df1083610684a5041512c610684a90415112660d8d4918250c6610684b1041508361068f1908b211243e98deb06320eaa3e9c20d1e3211247168e810eda392c020800d085610a414c841b02ea1f4c40444499c9653b474d83351d850c6e72594ed066a3a6a18cc42b08520aec72f420d885610b410694eb1d350836725820d015611641d58f071d020a6c02085ff03b610ac0ee81d103ae10a419a83311d863ac40d1841b1c8e1d14b9f8206841b3c1c74086550bfe11240068deb00760a7c046831902ea396c10687ce86333c1c7408deb1c960cd4761808d053e00ec32a85ff08920034aae820d91ae3c94afd81f906360c642ea820d0f695576215842911be3bbc3a2841a9e0f3c1c76183351c953c1e217842b2a5619b422c8e7d1e0e55743b784b49e0f10bc215952b1cfa3c1c0e881d70b5a06b2aaec42b0852106a783cef90f26075c717857d1e224ed4783856509da359aa41c41108852d7e5af8bdb2b362ac4181868517152d7e5ed959b2aba59acb738ab106160c0c1848bbd17162dd49b5941325323b7c2088b5f176a2ea4193844307ca0c548fb81cf0d360b8412c91f4a3c30c548f043b9a9060ee2b73c7ab2b3559aeacd87ab2aba10bcb7056278bc6176c323559b9562566c5c5830317b5566eb358ab117be589c5da872d17b61a643cf830b06122ef45ba936d260e103c94c837716be2ea49f9831503ca2f4ca66885d0ffe566c4f49737179d0cb6a13832cacd72ac45ef8bdb0f3e0c2c1818309177a2e2c5ba936d260e100c207929907b60ddc5da8b5f17520c54a66885b10ae2144483861729b62f4cacdc5810b1257142ac8bceaabb566c5de955d2cd6103c057566b95622d7c0f28bc7019e566c5de81f52aba16ec5ed878b0d121e54057830926a6100c2088b7506ee2ed45ef929908461cb40ab879f17520c549f994cd17a621743ff889d0392571c09384610a7e15645e7858913d155765ed936d2aba2ef2b13d413177a566e5ed955d86162ac29b7c13b0dda4c6c1ba821707654ba607a8120a3b713b48ed5247883a110a8efc25b23be0b828edc60325e53676006823b1b39376639b87ab1bb210342578772a3a347445e6477d8efa0ef28e8caa923a22f3c0fa94af06122dba8e8caa923a22e0c1818bcca3a34db437891ab88221b2277fc73726dd3b7e2088e769db741d46bc4ecfa8a24f0a765c40326d93ae62eb85e30d993a961f3815a9d3b1ec4bb84e918d5a5b9a73cc28317af027c5eb4e3fabea4d4271dc3a31bbb1b8c3924dcd8ad613726e4c68b149536ae31e863f0be912ce2598dcc9b2b179c2ef864099630acc8054c938c0617f4918439fa45a491c27890c087370e6c1cf439997b60e646b54c398bc21764321468f8bc2176432043558dc60dc2138d1ab23a245dc14c9064841f3a74109420b801a32c46498dab0476014ca768e9106aa3b7c1058e790caa1a3c61c828d1c7618040198207101e235c40d8271062a083a658d4ed1d22082c34783551dbe10ac216842f1db61a6c67c831519d5324e6ca820b0d1e10ac2178cb104ba324c6284cb19c7653b474883311d49324e10594ed1d221a3c216842f062a313a105ce3b1926377465880df1b563654105842f085654ac76783551dbe194c61c828d001a0224114880f0d36206c76d94fb1c7d32c66588d95801a08cc71d420b801a10b42148d9505da0bc41058d209b2b10bc215952b1d9e0d5476f8c931bba194c61c828d19620bdc71d82298c0208a40444cb199263774217842b2a563b3c61c828d06aa3b7c71d80890072244e4898816992738ec73e8eff1d7130e621583551dbe324c7308ddd1b2a30e4179842f050a17a4216828300420cb474882ab15ce0c545724c3988520d5476f8c931cc23774155842d194210ac658842f050a17a41418021065a30e26cac42f06aa3b7c6498e611bba0aac2168c8f08560a142f4828300420cb474883151921324e1aa8edf1cf21a3c14a842d085e323c2158c9129da30e618a8e908fcf0084008811a86ab0d5477f8e3a86ab003475c8e2d1cf21a3c1aa8dab00a608ec6e4828d057637746ca87e71c750d5675c8e2d0d1e39e4006842d085e10a476583551c7608cc1478c391926323c12e8ea507062de21aace2d001a0a3415d8ddd1c76557401c83549d973ae476d8dc9051a0aec6ee8e3b0072370440b87d70d0a3774aae842b0852566c20d4dc99b923ae2716c2b71c590d561aa80571c7f58ac76543559cf20034347823306a91a3e00682cb1cf1034e34780d2909f0df4746484984b65252421c7a1072223cc432962710c51f9e046835586aa17242e392e904e50d561038345101e173446b8272868b38fc10341b796e604245f5415b86fe0c5436b872d0f3a) (q (ReplayFast.packedGroup 6 0x1d1c189857712b226444a6872f127926a6228845308ae4a9493f84ed253926364a889450bba179422981f52b8a1574a57894b27662494496864508c601e431b8fd292d7157cae240818e9e02049b581f10bde17744b594af0d8d25ae629979b0bba17ac22884550d0e1b3c25a85ef004a17ac00b936d080a5a1c3a189d88d9f59d44d6463583e2104c9cf408181021d3a2f9c02908a2005c22b8a54810318d40128017019217cc4b581e5282602ac2f78029003e17742f584510bca114c9b695c5056a104404086450d9e05cc3a189d9136a270c4e389bf2f4e26ea4b5c5ef0bba4db49b384110d8d17ce01280170c6a0324a09898d0be64a644c4936d26ce0f6c20889a502b626a231ac96b145217ce4d1897f003e17742f28017260e18d404086450be63bca514ca292c1625ac00f85dd0bca005c0f28a39138e28fc4e180810c8a57143cf9413136a1cb41f6815708a2114c9b682b70d9e29144df89bb9376161c2af9111138928fe2ee85eb0d0d28e6514960b12d617bc01485dd004a17ac343941326da0adc367874302e6276600f85dd0bca005c98381f50f6602043228ef3045a537c4ec46cf88aa115c367857703aa1e44964463588a6115c6f3899d0746256c4d287a30c6a4732514d60b0eda4db24ecc3631241274622a8457271525ae2288455096a27444b592990bde00a42ee85eb144227ac53289a30d0e16ec194899107f625e451c812902120df4a3949d192d64a64a0989d1144228e454a8ea526ce2a424e8c6852c1525ae94c845108aa25ac4e89413096a27443428a69147a28944eac5bb135227544be49d18bde00a42ee85eb2c161a1c1948991060627344ec895f130627442dd89d586fa04a4084932a93231eb42038e53274525ae3a285ef0bba4d9c3634941af3e26623aac6e128b51d3e51f89410052114400b845714a20c0c4ea8a290cda1a142558a590e9e29044b5851b023617bc2ee94d10d8d1d3e528879f147e1d544c885a114921cac2c194050e9d1d56528879f147e115422b83ff0b1250143aa91ed2f4150163458941003e114400b8911121e227447695c70d3e11e4240807f1f8928a64a097a314a2114422a8a29096a16542d685ab0b4a29244c88a59148205643958c9987fe1e7c522c113193128a64a097a314a20c0c4ea8a3f019e00a4228801708ae02ac25680c7280a2964a648a292f52264451f8a51148229149bd57ada4da49d4276925ca6f717bc2ee86ca948b055c21185bb08a6115c1f2811303061fdc44b87c326f6049c52297ab8aba14eaa02ca5112820c0c4ea80c7132212b405597a3147e115422b879f2f5628a49fd8a4902b2161c39583ff28095eae4c88a51128200a4228801708ae5e9c52097a992d6295608d851a92d7150c2af855914aa25ac4428a44af4f0fb40ab872d0f3e1624a0257a18e4e5e82bd2c6e10aba516aa6dc3ed29b55e8e0f4896a9fc315947f0576988aa115c39a97688b431684bcd57a18aee2922955d2ab09e2442abcfc95b003e114400b892900fe01d47ef979d1f8a13c47aa579d89de13b47a54fdf88a2115c7a88fdf09f23f02bcdc1670d9d5e664a3936d14820c2c5384a5d819e297250cc45308ae04a40958a191bce29b2bcbd55125fa03fc092579587461b8c1b881cd26a956de2ac88288dfb1b541ce94b72b6e1bf2bc9c63303d60e7437f88eb12021d3443588f2af2303b48b1578f8e6a1afc27056e7abc20b822b7c79b0ade5e3a443c60b2dcd122e443848aaf1f1ab4270578daa5612d2a8bc6270dc2545abc5c66707920a2abc4c5d1098531761c7837d18b95e1e32c865b0f355e164db892b05e626babc1cfdb2e395e065b282f715355dfe7928442aefb5b3c184830715495dc6305973f8d521b32b0dc6830cfa17d2afed61b2bf935b65a883051ad90d0e1a192c8ae6f0c1c59456e7a71a17d432f92c896bb59c40898b5ca7cb5b9c5b94d518f521c9260bd163054641521f0d3e507c2305c1fc8d5087c30f7c1f055438bb2550ab7cd46308761e6aaa0cac505e630229f6d3ed10e152d6a5a837d2a815b9e557830517755b3e54d8b6b06162dcab5ac135266559ae35484e0aaf71b84abd4ea38f2a1e2c3924e999d323a8c8bb85f922e958d635b86bd0be958be20793909c771ec471d554186f22eeaa4ec37d19d92cc6b1a949d06120c1c598549d969e0c146b54a53a93a5504529962eabaf4b5c170559b968231fc1828d5eaae70c241858c6c9a830ffc6a04c5998b20bdc56f555d8dc21bb41d754b5974e0e3c69042958c4e1b8423a4273852a0b2c32a95d7000e09ca427c84f2abd4fb69908672a6fb1b8c1ba53338dc214f2958c2e11e33024440f4ec38cbe3b0a788d095066e451241cc5e9107123ee47d8f191e213c960e782e09e330bbc1768b2e9e232c141828d069e0f469416591c29df30b1c04d82be976f47445db4ec3a5ce0a1404f82e09d63406c0be90949d37094412191909d03153c095933320750ae632f82b92b8539f673e8acb00f22a7273ec07700ea2d8a725c6ed2d69391eab98f24907309ec48d461787ce0c54a1b94b50c2d20a62d387ab0b890c464148839062138762f185db0c81020e02e825b010537ae10b82e093cb1b542a589e498ef161cb674b338bb217a436647d38022010c9f6431b86362b841858c7689634abc34d92b08637) (ReplayFast.packedGroup 6 0x18cc8888565253925fe22984571fa215947e6497d8aa225345428975110a2a1a4b3c5ef0bba17ac22885e508a6115c4b88a7f129629f453c80750c663f8488845f38bde17742f585e508aa17cc231897114fe252c53e80750c663f622f9c45108a6115493d45518a86114c22b85f30a7607342a8945b0f1217124b2c7af0b89216eb85885a92c713ac94445f38aa2150c2f9952d299e4da22f9c5510a8600a4228801708ae29542f9899d0bd617942ee85ef12e215440148451002e115c536811d02164ae4870875589ce43722f9c5510a86258c2f9875492c7150c4b1952d26d1258e2a88543299d257616382c108060a2a49cc30b05ee02044b145518aa216943aac54d0a8a25ba2a8c95d0eaa16942a8896e8eab150c3aa85a5127215462a985430eaa15444bd495d8b4a29b42f785dd0bd617942a9897092b70fe49889419291d195e39587a10ea509d604782990cae09d24acc08f0072180c14c865708b655544374945a60e1d3a49cc55714e524b61589162923b01043018df32b191ff6121823922391fde371836e8fa3206c05847c9810227fa3b8c16507a115fe930847924e1111e2dc85b7099506260c481e50ff900d601a843f803e005c03f44338c063712136d22d066247fa01ac451006a114c48e403588a2114c3de8451006a09b438c922c84db114401a91710052005c1bb826d24b210cc830934308a200d419f90de8867114401a8fc3006607dc219823108a649f402a8457250e115494185ef0052111c00b82a301be023c05987cf0fa21ed43e480f101d601ec8ff90df071e0cacacc84050e9d10ce22884530bba179432287bc84db0f6c219874f02b71ec421f403584da114c2289365006a1dc40ad857f08f63dd4058881b101e202415282a3296612bc79c457f8ee2056c228845326ca180c01a8455252e24b43fb857e925b114c228891dabde1ef23fbc45108a61c643de477188a2114c3de85dd0bca1dc412c86448ee3114422993650c0600d422a877108f6091494b857fa4720cfc198833b21d6481c930958b07820ed42bf91d28ee3114422993650c0600d422a8fd71f4e090c19f833106763d4cb798fb72b160f041da8f850aff0a3cada820684db114c22887bd003e17941a6857f04da08b4117825901020de47d3426d88a611442f7834d00520ca43de85dd0bca09b22bfc4530bde0d34014832908a21ef42ee85e50afe09b613687190c8115fe229847b069a007c2f2822d045e09640408379247109b6229826d08f6481c91c834f236509b622884532de63e9c1a78f74838b1dbc28d41878a2e12d201ac03500823da20add4a704663cb2093c603040d02c630c81c481031d3c04080b1024e16b41a6801f0bca056c116930712fe17949d993511de5056e2bf89a3260e0ddc1d389a512b61b5c3d181e9025231042d28998824f02c43a78081024e056c4ad826d030d1b3e1b1822c84db17bc2ee896507461b1a0c3c5dd0bd658bc34380250bd64e440d48405051240c44af415bae6a049e2bf812704da061c9d986cf0ee20e8c0ad4771802e00a431a811b12fe01cc1c98f471ec20d043b78f9c8d9f4dac4d2426d824e15fc0ad929926d625fc1cb80730b4e268cb92899882b74dac4c441278bde177409386f10d8d049e093857f030e4ecc0ad89f3144a271c54b820500e60e4c1d18f60830f4a644c48a23030b07c4a57415b824e15fc9d9815b00e61b3a0adc5dd004a17ac0c2897f135a27144d98e9d03521014343815b138506161c982fb0bde00a44c189cd13de0e8c74e8f61034e10147a3832b06723e2a0adc2890cde351a093c5ef0bba00a4a09832b030e314c4c440b18e9e02042bf85810bde00a4229845703ca1dc4058941302b62474195892d04da285450785bb019e0f9c084842302ae1cb40c287f70ffe1f0c488812702564e4c50d97ab144524b62f785dd030e289248ec15b0162504c2bf8175123a29a44ea8a3c923b07942c0891d145a16ec06783ff100a05642ca8a34900b04a42128805262124760f285812cf5056e2bf815b019e25b20adc0b1282615fc0ad896504db17bc01485dd0656061ebca86c682b7061ca09815b02ae259a0c3c5bb12d9056ea09842503ca25f44b383ed02b6072442e83152999056e2f785dd0bd617942298457024e04c44b885410dc2056c4bd40b18afe0794058818713e605d42f785dd0bd6179422a845703ea1ecc9b3936d248e25744f683db27f609b44f141878afe02c44d6830913d502c62bf8581125a4a6418180b102ea115422b8a65152a28842008187150a4fec48e4187884a033c2dd81e502b2061c3fb87c3025225e2496c57f06060bec4e147718b5602022bfc57f0ee216b4494477192624db401285eb002e05d4064892d12b2101c3b88289206124b62f785dd0e8a1694366491d8f6607d4923457fa6da0f6c4a887b3297e504c2088929127a25640ab857f0f3e16944a38a4503c624922bfc45508ae1c9c396872f12b225343d684111ca615fa040c74f010225144a8868b0b76007c00b8453131a2554af787a30c6624e44a395c50ab2150c4a5892500fe2474231889f1fa64a64127892c9273254431989450d1616ec22984570aa226a4231894b1bce247649c86d7084a18cc3d1801f08a2005c229845508ae5bec492807f27822474094911111ea213440595f30e4e)))) (q (q (ReplayFast.packedGroup 6 0x265c06e89a6897314845198a0d145e28dc51d84250db21e7c25c45218bbe17b410087590cda1a1c15e83db0a42287c5418a9301ba29ba290c1e50a4229d43258a888a43055c21181e50b761cb43cf94db1222241c44e81c910161484ae34759840240c496989e113e2272c4ed80dd8db203721f6ca6b150228c44cd8a7b14ee1cac1f6879f02ae079452247578f2a591209cc4ad0be2009c2f382010956165481892d309c204e44e589db13ae277c2a28a4a8e9f1e2ca6082058d1200742ef81ff002a150c2af855904fe01fc7798263137a26e452589b080fb01f410289c88dfb5cbc8b445f3840211442ced00d0526449a228c28f0546409a0c1c0c708d501f60c18a0b00fa27e42f882030bbe07fc36386cd07e61ebca68855f130a1144430886310ae23a42ce8a0302e2164c4fb85c5299a0c540e6937d13e916762c3865688a301f44fc948f12c108d6101820108121dc20c1ca050b3a261411a840b0eda27dc0ab807d13f211443d38961030602ac969418380fa27e40f3810903061fe4431948c8b3b105411a445180fa27e4101820107b64e841ee89f680fb08144e4807d1416104411ac2010d0a0afa03ec5f3040a272403e89f50dfa11444fb85f10bbe1d143968235130a07c42078a050f3e1d3c3a8890d120e211c42b83152b9250dc1de810714061b340aa859d035d1d3e100866d284108d611a85f380fa27d41be8960846b25840f1807d13ea1bf422889f71d4a59ecbbd8a090be627f2102c9330606281203ec5f10bbe1d3c1d186c703fe1d3c1d183a1135e1bf400e85df0bce005410289c9082201f43238234840b258410181ff1c9628043a783a31412153c1d089af06ee04ac37e845113ee009c1008015040a4dac4c2811b0212420414996488e9f080c0ff836f06da1e2445e46fd88a227dc1f283e714164dac4c243578efa0d5a2f9c58112d511461018201130626142f885df08a24e8436685f3021225822f9c2030402260c22893a107a2072c0ea86fd141626141ff81711406161c2f946fd8852005497a45f38b4a434a228c2030402260c4c28171140605641ed84071416161c4b093110ffe24440b88a030e56080c1008983130a161c9c28a0482e305c422845ef83e616a40d645eb8eb21dd43ab45e588c630a22eec3a701091686310825b2759154629593b6897f156cb3744578e0e1c4c3cd44559a464c4c02d8059123d114e36f862c8713073c0ea81ad035e030420c4297852e0e22228c20304021d041ec417791f62b3201ad59b2ae65cdc56b4029aefa4f92012c0251f5e120492e402588f611e47dd401f802e1ae436094d6802f0094bd2803512a200a400f801712fa157c090807f0b7a05dc22a84bf0606251a0bbc5dd0bde27443664035803e005c03f80170aa200d4012855f005204842de845102ee27744af811108a6115c03a893082ef00942af85bd2f4a05dc2d08017005204844a888b10aa2115425f8a192f32251c1ed840f00ea40b43a744bf88a20444229845700ea252c25f894c88af5e747aa445388a2114c22b85f31fbd115601285ef0bba17ac2f2896f12e225d425f871b127105de00b80250abe00a409085bd2f4a17bc2ee85eb0bca115c37e817712de25c408990ff12ea5da43664177804a5e944588551131204243e1845514da28644a385b9029a01d452e87ef1eaa05dc43347c382120094bd289792ed2264453c87c312952646229845721fe253403a8a6308c63d324bcc5ef0bba1b324a8c979003e005c03f895100ea25f4012802908a2157c2de812114e23f7cbce81111ea925fe15a946292f7489c91884811f3d25b67d084791f55259e23d8487247925565968fac928b096c3224939916211442298457246e48ac23d8fa4924b16f425a48b19162249449c8978924b22c449249418b2a1d0a49ec48723a922c61c788b092531b8c1b948b186ee25123e4c1f526a5110620284408f87161403a8f548dfb00a400b811d128117ce874847b21b9115621084270f91037606e88b111750096012937a887f1e8c31991ce869314d437740dd897e5a8a040c685157500960128a67004a25544bd936901022a1c00f801708a611543d585a701ba29fc03f807508c625fc7e540258bd6179401293690bba17bc3d585a701ba25c453e8633087e4da43d585a701ba57bc04084551296259c03a8fd881bb114c22b85592b0a1712040c59b13a100960129369010214744e8801f002e01fcaf785f312d902062d89368804b4da42d8802526d200a4228801708ae146ca96811a804b00949b495ef2ed2169c2e1874f0f4a0e5c26781eb084204ac36a85b90aa2114422984550dfa5264aa4829d11fe23d4480810700d622dc435903b086e0f6c1ee808113462684240911108f615949424081835e05540b287c301ba24f2012d36926d60e5c9b48991132a00940f18928804b0e5c09580170052046c2188081004a17ac14387450aa205343f487eb0fe222bc42288ff296e40ec2d895490dfe1e8c4cc89eb08a20d241478479214d0d26228845506920d2c846908907f654224ccc45108f243824cac397021224a6494815f13292646b9c9368931b07d4a41498983c607a44944983880a1dc24bec55100691f6e3ed80e28be7114422984570be6259c231897d12fe262403a8951130625524c4c45108a6115c4bd89791307) (q (ReplayFast.packedGroup 6 0x24ae07584f1098d249e30387192b75248e09595a287a305641e8468d8a9e5c4225cd105257243820c1c01d133a12e44a789270306008c00e840f133512e64a78999133e250c49d85bb134224bc4ab81830f3e007434681f5132e23d425c89371d4a254ca5782f1125512e610181ff1c9612e44a4892312a6268e2a786d5072e5a524cbc20303fe215ca7194cd062a24dc72584b912921b544a9492f932e24ba4d0c2eb0039267e00e899d85ee253a4ccc94f003a266417b801d13370bac49749998046100c0c1494f803a253c4cd8a9303060bbc983899913820e9c1d08a37151a3a9450f49998046007420189989337253c00e899713330ba44f34997804610440c1499588ee41a24c9c1d703a25aea087c60b021d264630386cc931f019caee498d927e06b24c5c0a70cd20a1a4b9c973286d1486396852092270a8c06f803312264f2a4c4c5072a210c4614983112bf51f6e067812b00ea17943ed49878b2615642e281cd28e9141602680f90a0a04824c2c6a90a064e724c1c62103fe181c4c0c71126165b8433385f4928b18844a248878c46598a3f0c3910fc2539200bc017110d25fe00b963492fb005cb0d4681802e1a023bcc0170ef120e600b883892f3005c6d54975802e5de24b8c0172ec925be00b963892d7005cb604969802e50ea36ec0170db9258600b93fc92bf005ca6c4951802e51724a6c01729ad252e00b9488928f005c9c6493f802e512248dc017123524e600b9362836b005c0da4933802e4d62498c01725b9247600b92de8057005c01545f5802e17d245ec63329a917ae1fc96e9281a17aa37cc69f0f021be2428c5992b890d5e432886110a2215c1ab48b185aa227e1608b26910b0a8c152906490cf431411b90849013075c3cd44cf8aaa133a3f7c4ed12391f0e00696e08f071e8c4f244d78bc6135a18bc041101104b609683168dcb181c981446b8f4a11aa073c6e501cd001614d8004824f0104093455b8ab655ea358c6b11b991df6aea8d9c8ee316b46ec4759813625fa3abc017059200749e3456d8c4615b23a7c4ef28dd192e1f287828a4f152c29345f38b0e5c522f6c54d113d177e1bf9640899f0e5cb4e44bb8a9a4d12235c39d099d0fb61c8970c87d30dfc59d43e3871e12ea073c5e301cd0f4e1ce9682800b180400242358d52549a102c3dd1a9105c6312912280fb0e0ca704023804601f49b58170830700740c182f305ee29320c1d659003905c610081832d0a007449782f713cd008e10281710046005411a83ed13010816101820100fa4e840b8898b0f560f8c1ee898d131d05c611a81710406080403e93a1004600549b6892f040a0fb20b8d36d003a0bcc0b842e78f56506a0b8c2350406080403e93a1144e008c00a80c913a60fa42f9407d840201f40b881ff05ce12bc2f6807d02e208041e99127054a472a1e9c2cb00390b9e03e85f302e101f61738171051a4db4101820107ee100403e8771131d0b9e0b8801d26da0b9c52b43d18b0e4c42176c3dd06f247820b8c171046a007417a89e6846b08040c1c2bf095e11aa0b8c2ed26da080c1008a5713a611ac0c185df144e05c41e883d3046a291c0aa8a110b6e192c9b6898f003a009c0ff801512d2046c0f18109100a0b3484d464b8b0e031c4c745dfa6da080c0ff864b1422177c1d287f68bbf17c42ef86c68c970c5400e820303fe08048dd82cb2339060e9b689d303064db44e98a57046a0ffc4c742ed85da4db44db864b00390bb600e82ed26da007416497848307060caff472f8076396a325c2ef127d12e610181ff09710f4e10181ff04020f4c1e8878f250117b68cd9115053646b2292c3a702b514860ab8a4489730e8c3fb43ed819217ca1f1c3e3139e0fec4c543e387c60f944c043eba12e0ccc8a343dfad92105a102c93f12760f7c49341399c96158206ec557110901f64e98a5707d6289a00ec07d03fe0804a6e82db0f2a51b406e81390b5a0074af0879127c20764065878b0d1217c40138015298a150c10284e10eae01fc2b084b907da148425785250bbe07fc2f386450e46097a292c201193514860e781d5004e0054aec44b9839e07540138015018e57621f6c3ed13bd04e6a6e879528da08040ff82db039e0754065878b004e00542d684a3298a06b4102812081bb01f4a6e879528da08040ff82db039e075406587910f1617c401380230bda1d3c06e849b0b2a15ec2e2939d0942128c2ae92d3015d037603e94dd03fe080416d80cb039e1e54a36874f03b207543c8878b0be2009c00e81390b8a15f42a184e10eae03744a1894f126e37244a440dd80fa53743c5820103fe0b6c0e78139003a1e440ea95e10b8a150c2be80cb0f2a51b43a7820307b21a2406e85b9097207942908a1314b628ac53084250db204c40ab85850e5e149498445218be2009c2708a4b143a285c2c292928973264c525898687db275c52589ca81bb01f4a6e81ff04020b6c06581cf0f2a51b43a785df002a1e2c09c879103aa4b8c00e81d90b8a17c4013857d09c21d5c2a1820307b21a2452f8a6b133629ec53b858507da037425a86850606277a1f6c99b03ca01f40ff820114f6080c16d81d529ba1e441ec8a310046005405580c92f4e2a04185975d148504e603e94dd03fe080416d80cb039e1e54a36874f0d1216f409c40dd87da12e44c3898b133e) (ReplayFast.packedGroup 6 0xa8c82c84a924be11e424392671f7a0456897811494530a9415080ed24f20a8c82c84a924be11e424392671f7a01a46cc4a27827a077a03ec07d162d289693284871f611146343842f05aa18842284a23848e09147dd495781ae3662228c6410dba24e2076c4af08a2197c15182a1142a0a3451189570c0a1a1c51080ed1449287605782e081db181415082a3203e08cc50a82c901da40f412f962b20a253ec41188751c1e0cfc27283311fe6510c81a40ed85460a8412e8f3308f612148288a1d01d928866a595cd14231eb4bbf495785460a8451282a10546415c51184510cbe0a34510826308f2284482892e7266a224c4ab86869447114415182a1142a10bc16a8a2320ae181431089830c81288e15182a114462896253904e94472854510821b042e0a8c15084871e6655f4ad68ff3067e40f2510c2a30542121c0428f32943f1d8cb704451854212bc2284a1d8c3e3aa250dd2f12b192866b7085f485230a4415491348a6714cc238459d8b3a0a441539006942f3cac24384a7201d28569b69330942749e47de84a9090e497a508c48726263cca507c35b2a45280e28986c8938b3d8c24391669093129c8ad481da62651da076c0ed182d1f9607b802a8fa3183c281973e8f8f1f1c088811315311f1e554810915811ee63dc901d0bf2406a3dcc5fd0c0241f23dad1332316406c8c7874f232903860ea81d902090006042800101c20ddc9838a031f051b6e4b889fc8aeb2dec5bc8b8101a62e12263c7612be907be4b88576800312a4000411585c201646cc4001893a129c16382c1051a038442480012c560214118845f29e6129428794f309ca0cfc1998115231a40548bd911b230a45040be80370896015c0fc808f07821aac05b832b0f9e03943da411581d6045480b90132032401480890090a3e15941e086ab098a0c9c455834d0f8e02c208ac0eb006e07bc8c39189223245e489f814302fa0f043558115064e1f941a687d083df00dc075844f011e07bc8bf911f2286015c0fc83c10d561ee4193881d069a02c2260c2cf00b601fa21ad3a70a965cca1a8c6ab12f225da167c92906e6187432042cd85820f1c16340e1abc6038410ac231010905e6924817d20890386424849d01c10516100866912ea1902070c00129e61394b158047094a55bc28184a9094e051491a914f23460384920923f20864914a51803d00ae18640be851f01d6180404483452dc6203c17b88a1045217442634145820e05148a6915513de402c8ac915322a2528c2b28037011e147c5059726828b00f40bc904d208e410482290492946180428f8565028a081a0bcc2a3011e00f40bc924b24aa03ac0f7c17d135a5c9a0bcc08f007a07dc30086530112203c40b88790fae125405b817d2476469c92480570c321302000c04729e658ac042823104ba096c00084a9094a129c24e94a30a3242f48428a0f1fe10516505880e81c31274921408b851a40c42ba9394800353cc28c808504b608c4a7984e52c56011c25484a5094e12740009093211641fc8468fef212e0aac329956f0a064244847851f0aca089c5058a0d112a22443e788df0f8e1f0499794fb098a0bdc4e2400183ee5a3c00090e7213e43dc87d8ff900ae186430080890072203c40a834510360b3c166821506a21edc70a956f0a0643d4879851f011611b436d814501c205e421a81ee80035a3c2728a0f1fee3ffc801956f0a0618047fe8ffb0a3e0002507c4e5141e180488690f12ade140c88491030a3e2832507c08f0072081c40788171026206c43c87d72642282405b8a0f0ca64cbc24a867505ee161c5084a0f914221e4272910d21e255bc28191092206147c2b28a0e942343b4a7d90a08993174432684c90ac6126a507d789044d28362b285c90b96089c97884c280031594505880f040e0004001849525e21312505c8791142125400584c4941300e40774a058ca6408a501c18304b653cc023807f2626006c02c896f05b6186ca038a018cc625d24ffd153046646924f3d52b0aeb534caad429b8aea27f214cc9e7053641ac14c91d685370a6c158902a93fb199424d45738ae620224fcc9710af927de1e7828a8e9f00dc3a749f5855e27ce156907693e305b401549efa01645540be908493db12642bc49eb86720cfc8f449e7a022460c14f912a93cb05b40b4802a93c700bcab049e19f6e11ec93049df88de135caad49dd8c0a4f524edc3c125f9165e3d585970b8927663d585ab0b89275e3ab82e293ab040c35a8dee8293079c1c7814893a70b54a3d49d193a2274c0a381412109274e7b081431e8127466318f68939f560436249cd8216272e2aa8b249393063497a49c7931e11ca4e2c00b000602ca4e1c1ff0eb61d8c33c93ab0be92706463858a937f4cf499749bd8bc6176c32245d58c3217524ddc40f076526e628a94f6936f182c4ce49b58bf61efa4d9c02105112426007890893632a841bc8aa4935f1434afc49ad90f22284a3e49a985363bba4d3c0c71f052696022811a93431884322499faac6126a4cec65f0eda0adc343499b8c6618dc5f649998bf600fc22d4997ac4e543a491c1eb124516462b2859085eb0bd48d7495788561eac39b88868fb707a43ed49538b5a533a4a7c5890ea51fee1cb87fa9293251c3bc49438db25a8a49dc6790cfe1b7249bc2b5033e021a497c2610109))) (q (ReplayFast.packedGroup 6 0x1b2451885110a1206b422e89688a6b005c1a481a91466143c29a459b8ab228ca29ac01714620d26131821b051a06a41d380af2532005c04195f10a6a064c2028349146914d614681a9074e02bcaf8808304c60324009804b127a214c10d820908720e9c21d9299085e1d6416996f90a6a1f0c37745358a5a14d42cd493d851a06a41d380af0106229c21d8017085e158449e82ff0eb250ac50f459b83be0f1c20e8173272a166c2bb4a33927a047c4c64349887210bc16996f92b86077c2f48348920b1b5c5d242ffa15224120d4c017146606a413094a3042e11520d4c01714660bfc0d4828d04ae0a4438d92cd0aa62bb451f8f25298528fe164801d147b1a4c51dc69112e928ce0d48a3304c208646cc4a398cca1e6a519c28d010606a402196c5085e095cb2988548e434c7c6cc42ff802e1c8417f82612946085cb0c42ff802e1c8481894a1051a294c05781a9085e020c12b816105c2073c06a80d728c60bfc485d2cd0aae0a4217fc63306ee01ac148807f008a011c44284790b8216f43cd81ad096a054c0458e810a5a2d1417f8d628e4306a414680af2be2010c948896e8353005c13481a929424bec39084890e364b32390c07d04c506a61318219042e09a400b842f0106408448581a9146a0b543ac8721299d242e2178083051a107c20b87371466242c2284a33882e107c0258a332d8a0324b6480210d6e0ca2442c8852d7d28de19c91ee94671d645194a35a0ea326a519c42f05aa1142518d4a125f6121c44296b72c0928be48c82a50f7d28962f486ee943f1b2436584070bb2570a4c6d68f1fde0aac84b44518e121c543cd4017802e4c1c00b8a2501060a3412b83a7015e0b7450f8407144d005e4c682610432085c10d8a25002e36645104017851a0b2400e8451002d28b68a5915708f2453203ec21704120a3452982912c3201f2515d19122e211e48be498d944a095c041876d131928a60e785c4931b4c4c041828d02c20b2400e842f2562107c0e780d700fe366400985ad1319289e32f860b0d0d289613182190436129c5128853a0ea214a512c90b0592007414680178cbe0b4c00b49c59ed24644243917092170b54af0885392320a3c37e407d8aae01f44e2890b295204a459788530fe251a2510c4552049287e76182dc943b197c2fa4a17804204f250ad1330526406a4e2cb0d06063482180d6f5020901f604183db05fe0c0403e49b58f360f64a1386ee92af52140cd818f144d24f63e38303125759c45ae91d08e430eb438787210f3522d683a8024909310045df48319f3a4864242921e813f027c06c48239046497423e9256904711dc24192648f7f5b0cb198fc908f23f5237ecf7f0dfa24f47c046fd88f211ec7c34025804a289492b46cfa18e3eb40a092508133026406444518d2611422c8c6290d9d1156a5a829106020c0c154c37d16190a46148830111690a860a3813f22110a46552830317750456104800d284e0da4bc385f481db082400681df1262419a041c28d142a10bc07682a10b220a4404d84a901060454154915b0dfa11547b194772c56255c411915c88ab0a3450a80ed054216440418115055212a48ad86fd090a11ec22a915d0c3e11bc6ad855d14391bf68b389c508f2255c37e915c822b2854041828d0542164414884a9013603b42179177022a1efc7b794772c56255c8c18823ad2e11dc6cc81652d8e11523dfc28d142a03b415085910522026c2548083022a45dc242847b08aa460c30f939b1ab6599c0078b0f0b86522c0644115ac0a0454a5c46fd80be5b9a041c2a1095203b437e915b0f7e020c7b1847b20ea45723dfc0ed054212a437e915b2ebe271237ec591054212a407682a922ee1bf40418f6f08f641d48c146fd81da164415084a92ebe58122cec01b12dd164625782a08a3b07540e781ae88ab03b48c982a922c50a4607682910df9114604880af0cb225fc40f42a780be41d4b7342a181da445c2ce865f142a10bc011828d05420a9c22a86050d0e129c80784510f56147480b848508ee3cacb1590108a3b181432f86870dca3b0c39b95f525f1115615082a701da445c80d8455142d005e217801688ab03b415082a72036445c253900f090611e4bc890110942017ca9c90131a4614ac7f7901509e212ac4cc901907f60ff42c840178c16005c50f8686854303b488b859d0cbe285414682a108aa181434384a714421eac8ad851d22ba187cb158dbd0e32097a28ec0ed222e18142ce865f051a1a1c50a842f08ee5e4438b875b2c9d1156076911708aa03b48b39117094e456c23c915d00be11c407691170942457c8b3900d0bf6120cbc88d230a56421c8b080eb09e21efc43789ad09564592150c0ed0b3a445c50a8023051a0a84228c6050cbe1142150c0ed222e459c150915d08f22122150c0ed22ce445c034862b276e14741508455938a2122150c0ed222e212407691170b3a197c01182a10bea1a8424197911a46547c8439161136a20c449542a181da182c88b40ed94520a94150828f01da472c1519059142a0a3451591ad046628b48d684551f7a11ec242926724e6187c23996671ab6003c58780870b86522a22ac42f059258ac93394fb104621d425684551c1e49dc27c90d69457020c7de8a2b145b12a492f4a2b88f641d493340838086020a514ca1514520a8407682a524f2) (q (ReplayFast.packedGroup 6 0xa4600b807d0c910a3e03a8ade850f01f4172412f96ca0ba454d40af919a292a03ec01700fa1c6403e80af0e2e005a057d307015e4b34a51801700fa18f44428183051a0a440a381430aa64bec4c68aed262601144ba807f0d221672057d307110a0a34041801700fa10bc143825f042e0a4405782a508aa0a3a057c28d0106005c03e8885085e0a1c31e8183054256cc0d195f11476567a03ec12f0f66005c442842f01060a3403e9031015e4c1c12c82e101aa518cafa96f92532242c347964f0512176c202859b0ddd04be041828d00fa40c444280af002e299c12c82e101aa035c9cd81d904ba060c347828914ca04ba533c07d20620a340578885002e020ca519619042e097c170931303b21a3ca08836c92175ac403e828d1216294a03ec07d0f66005c442842f01060a34057930704b20b743ac86072c9d29963048a63075901f6442828d015e005c03e825905ba020c34795c305c207640c183ad0c0e298a03ec28d01062214217828700fa097a531c281078229860d48374910b005c041828d1f0610a49b387b313a20a340578f830852221400b476982ca10621bfc37f072e52721bfc37f1735024e767876925ca10a40498ece94bf091465b44c78852026c26345678c0a0f22263c5672df1024e26393c28123024404948bf917e1cfa52ecba717ba2f6c7528bb293a3181c3af964e910b181cb7086c6825f04bc97d47618c42419a367c6051b7a51443b487612c9d0a963ac809b19764bda150c9d1054a0a84367485585aa097a39fc04b051e04fc17f473b8e761cfc4bc45ef8e760f62151c78f14c104be442847b0546221423d8b59054a41aa00bc12f002e0212175d3251cf10a1e02196c52626215200bc287025e005c1468f830bba10a43d882eb1c764e1c130805d17890bae143828d002e3e0c0c287b1085204bc2ee8a5f0106098402e807f0e0e0114175898d0eda182c1e4d7870d0d0a1e52f8a5d051a02bc097801701063e0c9898429260e0e841e490312df217bc14343c9851a005c7c18429025e4c4c52f8a5d015e020c21d903107920a1c141942b0bb2101c363437f86fe2e3a1e4c6670791298633581a894bf04bc021801701060a347c196c52626366421488cd263d2976041876d051a291a52cc43b14690a3e52c91c7051e456252cc2a52db1294636f822e9497010cb629336948f182caa18686948319fc33c81a8946b5b84a384a178032285a519c5790e8528be0848b3e942b4c6c9db43c987920a12356c6ad27390f1eb388b5d179904be519801705ca28d400b8a3305ca020c0978405078d04be00b82e5146628d400b8a33010604bc1728407078f28545178a4085d70bac1e34a41802e0a341319521206128be253801705ca2854517412f802e0b945198a35025d0f1eb3c81092c210c0e1d38268825f005c1728269002e0a34041841d05ca28cc21c843b025e28545198429002e020c1319031078e0f24429412f81060a3420e828d28a2020c5198439002e0b9450a842904c6548c83383c7025d0bae18182eb2d99285600b8a33142a0b9451ac3a104d12856254801705ca098ca918a149467005c99842a385465aca517c01704c6548c48c82a30555285600b8919145e0a3ca4086fc90a74eac8334293aa6a0ca2025cd4f054a5a4200bc017010a012c51a8a4110a504be09782a30526285451984811eb9214e0258853146b28d416e82db0d26356c64d4a35809628d2429c04b051a3c6416e804b094e214a520c76d010528de0d4879a8f5b020c14682fd0f5a1d8449bc42f05ba4b240308a4285fb514478c96f085f7292c17d82fd155d058600c859c8097005c042828d0106291c0b089370096294400b8a36926f5e549aa8937078207c43af841c82c3012c528801702c22962155ca411e6e121c5894161948e005c528842f01060a34a5092fb0556122496b92cd02c207d452dc55d131e11c252cc28d146f57f4a5092fb0c7218cc525808780ea2b72025ca4701060a343ac804b126e02bca3c8086926f1ec49aa83a3294a4c12025c0830eb2012c06b80878952291c528842f145e1ecc284404b80960a3404181610136291c21782e1297602bc043800f002607d4b1681df0aba04f2025c083148e294400b842f051a0b4c96b8937009628ba49bc087126e10140c995c303be1784b4d42aba9420aac97d474ba2b228dc86342ab85561204ac382a520210aae15182ab29421d2c97d4a578f524c12528c0830eda294252ac2c9003a10bc3cd82e1035218a41164a51851a289a526c4ab2b89292e54d830316e529261698374948f0a3400b92e494874eac1164a41a0b6418c2408f3494674044149912a825f04bc1478a152cca3caa518c65b0e7617d22cec00f0b392896a1586e90be92656902833921c924f649e905b08fa418a49ec48313291f0e3e1916b08fa45d23e1c48308ee4602373d395096917be2f08a2485430a847ac81431fcd14d635680fd81fa4e72284c88708e50d261a490e31eae11ec87743498692121c23c8f4c86933d2c24090d883531bac37385f4802f06a498381a9002e020c14683a7015e2d341a4825702c2366403f8045008e14249b585ef0d91142644294a11466142424192cc8a1316f425a84fd01150d2600b83492cee06a4b16834983520e9c14680af169a020c21c8017059200741a4853526d6) (ReplayFast.packedGroup 6 0x2682141c6630cce4c2a097c12f1a8e0a0c8ac412f9a8e04bc658453fad3614fa5b3c39316cd37be388870512725b844c84ddd8d4e1d744c84dd9a61e4b5c29c853b0c525a6a6e6c48508ee3e826e4c4a71f5937161218f689b57181c4d04d9d96ea18cc5b94d6b8c124f521c6c7df06550bfe1c682fe9a8f40f48a482b124491d563aa90de92c70ce48f8492d8dc624b23aad171067247fa25cd2b9097213d43aa44b9a572258c25c4d418e2a5b846a04b9fa1be43f427691049583534c5cf492d928e351a16fc5e915810a46148892d05bd353e8008339207135268c9910906724842496c2b31259351e62c89389a831d0c2284d2186ba0f0c0ef4cc5950a459a0d0c7630eb628da0cbc1a1032e077a65dc9710af5067e0cf931885471e541514cb78bae4f42515c32b2e2657423e1c7c31455326e3d787ab0d9131d63d78ddc96cf2d9c1bc8b6a96272cfc4ba4a8995122c4a593cb27265131763d185ec8fbb31743ee8b8a98bb152c2ab8b8487270e4c62e4c638c165e1c3ad868698b3088c2294b7d85822df41634c4f8d0a29043ad806d0f3531063ae873513fa12d22b9c5731d210ba6a4b86ab01ff03fc07d82e9064d0e361c9838d16fd2e7e96c841a965f054c597437b87260e341bd8b9e986b1f1c184892a98535e045b94c238d0a0b04163840b2a55305e35586cc97f71b345f6d7132dc128e63308a38977f05f4a2944d989b24cca586c28d16192ef64fe95e526092eee084814e85ff59a45b1408385fe020c1c7839718e92ece9828a4296fb09dc20d4b658d7a24e25aec7b1297d277e3d886e313bd2d6635a832a967f199c331845096770e341c98bb6965f04242f94b2d885a1b8cbc34a7d8e2a29f2593cb27246211dc91e4b2788fa120c9134b0f80822c3a544c639151235aa589ca8918e528de2168a36873741cc0bd9104873358541cd839887f700ec1fd4b0f807200f47fa4b0d931640c2566c4ab03652b062ed8686952b4abc9468479253d20160f188049337266c619863917d52a4e54a8a9293573a6c4d54abb85ee313a54bca9705e20c245844a9796a20bbc68d4a95952a0bc41848b06952b34641778b4e952731646444a91928e0b82546c05706892a2631b863318e90e763d2839c835306a44b04a8780264eba542ca8506820cd48594a85a3ea0ce486a4a8391423a3a540d18b24160ce487c4a7f91de4bb4a784a7d8e125e1c4ba49df87465a624e6c5e313bd270e0f189cc8d1b19fc4e1439d873a1a32290c3e70a41253e1ff894e803f060c00f49cb8f3a272a2cdc7312f1d012e025859a935318044d448bd8f4622f23bcd4dd0ef120e62ec883893db005c72e494d8306253248dc18312350c3e00b830e910b1acc442416f82de27b218bc017062d156e09a855a89b7082426d4a7b8aae5e4a402c5b928cd083e0f1880483f307e4107435383c60d4a522c3ff148929e60f595a2900f005c4034a77872659b2226c29f1c8d08a6158822883f711340fd406d802e01b253ac6e9198929c653890b909d648aa539d09d0672467a538c4e909ee42fa517c1e3145d29be1b886d3126129b68db8fe494d70b0414586b585820f04163430d8d6a0c3497e49618da62582534c40b25fa0712533c3971ac129961c8838f179d297e23f9226949748b47d3847b247128ee205828a862303bca18932e85970b2c1884a25a1a2458c19c91f2840b08146a04a21923a14f250bc0a3051527fe60d8c3493eb58049f449f3944a1e6a2cdc59b2c42331a421c3f310852676b2f8324931b3a945be490b917e3d8411d9112919b24641a48341004922fe119824504863dc2442c3c5064d08ae95f822a8ffb094c1238f688b3b16745bf47ad8ffa27fa3accfa7048a454a39fd6e12a1d1ba65fc83f919bd1b3e3c887728b3b2e341fc8b568b370fcc1f88bfa8a6714cc2cd916704923eea2cdc24b04aa3d8a299d223229209347ce43df87be107a26dc00d2755131eaf592b5298e11ba054c1d3015224c2259c4b3075511569ed84e087f700fc7f742ff87260e341ca8bbc85f71ba431642f989b60492174c42b03bd0b9628786c885bf405c4fa9054855b175c2f186c4854b199c14242a18cce1e6a148d27313e6464a143cf311ec20ac47d64283855a4132097c2af056240f2057c283142e39e2049c98f0a66077a048cedb1c95020e5b5839116e9012e1f783fb07fa308a00bc28d0106005c02580af05ca57340498091025e0e8c6a587ac825f0244057828d0106005c02580932b9a0b943d89353039e352c96440af802e012c041828d015e10a49b386ce815f024400b804b01060a34998842f0d9e02bc12c872305ba0b6c78c81cf13b102be998809128aa2884257804a8123005c0258605133a020a03ec1d90cee0b82025c07d0306005c041828d00960a1c0978291206202bc38683a3012210bcb7c801100320084b728778815f4c1c097404b80fa0a4402580170e4658b4ae6404b809610bc148828d002e01f4041812f0f620bec15295b3015e0a8439f870b0eb202443cd42a580fa020c148804b025e1ec49a982fb039e10bc00c809b2ca622fc16f973d2f290a8603e808300960bec217828d2b6602bc150412f851a01f4972404b85220a3400b807d01060be404282a50e1a1c8c45383a3098e0bfc9cc804b2d4e297c0a0812e854b01f4146930705f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1e2879a853b1b5c094829c854f067415386850e3654e4449855905590a9e153912f03390aae13c8bd883e3031c0f842a7833a0aac2ee805f0d0a0a340428d9900fe08c41d28013005a011433e84ab09421c54a4b89530b8a224ca9c81cd039e074475c9333054e13942668d41076a0aec15b8275aabe115413a8a8124260efc219874fa1c60ce490143bfa0364254899817d1e6a4e249bf4275890609d4844916d2252403c9bf882f0fae0efa13ad593101e235c7b7833923f646f413a903688ab483c3aa85fb08b621dc3ec8819040e424480b83bf82123cd215dc359198a2894241915b23e20ce486442ab833a017c342807f0026011434184ab0942293444995390bc62a3c1d68091261e1154195426f84c60eca0fdd1ff08f6481a0d0ce392a4506760d087190342067430286410bc64dda0d0c1fb03420aac1378176855706840fd82ab074e557c25587150e361ef42a697330b8a0734b3742ab834207ec1378fbf02ed06860fd8685033a0adc0c182c90d0612ac2508f85077e0684137c71b1499068614682bb0556246415b86fd04de0ed4341841b075253440d08952877f0e9c4f841fb833a07ec1df8177085210ec318cbed26ed0efe0ce83bf03f61a1413180b90412003452c86308d6711e47c74631a6ee28d435486a50b8214e421a87bc898f2a5c62d8c8b05ee2b821dfc68303f61a140ce82b7030619f425584a11e7a0efc7f383b3080610ec1d78a37098e1acc97e95d31465131e72584c683f70a340c1819d05760adc34286830cfa12ac2508f850bee314c3a795c508620b2437e891905564ddc9bc95bb0d521a841a483390c62091c0fd474fab8a07d43d9843105923e1415589190dfa09bc1da842f0462098c1d0821b133a17d435093010d520d2419c81fb0c632a04909874f241907ee04680390bfa370441d8631159207ec06f8f7308f23f2a137c03904de20bc46b87d70f8a203c72d952f10da037c7ec8fc71fd225642c294f0833b067438c86851fea06760ce936d02ee06749b68685077e3fe440094d12abe062c2a9871b0f7920ce4199744900306749b683bf0d0a3fe440085bd0d92144c9fa4801a74e2004aaf43bfa0ea098a0cec3bf26da1a147fd819d07663ff638d89529ff709dc7fd419da6da08147fe8025033a22d6b1e80d708e10efe34288b5095e12ac15e81f3077e511433e842f26da098c10b91211a820eb245ac68526da12bc45a82bc8647246c1918bd8916b09dc131820511693ff60e38d848bef17dc1d94ffb895e0af271ccf8520ea175c71c4ff986b200927fbd36f07590f0e20d83c307593a6e3d585970e6a0744afa4a1783323a6a0f8c40f057a52fc0f885b30f164b141708a16878728c41e1832107b13fd63028cb70c813fbe3ad87632c9d2676a9b96f505b226725efc17d030243525ecc75705b52ed65e98ba9176a2f7c30b8bd89fbf0c247ef4fe79f0a4ad255dcabb18c13f865508ab115463a945594fdf98120bbc5f54a7d99362fb478549f1885e0adc15d82630432085c10d83ad12fa1c6c53e89530836047c9c18323009e27c27b9c80f102e235c3eb8f73205223bc82e4f7381be02dc7b98fc49faf573cb064fd5979a2aa41858bb690b307cc2d683be86b321641ac4fcd83e6285e0d89397142d068638d856128fe06827e4c9f30ac13efe13183a52a45394e08c8e528323064497740bb81760306060802a9f6f0d6ca9b4fa197da1b2a7c3d3b7261e548a69cc3dd17c9307669c83e518390bd617a83b693ff1a1436443e1a57e0d84b8e41c787c227fc18d8309038d3e1683a891b29220b6a7c0c97714c3550c53083ac9eff082400643c383a60f0c1ba4f758eae4b2269fcd3f1841306e2ab854b15550f361ae835f079a20240ef47ef8fde49b2224d40325e508162248c1b040939be41293470a3534c67ba879a8d03551c69886d91b1519ee26d86808343182c7258de70d5239bc340867b0c4a06820cec55d076506460ce819103bd37fe0088dfe9eeb136c34a4f6fa1b63fd413a90a6868b18541a243cd83be0f341c64f6992620dd27aec17b20f13d6e2ae84708fdf49ac8fa925d0fde459a646cc8d19153ce63c48f389eab059c2bc4f398f1e1e544f94f378c161a1425583189e6b396c05b808f22593cb63c787950f2e27ca07fc0ff06513cae8b2908702fa40324d9cd09072e2e4a196c667079626cc1964f25a7da4e0278cc5132a1d3bbe7d780df209d2d86009960885d75c5c17543858dc20e12424c84916c22d6a424c3f510912f3e5e78391176d25ee2388295070925b698b904692cf25ec4b3896c8adf14b42b74edb94be292a767c48721891f7e00d80d90fbd3aa63af845696c30fdc5b04e61890e435258fc07516d50d6658f8359157d0a8673082a12b8502a60ec80a89d3b073c4b581ac9d37045c0c6898f00553a4635d86c30be93a063fb837a9cf34cfc0444dcd84fa17d252fcdcd14be3e7a72ec10912e527864f092589ca7045c4a8453f9af214fa1bdc37b16cd391e31b8cda9be74c1c9724ddd894a57126e2c5171bba4c2a115c4db045530fe83a8df285db30fc61d82ed187926062448fbe830f14640c3490b840226023acc79b2bea1a52127c7591b8a093c3ac45738ae6077a45fc90b117e3d6a70ad5f50be937ce06d846f2bd6189c1b94d479ed212048be4cb18c12) (q (ReplayFast.packedGroup 6 0x1db433c867f258e3dbc00b87951b1e15042b0897f0e360d54afc8b3d05da08c46a58f7384620214a564f6f8a261d6c4f984570ac13d9eaba84b49ecb3dfc1314bf5883e2fd279ec04525450f3602280852b7e098207fc3cd01fd35762ed85d72b612fe61348df2873706cc1cd8ab697ef4d1ca698d5c96cb082400681ff16c92d5e214879316a12ade55b8b5697e71b8ca2b4be182561534a344ab797c22ada5f8cc3f17dd2f865f88bf917ee0c2c5f981f5061252bc5f04bf197ee2fc45f9830b156d2fc60fa87b326a62fdc55b9607087e0e845f84f3783ea530a27fc4ff29fd3cb60ce8cd088cb4c0428984649e331b4c1b786ab0be91d6651c87589d033a0404143fb961e0fea788c2b72b1d39764fa8e469947328ca148c8e9c8f48b421991529c334554219922e9bd71694ad34dc1a59648bc92484e924991b3e3c586ce942310445084d91862a5724ace94cc9b1f54ecaf04d8d89da383a527c5992989261e2c984cd130e17143c78a4e9b031e6c1af96f49aff00e41034d6f8e2e27222dac5b5036535b6272843285f714ac17d4d61890a35b2594cd611a3e357c594843f176d35b623b8fd2995f10fc6574d539832354c7b64c3186c630c2288c50d0a2212d2668c40f058d2f163cd836317891006667863319a10e6e200949f07351006868905502fa49ba1fac3f51ade10046104a758f4e29e22ceca750aae16726a9c47f23013546240917e8a5f150cb8287dc81fb14bc07e4d4d811e02348ec4bf5809636125c1cb8317ea0d226a3c717132d29c638b95aa873f29c41cf4c058c0230140444d3f9aa21b3250cc60f0e2a2cfc50c47b58f6a425269ac88708e934ce24284831ed927de2f19637298d20263428c230969028e05188090cce27da663c47108de003c94d4c1198221a6c9094c819eee3202662cc591ab50a861508808993f4e2c0b942a1879e0a82631c1ff00d200aa62dc7170c9131662eb95de98a31cd48e245ef8bde150261bd43d093530c6890879a985f1e34a26496392c6456a14cd3b72eea098a138c2991a5e11dc1384a85a5a258ec7234a6d950a3c44662499f9eca12248ba46e9833a0b02052c101014915c63c7878718c502960528571133d0fde92990c502fa412a1fac6e907ee0fd461b47fd8ffa29b2541d1451506463a616d4d3272a0a2439e8576984f0acc80d4c199a8e122423e8f669823465c88683392429303e6348c5105ee2b425f6c27d057d25a64b48262920b1b544824bb59d1e45ea268c02109a228825a9c06d1bd63e0a5a8c06d1f0610bc3cd4969ad120f82064c183005625a40644b438dd65dda58dd5cf16b52c6627b84e91c312c5e38c93d2959b25fc36e9776952f01240904a9189b608ba547c79d02192a36518874294fb1e6c316897094c7091c1298f40813f0b4c04f424d9e92435412690868afb1e442be40e185c603844eb467b8d761d6c3b1867a92d325a40824a59866248624cec1d7133909ce11e827294671c5c78c44b98a8612e2512c69318b11f6e0c18a9085f315343ed416b82d60be21c2c7af0709287e28b971e89b304d426c4839830620e216bc66305ad0a6e052829a8fcb080c3f24a1d840228720a2c607028926d621589b493e30ad450f49d18ece27424e7c20114c50d46101835081db07fc0764115840604524e4c607139d26760e589c8821b153c086495980d2097a475d3db0e6a4b0c973486d998e587c66e4853802e327c57b82f719b920ee3e2818102fe3fc2411c0172cb520164b481b0900337fc0b1967e8fdf046408b802a8f8b42dc910817d20790dfe1bf96b905ee5b4a054c0a906e11f0e03686a585ba3e0a344c6ef12410b5e16b97168d03085c06d45f185ee2c722f7c7891e5917768da8d3e8aff52b49de88be86db0dbc1b687891f9d15ce9d383972abd0f0e185974a877f22146bf885286370c6c6b68c8a86b30c2c5a142a7894e06720f8c21912a106760ce95e3033a07c40424275904615fc92c41f1833a09d412b868508520e9caa186c903e2350c1d0806b06ee0a9c1ed82b70876100c51a868928e21aa42f886c9196e182c25584a11e6e07bc5f685430cda0b6c2ac80cb06b20f0c2b98bb528ca0efc5dd8d4d0fd61fe447493110ea2161c3cf8d8e8ae723ac3ce94930d0240bc3a843c3878623ac61b8bb51b22354c72e8d34878736346c0935f1a650d667f0835907862c645a78ac71a9a51945a384250f3e20121e1c8eb0f3a2d14a498b1727e62c821accb5316364f045a842a7a6da09d60c1819d04ae08c41538685051a200422a84af06b20adc1e1871b074a525c25584a10f862c3c13a94cf083509d638d860b076a10ac2b98a7d09ca09d22b9c91b05b607542f743c38c164ddc7c08cb70d4a1f141e14359833a1a14153825710021154257931303060af4ab38acd095615cc38d83a5292e1774102827706b117764118a248ae71a14250860b033a095c11882a7051a0eb4add8f810d9251c479b81d31262139435386a90b8200b41ea8bed040a0b242b985dd0fde495c8ad91a90c2617f454648018306182c6a18d2308aa016cafc94d11f0104e609c83ac8f8b12acaf446d78336516230bc0450abe04822eec43322ba11e48b34573a4c649d423c925a88ab004c94840d39812303c61680d3184d0f16297852d0ae50efe60c8c11186e30bc30b8c308577) (ReplayFast.packedGroup 6 0x12948694f678bea24ccbc387729ecb5ad49878328988310b462041fd889e07f2502c60114093bfe026956885ff269c17f40d78402035a6f7c5ff265d27de0e989f689a3004c268459f8d0a167a33dc1ff0cf50cb63c3832c943f38bc50f4b2f874a02124c3c4071dfd0fee2ac8986813f11641fd406180c2027a530d5bb14c1285e1ff8b2e87c310b41f0492d8c0e37ba369c42d125915fe118857e81531b4c05446ad8092285a2b7c56f0d59313e7df826892f74e6c4bd4c418ec6313a475c75b1881167e2cf88ea9b8b08c47ef432d8f220cb25cfc4b9173d242e303890a943f371450f4b438f522d0c4bf4f398abe2592716c1eb07e20e3cbb5937294a31ebc3928c7514a127ee0f181e503ce2a9241dc53111691f164fd85f5043e0ca232cc83b0f8a41240bd90c2836306c42b042eb8cbe0adc71682ea8c4f099c041453d8cb21a5229dc53d0a76189c2394ee38fce1f92758c5e30bae3b8a739c8792af128ee1638a3b058138564978266887b05dc0ce843c9bf70ac42194db38a5654e26c7c93325f135b62ae88b4940b023c0448a050ca60ac43b88587180933162fe889510f2206446f95930c6e4cba65cc2c91f0d32c62ae966e98af11541314c379d6246524d7c455135d30be0ea81cf0359045698d811501b5307e0d98ab6979f144c08f80931dad2dfe0248b7e9767159424a4b7f804202f408d41fd83fa552a0b8c69102e12aee55d8ace96af307c1e18abe967b487c7ce847f2435299e3c4878f0f2a06ba532d68108651df611880850ef9269e4d38a27885e10a40bb49a7934e27f63c9878d0f2e10a45a849bf8a2e17124d4c4291365269e11880ab051a54741058dfb1ada10b421489a7135226ce38c83ac93533cf47b249a79b661154ad2499d8aa6588a4c9c03b289d25a66cc805d125d25063058fee9277143c62b42fd88aa366417e92ba8acf1814a2885670c8124d654383288e3b1604385c657190d159e38e870b0acd24c61328df281ff509c07f491f83c6079c5bf484982125c22390c12b27c516769c38ea317650fd62ce88490aae0fd229ccf390a7119fe2f185e113b225042e245ef9ee6188445f45b58c1e143cba445af84b232c22d1c5192881142e30f9564882b1db452341b98c1606e440f8451148d104e3008017137e0c5a1b2c04525c10c0612d808485ff242417ec059001e26740cc931e85db4c4cad942d7a5ca01b416f8a272b724b2417e81cf26aa51c2150c6070e2e142c04b976e835f1e6c22b943d0369067e28995f882e31ccca00416393660e441c78b9a81eb2f3c5328a668187031c06140e1a17a479c19c914e8187547406140d7928e51ea064c6b712f1030e20a85b4812f1d943ae96e11c29024e0498097082a54b407a85c30f5616bc287875f0c1e12a424e92e3035a57a40c185a3001e004c0eb85092cd626a42b0943d0bdd025e07a85af095206ca049c0930b5e1eac17680f52a5a170c0d781d5286606cc9fa86cf05424dac96489a68127024ca96871b01260bb407a952d0b8616bc0618097035a12d40b181672bc9025e20983ad085a0ecca9685c3032602f404b80e08187024c20983ad085a1d7c0c1840d082a0bb407a87ab2a5a16bc3cd8d810dd60d94376856109fa3a440b884b50cd6030c05e819f0192035ca85417188260ecc1d6841501ea54b42e185af094606b40ea8b5281c327444b440938826103420a80f52a5a170c3d585af02e20bfc0d6893506024b94049809713a2259a04bc5c30e41024e83a8c3f138e024c4c785e30c46189c30f81d9012e0b5c2389783064e0994295804301c10c06a968935082a26a217fc4152a5a075c4d48413082a4b940c9816702c6075c0ea8413082a0bb43d585af096a19fc24d95e50bc217642f48a390d96587437794871f0505c6209841505da54b42d7817103aa075c0b18167032612d433f95e51d524b3c04189f5290e2c320b8c413081a105407a952d0b8616bc0d684a3018602f42d1891f126a05c400b82fe82e3060c180893103063aa438b86bd0d6e251c0b88260926b03d42d78992860324d40ef830100c24c7c12f43018aba157c0c187ab005601b4bad8300926b10b43718cb92bb65e0a48fc01713e90bb63b682ec900b0fec22d42ed81ea16bc25781b281eb03d425082ec81fb03f40ef42ed81ea0bb433fc7ab2ab64d3c49a840d27290bb607a85af26d60bb436784a3258a0b0c31ad2c91f050bb631a92db26d60bb407a87ab2a5a10540368f83085e4b2433f879b01421c1c61b467fa59202844fe46358f564ed49a7841526d61eaca9687352c7e14b45a842ed8a2654b207ac0f52a5a16bc17680c71ecd0bb634280f4836330fc6f340f58b4654b42d780f5034612bc05e8c2f28664ed40d885130092060c2ae891d0a82331448f41b18b5e1eac0d184af0ee61ccca968513185e1b3ca19818d0306170c2b0897f0e2e1c6c54b953b0c6a03ccbc184710c5a086c97240f58f5606c42d7952d0b86060c176946b01ea1e3c3ca8f670cf219fc49d8fc881eb06c4010801b2a5a170c3d585af0306004c40282ed01ea036407980f928d60b5c71c85410ac226a60368ea88ee300e47398d7e800b00144d442d7a8c60b5c3cd42ed8f2e2d5a0d8d52d0b8616bc17681d7036255343b684b485db060c3b885a32a5a1eac2d7936b0a2655d49da958b096a))) (q (ReplayFast.packedGroup 6 0x1564a3b85e108521bbcb448349002e581c0848b628efb4db4208806c8dcf570c373469587ca08f207fc00d2aa25af407f468da60e07d438d89d88d0f5bac3ed459f801a1a322c8c00d2a760364974457f8b8a14f62d285ad023d12fe0068e3f0ebe2c5a259c011004207c2155c01105550d162fe8344887b1024a0a40c183e616a49dd9435018206ca155c021055507c60f88778885f0c4cbca442d801a2fea215c3a517e110a611885d90afe30e45a685911de50f5eb568f5686ff182c0ff86ab12ee17d43ad876309b50d3e11880851de50cf600686050e221c1431e978712fe0f22196c9e106470c8c23f84771f5d0c8e92b84851f6109ce4de87db02ed09369db855b18c508f605890c9095208f486a80b121923fcc12680011e9109368438245016243247b780b121920c8c86b9087140a1274866423d8646435c34d862f04e60934843832321ae0cb48668653047a08a47f9432d816212748644273a10e02c4864832321ae12a424e84a51fe643348698a05046208dca4a909a847b02c425490c8816308f486a80b1067a3d2423c90cb0c56224a11ec0b1067a0c047a440b1a1360cf47a4832321ae005c05890d5047a1a6c23c90cb210e104c8668483225e4344449849f2a720bec7c0423991ae206c13940b1867a3d24af1909b067a3d2485b8239210e0c5c407881b07ae10ac86580b1069a0d3c8558429065a176c1bf8934885300341919087062e203c86580570c3211dc86890b70472206ca9e90a501620d341a790ab0bc2186c9b68429058e54c41e592f7259d0cb60068323210e0c5c40780570c3211dc86890b70472206c058834f215654f4852834d085a0b1c036832d25f110b685b8239210e0c5c407881b01620d3c855834d002e12b49a38f8088530c8c21490d688570cf4b158f4888531d244c5841321990dfe31f837e87af426c16494fb2c56432a19ed0871cc2003400b8245090a434419e806d004610cc272847b0c0e35bc865861f1b1d0cf6191828d058e091424290d1024e204c990832321ae128c21990cd09ca3744197c7451add0c8e25584a7210e0cbc852832321924db48698017095e12840d990cd25ca3e0c55b8231059210cc2c28a7e865f0034191806d26da432486980170046197c97282310942421c7c2843309ca13cc86885c10c1615c434389f30b3e5682191d0c9002e067434290b7210e090c7c2843309ca5dc213ec33b065e0cf4841420b84ee0c8a0edc5870e565a4c431416d872e52620b4c20500960f6c10582bd0c36081402583db02d2301c13e4169818a1e4410583d702da05a430d8023005610a429e81da885308645ec427d840a0f6c0ed804a841709dc13e913083bb1c64a2541db8c360afc5f682770d2907468e881ab82262d52006c1ab001a082451381d104be075e000826083a310a421781d70356076c21683ad2abe0744bab84bf2e6615342af81dc83a3082c214842f144e10b41d68f8303ae06ac006820908561e340e8826309521c8c16388292696106a105c4a70355054e4fd81531635075e217842902ee06ac006820903ae53dc13141d7835653cc0068209085a10bc214955f02ee062c12f85532a2607720d5c1d7087a06ac217842b096654ac006823d002e185410585fb085a10a43be869b075a1bc431d88dd11b22064990831713111df6259800d041210ac3cc877d033a3b0a3bec1ab085e10ac259952b001a08f400b820b0bf610a46fb8e591e063e0c3b88433058e12d408984e52b4e38a2259c43d0f261e343cb84290dd22d4221ec1ab0c5e0034104892f035618bc0068209085e10a4133817685d70f9458e41ab85d627f425981d7085e10aca9581ab1d7e376c00b820b085e10a43be82c71c6e180c21987710d0a12ac41985891d8d06ae21e82c70d0a06aa21ec00d041210ac0e8842f058e556400c843d033a348c12f44b393fa0af40ebc0ab03ad0eae0ce82c685d7389417583ab13fa1a14a768183002e082c216842f085205dc47d8e8d033a12cc33e843309ca272438b897903ba1aa458c43ab93fa0eac0558017041610ac216842f08520b04a95817711f63a3425a94ed0ede269c12e84b3086613944e4871703ba154caaf49a7801a082421689a904bd26269978e4285d70bac712472f8c0600ec10388132642203c46b8fd3159112ce0068e31069e38ca175c0171b72269c105800d08561e642178a1f096626247278317101e205c46b87d705d63c84609978d1d050bae0ed842b03a210bc21482eb0eda3a0c20d81750e5d2626105877d002e10b42148989086638c44d9800d1c660d3c216842f08523a324c4c20b085a10a427984ed03ba1c5ca8d8989259e3aba712c20b002e38946dc8e9f1c5e3c7472a877d086613cc0ee8bcf06623ad2417cc13105e235c3eb887511be1cbc22d85890ce9389672a8e2529da0ce474f417f82fe2ada259c4b303af269c1d541ab885607440eb8429035608127e9d32d05ee57ea7e7c6a92a0d3f2eafa87249f9314acab8486790ce42627dfc43322cd3e168648f81a1a6433c27684329eff43c40be906a8e07140c381417f82fe435c801818122193dde0be8fea85cb1c6c172417f9eee05fc0bd907a9eef41640be927686231a6c06f83109ebb3d740bf817d20ad3d767ae927497bf4ffc13a45d5a002442c00b8bdf156d112e22585d49edf) (q (ReplayFast.packedGroup 6 0x5324342860f030616ac05787ab0e0612a424e951d03ae17140f081cd039e020449c86cb08ba08941d683b3261e253410e828508e211bc00d9551298d0a160c183ad07660874118930f12721d14142875f146e2cfc326826300d60fdc21a8d4887ef0a341fb8c05086a34ac8be91871bc6118cb9943f786ee0a343dc86752e66557c9d3843511be12ec83690711ce641ca10ec21f043a24cc53f4225858e1d7cb8089390d96060c0bb81710fb63a441128a54850b50cc3168bd6810302bc040818312be0a121b7c5cb0bf21ed2142c0b902ed088e4f783f70bfa564c407881310f24c8433a9255249641341139244810316ac09786850d9e0f6c30787ab0952020453e41d7895204bc342860f0b561eac28786cb14fa24e436783db010104be30780930b5602bc3d5812f03ae171425381cd039e088c3af82850e122d42142c2230ebe18d41d684171626273c7c1422383061dcc36787330e6e24cc31a8289050a004401092e30d7e0eb44d38223298d075e298800f0a1e04bc38d85610c1e060c05787ab1d62299c38183ad12661e6caf08de6825f04bc3af860f03061eac1b781d694a3136c54885f5128e19aa0ebc1d70b5602bc3d585c5054b073c31a41d7854a011c0eb42a5825e1d7c30781830f560a941b7c50f00da06ba152c75f0c1e060c04980af0f5637cc152912106de56bc528436f8f5624e43af84db01264b8c007836e94a32624134436f8bea1b2c20b892d05022942152c25f1be504be3078183012616ac05787ab1872129ca1987730d9e1ccc39b8933054a570c14480112a3a4b8c6f986bf04360dbc967812f18c7196455b4c398b561eac61c84a70ee530e661c80af0f221a9261cc5ab0f5630e43b9859f00da24e261cc60f030602bc49986211872011c13492e49873183c0c189330c4256fc5fc463580da18d2618c21b0d0d2fee837826097e346340be908e9767404c80a8bb320312fb6137837297cb3d647bb8f3e86df06a41b78021134d075e03f808500ba075a5b4ccc119ae0c2c5784b438126047a53ac35b110907be63f8c6d06162b5a061ca052109020634282c10c1e16ac3d5868525a609eca12875f036a2b34bbb870303de183ca12868525a609ec3d5875f159a1b2c35581b50f360b542d59739018653dca8e95ab1de6098c0408be718da2a246388585242502062d5808103062fec53a8b4317da0c2c5f88ada96870c2c5684a7581022fec3d38685058209ec0618a7518ce2da45688be50aa65d8a53ac7a703060c2c55a8a9b15ae1f1c0ab85531c5a29d42c2812915b62b3c39a8b4297f71a140618745051a2b7404281b716e6047c03a8f291eb239e47a04bf18c1e1c0c62c81ef893a07ba5f6d7390d0a0b0413580c327de2fb434282c104d64fbc42b886101862fc4b2b830b03ce2ad25f8d73901052fb642b886119122fac3d281e7073210da006c00d1f952f5e0068f6694cf003453342fd801a0bf22b3c00d0acd2f160068d8e928300344a046d7801a1b5a5a6c00d17ad06be00681ae812f003404b4a5b801a296a0dcc00d03710a8600682a08a73003429c459d801a16723acc00d0eb10efe00683be967f00346c04b1b801a34d258cc00d1a412c4e0068c3094ff00345e24a7d801a3e8250cc00d1431290e0068b128577003415d4a39801a29f21e2c00d078918c600686308d5b00343564191801a064251ac00d1a6115be006856e94570034754473f801a1cfa115c00d0455289e0068d40925b0034496438d801a0e32485c00d12150a0e0068282832f00340cb43c9801a0f222b8c00d0ae1287e0068b3e93fb003451c49d1801a27424fdc00d14691d86006876092af00344ab4509801a14224f9c00d14851146006845093e3003495f49c7801a271a4c7c00d131d260e0068982910f00344434457801a115a4f0c00d2f0526ce00697869353003497b49a7801a57424c4c00d2c9d24fe0068fda92730034b704935801a4fc247dc00d20cd237600695f4846b003411a48d9801a24fa42ac00d263d1c7e006871e908b003449c483b801a4c2a3cdc00d0f35077e00681de8a6b003429a40fd801a03f2414c71709fa27223efd475099a44923ccc085117d1e4e3c98268827f2e7c1cf813f1fc51e4e006879304021b24141871112f25b8442a91308f2f003416a89828f27181c75c8644815f02bc983478d971618cc5c4477d86620cfc85990ad08f242ba325c33f215905ae010943d0d9605ac24d45318a1e503a27dc00d145600843ef40af801a4db434689d1015d10a665a8af31712192c66d40af801a4db420881f513b2060c3d9875f015e143c307806d035d02be006936d0ebe1db41bb8411080e0f6c34681f513b2150c2d580930f661df4b70879b085214c42ac95b907421bbc05784db04c613ec0359477096a40c42468ab70aea04243c6814e8a63003421487b326da1d7c3be879b03ea27645e7876d0822101c1ed868d0b56024cadc83770a860e842b08531002e5c8c55b834900d64c4ca3b84b5091a1e345dd8a9d2ce62e223c6c7e90fd6225c4228ca32b922b9c65a93bf196510a600687b326da1d7c3be879b2dc207d44ec8bcf08221a34049883b08520b7426d96db06c61bbcadb80172e460d22214c00d26da1ecc3af877d0f3607d44ec883b2dc22f3c3b68411080e1a342d58093272a12d44f895f12b86) (ReplayFast.packedGroup 6 0xb244f34039918e197477084bf1db20d943b58ecd1c7a005c2fc803906de398cb6d8ea70c2617e42dd85b900720ac4125959306de203c40b8e630f6e1f5cabe846d177e38423ddc4bf0cba4f1237bc5b70e8a1db42c781811d750fae00b83ea847f13bcb8c4237897e3b641b28ed5091211f46d68ecd047e38f401c82371dc2005c2508ed1099605d40be811f1c2108de71e912f20ea224c99a8e630bc608dc0448817119212ec75d86cb0d9a1d7c228423f9daa11f476684891b5a0d9475386f70fb6230446188790f7619c477085f920ea224c7318611047e1a6c31d47db9daa12246d6847d1d9a1dae32e84bf1db20d9477084bb1d76224c3b5875f0ece221a3b5ceb9112519761b284a12ea912fe25f8365093e38f476885c98b76124c43c88df112a20643ec8601056202245048309265d15a62cc816703e606b229cc5390ad23a52265d72d261a53ba25fc4ab1dc112ee2db81810e9a163a247c4a11dc10d962e48dcb06ca54746ef436586ca123c6f0436588ee0d92247c365090612146fa962b1b2d111e35180f1088d0d966f685c91b96144c1b28d6f1bea11e42478d970b92372c6d78de0891f37b42e48dcb0a260d946b784871be90d963a283651b9e16dc0208e0f12be21cc4e08df086cb0d946fc848f0b6e16e435086a90d5637a46eb84ed01e237c4265849f114a26146f2448f8b92372c2478a331be9123e2478de909da12fa247c5c9091e372a1b2c5c91b96182c1b2865d0ed61d6c3b687631be2008c2768de92a7e1aa4a83852d1bc22f5c46e84ba8cbb0d942e48dcb0a2635bc6fa84ab1be213b46f486a9091f541c23c8de086cb123c1b285c91b9654fc2958de10a2635bc25dc4791be90d9624785c91b9654fc2958de101260d9423d8d96891f182c2e48dcb0a2616ec2db85b91bd212ec43787b710f222842618e8f098a17442e786a11bae0024247820328fe562c2368de50cba1b343898737110e37822e4c5bb0b6e1f6c27289811bbe00fc5158df9094237944e78ded09fa37a4b8c88a50f82223c439848f0b92116a4e7c981139e377a515c9811bbe00fc3ed84e511e221bc45097191bd213f46f689cf890637d44c08ddf090a11dc6cb962b1bc126063ed84e50a0637a4b8c88a5111e12746f29731094e37e23edc7db130229c46fa4981930237844e784791bbd273ea7b84811b2d269e43e8985911e5cc24c0c9811b2e00c42438ddf093a129c6f28dcf1bf25cc400b8cc493031f6c4c08df129ee377c27c899910de2284b8c8db31bd11f6e6f689851bbe1f6c6f689851bbe269cb1584771bc1269e6f689851bbe12146cb4985a9ee183c6cb847f1bc24b8c0078489273637d24c0c981094a377a4c0c98109ee16f46f64981894a377c01f895f893e379425587b91bf124ceb988ed09117128c768488185fe348a3edc4831be91ef62ac8c828f73560cb9847b59032049c72645d38b7616e42e9474b90aa01fa2e6c5bb0b720154122846d0b9a0892369c08f0b7616dcb83845c814b14ac23880a50b86263a33ac2b111c519c6250972d1da1193676e84811b5912fe2de8df08977383c6e7445d8b6e5c6a1fbc5b71b6a5d346df43eb811e5cb498689e284ab5cb444592f2849309246cf82551cad092612582491b850de600b957e86df184c2dd85b9046e015c103888108d90bd6a45838c85d72c5c3b384be858b436423e90e2850b1ef414284831ac10a16142847f08fa3f1a142c98124fd088e1758abe83fb0424633867118bd04be097818b26ce005c64a812f03161ec4a5f8c0303fa344c1ff811f172a042411e840319e62bfc62a808500e62cec6cd8f4728e60e8c0948ce483fb04bc0c58017192a2bfc76f83a718aa0c2468741d792f24e1a097cd1115fe343c184830b18aa34049838aff0742339421f8b94812b0e3c1bc8ba2810304bc34280610952020438c89d1058d020603084a9025e53243078081012a143c38b956f0ac2004caa8931a812b1a140c185ab0f5617140e682cf0c42190404a897e8103020403080b78a1e29c2040c093015e1eac2d58061095204bca6486850c1e060c2e281cf01021c1405b91b90f361d7c16340b78192025614182c081030004a8e864113a2387432492cf0c3e253459e865905ea2d5a030c12f0c1e020435f951d2e9253dc9718013050a0e144c283f7093a1afc0c18a67070a004c008800f0d6e532434280930b561eac62885c302e625ec04a8171128e1b4c2fa8a2b027a18b4162806103bd025635f818314ce004caa88011001e4adc14687451f12075c0ef81af027a51ec3fb8e05146a08c43268223012a0facac38d4d016e564c19f910e816f561c40788170fae02dc5f2836f0902015495681fd242d0dbe7bf92a6812b4adc11292b706de19d446f88e510f21f5c22e80951e6a2fc425d817d044e423225dcd511ed502568038bb3012a404a22ecc371e6a406a111c74b0446117430085f922ad117633a88e511ce1f5c40c82071e6a402a1fbc0810c1e1afc142812f29ee1a140c180af0f561c9424e86dd02e209a40bb4285825e5324040860f0d7e4b8c00995510022003ca7b97490d6e1a140c185ab015e1eac38d87090b8a12740e581cd039e3fb4b359333198e0a141d486d306ea075c7028a7e850b1adc1d2894d03ae2a4413142258c024f7410341d78e661d7ca174081825e)))) (q (q (ReplayFast.packedGroup 6 0x3c4c78483eb1dda09540298f1e84ab00e41b784f903863c4c2788f090d520952247c47b0ba636fcafb8e6c86df070c08780391c46387c2768e1b07d6384c029836f1c4d10363db847b0ba6366cafb8e0087d702940bd436f821e00e471184ed1c361aa40e18e1f04ab13943038e088387043c1b7803882f7043c01c817b04aa070c1b7c4f709e6388a0e1c36502f6070cb96887910de043c01c8e0f07d5070e12a854302f6043c01c83650b6e3bf470b81c302fa163446388731c1e391212ac17b021e0d9401c85b704aa3bf470b8efb02fa13e4247858d118e21cc4cc93811e023c1438b8941105109560bd810f06ca00e401d972d1122231c20684bf0f720dbc12a871708bb25047fa425580720d9412a85fb021e3c7c22e8e26897f05ec087803909ca12fc71184ed1c36132c71384871b3611e46d98e12899705ec01c8459099512fe272817b0072116427c84f11e1212fc78f84cb9ade1c5c4a084b4897f05ec01c84871b7e11e46d98eec881b043c01c83651e26387c27c845c837b13c4b8c417b8b2a05ec2dd85b71ae105ee0bd81bc8387043c01c840d1c2d06f62dd85b70b5a30920bdc77f0b7616dc0e181bd0ef605ec3b78a451af905ee27285bd021e00e40bd8e1f09d2386c35484e1090611dc00d8e272736384a0bdc03906ca05ec27b8ec487d70fac6fe44bb88f23c9a206c4f71df50fde9788446821f043c28b83f6821f14f4087803908b216ec2db85b9096a10343b6808d1936047c3648f55298a15746ba440d8b7616dc2068d7b16720c2c9b68d58881b511408f410f881a047c24f840d2a76124c64d810f007211642dd85b901265314364855d179e35bc5e08d23166e259c03a891909330cc46d2449399362d0c3648f5b298a047a226cc5908e5103624f83f78a2605142dd85b72b8a08dc186cd7b1ab20c2c59c423787f61e2411b4145ab8a16ec2dc8d77166e0c2c6ab410f893e0514087803908b2562c3558825040651040078045061a1b8c1fb86cd0e6e1ea452b89fd23ba251c89884a10f7d0fde30586071e4e121c6e3430d8d5651fca878c590c1611cc3df410f893e043c0a2d58b104a16ec2db85b90a0e144ca69930f1ae9043e24f958b104a043ca699441002216ec2db85b9093635d4a1e855d261d043e01c849f06ca562c1da86ab01ee080c01d93b5061a126408781cf11b2047c0ba92c5089a4bac2068da31322121c744410f823e0c3441286ab274a04ec0f981de811b141c354810e80a711e401cc3650072014ca8e84a5093a129c046814529ee117c272848f07ee0dbe1b78e2a891f16dc77e8e172e423bda1fbd72d0ca621e4165c8df13d90516a8e81451c2e38ac2e48dfc828b12940a283f706de0b2c1f5ce510da639121b7cf230da63c12165c5b70b9219d477e881702fa23242c641458c1e13949718013028a3bf472885c91e45051627284f509de05141b786a9273a0fac29582cb09025db42e48db487d73bec2e48f1a86df3bdc2e48f0e85973bd42e48ee4828b367c7268e4909021aa49ce852b1c8102367808f270b92395a029c039093a00e41b2808d00a605142538f04828b547470b84a51dfa05f400b81451b6a037c05a87d7102e4f2c7224145aa3a385caf18e45067e3ab2029d51d028a129425380531c5505162dd84a5028a139428186d31e125c64452888f09265d1c79189b71d090516252951d29ee129c02983eb1b8d023601c84a5094e00e4a8e81b306ca023470b8efd1e0a3b040be82b3058e2ada046c0392a3a0d940468f231c463b2401b817b0566132a046c0392a3a0d94b968891118e023471584bb1c1902361b2972d112a1f6401b817d002e53ba029c5bb0b6e124c2e488911bfa3944463817d0da6163c27284f50e8a35bc726403980723b7425f8365028a014c73184a11dc20b2c6d68e3d1cc608ec06f84a11dc24f2c300880f102e2b243db87d7011a39ea165c0172c563b342e98883103238f411987f280a705147318365097e00e476e8053118e181c76c8ed12e5a0fac4468dad096a21ec37b81830ba63b3430f912f1b7a20ec353865b12e22a320a2c365097e00e476e80530f82181c76c81451da20fac16541458c0e26842508ee120ea3b3400b825b1b5a38f4017847f028a3b54407871706de1edc4e487450b99014e3ea881510fe2244b968ed100a639ec046848f0ce23b82247c607028a0b2e4a28dac828b4f2c71e408d8cd2029c00b86071db2398c2e98ecd273658ac30f800f003636b49dc849b01be518448a8145023a3842029c8912e5a3b4441680531cc6304c2474053811a1f5400b830113c636b201cc4bf06ca00e40298ee10596224433842cb9db21f041b78ed509120b2c6d6436f8a2613f4708823f1da50b2e2728ed90b721284768972d0da6225470888190a0e3b4c0428a0d046238f400b8d7e846f1e1c3ef40538072139425f8ed906ca16dc2dc80530f82231c2c6817502fa384428385131da63b54262848901ca26946d6405386ca205471e8675048236b201cc65d1dc208dc2a184bf1db20d9401c881500a636b471e8241842a0222029c82109023b3483a8e6300a618541208ea1005e236c3ea87cb0bf206f43bd80170d36037c31d8915164a01ea01cc7bb1da219747708237097e0d9434d80391b5a120406f82531d9a41d40528e6300a6185416588071cf6) (q (ReplayFast.packedGroup 6 0x381a052c00b033e38f404d8ea7067e384405280f706623a4a052c00b033e3844289830c813701440bd800b0e36067c76e8e3d07d62f3c76c8e11014a3b4c11f88ab1032026a052c3eb0d5213f42958fc9014a137400d8101271e0ab423a419f8b6a00e20bdc0510012027438d83eb179e048c78f8e2702f6067c786417b9cae06f43e088731b19048e2438051801216dc0bd8255024601446dd8d9f07d62f3c6df8d9b09f2383c43788731142231c0de858b1b6e1d140a2c4fd1dad01460a28050833f13f4295856080a3067c01c80430012000c7758e411dce1c6c10a804109fa0214b6d807f0ac2399402880590b8617041e2801701720b241a2419f8012000c01c81451dd63904b6d84ad179e39947768e13047e22a418b4123800600e40918da71d0e3aaa091c19f1b3e00246dd8039067e0cc419d8d9b1b4a36a402485130245067e0bd82550bf6002401c819f1c9a01041258297112a2064103833f051a0cec70f82ed1d890a5e004803909463becb988364833f000c01c8145033e0bf4709419f800605140cf4255800600e47788e871b8505ee0018039001605eca7e8e871d9905ee00580390b6a36b2072ca15034102762438f168017002401c84a91da90026005829704aa0022005c00b013a0a5c072833f1b4d03960bd83f7052e02746e1861f0c0e002c00484f70e32191c00b80e487ef120c00442978072010ca0f817b8016000c0bd8eab033f0cfc720417b800602746d880090906578c778409d890a0026001803900a600e4004809d1d0e36b204ec0091c7a122476e800b021e1c6419f8ea68137005c471400b8072002c0bd800b013600e40cc809c8137002c01c8b7f01360276a8e803900925404acc8ed31d260fdc0cf409b813600e40d1818d034a008c4c786ad0925026e001803900a712a4766400b800600e400586a900a6012428393a5081a027449f809b0a6e3af40d193d6813b00e40248507030603e4a9d802a813700e428386a9274a012400185bb013a026ca20893f0a6e390474b8e7f052e3b92206c1f327ad0dbe2568eec828b3a1c01c400b800600e40058e131d0e002c2428d9a821f181ca7a400b828a1214087800b06dd039611884328017002c0208039094612bc6da87b91b8d002e0c1803900924c4c00180390b7616dc2dc84a31c1e21bc43c88a1098a002c07284910056017c772436f807201240018ee7283e36da0a2c14504ab12146cf4145800636bc720410f807213a427984ad1e11000e0a2810f0006095423c8f1686cb12bc78d425588ee0516087800300123b7423e8ed4821f000c004810f1daa067c446887b06c9043e01c84a3028a000c087887d111e11dc78d97311df5043e317800308f6174c23b810e838725043ad883a8007000c35481c30e2e13f4a8741c38072070c25780090819070e224800903863b444d3836e8387116c22484791e025cc4446887b04aa174c0e1445b88b611e423d8dc288b70024326440d89763b82001c009000600e4769847908f63c346db81452bee3c3c73485d310fa223cb98840c8893128c01c440d89463bda0cfc039095e128c4998ee080ab13f47104009895200e2001c039095200240018ed5033e38442898054833f067c00480031daa5c64451887b0ba6398c1b786070e2e5b5c753833f1c790dbe2e98e6300723b742408dad2db625a20cfc0030072139402a819f09de0dba1f5c4ad0071015600480031daa0fac22388a310f6174c73180552afa36b202ac5bb0b720154240846d1dba1844ab243eb820e3a4c07b830c8013000c01c800909ce12a41b7c4ad1db1002600488a310f6000c01c84a906cb174c731847f08fa36b41808edc8013000c01c85bb0b6e16e4b8c84c50986002c00485d10b9e11b443e888f092e067ca8e888a861b00e454b819f807205ee2548e10800711dc01c800309da05ec2568f1282f7000c27684f108f60c3401c817b08aa067a186c039095a36fa0bdc4ad1c45000e001886f0f6e228423d85d308f25c6418640038b6e16e40bd84c50986000c2e5845a82f7228c43d847b0ba605ec23c830d821e095623c85d30072095418695f71c020bf628982fc861b389cabe8e7084ab11ec6cd825508f2370a12ac5130c0e1c5c5e7947f1b3e12646d3417b914621ec2e9847b08f2043c0bd8dc31b42181c38b96d71b4e0cfc6cf417b807e11e4451887b0ba605ec0e1ce712db6395c19f8eb682f7174c180814511e239d20a2c4af0071043e6dd8e6b06023c5a01cc17b093e00e2029c48308ee12147138e132c56366a01cc0392b8a070c2dd8053021e08dc6aa8b35061635ca087c0390289014e01c95c50b7616dc1864039838605ec1b280390b6e0954029810f02fa163446088c7114221cc11f9381094205ec77a80a51e1d043e08780391c260dbc6cd84870a16389a029c365007205ec087805307d6389c2508e2b2702103443743eb86ca00e42dd85b70b7205f42c688c11196231c3db87d910e64bcc2e3846d000e005ca114255838605ec01c836504aa0dbc77684791e3e123c3db84a110de4e04791436f8b82017caf09539266a3d6c28489390ab25d6439a86c484ab36fc728810f1c4600e4301836f04aa0cfc759436f83860d94224803884ab1c6c01c82551e3e181cb6b83171cd909560bd83650cea128479141c38072070c1b784f909e2) (ReplayFast.packedGroup 6 0x1c144fe800882e31ec417694bf068a4c1c1af8231262a021419481dd02e23d041198f4283bb41d42d781dc86530ca417687b1297e3cdc495432986124c1c17687b1297e0ca43e3435f85da1ec4a5f8231010a0d7c79b8c3506cb298c1eb435f85da1ec4a5f83459e6e047a194d36d0872530a176d3070462021417687191de50bb638482310f624db421c94c3002e39f483a82ed0e3615fa176c06d0f621e6c0578085002e1c6c38c8eb91bba17144a98b830a7e1ac4176411581b6087c08a431f84c255f4134431992520dea186c75d0eca1e6a027c11f009d0bb617693a91f8213dc7ee42ed9e963d4c2748f50857715ec0928eb912e10a8e02c805b03210a5e45880b8852307b4705427190922d540898b6e84df0214142426581f20c62001c00317d10956699899e814b0b1c052424b858e0b0420481a72f19092620d86b5083d08fe00295ba8477306c558854d168d0776b7681dd090a11fc86c417f802e0b1c0d9817e840726b43e794ee83df011469186d7023507767a584771e9907162898b61257506c638b86e50d1e387415041af87865d4a0b8c245047641fa0b5c3db02d604fc1db8309060e088a0b5d2e5282a05da09fc13f17ce0f94632413f87e234e207eca0704dd0296148839a81430d7c1b4825e800b1db400280a50d7a1d9c3af80a1260a227c06bc6ab07824bac01080d68143029435e80930ebe1db435f80a10d561d9c41288e129d60ca49a3933308160f04009801b16364b8c07e800508aa34bcb9196ec81fb1dbc3af876d014a1afc05093470d56238499994eb08161af4194801325c6209425c8ccd0ece006c58d83c1000a09c2052c0a10d560294a75840701fa04fc36583ad295504fe05280a10ede04fa07ec0a50d5602843b780fd0d9604fe0408e6e81fb0294a75840b0d86005c47e40a582d603e41af8369027e181c05286ab01fa04fc361860702d603e41b4835f0142102c208832b17961154313931c827f02040b580f90ede028435586cb2dba101c09f84e506be03f40b88231002e1f7472e41718d561b2c09f816b01f20d7c6f9416b81fa1aac040816b0d9604fc036416b8eda020400286ab2c6e1dbc3618387024a05c4355832b00425aa209fc0a10816562c53440fd8dda03e4050930f02e24bf2030c60f0a1e1b2c38b806081431db435580a1081603f419540a180da1db400280a10102024c980804f0026554409f8767040603e415d83690dd624bc3038bc4827f1db4355832901fb004c050c081000a1aac3b784b5027e1764050832917ee008424d40a1827e1b0c2ec8081000a1dbc25a86ab2c6e1d9c0b5831f01fa03e42b7836b024a126c05085c303bd03f63b78005010212d409f86c301fa05ae3b787670d560cacbcb816a81fb04fc36186bd0d5658dc18f96130eae170c58c80fd036104fe3b3875f0d56080c0d7813f260a251c2e184fb02e3102c036413f8d561dbc0028081096a06bcb1b86cb09fa04fc09281710dca579401080a1262602bc2e195511632102c13292e482e31aac3b786cb000a020425a82030ebe1d9c0d7813f012628dc0e280af0b8605c420b41c58ede001404084b5035e1aacb1b86cb09fa0494aad813f0816101c18f89d71f0506be04080050ede12d435596370ece1d7c10194eb06522fdc1e080212bca06bc22b84b50042579424d85e10ab226d20b8c83909f5014e8a9924d24a2411c5029240800b014c049800508162d843558329080e1d9c3af817106d22d420b8c6bd08162d843558329080e0f04352860716c21e54b098bd905b6010c0ec8bec827f1d9c3af820309b60da44fe8e9080a71aac049800508162d84194840707821d9c3af820309460a8c5a840058d5658dc3b787670ebe024c10187452b164bf419583270026008400d813316c20ad420884a9094604fc2848171000a1b0c35f81c50546170c1d9805312c105c630388dd0c8900161958a8725fa0014a5695a91de500160f78f3b02ee1bf43df82c9000904fe355832b064e04fc62b835b08aa09a209fc0930d560cac25184a916c2104415a83270266006c010801325fa562cb1b876f0ece1d7c101860711ba0a8c2fa80f902e2278409f81dd12c104fe1ad825b0b86146c0c5813f2abd05ae010849b177a17640b5401d859200744a341fd80224a82001c00303f9083e001820e8457000ca7141c9800651ca0dec0031019067e00181c882f7000c3c2412380062352081c00311a10406001880a81f31d9c3af879a814b24bc498409d8fca29ba04dc09b13e2098a04dd0211616077c05080d880a7248411540518a7611c201cc4fd2ae1002e00b89e28013181c49c85f48007014430380030c3e0024aab800a80130024029803906ca014430380030c3e00240298645046200e400b84a31df65cc43da889480a70144285800380063904001803906de000c02880091dd61c5c30380532e9e3b9a029c00300123bac028803909523b3438b86071b1a21bc45081bd088e384c74b851328fd0146001803900a2014c001805102463bc2028c0510012029404e80f9014a026c028806b0b760fac08081031e3e3adc7868249067e13b4713851320ea099463c410382460292080c0a50202014207cc0a500a203e4080c4871cad03e6052809b00a203e42438eb681f30294028800901f2027427e8fc881f303e4081833f0662))) (q (ReplayFast.packedGroup 6 0x140c4ba839b136627f44a381d50cd6041439d94ea86cf181c322413d8d5255c428084e30bea19844fc40ed8b7a3ea205dd50514bd019603281cd06ce076417440658c42559430380bb039a19dc0e9862100ca1904a5783c30796010446983d701da04cc47d955f027604f2076c1d9039a074c009802125c6007c07643d78cee02ec032825b0796010452f88d2879702ec12d867701e63bfc76d43c381760734303862103b21904a57806d130618d2032c60700ca188432095052d1a4c3c15943c1a60e3e0a1cfc7c72b960c2c1e3413d8a9a5cca099c6212aca181c320806503b207fc10b894d073604f415986b70d5214e205dc39f078202ec3108065045a04cc09d8677039a0104ab883c322a21e2c9a98d47006a13ac8a943c38c4207fc496899681770e7c3108065045a0d9c099867703fe02141e08041067201cc7c58245078602ec13843c3810a3e2c81980df15ae044454d43c18c420194116813327ce19dc08f8a9701261b243cb8df3180e0b021cdc60707350e7e03293e703b21884303864307371e5c35c801d25910d7e0c7819b03bd0cbe2ae8952846f164c11b4329ace2047c11e4311ac86192217dcbdb00ea2d3a16bc2c700e50acea918797034109064d4864084672c641c64031806e00c479942038c0a09a20bcc043058d05760ea8e9c818724145d486d917a500f602084a7094a117c25494f709ca1274a5180c3007a0574bab817882bb4134922924b24aa03ac0ae4179894e129422f84a929ee139424e80c32946011c29880410c0205e48249043208a411c82085650a3e282c407821509a905e625384a508be12a4a7b84e5093a030c30094a30082080c0bc82b3247d080e25384a508be12a4a7b84e5093a030c02094a306820ce401b8601008e14c4075823305ae080c8f3921d0482396c8e0845525d509063eb881704810b5e92182b3842a1dc2119c041067205d432c817d23d600146ee82488187030c8a84225806e05760be82028187010407594a322aa402c4f7914f006e080a020c0410186129485c40c38082030c25590c68187010406184ad1fe1030e336815d044a08cc0618f4684670574767422582ba431424380851e8d0576112815d1e8d089611283db0bfe0104042823104b6426400b9085062e127c4078817102642f443c87d72642023c3b88413092a28246e881e50d3a17ca112c15d1e8e08541129085216e0acc011845908661cbc851823321820e7c23b86a92176181c08793d505130a0c4bc42338b7a0102112c15d1e8e19b4061808482bb0574767412387960a2202bc835024500be0178310808301048619085002e015c8628247046642e4219848709e611e47a390c121760d7c11284b48467421402b90c5048e01047f890c3094e431c502823280af0bec86384a700ae0b5c7a342fb80ae3d1c84280411fe2244c16b8233893a42f202bc0852c5642ec0208ff121860d7c86390850c02005c118825b1afe281484c880f217a015c30c881b093a084ca9e90b90592428c21984771316308c2728d6f21810896842822520ea219c2194225a0ea0bea020c4af073612a48639085002e42e40208225218a0ca4123933d2b25089685c8041094642f4329801705ae3d1c1809099046610cc11284e5065d0e6e25490b921864304279839b218a005c84282d708663d1c119830121310e6e25490b909064302194c0170d360ca21c3c76712710dae3b1879a86bf129c0428231095612bc25090bd210a005c7f890c32172180c09384330ee2203c32c858510f2182c3b694f11e22428a194cdef094642f2061c0c32172431423c90bb20ea098217dd12f00be127c44990c308e20bec27690be8187431c24e84a5217a430c042823101850b5e85c815d890a430423d850b217501ce00b806d25ca01cc1af87b102e22d8c0ae81f5260e4db49aa837707b630ec094832925aa101c55b82d7189a078c084814d0fd61fe41e88c4726921c3c38685c52c62164cad34329a5ca0d7c0b8801703ea4d5461d936d07b64c1c1bb8b63187a0ca4a688c43022225cc623871b10a10576972835f02e2005c2a18df3074630ec1b58c3d16c61ec40fa936d0b8a0f6c2c08387188e0574a1b885d0ffe4c444a98ab6870f16642cb841c86d74b941af8171002e150c6f98b630f6201cc03692d5156e078c0fa936d0b8a101c626879f06d6311c384934886d731340ac872b148a1694621435f86d601cc1af830906df005c54e436b810a0d7c972936d260e01b400b82eb075e0d3c1b180f90d920dac9ba85010ffa37643ee436ba5ca4db4983806d075e0d7c03982eb069e0d8c07c86c9082a02141848377002e57142ac8a8529621a74afe8aef0bda2baa1b4c7b303ea11944df435f86be1b2400b8b6306be31340398c4b0f464b9498383770f662b2c0f4836b06d22ada1b5cb63159607a4625961d150a39f448b8c4486d304245179549188e2af4622435f815e4b921a2d2d5156d01ce00b8c49002e4b94036817100e6336cb128407080a337455b83950f3a37cc21d8b89145e04240f18cd72a924d24aae8cd280e74b9400b8345156e024c0b88cdb19ba1e741af837715e62e2403981e9021a334c66d8cdd0f3a1eccb0e8ccf150a133a1afd2e502e2021432494ac86530ca49724345a5ca05d4194d36d015e1072176c70901f21adc35e894683bb) (q (ReplayFast.packedGroup 6 0x3c2a25dc133009a011400a8011001e1fbc1d4837b006a024c24b80290aa6023425c818f03363ae44e344b994e2259a099c0150022003c3f78497008a013402484bb02660b1c1d582030972565a099c4bb008a04cc12f83ad0e46254a25dc497008a0134024826904c604cc1d542d98aba533a099c19b031e0054008800f0fde12ec3b0862104b20b64169813303bd0b6624b804905820b646de41338336063c3b08497002604ca25dc045009a09a483a8bcf050912e6022825f001e09a4310822f0f2e0b660228269001e097c310822f092e012415e84b905b2047c197895689730114134801507f512665a1804504d2097c31086bf1dd1125e26d84e7098612641a286bf092d126603984e109b6139c261862f002e046455b891f020e27d452984b909322d4c0e783450aae125c42584ba8933005c26d807309c2294c25c84c30c5e01141d6849904be0824b7744bbab6e12ea270c04500e609a426d84e1008a139c08c84db009a13ac35f8bf489d7157c273c4db023e024c26e44e18bee3e0a26ec497068a130a26dd30726da37ac03983a708ca5712265caf7171a33746578cde8803175c2f186df1a7d0fee31e892c87d3012c20f841287c72c3c807803721110d161fd8073002e1d1426d83e308024c1c1bb83a1068a32b457a812928721fa445783e9162233521f4c6d92c9a332a1a2c401260e01cc1d083770f660f8c26d80170f3a0d140f48075021a0a746538559194a133c3198caa868b005c5728ea507d20d145734401802e136c20084cb03d607a4574440189c21e7400b83fb13ea100465e8cc30c66594426744cb87c6005c1fd89f509c21e7426d855909961b5408687e12ca1132e6698cbf096318cc3fd43e387f6136c26e84e107c61e7400b89f5005e01cc0368745148e32dc77484e7198618cc0a884b11e2a4acc47a87470e9a1a6408092710daa132c65f44e787f61d1426d84dd196e138400b89f5005e0eb403981eb07e6382c3fd86d50c66334c6bc8d5b16a5132e2658f828803523c3fd88650c6610043f681110e022bca270c3fb14a50f8e00b87450d921e742c085a90b262adc51783e31981137626d83fb00e6005c3a293070f6657141d084dd0d924d2c2c98ab7145e0fa465444dda6da0f6c983807307420ddcae287b309b60fec00b8745195a2bd4a1c87eb0ff21b249a58593156e0f4466c44db87f6005c2a188fd0aae595452943fb8646534403981850e8a254c7c18aed0222060c039806d1d7224b476b870728ae0c7c24c837d00810c8e00b8ab702120ffc039874526ce1ebc20f823d023e157c191810907fe2ba41c796e90f4221a43ff83d115e20fec57784d58a9a248a191c11f0fce24243a2841f002e2adc036807528be348cb4f85a51f0615fc7dc81cf0b0e0b849648b6920ea30b4282832289970eb410b930f26de276c16e44c582122ada24cc01709322b92091c07300da0eb45a9821726de1bb406a82dd0f36199c09144c3802e592c5c444bf943e25fa25dc017197e598466944b98f4a1e8c661449999420c2c6554497802e21b21dec72d062a0f9c1de44919ea6437c2439106891f055ca05446d89b61bba22dce1d27b1112e083858102fa307a209c4130a2a146425481b3047a000425382d7058e005c1188ab702fe3d74795860109aa204c990823d23fa1274829817d24d111265fd8084888f0b1c03644159d46114a209c413047a011c30684a5095206cc00b82c72e45104e02392a2881b08f4bb0833f066644e21fbc2af184d0fae35580050d990f5e02685a28783181cacb436b8c1e1c0a18bc6a708ad0a8e28682a286231d6c1b54289823e572c020424fae46047c02041f7847a09f402040539662155c014402f805e3e9c02984a707d5014e0178fa700a64c744a283ca80a707dc8a991a5011a1eb4039826100a648b418b880f10360c441e041f7811a01cc0c18231094e0234130801700da391c272833d03862722046d153051a4c740fb84a7095e103425084ab245a391c8239241249a3704301877109f202320fbc02f1f4e4c74206841303ee096c83a83d683ef104c0178fa704c2093c2098261234a0a348a983f7245a4c74206812710264c84407881b1c8e13949288601030607dca7d8f07082a49043298dd108961d1435082891391105698e840d051a454c1fb922d024e203c40d841304c20c4472384e50946127c611973f1b81104e01780851f4d103611889ab13421eb21fbc02f1f4e0fae0298231292a1eb21ebc053164d02360c08041011a487a1e5d075164d0e6e3d7859c862346940178fa7059253ec127d62b247100be1e584a907ae454c823806b12da093c01791c3094e2d24916402f805e493c1eb806b07360c446de439b805e493c03583eb0c7a0e6a1f5c06b005e493c1eb8c0704be448448543d780d60f2c1cd823100a50f2e916802f249e01ac23d839b247225649cd43c3939a4ee2017c3c324a217e400b8487079648b492084a9005e411a1e1c66d07864ce21e5c4872681014e25484a5093a014a1e1c4a724a10e6e1cd84a724a212749208fa70786411c489915287370e6c7d343c39f4e12a41cdd22d263a11ec243923927aa493a05dc39b0c0e006c31085a10042004c0ff95650c821c14159933b0176292a1cdc0650c0e006cb728621045e004c0ff864125c61c4438286b90f2e) (ReplayFast.packedGroup 6 0xba0c6c319010502f60cc818d0a5602f412b8259034a2c2c10b893f07c106960d2850d299e0eb42868530817b06340cc80490e96143405e8531834a571205ec52b04c6024c024850d0346008c0d28199299e17141d68789017a249c7b4452b8a5614340d295c5076514ae28680850a5614c425482848a6302f428681a3004606340cc80490d5a263c54b94ff2d6a11d40498eb88a57192428681a5299d1436289850d0e361582286c51300920664286851f9bfe1642286c1a326da0124a20855d1fed140615f81a3058113ee01289190676259a278c02b04321de21f7c3f107de2ada0e1c723038613464e8845a83871c8c70e81c309a24f620e1c6e50386159a268c7231c3a4f3c011868f0c0e06c426884efa6da3e0a268c06d285a1a1a25fc6d725dd0fde1fb8b22891f0f94247444b8156112a1f1c201097d0f461ff83d0801b1b7c006409f813e0f8a1bcc03306f1009e01384d0846f156411b44eb82ea285a273c4591009138640087e689b71e1c33f40978c0e025a25dc3771d0112e62a18d52853354e414c44998402286224bc18312910f161e2853488cb1ebc4bd425584aa2712226c201148510d65e8830b17710a8e0428bcf1a4601741308085179e350c0498d2300ba10d436b82ff0546016422a82bd0cbe021430b91df1f9910d62b3826086c70d8c88590e309da44021b1d28b09f24aaa14dcb31051f4db40b6d307011b0ddc21a808d1b3a0a3c6448add010e07a40b6836301263234088879d190204343de428f889a10d4046899b1b3a150c1bb846515be0a3c5dd87e9112e0a6c3648559190a5bdc63e4465886a18cc046444d887652fc0394363886a02340db899b02120d8a21ac0730822595436443638c662dd20b6c55706ee02343198add0e021fc447f829b191a1e7403991ab0ab205b4641429b8822005c542408d810a19240468073082246ac21a84e5002e0a6c7b6436192120044771429b85ca10cc7e3408d887210ec324844d00e6100c8d583af048a0214232808d09522462046c2a7069e0d8c1b082c1169a274c3cd941d011a0a6c2d2850f0969119683a834e889b1194226808688cb0a3c03a808706ee2b5462e8ad90ab21192226c44d0d162db2226cb7506ee1134232d1ab00e511362ac8b710f0623fc45b889d0a4e2db2043c08716e510d61d78649069e0d6c0428f991eda0ce42328f5687ab00bc27b804086d31404b3540b1867e0cec0584317927a2a2a188ca150fed0bae4a98975023d08be38b959682cb24e4785409b95a231941858c68811b0d8416981de802b07645244011862e08bc04d8497009a01240ce83ab011a00445be801502ca0e944e84015845e01142fb8049092e2df4117801505d905960248497009a08bc17583aa80230c5c0bb822f0136041c0088049008a125c18b804d033a0234009836902ca0964188907505090596725816486d32d642f48a6a82cb05dc1d282630c5e1a3c51d8164862f08bc0248497009a0eac21c843b0afe0c465e7822fa60e08ba15bc9a1123508be117849700920adc188808d023e1afc5be8176862308bc0418045009a192418842b7808a013411782b70c92020c188c09b187e259a15bc22f01360adc30289a11252076413942b78136023408f855f18e908be022826904be188404d8015011a08bc6de87af023e2cb44ba422f892e0124163809b008a097c10b801105825e2c134808d0c42005411787af023e2804982422f84be09a43108ee882cb4e9caaf973302a620cc21a85730f3a212a04dc497008a0124007809b02ca0adc12f930704d2188411784991b7a02345be42b782ca0eb424b8c5306d2047a0b2c2b7092e01340ce804501360c4413182b726ce125c0268049002a0b04046811f0abe059410d84bf16f90c4638c82b781364d9c24b804500920054007825f04d21884117808d023e12645be867d12e90596a9182848137026c983804d092e067404d8497009233441d7811f0abe125c02482c7013610e421d857e81370ea40bb804502ca013404d837b1db5026e24b804901360b0413d8277058e003c15b83110ece1d7c2844311802a0044007841b0fde1b2215bc0150406023420d42038f521d7c35e8acc82cb026c0b2849700920b1c0078513089a1c1c239862301f23ae20b2c165031f144c6a3416586f60114026896681370134022800f01365b9411692d7050a175c2f186290c4a0c4428986cc813705dc0268497033a011445f809b1c720b746a58b6712cd026e0bb8045009a125c0ce88bf011a09dc15b813f013627749808d848137009462d832c811b125c026804902ca0234024804d092e059404d831682cb3cb4b17409b802a004400787ef092e01140268049002605941d083a507561ba40ce95a70812063c0cd824b096a026c10b827b093635a48f28375027201f43c585c482cb0054008800f092e01140268049002609a412f8621042e092c1018dbd09720af4aac865f02ca28c43e283d48973069c38b94ce862f125c026804902ee0c5c1d589bb09720cbc45a44b9808a01345e782eb05090c5e00a8011001e1fbc0498029092e01140268013187e3ae41b394ad12ce24641c7833b06622b4c0128075081255447c681338d663e62046c093002a004400787ef092e0114026804902660ea41bd8029006a154c04684b909760b1caf086c9062e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea411792f310ee1f6400b81811326001c05a8f71093a3e7c2ff849f1f5208bc9798871264221bc40d81ff0c0e084c0c48eda8427005c38b95650c921844118821305ee19cc3a2845a845f181c279822f005d060679881811f3a3d8445f8dfb09e60c6401741ff802e128c798803b0bfe11643368f7b0caa07fc4178f7083ff07fc3108241113e0022120c6210c0e1994330883b0482043c76d4225934222fa075c0eb044906e6205942c800707d40018c53295e01ca001d30726da0e9c00181b915ad000e1d183a706ee10c45db81b900e6100c00141bf837e02bc17941bf85e606fc04381710d910bce0df959a854f1e7431c91cc837f0c8c0df8d5f054e5ce46c442a79a5a06fc9b38d5e837f0cf41538d8705e621943f68bcd168206fc1e38700854f06fc1a88d8906962f340df8c2b074a047c1e38d2907e20a9c11e840b1a890d460df8c2b2dd221943f68bcd168201d41a883a51a5204a40a44351837e0d2a179c7a5037e583c61541bf979a0d446af8b4100ea024c6c487a103da0fcca47838f10ca21843f6885717c20bcc6c1812f065e361c23385df10860f4c69495450cda06fc9b78313087a532c6a24351979a024c6c48c5306890d2e08f83c700810cf61c78bcc854f055c1c781e707e204a418a8357086e1dd43bb885b091d06e60b88034836b0a9c0c181b9015e06d435f8c41075906d60dc8679015e1eac2b8860b030606d45a84229883e07cc11442f9875e05c41d442eb833a1922004c0090e223ba2114c5b3035a1da43fa419d895629340ce8073030619f434186dd0f5e259439281cf134209ca0cec19d00e506de3d883b0834f451423c913c826704cc23d8487241105a60d3845b0e0a1c444d9818312f21c5c1a8838b02d2181c78886a709564c1c4a985c50836072c1ec4169834e116c38887051366008c31e80090e2e0e2c292835112a60bac0b4840c834f2504342876d00460cf20c4c61f0785057e16e82db0f1628a20a7c2c10f85021e56e815f18fe2dcc0f481b70222053c63089cb05361ebc04383db07fe0fcc5f593cd18e5021e0c48c7307de2fac2d6818918e6021c0db815f0e8a3b5cae24087836e2dcc0af8c7f029e31841be83ef17d62b740f4811113960a6c3d780410882565463493c9062a021c7c54189836e2dcc0af8c7f029e3184094837d15ba07a408889cb053610c43d0818914f20ea45f585430082533c2c081a70451053e0db815f18fe2dcc0888add03d20be41c08c730f42523c1c78865108e0d1c189814f05360ecc456931b1905053e0af8c7f16e606dc17c838118e606245f5948f10ca1fb41c781110732150c043814e83130e3c088948f10ca211c1a5886311d221a43ff87a10b1217ac0c496fc87331ebc5b981b7070231cca47886311d20be4a678a4f0e390e060fa9355036e057c69642f9836e0ffc1f383fd17d631a442c8c48845306dc5b98add03d223cc43188e92442166438541b782be2dcc63f85531916057c049811f16e631fc5f5810b036e31cc1c78041010a021cb3e8f52836f322c04983ef17d506264a787290451057e0af80af16e606246418559036e0a6c1cc855707c106de35f815e8313057c0438b7301262fac05781890d7e0a6a0c4cc7307e20e720afc15f18e607d4a61828e82bf0624645843102be2fac2c383810f42057c5f58b7302561534b45415f886231ec56e94d116e60a6c1cc855702be320c2ac83e0831310a45f583ef15ba31ec06784170b4a139400b807305f21d140408685299202140438feb027e06dc7e28f25031110a62d294d1010a021c147839907663ea220bc41717d60fbc0bb4417a9a20a3c0bb42f999160be4643815907de31cc4ad8b7285f3169456e8237190631ec17c88b508c6037c0428fd085f331ec11b8c8315ba0be45b943ef80e64db45b9840318d210446458add03ca04241f784170a86157c2ae808718fe320c2c4872113d1105e20883ef0212100c6348c8b03ea2b740f289650b025d9c222842f18c10fbe0848c8b15ba079414d8a770d921e745179549190e08dc64143e1876600ba110c00f003208844b041af96ae06bcaa04391a58233e41798b208643182c216428b8bd20c84145438b8e3211720ebc7390e7a075a0f7c45503dd0ca634d8323802e048a0d5c84903550a7630f8dbc8523286cabc424f87160a72091c073049e0ca414883a10722334c19187ab02463e0a1c8c073049e0a441d08cc3171207ac1948cdb0daa153c1c84291a60e0a447c1439188d61f841f042918652336c12780730d02334c2a58073049e01b49838cc315e607b4a2b86d10652336c1c887e119ba024c1f78290865301cc12783a50dc64d9c03694571f05093e1918093082e4db4661824f17120fbc35f8328849f105c9b683ad049d105e1918093156e32ac039841719864d9c2038428882f0c8c0498431082e1cdc218824f075a01b4228432399ba0d145c4424f971214349838cc319560e0c127930719860e0c2958cd30ab200bc2ab8cdb0d7e0c8c66e452ba60e330c1c1854d005e157c66d8cc307062bcc0af8cc88a1b2e24049834519b90f8655b809319b90ec636e872483a321240e84381870231c4643830b15b50e0611b8c6f15b20c2c64142398caa27b411c88de86331c5cab28cb70c3a186c07c41bd92ce1df448c41a591f206f20ccc3810762) (q (ReplayFast.packedGroup 6 0x8f401f80ab0016488c0da927922ce085493a80b124ba0b1c03982311bf613dc2de9270845f459c10a92750162497401f800b244606d493c89af24e202141188dfb09ca13a4a86926c842b085411e85810162497401f80ab0016488c0da927922ce0fdc1178fbb048a0c62117d167042a08f42c080b124ba00fc0059223036a49e4ac8834f1bf6540cbd642158016488c0da9279007e02ac1fb82c7089502c624e926b007e104c7dd800b244606d493c891322cd00fe82b84a3007e12a492e403f845e12b401f8215047900fe93a91c90016488c0da9279007e13e4478886f11ae49ac00b8dd311de0bc47df400b80160c4492e80b122cd0c4618884a9094a49d4209837720ae127493591670a662812188c4a724f1002e00583112da90c6622c916708665eb418c8d848017002c16b84a924ba08bc15f807286333f3c012400b86220ddc29984af22ce129c92e86031f76415c00b8d7f102e1f5c250926b011e002a188c37707990bf613b838c845f005c2569275042a08f427c9167086602c45368231069e288c91186ab00e608bc13b95a8842b459c25792790bfe12b422c8215004a0bf413a4215a4ea116410a881710ea383cbd684f31f9e49c210ac01706f2049c10a8fba861b4aa40be8a948323145c0c842f38c1e08fa175c1b30cb2005c55b42e98036156c23a427d881a09f40208341066e44da0d3c62f090e069c4498f5e85bf1c2438a85150c1e0c3449c8b331d7217d2161c4ad27b5067e0ab819e839304241f281c88563106c102823c855b2e4c0848c00854301f4142428b86ba0ba209bc37b0f2a04dc31284ba850f1aec16f427f8c6618dc14d4135803604d429d407b983212e48c8400780f6001c00542418d36021a11ac28b1b9a0caa117c35b29cd089600887e484472c7c569421f836a4c1a109c51b096a1334aa94201a7be195a0ffc41b040a09d2090c011023e37fc0f9859081e7004409080f303fe157499941b9822205dc7c182011066084c9d380b90ae601040da83ad043e06e40e9421f8126054c0d7811107ca08f407c86ed2e6604ac45681c92e85084e1098f83040220cc342811102ee02040dc8965173e074c0e6855325fa42c418a8e8d074a0d52109c20110663e0c342811102ee015438d87070082213caed80810aba385410f8b65276e4d5c1a48d990969080627287451a5a1ebc100860f0859080627281110e8a34b41008b3302ee3e0c2a982230082084c42786ab0dc62644aed82691b324c4c53542239d723b5c03e849111264aa2109c11109ca34b4020884f06aa4c6c18881cd03b2259411a80550efa3cea100c7af064107fe00894fe83a70e4467885f1072234f20d8c485005d06a605e889882df06d4163410588065a82075c23f1cee56ea071c07d08b63b7c4e8864902d2181c32086210d1e365402a802f2b2e3be40bc81a9259d032e02a81690339019e1af80670fdd02de19890b0814f01f402a80a6816b18f4100828312e9029e009802f0282010204bc6b7003a211203ec7190d1e01f401186070c82186c65b809718b25b5c0da80550f565714a1685c5075a0734a6380812db901f638c84d080ab015430387170b8226240b78c5b04fe3874347956527b21cdc618405580fa181c38b85c11312316c0b795650c4209fc70e8055016e12cc4a6891b03aa076413b93d9146653ac4758105018a1d5a03ec6070e2e17044c4872718b6142c0b780b52aca188430e8183036209fc70e80550a8618bc6f380eb0ac2144ca2b83772bc6134403e81c3014e0b8448d93f506ea02ac065826b0626074c37f88ff11ea24043f1885710d6038c7eb83bb1a6e2c7469e8bad01ba34ea071c3b701c60c2c69240e382a6088c071807516b60f945d641d38bba08f45af810918662b1c1858c2082df1c5c70e93d9016a316c7c1816f0e2e1a3c0b489d1299254ca0b7cc5b030606c402a80b702d205bc05f84b52ab60c6416140ebaaca188438b8e1d01d6531c26881d327464f62075cc5b030606c438b8e1d02d2181c11f942d27b102d638b80af08b5029e05b87170c0e565c26883ab038500de7a583391f19004e00980b5014e00dc79884ab1f5a3b6c0c486070c3e19047cf80eb2c0607fc7b882132bc22c5400d859506d1084e01d892d121613947bd88f1104e304a0ffc6070c3e190441589830581062630393d4814f02d400980a71f5a05a417540a7802600dc33680a6816b004c01b87172aca1a3c32485e30bce186c0b482a1014e3eb2009c4a7094a12a424e8fad1f523cc47d180130e2e02d432440eb83123eb40ff80eb094a12747d480131f4507fe38b81ff1b2a06c20ffc1ff1f51029e05384b483ff559438b81891f5a03ac733850f127601041568f31050e2744225418982d201ca075cf61006e3cc47cf8607056201cc036823104be580c219862109ca0fec32040379f3e12b47d480370c0e005c1178f61044a10ca01bcf9f046203ac01b8f6081d73e7c075802f09e606062568fa881d713945384037802e10ca009c02f2a3a12a425380411e623eb427a803702fa023c05a8df3051a53bc07587cf1f4a21e428184952a2a158c009966a816b08c45028f60814f3cc424e8f9f0bfe181c24f8fa903fe080433480a7045e4bcc43788a1016a18849dc86a90d563e947c58e8f0ac6579400440b5893a3e7c2ff8f31093e) (ReplayFast.packedGroup 6 0x463a082c05512d20ddc2e18d9910aa016402e805b0086049406485c10a8601140428455262604e4a458099021a1b2415a81050ab22f640a7c153028b01ac41993a72abe2a3cb99410d80d6110c15f815304ee0f3c41993a72abe02e43ce824f021a1e6c74686ed2e6504e622a931302e6031c0c9969709dd049601c85c30b7a11549898093024a20746cc84a32992327c42a4125824a021412b8039019216f4a7e804508aa4c4c0a284b50ac216f42e080af027209d437695188273534caa88138828b02bc36185bd010a1aec092825700720324a7e8045075a053c25a955b27725dcc4fb82e6824b03242de85c100aa53f40228085262624bc9838969024a156435d8145052e23ac236879a828b25a4042965d0ae6528c4048f78824b0154042831f260e024c01c85bd29fa01142b0810b01ea4b3cb0b83630d0218cc9d3410b873e0102070d433050500e622a84fd2cd603242de85c100aa0114042803904c2038439a8773000a02bc09c40e180aa021401c814504c100e622a84fd2cd600e429680c90b82015402296db0d9225a40428735052e1e6a064c0450c165d3c02a81b512d24c1c49782a30b7a1704a7e8045010a128483a80c901c20a1c2cf947081c319ec07082bd224227ea070c28d09ca06d411886312cba4b3c0208e19145a40fc649843302fa1dc491440c9854601540da89690ac2379c4ff81b51d161db404bc82305d5011622a80850f5e4d9c04b80450086011c06485bd0abe1c1c2ae803903ba042c30584a101c20f2435b859e81c30154305871b03ba4edc118828d0d0a05941f5818902ea0494516903f19261dc407041258e3601543058685085a597409241898e3601543058685085a59741cf8041024b02c40928f3a82cb0af48908164824b015430593b707d61df2085c0850192157438d845500721c1c2af85bd012e4c4c0238043008a4d9c3d784b5011627f413a856929a6049403681230e922d442618aed156e515c39a810b292e10740fb41258086060c0bc87d304062df2064c097008602149b3812504b618f40b480c91216053a064c08512a605a412d936703060624064913116fa01b20c4c08526ce198c0a7412583220494a6886bf0d82025c023808526ce1ebc22a8183032a24bc63a83850e4a4e1c0c49497276e1b740ff8281068506560c88125012e011c0218045010a4d9c98981b504ae1c240a7844d0c5a1694109829883230494a688097008e01140429367225e28fcaaf81af027b042409e4125812e011c022800f010a4d9c4a98125039a075c3d78455010a0a6428480a30b364cca092c953012e011c022800f13b2082c051ceb908e5025e04293670f5e01fc02e80970b7e215409281b50e1206440b080a3095a053a0c8c0970b7e530c092808504ba06d403f80970b7e215402d8059032201740ee822700be082c0cb8195088d082e042936703af0e7c09ed2a9058a11dc24190ee824b01fc04b85bf10aa021402e81dd08aa4c4c0c1892f02d216544a984ad02e61cec166806d1075025e042807f00ba0774113805b00be32c49b387af08aa4c4c0c185c5298a072c092807d0c7a05a431f8705059e04f465d8275096a51dc4d2851b03120e7c04b820b056104f635484e3027a075c3cd41258f5e021403f805d03ba17140e594c5044e016c02f8cb126ce11540c182610e12046c092881d09460a44354957109c61b042be8a38852301fc02e808504c2077402f84550a360e7c5cf818b02c22f64349827707c607fa0eec0550e360982092c22700fe016c02f8cb10f5e11549898085030617140e581250c7a05a431f8705096a1b6c0ee875904ea04f451e82ba824b1ebca62822700fe016c02f8cb100ba02149b38455262609840da870902360492141c275096904963d785c50396531425a831704ea049435495710d82125c0d7955f2e661534186427593fa126a092c12529a607fa113c07f00b6017c658805d010a4d9c22a84a729ee26e4a8e94fd08be183c27286bf29a21ae425483e9092e12745ac81af2abe5ccc084854d216243f4875910921ea441423182908313557c42797330a9a00ba047c1af0316074c08986948063104c13a4023811e3ebc01184a71f79008e011800b0d36005c2fc808f1f5e062479984a5093a3ee47d98653265e237c47288790fae089c7da8505047a137c01894ee811f3d8c00b8023064211640c4802300160c6440b8875086600946c2833703123ccc8ed84f9011d06260c484a91f5d06267b180230016091c00b84af1f7a049c4099321094647f47d9408f847a3f3c7da40239ec6008c7d7808f0952129c11882d6804711649b68017062212bc01182bf02461d2471c80550659008e22c833d0046015403e8283065a187c0c4897f12ea1e4a188c4591e660d2c163805506210d2e0398169002e3d8c0398231024e203c46b833d26da048c3a482c90c7a01b47de95fb12163df219ec33d00fa3e7219ec37707810cde2de8fb886570ce411e43218016091c7b143198bfa238c6bf8f32811f12a425384a5093a3ccc7de808f1f710c461968d850c3e05a460341338266480c8fc84811f1908be1a083371ebd08562a4932681df262c1ef40b1812a2edc1be8d1e811f28147d9400b8016085493a80b10b7a361201fc03b0bfe023c24a94ef01de4cbc6e8872b03ca056464c400b845e))) (q (ReplayFast.packedGroup 6 0x63696481cf1e71060e30792e30802003c63a822c813b021405380731072027420a809f0306183c1424183812e326c392409d80b601cc41c87070e26157cbbb809d0c1e3c649838029006a0dec0889575008102769838073005202741c9818d0976233c0ec86ab05fa0b6a04ec0a7010a259a02dc085014e01cc3c387910d4e027441c82e1039e07649a9818308a6016c0c6860f12cd060e0539387013a1e4417081d5039e296a04ec0a7270e157c0c186a7014e01cc83a8eb90d9a183c04e81b72c5e067a0dbc029006a04440d3409d8f221e3ca9d809d0459069e0428348833f1a9c7b986cd0c1e021408f82710691065e0e38073083603fa0c1c0a7270e1e443c7807301263b7c5b286bd0d7e526c9808029073e28941c9804081ff05f40c140f7958609dc4848f7501fe03dc1ec4175864a0c9c00d9322814f4c1c0398dab1072029c0ba87950c36181c78c809f06f6042e08f810a82eb00a40538dab00e60b74170826b04ee0764494818d0f32021c09f809b032205d40e4830b2e1d029e0498dab0c0e26f413986cd03b202640c68085014e00a20cac9bd056d064e0c98b2b060e2d120c9c3050612358a0c8cab506162f9a0c4c0290a86021c0bb829b0766020c3d18189061612c418d8093156a0424b45846b008204a456c836126de2b3a0c4c08307660214544864904463eaa0c1c17704ee002c0118183036a0ae424384a71dde4864569838f0051060e043800b0d36284c163417d8046094c0054175956a2b4c56781570f4e079c21b8315077102760088951004202720b9c2d312990596ae58c1d0479058619a90ac82bf54947db415d83060b7a033c18300cd05560c18234829f060c0db4009830600220a2c18307f504f60c1815c8273060c176410f83062942086c183043903060c180c0820b060c5eb40ff83062792077c18314cd03a60c18a2081c3060c4bf40d383062902064c18312f902960c18978813f060c4ba4099830625aa04bc1830db9022e0c1894a80ff060c48e402b830600aa02dc1830be901661a483390265011ea4d879a807b108c0cf4039839e007a018c02d008a5aba016c031008e01fc02d8085007a095c01695c5008a060c01c808b0c1e02045304039808e01fc02f8085007a097401695c51f06557c17f80c7035e12a409e4031810a00f40da804700fe016402f825704ba00b4ae282e102be1e2c0368277298a00e415a80310d9e081201cc03d005a011401c8084808f00f40218047011500f604b803d005a57140228085251e15ca04bc02d2b8a011498980850002025c04c8f832e82038a04bc1691dd21a3c25a849b1d3632da01ec0972a3a00f204bc02d010a025c0b4809e812f0114016802f2b8a5d0404c8017010a027c12d8ee9021e512c04b82e103b214ba04fc3cb125d025e1608455058e4bac016802f2b8a0114042825b13a20db44e484e5012d026622a9313010a060c0218969289613c204bc2c12e8212d4aad80971faa2d7c11b854b086a306a04bc557012e08dc0df83591651025e2a68557047635941858d8a811700b4ae28045010a06d40458d2303de01641d682c716a5022e042825d036a00b4ae280450072022c04c85c50f12025c0ec8c2f013e0294163817f07ea0ca4005409f836a0eb41249646812f021412b837705c2025c13283ad0bb608ccb238e4b2bd2053a04cc1b5010a00e412b83772b8a07840e781f305c2025c1d682491c96051204bc1b5058e13ba045c1b5010a011401680392b8a4c4c3d585c50396073c04582e701c1022e042825705c2024c0da9313000a12d407782c10cd228ea01cc1b52b8a1e543c584470b8a53140e683ad2c8e0014124402da9fa16f4064805d096a04940228097005a16f402e80c9179e111caa186c909ca53f404f912f0f2200e402a8e99010a08c422a93132bca158ca6985691582022c20e95510862257407f80d3059252e434d830f106e20f441f88a110ea239c27389ed211245bc07484c8812f00b402e80c900aa01140428297125d00b602e80c90b7a53f425a85c100aa24e402e8125007216f40229313010a02640168e35012e095c16e8c2d2ab5025e0b08d230b8216f449793072cba086c57685590dde1e6c13a87410832025a016c05d0192015404c81611a460b04aad85690ac60b1c22a92eb04ee0a34989896f005a049401c94fd1d3216f402280850462034c07f8f3b020a403c844917322de44ec0be94471d1d0416a7e8f3b00aa3a64273886f114253f479d845525d6021423c810504ae1b241708559196e4d6c5da81a6820b4c1c20d40ff810a08c4a7e80550b7a032474c803900ba0a34163845505824bacaad856301a604940229593102e21d407f8e3509cd03fe71a88171192203c45080ff1d1e42b481b971b240103fe94490dd2e36417a069c3630272139c2198a8310dd026602e8125007203242de80450132279c1604099961a150c04288531f064c1c1d086c90ab20d142ba405d8946170c6cc885502aa01544b48bcf06ee017402d8e87008602ac0928039019216f42e094fd0a860114042823108aa04142b194d30aee059c3c787910e7a026494a81f1051a1584a9880ff09ca0afcb2383db021a0594a5c869b01a629746c991b082cb10cc53989950d3608e40698a5d0212429a086ca81021a04e63a79174821b10cc8a291991ace) (q (ReplayFast.packedGroup 6 0x1d4c486890711f2040434b86fa812b154c0a54047874a085c497972a803b4fac9f740038d7e16ac0238055001a000c36781450031000e023868d0d6e1af438280f9003a16ac00186bf0126047c0584047808e5cec023871b260d011e0538045008e1c6c13494ad012a16ac35b86bd0d7e024c3d481390ee6115c002801d04e204dc0204139808a011c38d8269295a025400186bf01261d7c39b813f035608f2023c095008a16ac00186b70d7a1ea4040801901620a141348263003a1c2402340b18372557a04ac0930d7e047a001c6bf0272050422b87a90f361b8441d8451260a000c04a8081126a2c9a001c1390f52050422893050d7e000c04980b10511050635f80030d6e1af400e818a82731cdc3af86bf0006024c0a08139023e0e7c11e4141823e059209cc3dd07e2305208ac60f0a1e1b32086c3a517e503fe2728d2c80a3076402840fb843e3342009c07d002503de00c8b30817302e401a40ef87f2076a070c1b30ba9018e10b810c80a3018c02840d396a601ca065c27f010d03260e58578814f032405380a98c161db405440c9814e032406580930f5606d49b880c9001a182c2b880d301de2d42069c4af001a16f40da93710a26157c00b89f518c5032e2b8860b001a207c22b89768193029c34186850153003460b855f12ed029e00684ab094e06d402a80a704fa1db406485590abe32dc23780a8819306d413e89b70eda003402a860b0b8212ac253842d1c7202a601681bc814f003402a84ab094e06d42898f3d2a76124c27d800d00aa06d43b68a0304d20062051d53b29a22422006c21f001a028c04980a71212348c05440a7814e00343b681b504f9028e342800d8c1600343638e1d094e1b240738cb708de012e0188284801b003425380ca801b182c0da93871d461ebc4a9800d1272287478580c92b5e034c6f9804b094e00c4051832c81a74b240e794c2814f029ca4b81b501a611540b4826881a7034c00d80a7045a1784b7281b507360dfa069c4a7014e03ec22a801b268e034c028828481a703ec22a801b014e4d1c0da80d31db60a74999950481a7029c0698a4d06f5034e0da845504bd029e0da80a718ea03844ec867901a607341bf837281c306d40538c7512ed029e22e8169014d02ae25f8d22815306d46f9816917f1028e0da82610146548a053c4a70339014e0298198814706d41308115276d027e4d8838f0551027677c822481371a6c00540978aae00ba027c0190c9100d6027803507b601cc0bb840f0822100c263809701362ae41788ac481370064549879d072a026c1788b210e5a055c5578a2f0212078c1a98b4b2a9206fc11b8b4481372bec3968157153e1e74517810903c60d4c5819549025e08dc580409780322a4c3ce830905de37140f28cf90a4206fc5cc8a2f054e016e68b82371a2900d600c8177011a4c1c0bb4019803205dc983801900e605dc0b88c29006a04241bb83a31576016c1ed84110806131c6c88c0e80b70064027d36d02ed00d600c817702e2021c0398b5d17c60bdc55a40198032016c4a94019809e00d400c8073012e026409c83aa813306d45be4097809e00640da816b00b600d400c807300fa025c15a80851c720a1204bc01900fa013c02d8035036a01cc15f80ff02f22f7a027c01900fa00641d187b100e6504c5ae808500b600d414292d710721c2404b80990f3624e417082dd2efe28443a181d9056a1364a3a804f0ef1026602d8085006a0a1451f8b150d520a14ae281f50ad9025e02d8085006a22d4142405b8e36006201ac01900b60e8c0da809b00e6025c01a86bf09522df204bc09b012e006402d83a300522cbc03984e50222047c04c83648137025c00c805b074600a4597807329a2026c01a81930a921c6c04c87fc812f00647fe80968137157425294ce812f0204043801900b60e8c014809b0a86153404b87d1261d026e00c805b074600a40438191021201cc04081b516fa02ac0a9816b06361e7c1bb809b17de025c0958923029a349c63587e90382179204dcd6b1ada06d472f96308133182498a91b90b5e1c7c322819505c209dc0e784da812f31bc1858ad880b7016c00c871b1bb9016e1d4801980e6029c02d809f00321b0428780990f5e025a04cc019013e143c281809d261e22d200cc05b014e01cc04f86b90d82007422b80190f6238ec04b401980b6027c35c86c1003a115c053801918ea0dea00cc02900b6027c35c86c1003a115c04280a7005e006402081411f3e120c7d54019813e1afc18d805b0d721b0400e8457013a02140538073002203dc7b9809b07ce20c420d80991ca60064033409f813a027c0148035022202a4020811f2a76024c05140a9813e027402d80a706f61b8c11087af18ea157458d409f813a029c3d89353039e35b47518e3b2bad027602d8085014e01cc04e814f0e0e1c4c22b97770d220b54070809f03060634054819f032e58bc0b881d10691067e2809300832f016c0a787070e265ddc22b86910052027c01a8111014e060c0d340a98e0e02142578f0b09421aac05489670266004419981a6831b029c0c1805b029e1c1c389977708ae1a4404f809d010a27cc00d953b292e06f20c1c05b029e115c04e84a7095222c204bcea30e4a24dc13d8096829f029c04282850c1e3a8c04e807303061afc28a818d04f609dc0a794d1032d) (ReplayFast.packedGroup 6 0x5c0a00ac025154a1ebc5578aa70d1616540078a99155622d400a862f008e2a8401c8869013e5ba201cc1310db2118c45b889d27f214a425b8543097a123406485c4802b16540078a99002a162455480391e71005655384630b2a4a9431f801515523ce40e581cf09a6253200ac4630a8a015494f400f801e005c6298a9c801f00245598aa507e6130caaf802900fe2ab40078aa900e2014c2c18aa30cae241c42b9437269a2a8418992ff26dd003e0048ab30b525344558800f26961e1c5618aa31d4a2a8410b8014801f002455994d115622abc3cf800f0ab210245558aa3117a1b5447a88f711d2013a03fc0292abe130c0048ab303e6059ca948aa300fe2aa4a68808115621e4475284b3154251e4063808a80ff16640048ab300a60b6403f40818b324b64a948aa302ce002455981f329a22ac47528aa1042e0054a0480c709fe06b203fcab100a601c45518ea51542130c272806fabda031c0b381f30276077c2cc856903fa54ecac4936f01b1014e0388aa30e5a2a942108aaf0f3e2aac0378ab10daa2a9cba8868b034a014a037c74500fe030454e8aaf018e2aac0388aa30e5a01bc2728aa50f3e2a9c34588c51542020455694450ad202ac1838a9b2e56004408e40818b060804481407f955601fc3d7807115461cb40378aa5155e1e7c3a8890d1222243c459888911da22ec5568a4f0a862a9c34593f9060e1a7c5508a9b0c5e011caaf407f80e22a8c396806f154a1084557879f15621b543a8890702021a2c553407190b20dba037c3f31549018e00480250d9201d42d2802500de0becae285590a862f4c5e38077282e200c031406f8b4a01fcae285590a86009403a806f00ee018a037c37704620e84061969511fe22dc44e806f00e202045d38ba1174a1a2c2934081ad2a23d442688ff116e0ffc752812d01022f445d882f7002e2e5ca098b84810310943ce81e512864fdca5e93f9097a113cb658469175e534c17b81f9178602b407c8c7680ff57142ac8543001201d403b8bdd16ee2f541d08bab282e2f22031c0250c920094004808d00ea032c5bb83ff0015014e36a85472d29013e396822b0d321d42012c1f50f664d4c1d38018801316ac004804f0006018c2b0802500aa170c3d586850ee61ccca1986cf05ce532404080af0126049415f955b096a0314a9880bf00a60b4c03f9075078a1502029c34f04c6032c09f800a8013013c3d580250d0a1dcc39894330d9e0b9ca648081015e000c03180930b8a073c01880b1001241d402982e101a6023a058c8b9050a2f2c0714025814e01cc027800300c61eac04987730d9e50cca16943d18b21cfc39881050c1e02c437380ed05ba4b2410b80d5064e23aca3b8024816313bc027c0b101b602e4b6d80f520ea0204027828481eb036c05c80b104b25b6c83a80810509036e04080af012602c4031811f01725b6c9e79075073e0d2205cc003016202bc1d989d1005902c600180af01724b3c058806301b61584002836c8173018c04980af021502c605c80b100821eac03180930f920e7a058c0b10f561f2400192ce8163018c3d580b1039a04ec2e280030ac102c6058800506e102c637186eb0dda02c49d8808101e9044e31c80ca81eb018c2b093b704dd02c63718063042e044c0a680b9016203d20a6c7ab0f91044e3d587c9042e018c04980b90082062c08981ae8173018c5a1402d805a098a031c081015e000c2d3802d00c602e40298559029a4edc4b392cf0106085c2b9414d84c20d3c0c44053850a41d461f826100a502e600185a7005a0f04031c5a7005a02bc00187ab07660eb403e86c30006098c10b80b900c5052e0ec828a81832acc3378aae8147028c691400f814e16a40f99435029607c400780110181052e2d481f30f2a1e2c06393f509c2511413a8510802b0aaca6287890f1651e416e82e1002a089428e82b5185d04f676b814a8233020417240d381a6047a08bc0d3023e034c5e7807d0a0e045c6a1805120ea098c58a82e10069045e0698d430a322f3c15040d3829a046408b8517017a2f3c0da94d1298a57141d6878b0766034c163840903e21404a95818681a7571405e80d3027a3e0a0a6c093179e052e4a986c8828b098c1a7808c82670d6c0ba40259232009419a813282830a5c1c3413995a601e455240098c3e1a3c004413789460b0a08ec19b0a3d041e042801281db41d46ad82e2809300c4009c0131f3e37247b0813700263e7c02484a91e6101260098f9f01da3e8c502804881db004c24e8f9e809312947d440138026029c7d6403b8032032a009c45900763d840098023055e01240a0401381da3d8408e8fa90cda1164ae0895500263eac08394ad0866120c2768967005e15447d2411d88b212b401dc13908b200ec7988f6101da19b445f801304be37ec7d5808709ca09fc4b38483005e24947ad85c32ab6003c00d811d02ce263a076c459002e3d840208f9f028a3cc40768139117e37ea0a2cf611f3e01042568fa909f205062198137802652b2024c18109ca13e427680411f4a0124a7f41079f560d3c133824081db041c7cf84f901da0f5201dcf311ef619540098fab007657ec46b82ca80773e7c7988f7b053e00ec2ff81370f9e237ca9782f7265904de7bd8f3111ae004c09b8c131ee104e60098137a0ea259a01ecd0d007903e63ce872b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x16eb6d95e31c0600b2029c33b00a5013e027834112c5013e0b0823c808f0d3c014403da8260072014c029004a0a3a014c01900520204004829b007a2b842ab807f0ff500f60438080805300f401480252d9d00f69b696ce805305b4014401d803a00f4765809f003a00f47658025002e048c0578c9c803b00740048d0b15fa00d402d812f1726013c68182371a0a011ca688c0119fe10ac0ac8587019e338c1ff820e808f00746848afd1726011c68380091a161e7c0b180750c665aaa027c01d15fa011c5c9854d0256013c0f480752dfd016e00e8d0700b6342431980091a161e7c57e8b9300ea133a02dc05b09ca007403780f31a0501be00e8afd011a2e4c0f4804700dd023600e808c80b7007402d808d8aa62e4a02dc01d0012342c02380ff1a0e1e7c57e805b12a630040f2858907fe17cc88285951a09016e0048047003a342c07f8afd0aba340c5c9812b03d2016a037c12b00b70254027c7e919fe033c2f24047809e011c088812e809f00745c94047803a2e4c0238d09009e0ddc02d8377003a2bf40f48d070012342c3cf86330aae01d421f891719c6340c6bc84610916054202dc01d15fa07a468380091a161e7c2ac8d030c6601d448b404f803a011c6848afd172607a468380091a161e7c02785591a0618cc03a8163122d013e00e80471a122e4c0b18096808f0074a6882ac803b011c00e87a7086201bc1858749257a0024419808d291e218443188e900b606bc42c80ab0e5a013c9c9878114f5016e218804700de0024419801d257a523c43288f913460c2c3d384eb0422016c097406f8862557a023c01d0616011c2188009011a003c0f5838f291e21943f6806f15725344197812f1602044410a406fa91e21a43ff838f003a1e9c08483d116062674097823709aa2c0202dcb01046e2c0a023c009003a0c2c584401d803a002468d401d960a07b42188323006a2e6402d8c09008e0f6c20480ab0e5a0e3ca47886510c21fb442388f910ae00740978111042a0d1cae485231a2a0c4c67585832636345c1d2806e803b029c20480ab07b62e64a688d191346345411b8d17018e0072023c05b181207cc5cc87450646026ca6885a91a32523c43288f9134634542ac8859018e50fc02392c70122039c17a409b8e8a1b2402d8c091ffa04bc5cc8111071e0484020405b9732016c67583832dd221943f68129160a01d40a4405b97321e84582843100b601d4408838f2e820114009405b973200d41d28d19042228bc235805b025d00f6055803d001200d45ce802517364c1c1d08ea5171d00f601e8025001234745848d1b006a4c1c1d0843f19dd00f6055803d004a34643ce80ad064500f601a80ab004a026c58381e9002e32746298c0b260e055c1d08ced02520ef401e885c81371e7c055809b0cde02b4057cae3006a10fc0dd8c8e815b00d4629930706ee0e847528af917fa07a40848a2f0a425524674812f046e339a04dc79f006a02ac1f3872d0136314c983837707423a943a88af917fa243408487ed0e01026e056812f2caa02b4097879f0ab2005c571809b192e18cc03a8397122d02b605583e70e5a15543cf8751121e23b448688f90c661be2055c0ad17fe02bc62980aa815f33e40578afa815b2bec67c80ad015f0c2c67840ad95f607940568cfb001233f467c87a3006a2e449838397074204245178ce12a9233dc4e18cf5046e04ba056c02503a502ae00b8c90813f005c5bc409b95c607a45bc40878616021a049c2c92a550006049800100fa0f0412f80188127024c02a956d094a1884036890b1bba0a944b24093aada129c25482c12242260a047c4a9058d023658483f315f9022e1988f8c80f3023403c808b03864c1a046c08b00e6045c18f408b80f2022c07d9300811701e498080bd2c5d01e603c811700aa0c7a03cc0190766063c7b98019031101de03b8079001d002e005817d0195020e19c8f948103020c04080770271020e00c80850766020c009408181ee0204569808701ee022c6378b6b01ba31aa045c08701ee1bc454486490f462dac11180851fca15642678c6c8103155c5b5407f8de2044a038c48709121d52029c33f0479011e68c8d1b19f23a94675403980e6007e983936d074e0e842028b61292e01f420380170d922adc09188a7036a04dc2d2801f1822132c2c38b86803f58b401280092a9e2adc08486c90ab2366423893072c5a071425481c3069100560048b8d001e0bdc261807326da06145bc9299080a2e2c4c68b7a801f003c54c8015155a05645578047154a054c3d3801f15520024559872b1489007e0238017153a00e42d28f39039e557c00f802880732abc0238aa50f4e003c54c8015155a2ac4ba8960f01de00e2023c053008e002455980251a59014e00a8aad001e2a642c38038808f005c54e8ecb1546014c5598aaf0f3e00942d28ab12b8a2a9c2ac868b008e2aaa029c017153a087c0078a99155e10442d883e524ee3b7c03e809a802b0dbc0048ab300a600540fa80250f662ac4221935308060e845518ea51541005600a955e80a700d400ac015007300245594015955e2a9c345879f001e2a6400a8ab10c6600e45558c1b0daa011c551941307da2a92023c6d508461cb40bd8103113622dc2934039846e34b200ac5950f5e006400a855d0b8a135c0e681cf129a32c42eb863f20ea) (q (ReplayFast.packedGroup 6 0x10c18084650135010e31f863d2e52115498980428137000402a80568087029c26087f70086026c160408d808a09a2009c01303620102026c08d0d360ccc026407b864a02740114005800a01ea00ec10d0039026604c801c806b0b2401a409f82e6007204ec2c902bd026e1648154812f3fdc00e40918592092a047c7970039023600296a481170aac00e4089acba0072043c2c9109d020e164857281030b246274077800a0952038c005145901b6164978a80cb5b9c00e4061800a246202cc0052971015e0029364809f515400e404d800a4512023c00522990106002914a807f09ec00e403984f2007201bc2d5003900ce0028f40805300147b6402384ee0072010c2170039007e6ff953b29f2013428282950bae03a423a400d800a0bec7a08bdb021230ca002c0050122045c006807d048a091c023400d800a00a2003c07700510016018800d04d20004003802300aa02342428005066a2962002c00523e20cec8f1400780620034134825f002e08c40b4801f000e57040d18a65000e0004002803100660084045801280670014919833124090086000803300aa008400b8601040e203c43c8037066246fc25684a3245e48a4a7885630aca4ed491540378002001423f80e523f1001e02a8001002e001401880370662001c093880f102e204c43c87d7264200e47ca8f2f1f3637ec01f84f31f22127c7cb403980020154242800520ea07ea003c0311baa00140108f8d240a40dc0448007102d00de30380550002001401880652ad63b6c1aa82b2800f1f5c3e691e3206e051c06f800680430014136401f80620034134800100aa025c04384850082001432591e2801b045c006807d00620164131400d822e12a40da800d000200dc010801e806f0014b6840218002011c0028913093a2a0200fc0051a9d006e0da871b05ca0504030400d801a006c0da8117011e0082006c1170062003431782630c5e0162006c119001a18bc0188303041a5712006c00d003e006e08b8005009e121c00d4021806e0ca4010401f8952007a01bc3350655008600291f7068242d200fc117001a00c4317816f036a3e0c194806d02fe0574810400d822e003404d801f006e120c010401f800a01c2006c1170952007c25480310c5e098c0da82c1001a5a2410d82d509320eb2006c017046200c495b959310264c84407884104d6026c037862f04c617f40da80390672015c040802101061a6c99786a301e23d3ca9583b5063a0d34a91847d0019015e018809b00de18bc131848109123e1c8754039803a109c00b823100624adcac988132642205c3eb862f04c60824002809d0102008479789ed007253a4327865105a21bd43798056813b00c4037862f04c6001424084891f0e481a04dc0310c5e098c08c862f00f2016683a8058804700c4011833b0025025e02080050062004c19f8f44811b0014017833b066247ca020c33106720102043c00513d602dc0174037800a00c401b4059800a00c402c4083800a00c47a883391f25020600280312dbd011e002803123410086002803101063d4a00fd51d001208a409e841e80370014018802306820cd47a2400d800a00c47a683391f1d0016006801f000200c404b801f095206d400682d7003e003400d82f3000a277c010400d8036007c0008031001a09a200dc01b003e000405580470751006e00d84a9003d006e00d801f000200c413481b5002e0b1c30783d7011a145404381b3098a130a00dc01f000200c41348263000b29d41ad86ab0c1e001417995bd0d9a1c54228801b147e2a42006c6ab00c2003430783a707420234add94eb0a2a261a030c0610229014e1929577064d00e606680d10165007e018801f00a6045c03e803902fa0d041b240398052014c03e81b50072007c018968929d6505404040538156007c04d80390062097c10b8825292e014c05d4039807200d2046d47f0006305a01cc039022e00e403e80310072007c1318a0f119900e6055801f006209a401c815b0c0e03aa01cc01f006209a402a800d04be188435582930142576c01c809d1f0500e60188053011a06c4009402185f200a200fc01f022e02ac00f811700724c1c00f81a300f2008201cc361003f00e403e801f013e02bc11f409f803e0062023c35b008d007e01c807d003e00c41318a7513aa56f404f80fd026a02b204fc07d0062098cade801b13aa1aac2288f652bce0a1201cc01f0d560014018809f015609a40548991007212b4b6e40ab806200a4a5685ef06cd02a63558005015200c4134825f0c0e4f644c880a50e0a1c4405a89fd0156515410c8885021d02ae00286ab006209a44c884e50462005c00f8433011b00c4046955e813f4c1c00f80210123024401440218152001412486ab006209a49ec89910e224d2a00fc055013e1c6c11f80210156007c057cd5d008d00e62018038803f1aac01882632b52100c00f40ad8872052c21d8005196e1aacb1b803104c60e8453a8689077d008604f80ab0e360154010823f006235740a240218156001438d95431c060154054803104c60e84ade8bf70042126c49240ab8e36015401880fc813f015404dc03104d2025ea568028811b02340098fc302863d2a04ac07f01ed024601882450486004a046d3611819021e163817f06520382040c00926da137203ac00909b901be1b580030fa1) (ReplayFast.packedGroup 4 0x4400d8263000a0a5c03493b7003a183c0378cb9013e24e421d8096803b029c160835b0d6a01ec19380530d5e009a00dc0190006095c4dc802c8023006405382c70006004400d826280330064018807680330044009c26320ea0182008c0a7058e016c001c269089209a44b48261000641d40254003814e0b1c160826100024dd425a907500e2016400184030106008a001c0a700020b04049808929d60134b5c40018032004c00e8003003e000412c825d0c7a015c01080110755008605e81a905d2047a008c001036a356c008953b2735004600882e9023602440458066803f000c00e801f0146001200fc013003a000c010801f1b5e00441d282630102068401c824c8043000c6d7801d00ed000e009807d003a011400280450006004c1d282630102068431580370931000e00e804b003a01dc00e8013074e06d412b84552626017ca8b802b1b3205e43748715143e000c0108023013201948978509071201442b58a26804301b4af0879a803b004c1d383a52a31004e00e80210002010401f802f002611dcb158046807f0154010c01d04d201ac024401da6ce023400e8043014e0afc01f80a5058e023c355825f110209f200ec043011a007401083010566026a010c03104bd007631f8021009e007406b87f68087023404386e32bb6))) (q (ReplayFast.packedGroup 3 0x2400d4025ab8a002400f962880470ddc010d3070005007e0128002802b005c00f40018002005200fc001024500760008344803700042654019800201ca009c0010f1900460008ab6801b000457b400b80022e02003c001171500160008b84800701d4000c005000600043248085000e00a2002c0010006192401d834f006a025401e825304a2041c0998117010a01fc13f800d006626ec117800a80070024000845b000a029c1638011000601e425480768023029c1638881000500160018001022e13440f782688007000c000803100fa0f02001c0030952004c001805d1d0e012a001c003014e000416382c10032) (q (ReplayFast.packedGroup 1 0x3a000c0190006009400a80230012007c0108003002e0e8400d8543003a004c00080070dfe004436488ff0ab2018c005885f26ba001200dc01f002e) (ReplayFast.packedGroup 0 0x12005c000800d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39988 : (runProg 6 (evenMask 217) (s39988,get4 s39988 0) p39988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h112 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z6898,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4346,Z7593,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1520,Z5091,Z1520,Z1520⟩,⟨(R u49 Z2548 49),Z6107,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3649,(R Z7038 u82 82),(R (R Z190 u72 72) u100 100)⟩,⟨Z1064,Z4690,Z7739,Z1064⟩,⟨(R u36 Z1828 36),Z5296,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2797,Z6330,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7160,(R u65 Z450 65)⟩,⟨(R u24 Z1197 24),(R Z4807 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u122 Z2168 122),Z5457,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3096,Z6619,Z3096,Z3096⟩⟩,⟨⟨Z691,Z4126,(R Z7262 u82 82),Z691⟩,⟨Z1399,(R (R Z4944 u76 76) u103 103),Z1399,Z1399⟩,⟨Z2348,(R (R Z5836 u103 103) u120 120),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z6784,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z6929,(R u65 Z28 65)⟩,⟨Z960,(R Z4460 u120 120),Z7639,Z960⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5146,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6154,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,Z7064,(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),(R (R Z4738 u72 72) u76 76),Z7788,(R u24 Z1087 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5341,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2912,Z6442,Z2912,Z2912⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3886,(R Z7185 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1274,(R (R Z4846 u72 72) u120 120),Z1274,Z1274⟩,⟨Z2209,(R Z5605 u120 120),Z2209,Z2209⟩,⟨Z3116,Z6694,Z3116,Z3116⟩⟩,⟨⟨Z713,Z4172,Z7329,Z713⟩,⟨Z1425,(R (R Z4983 u76 76) u103 103),Z1425,Z1425⟩,⟨(R u102 Z2383 102),Z5967,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),Z6820,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,Z6973,(R u1 Z45 1)⟩,⟨Z980,Z4528,Z7662,Z980⟩,⟨Z1655,(R Z5200 u103 103),Z1655,Z1655⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6199 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z290,Z3742,Z7113,Z290⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4761 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2102,Z5368,Z2102,Z2102⟩,⟨(R u122 Z3005 122),Z6503,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z580,(R Z4008 u72 72),(R Z7221 u82 82),Z580⟩,⟨(R u26 Z1305 26),(R (R Z4886 u72 72) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2241 u111 111),Z5662,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3166 127),(R Z6731 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4242 u120 120),Z7426,(R u15 Z732 15)⟩,⟨Z1478,(R (R Z5030 u76 76) u103 103),Z1478,Z1478⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6018,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3324,Z6842,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z6996,(R u65 Z126 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4630 u103 103),Z7700,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1765,(R Z5244 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6250,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3811,Z7133,(R u24 Z367 24)⟩,⟨(R Z1180 u88 88),(R Z4783 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,Z5431,Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z6563,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4062 u76 76),(R Z7242 u82 82),(R u79 Z645 79)⟩,⟨Z1375,(R Z4920 u76 76),Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u100 100),Z5736,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3212,(R Z6752 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z758,Z4294,Z7567,Z758⟩,⟨Z1504,Z5057,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6871,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z6904 u82 82),(R u1 Z9 1)⟩,⟨Z917,Z4362,Z7602,Z917⟩,⟨Z1534,(R Z5099 u120 120),Z1534,Z1534⟩,⟨(R u113 Z2570 113),Z6122,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3658,(R Z7043 u82 82),Z194⟩,⟨Z1074,Z4706,Z7755,Z1074⟩,⟨(R u36 Z1838 36),(R Z5310 u120 120),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2806,Z6339,Z2806,Z2806⟩⟩,⟨⟨(R u26 Z471 26),Z3874,Z7165,(R u26 Z471 26)⟩,⟨(R u24 Z1201 24),(R Z4812 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2173,Z5462,Z2173,Z2173⟩,⟨(R u122 Z3101 122),Z6659,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z696,Z4140,(R Z7268 u82 82),Z696⟩,⟨Z1403,(R (R Z4949 u76 76) u120 120),Z1403,Z1403⟩,⟨Z2367,(R Z5851 u120 120),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6791,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,Z6936,(R u65 Z32 65)⟩,⟨Z965,Z4472,Z7644,Z965⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5170 u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3704,Z7080,Z244⟩,⟨(R u24 Z1091 24),(R (R Z4744 u72 72) u76 76),Z7794,(R u24 Z1091 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5347,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6458,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3980 u72 72),(R Z7192 u82 82),(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),(R Z4852 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2215,(R Z5635 u120 120),Z2215,Z2215⟩,⟨(R u63 Z3126 63),Z6713,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z717,Z4188,Z7343,Z717⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4989 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 Z2387 112),Z5987,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3291 127),Z6825,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,Z6978,(R u65 Z66 65)⟩,⟨Z984,Z4536,Z7674,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5205 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6211 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3747,Z7118,(R Z294 u72 72)⟩,⟨Z1129,(R Z4767 u72 72),Z1129,Z1129⟩,⟨Z2108,(R (R Z5394 u103 103) u120 120),Z2108,Z2108⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6519,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨Z586,(R Z4026 u72 72),(R Z7227 u82 82),Z586⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z4893 u72 72),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2246,Z5696,Z2246,Z2246⟩,⟨Z3186,Z6737,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z741 15),Z4254,Z7441,(R u15 Z741 15)⟩,⟨Z1482,(R (R Z5035 u76 76) u103 103),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6030,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,Z6846,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7006,(R u65 Z130 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4648 u103 103),Z7708,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u36 Z1773 36),(R Z5255 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2745 113),Z6271,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z7139,(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),(R Z4788 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2138,Z5438,Z2138,Z2138⟩,⟨(R u127 Z3061 127),Z6582,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4078 u76 76),(R Z7246 u82 82),(R u79 Z656 79)⟩,⟨Z1382,(R Z4925 u76 76),Z1382,Z1382⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨Z3218,(R Z6759 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z763 15),(R Z4303 u120 120),Z7573,(R u15 Z763 15)⟩,⟨Z1508,Z5066,Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z6878,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z6908 u82 82),(R u65 Z20 65)⟩,⟨Z939,Z4426,Z7625,Z939⟩,⟨Z1541,Z5125,Z1541,Z1541⟩,⟨Z2594,Z6131,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R Z7048 u82 82),(R u1 Z211 1)⟩,⟨(R u24 Z1078 24),(R Z4724 u120 120),Z7761,(R u24 Z1078 24)⟩,⟨(R Z1893 u38 38),Z5315,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),Z6410,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u26 Z475 26),Z3878,(R Z7173 u82 82),(R u26 Z475 26)⟩,⟨(R u24 Z1205 24),(R Z4831 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2177,Z5492,Z2177,Z2177⟩,⟨(R u122 Z3108 122),Z6674,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z704,Z4148,(R Z7284 u82 82),Z704⟩,⟨(R u26 Z1407 26),(R Z4954 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2373 u38 38),Z5868,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),Z6810,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z6944,(R u1 Z37 1)⟩,⟨Z970,Z4490,Z7649,Z970⟩,⟨Z1606,Z5185,Z1606,Z1606⟩,⟨(R u36 Z2653 36),(R Z6182 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z261,Z3718,Z7102,Z261⟩,⟨Z1095,(R (R Z4749 u72 72) u76 76),Z7844,Z1095⟩,⟨(R u102 Z1967 102),Z5352,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2955 113),Z6474,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3988 u72 72),(R Z7198 u82 82),(R u15 Z531 15)⟩,⟨(R u26 Z1290 26),(R Z4857 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2223,(R Z5650 u120 120),Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6719,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z721,Z4202,Z7360,Z721⟩,⟨(R Z1445 u76 76),(R Z4996 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u102 Z2391 102),Z5995,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3297 127),Z6830,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6983,Z88⟩,⟨(R u24 Z988 24),(R Z4544 u120 120),Z7680,(R u24 Z988 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6219 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3765,Z7123,(R u15 Z314 15)⟩,⟨Z1155,(R Z4772 u72 72),Z1155,Z1155⟩,⟨Z2113,Z5401,Z2113,Z2113⟩,⟨Z3018,Z6539,Z3018,Z3018⟩⟩,⟨⟨Z590,(R (R Z4040 u72 72) u120 120),(R Z7232 u82 82),Z590⟩,⟨Z1349,(R (R Z4902 u72 72) u120 120),Z1349,Z1349⟩,⟨(R u36 Z2256 36),(R Z5706 u120 120),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3199 u58 58),Z6742,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z745 79),Z4268,Z7451,(R u79 Z745 79)⟩,⟨Z1494,(R (R Z5044 u76 76) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6038,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,Z6852,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3635,Z7022,(R u36 Z154 36)⟩,⟨Z1045,(R Z4664 u120 120),Z7724,Z1045⟩,⟨(R (R Z1813 u100 100) u103 103),Z5263,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2776 u38 38),Z6283,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7143,(R u1 Z426 1)⟩,⟨(R u24 Z1189 24),(R Z4794 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2145,Z5443,Z2145,Z2145⟩,⟨Z3071,Z6591,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R Z4098 u76 76),(R Z7252 u82 82),(R u79 Z660 79)⟩,⟨Z1390,(R Z4931 u76 76),Z1390,Z1390⟩,⟨Z2339,(R Z5818 u103 103),Z2339,Z2339⟩,⟨Z3223,Z6767,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z787 79),Z4310,Z7578,(R u79 Z787 79)⟩,⟨(R u26 Z1512 26),Z5075,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2538 113),Z6087,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z6889,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z6913 u82 82),(R u65 Z24 65)⟩,⟨Z949,Z4444,Z7633,Z949⟩,⟨(R Z1548 u90 90),Z5136,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2610 49),Z6146,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3683,Z7056,(R u65 Z225 65)⟩,⟨Z1082,(R (R Z4733 u72 72) u76 76),Z7773,Z1082⟩,⟨(R u102 Z1906 102),Z5322,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2863 24),Z6418,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z503,Z3882,(R Z7180 u82 82),Z503⟩,⟨(R u26 Z1241 26),(R Z4836 u72 72),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u122 Z2182 122),(R Z5506 u120 120),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3112 122),Z6682,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z708,Z4164,(R Z7290 u82 82),Z708⟩,⟨Z1411,(R (R Z4963 u76 76) u120 120),Z1411,Z1411⟩,⟨(R u112 Z2378 112),Z5958,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3261 127),Z6815,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z6968,(R u1 Z41 1)⟩,⟨(R u24 Z975 24),(R Z4504 u120 120),Z7655,(R u24 Z975 24)⟩,⟨Z1644,Z5193,Z1644,Z1644⟩,⟨(R u36 Z2667 36),(R Z6191 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3724,Z7108,(R Z273 u38 38)⟩,⟨Z1112,(R Z4753 u72 72),Z1112,Z1112⟩,⟨(R Z2001 u40 40),Z5362,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z2994 122),Z6494,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4000 u72 72),(R Z7216 u82 82),(R u79 Z556 79)⟩,⟨(R u26 Z1296 26),(R (R Z4878 u72 72) u103 103),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2236 u111 111),Z5656,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3162 127),Z6726,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4222 u103 103),Z7395,(R u15 Z727 15)⟩,⟨Z1468,(R Z5006 u76 76),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6010,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z6990,(R u65 Z115 65)⟩,⟨Z1005,Z4552,Z7692,Z1005⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6226 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,Z7128,(R (R Z349 u72 72) u103 103)⟩,⟨Z1174,(R Z4778 u72 72),Z1174,Z1174⟩,⟨Z2122,Z5410,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6555,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4048 u72 72),(R Z7236 u82 82),(R u15 Z622 15)⟩,⟨Z1366,(R Z4906 u76 76),Z1366,Z1366⟩,⟨(R u112 Z2269 112),(R Z5727 u103 103),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3203 u58 58),Z6746,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4284 u103 103),Z7466,(R u79 Z751 79)⟩,⟨Z1499,(R Z5049 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6054,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z6860,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3642,Z7031,(R u36 Z161 36)⟩,⟨Z1052,Z4676,Z7730,Z1052⟩,⟨(R u36 Z1821 36),(R Z5285 u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2787 102),Z6310,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7149,(R u65 Z441 65)⟩,⟨(R u24 Z1193 24),(R Z4800 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2154,(R Z5451 u120 120),Z2154,Z2154⟩,⟨(R Z3092 u58 58),Z6610,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z686,(R (R Z4112 u76 76) u120 120),(R Z7257 u82 82),Z686⟩,⟨(R u26 Z1395 26),(R Z4937 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2343 u111 111),(R Z5826 u103 103),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3234 63),Z6777,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4326,Z7588,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1516,Z5086,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6095,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z6899,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4350,Z7594,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1528,Z5095,Z1528,Z1528⟩,⟨(R u49 Z2551 49),Z6110,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3651,(R Z7040 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1070,(R Z4698 u120 120),Z7743,Z1070⟩,⟨(R u36 Z1832 36),(R Z5300 u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2798 102),Z6334,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,Z7161,(R u65 Z452 65)⟩,⟨(R u24 Z1198 24),(R Z4808 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u122 Z2170 122),Z5458,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3097 u58 58),Z6622,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z692,Z4128,(R Z7263 u82 82),Z692⟩,⟨Z1400,(R Z4945 u76 76),Z1400,Z1400⟩,⟨Z2354,(R Z5840 u120 120),Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z6785,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z6930,(R u65 Z29 65)⟩,⟨Z961,Z4464,Z7640,Z961⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5147,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6155,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3699,Z7070,(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R (R Z4739 u72 72) u76 76),Z7789,(R u24 Z1088 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5344 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2932 49),Z6451,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z3974 u72 72) u76 76),(R Z7186 u82 82),(R Z510 u90 90)⟩,⟨Z1280,(R Z4847 u72 72),Z1280,Z1280⟩,⟨Z2211,Z5606,Z2211,Z2211⟩,⟨Z3117,Z6695,Z3117,Z3117⟩⟩,⟨⟨Z714,(R Z4180 u120 120),Z7335,Z714⟩,⟨Z1427,(R Z4984 u76 76),Z1427,Z1427⟩,⟨Z2384,Z5971,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z6821,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,Z6974,(R u65 Z62 65)⟩,⟨(R u24 Z981 24),Z4530,Z7663,(R u24 Z981 24)⟩,⟨(R Z1656 u88 88),Z5201,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2695 u120 120),(R Z6202 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u102 Z291 102),Z3743,Z7114,(R u102 Z291 102)⟩,⟨(R Z1126 u88 88),(R Z4762 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2104,(R Z5370 u120 120),Z2104,Z2104⟩,⟨(R u122 Z3008 122),Z6514,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z581,(R (R Z4018 u72 72) u103 103),(R Z7223 u82 82),Z581⟩,⟨(R u26 Z1309 26),(R Z4887 u72 72),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2242,(R Z5685 u103 103),Z2242,Z2242⟩,⟨Z3175,Z6732,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),(R Z4244 u120 120),Z7429,(R u15 Z734 15)⟩,⟨Z1479,(R (R Z5031 u76 76) u103 103),Z1479,Z1479⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6019,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3325,Z6843,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z6998,(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4632 u103 103),Z7701,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u36 Z1770 36),Z5245,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),Z6255,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,Z7134,(R Z375 u40 40)⟩,⟨Z1181,(R Z4784 u72 72),Z1181,Z1181⟩,⟨Z2135,Z5432,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6570,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4064 u76 76),(R Z7243 u82 82),(R u79 Z646 79)⟩,⟨Z1376,(R Z4921 u76 76),Z1376,Z1376⟩,⟨Z2295,(R Z5740 u120 120),Z2295,Z2295⟩,⟨(R u122 Z3214 122),(R Z6753 u82 82),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z759 15),Z4296,Z7568,(R u15 Z759 15)⟩,⟨(R u26 Z1505 26),Z5058,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2531 113),Z6070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z6874,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R Z6905 u82 82),(R u1 Z12 1)⟩,⟨Z922,Z4366,Z7609,Z922⟩,⟨Z1535,Z5100,Z1535,Z1535⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6126,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u1 Z199 1),Z3661,(R Z7044 u82 82),(R u1 Z199 1)⟩,⟨Z1075,(R Z4721 u120 120),Z7756,Z1075⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5311 u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u63 Z2814 63),Z6342,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,Z3875,Z7167,Z472⟩,⟨(R u24 Z1202 24),(R Z4826 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u122 Z2174 122),Z5463,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨Z3105,Z6662,Z3105,Z3105⟩⟩,⟨⟨Z697,Z4142,(R Z7269 u82 82),Z697⟩,⟨Z1404,(R Z4950 u76 76),Z1404,Z1404⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5860 u120 120),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3250 127),Z6806,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,Z6937,(R u65 Z34 65)⟩,⟨Z966,(R Z4482 u103 103),Z7646,Z966⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6163,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3706,Z7096,Z247⟩,⟨(R u24 Z1092 24),(R (R Z4745 u72 72) u76 76),Z7837,(R u24 Z1092 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5349 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6459,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3982 u72 72),(R Z7193 u82 82),(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),(R Z4853 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2217,(R Z5640 u120 120),Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R Z6714 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z718,Z4190,Z7350,Z718⟩,⟨(R Z1442 u90 90),(R Z4990 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z5990,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6826,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,Z6979,(R u65 Z68 65)⟩,⟨Z985,(R Z4541 u120 120),Z7676,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5206,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6214 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z300,Z3749,Z7119,Z300⟩,⟨(R u24 Z1130 24),(R Z4768 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z5395 u103 103),Z2109,Z2109⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6534,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨Z587,(R Z4028 u72 72),(R Z7228 u82 82),Z587⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z4895 u72 72) u120 120),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u36 Z2250 36),(R Z5699 u120 120),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3191,Z6738,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z742 79),Z4262,Z7442,(R u79 Z742 79)⟩,⟨Z1491,(R Z5036 u76 76),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6031,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z6848,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7007,Z141⟩,⟨Z1023,Z4650,Z7709,Z1023⟩,⟨Z1783,(R Z5260 u103 103),Z1783,Z1783⟩,⟨Z2750,Z6275,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z415 1),Z3828,Z7140,(R u1 Z415 1)⟩,⟨(R u24 Z1186 24),(R (R Z4791 u72 72) u103 103),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2140,(R Z5440 u120 120),Z2140,Z2140⟩,⟨(R u127 Z3062 127),Z6583,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4080 u76 76),(R Z7248 u82 82),(R u79 Z657 79)⟩,⟨Z1383,(R Z4926 u76 76),Z1383,Z1383⟩,⟨Z2327,(R Z5750 u120 120),Z2327,Z2327⟩,⟨(R u122 Z3220 122),(R Z6760 u82 82),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4304 u120 120),Z7574,(R u15 Z764 15)⟩,⟨Z1509,(R Z5070 u120 120),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z6082,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z6879,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z6909 u82 82),(R u65 Z21 65)⟩,⟨Z940,(R Z4438 u103 103),Z7627,Z940⟩,⟨Z1542,Z5127,Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6135,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3668,(R Z7049 u82 82),(R u1 Z212 1)⟩,⟨(R u24 Z1079 24),(R Z4726 u120 120),Z7763,(R u24 Z1079 24)⟩,⟨(R Z1894 u38 38),Z5316,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6411,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z478 26),Z3879,(R Z7176 u82 82),(R u26 Z478 26)⟩,⟨Z1235,(R Z4832 u72 72),Z1235,Z1235⟩,⟨(R u122 Z2178 122),Z5493,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z3109 122),Z6675,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z705,(R Z4158 u103 103),(R Z7285 u82 82),Z705⟩,⟨(R u26 Z1408 26),(R Z4955 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 Z2375 112),(R Z5872 u120 120),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z6959,(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z4494,Z7650,(R u24 Z971 24)⟩,⟨(R u24 Z1617 24),(R Z5190 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u36 Z2664 36),(R Z6186 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3719,Z7104,(R Z270 u38 38)⟩,⟨Z1096,(R (R Z4750 u72 72) u76 76),Z7846,Z1096⟩,⟨(R u102 Z1969 102),(R Z5355 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2956 113),Z6479,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3990 u72 72),(R Z7199 u82 82),(R u79 Z550 79)⟩,⟨(R u26 Z1291 26),(R Z4858 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2224,(R Z5651 u120 120),Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z6720,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z722,Z4204,Z7365,Z722⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z4999 u76 76) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u102 Z2392 102),Z5998,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6831,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,Z6984,(R u1 Z91 1)⟩,⟨(R u24 Z989 24),Z4546,Z7682,(R u24 Z989 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5211,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6221 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7124,(R u15 Z320 15)⟩,⟨Z1167,(R Z4773 u72 72),Z1167,Z1167⟩,⟨Z2115,(R Z5405 u120 120),Z2115,Z2115⟩,⟨(R u63 Z3019 63),Z6547,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z591,(R Z4042 u72 72),(R Z7233 u82 82),Z591⟩,⟨Z1362,(R Z4903 u72 72),Z1362,Z1362⟩,⟨(R u36 Z2257 36),Z5707,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3200 u58 58),Z6743,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z747 79),Z4270,Z7456,(R u79 Z747 79)⟩,⟨Z1495,(R Z5045 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2519 49),Z6042,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3637,Z7027,Z158⟩,⟨Z1046,Z4668,Z7725,Z1046⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5265 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2777 u38 38),Z6286,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,Z7146,(R u65 Z434 65)⟩,⟨(R u24 Z1190 24),(R (R Z4796 u72 72) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2147,Z5447,Z2147,Z2147⟩,⟨Z3079,Z6594,Z3079,Z3079⟩⟩,⟨⟨Z669,(R Z4100 u76 76),(R Z7253 u82 82),Z669⟩,⟨Z1392,(R (R Z4934 u76 76) u120 120),Z1392,Z1392⟩,⟨Z2340,(R (R Z5820 u103 103) u120 120),Z2340,Z2340⟩,⟨Z3227,Z6768,Z3227,Z3227⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4312,Z7583,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u26 Z1513 26),Z5077,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2539 113),Z6090,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3439,Z6890,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z6914 u82 82),(R u65 Z25 65)⟩,⟨Z950,Z4448,Z7634,Z950⟩,⟨(R Z1549 u90 90),Z5137,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2621 113),Z6147,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7057,(R u65 Z226 65)⟩,⟨Z1083,(R (R Z4734 u72 72) u76 76),Z7783,Z1083⟩,⟨(R Z1923 u103 103),(R Z5324 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u24 Z2872 24),Z6430,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3883,(R Z7182 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1242 26),(R Z4837 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2184,(R Z5507 u120 120),Z2184,Z2184⟩,⟨(R u122 Z3113 122),Z6683,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z709,Z4166,Z7296,Z709⟩,⟨Z1412,(R Z4964 u76 76),Z1412,Z1412⟩,⟨Z2380,Z5959,Z2380,Z2380⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6816,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z6969,(R u1 Z42 1)⟩,⟨(R u24 Z976 24),Z4510,Z7656,(R u24 Z976 24)⟩,⟨Z1645,Z5195,Z1645,Z1645⟩,⟨Z2669,(R Z6194 u82 82),Z2669,Z2669⟩⟩,⟨⟨Z281,Z3733,Z7109,Z281⟩,⟨Z1122,(R Z4755 u72 72),Z1122,Z1122⟩,⟨(R Z2002 u40 40),(R Z5365 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z2997 122),Z6495,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4002 u72 72),(R Z7217 u82 82),(R u79 Z557 79)⟩,⟨(R u26 Z1299 26),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2237 u111 111),Z5657,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3163 127),Z6727,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4228,Z7412,(R u15 Z728 15)⟩,⟨Z1469,(R (R Z5009 u76 76) u120 120),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6011,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z6836,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z6992,(R u65 Z116 65)⟩,⟨Z1006,(R Z4622 u103 103),Z7693,Z1006⟩,⟨(R Z1737 u38 38),Z5221,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),Z6234,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3797,Z7129,(R u24 Z356 24)⟩,⟨(R Z1176 u88 88),(R Z4779 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,(R Z5415 u120 120),Z2128,Z2128⟩,⟨Z3042,Z6558,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z630 15),(R Z4052 u76 76),(R Z7238 u82 82),(R u15 Z630 15)⟩,⟨Z1369,(R Z4910 u76 76),Z1369,Z1369⟩,⟨Z2271,(R (R Z5729 u103 103) u120 120),Z2271,Z2271⟩,⟨(R u122 Z3208 122),(R Z6748 u82 82),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z752 79),Z4286,Z7480,(R u79 Z752 79)⟩,⟨Z1500,(R (R Z5054 u76 76) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6058,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z6861,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3644,Z7032,Z162⟩,⟨Z1053,(R Z4682 u120 120),Z7733,Z1053⟩,⟨(R u36 Z1822 36),(R (R Z5289 u103 103) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2788,Z6311,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7150,(R u65 Z446 65)⟩,⟨(R u24 Z1194 24),(R Z4801 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2159 u58 58),Z5452,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3093 u58 58),Z6611,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z688,(R Z4116 u76 76),(R Z7259 u82 82),Z688⟩,⟨(R u26 Z1396 26),(R Z4939 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2344 u111 111),(R (R Z5829 u103 103) u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3235 63),Z6781,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4328,Z7589,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u26 Z1517 26),Z5087,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2544 49),(R Z6102 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z6901 u82 82),(R u1 Z6 1)⟩,⟨(R u26 Z875 26),(R Z4358 u120 120),Z7595,(R u26 Z875 26)⟩,⟨Z1529,Z5096,Z1529,Z1529⟩,⟨(R u113 Z2568 113),Z6118,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3652,(R Z7041 u82 82),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1071,(R Z4700 u120 120),Z7745,Z1071⟩,⟨(R u36 Z1833 36),Z5301,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2799 102),Z6335,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z455,Z3868,Z7163,Z455⟩,⟨(R u24 Z1199 24),(R (R Z4810 u72 72) u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2171,Z5459,Z2171,Z2171⟩,⟨(R u122 Z3099 122),Z6623,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z694,Z4130,(R Z7266 u82 82),Z694⟩,⟨Z1401,(R Z4946 u76 76),Z1401,Z1401⟩,⟨Z2355,Z5841,Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z6788,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z6934,(R u65 Z30 65)⟩,⟨Z962,Z4468,Z7641,Z962⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5167 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6158,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3701,Z7071,(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),(R (R Z4740 u72 72) u76 76),Z7791,(R u24 Z1089 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5345,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6454,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z3976 u72 72) u76 76),(R Z7190 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R Z4848 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R (R Z5629 u103 103) u120 120),Z2212,Z2212⟩,⟨Z3122,Z6702,Z3122,Z3122⟩⟩,⟨⟨Z715,Z4184,Z7338,Z715⟩,⟨Z1429,(R Z4985 u76 76),Z1429,Z1429⟩,⟨(R u112 (R u102 Z2385 102) 112),Z5979,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u63 Z3271 63),Z6823,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,Z6976,(R u65 Z63 65)⟩,⟨(R u24 Z982 24),Z4532,Z7665,(R u24 Z982 24)⟩,⟨(R Z1657 u88 88),Z5202,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6203 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),Z3745,Z7115,(R u102 Z292 102)⟩,⟨(R Z1127 u82 82),(R (R Z4765 u72 72) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2105,Z5371,Z2105,Z2105⟩,⟨(R u122 Z3012 122),Z6515,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z584,(R (R Z4020 u72 72) u103 103),(R Z7224 u82 82),Z584⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z4891 u72 72) u120 120),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u36 Z2244 36),(R Z5690 u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3177,Z6735,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),Z4248,Z7431,(R u15 Z735 15)⟩,⟨Z1480,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1480,Z1480⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6022,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3326,Z6844,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z6999,(R u65 Z128 65)⟩,⟨(R Z1020 u82 82),(R (R Z4640 u103 103) u120 120),Z7702,(R Z1020 u82 82)⟩,⟨(R u36 Z1771 36),Z5247,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2743 113),Z6259,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z406,Z3816,Z7135,Z406⟩,⟨(R u24 Z1183 24),(R Z4786 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2136,Z5436,Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z6571,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4072 u76 76),(R Z7244 u82 82),(R u79 Z647 79)⟩,⟨Z1377,(R Z4922 u76 76),Z1377,Z1377⟩,⟨Z2300,Z5741,Z2300,Z2300⟩,⟨(R u122 Z3215 122),(R Z6754 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4301 u120 120),Z7569,(R u15 Z760 15)⟩,⟨(R u26 Z1506 26),Z5061,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2532 113),Z6071,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z6875,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z6906 u82 82),(R u1 Z18 1)⟩,⟨Z936,Z4422,Z7620,Z936⟩,⟨Z1536,Z5101,Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6127,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3663,(R Z7045 u82 82),(R u1 Z200 1)⟩,⟨Z1076,(R Z4722 u120 120),Z7759,Z1076⟩,⟨Z1871,Z5312,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6402,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u26 Z473 26),Z3876,Z7168,(R u26 Z473 26)⟩,⟨(R u24 Z1203 24),(R Z4827 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2175,(R Z5486 u103 103),Z2175,Z2175⟩,⟨Z3106,Z6663,Z3106,Z3106⟩⟩,⟨⟨Z702,Z4144,(R Z7279 u82 82),Z702⟩,⟨(R u26 Z1405 26),(R Z4951 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5861 u120 120),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3252 127),Z6808,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z6941,Z35⟩,⟨Z967,(R Z4484 u103 103),Z7647,Z967⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5180 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6170 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z249,Z3710,Z7097,Z249⟩,⟨Z1093,(R (R Z4746 u72 72) u76 76),Z7840,Z1093⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5350,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2952 113),Z6463,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3984 u72 72),(R Z7194 u82 82),(R u15 Z524 15)⟩,⟨Z1287,(R Z4854 u72 72),Z1287,Z1287⟩,⟨Z2218,Z5641,Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z6716,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z719,Z4192,Z7351,Z719⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4991 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z5991,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3294 127),Z6827,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z6980,(R u65 Z70 65)⟩,⟨Z986,(R Z4542 u120 120),Z7678,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5207,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6215 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3756,Z7120,(R u15 Z308 15)⟩,⟨(R u24 Z1135 24),(R Z4769 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2110,Z5397,Z2110,Z2110⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6535,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z588,(R Z4032 u72 72),(R Z7229 u82 82),Z588⟩,⟨Z1341,(R Z4896 u72 72),Z1341,Z1341⟩,⟨(R u36 Z2251 36),Z5700,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3197,Z6739,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),Z4264,Z7444,(R u79 Z743 79)⟩,⟨Z1492,(R (R Z5039 u76 76) u120 120),Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R Z6034 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7011,Z146⟩,⟨Z1025,Z4652,Z7720,Z1025⟩,⟨Z1791,Z5261,Z1791,Z1791⟩,⟨Z2753,Z6279,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z423 1),Z3829,Z7141,(R u1 Z423 1)⟩,⟨(R u24 Z1187 24),(R Z4792 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2141,Z5441,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6587,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4092 u76 76) u103 103),(R Z7249 u82 82),(R u79 Z658 79)⟩,⟨Z1388,(R (R Z4929 u76 76) u103 103),Z1388,Z1388⟩,⟨Z2328,(R Z5751 u120 120),Z2328,Z2328⟩,⟨(R u122 Z3221 122),(R Z6761 u82 82),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z766 15),Z4306,Z7575,(R u15 Z766 15)⟩,⟨Z1510,Z5071,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6083,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z6881,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z6911 u82 82),(R u65 Z22 65)⟩,⟨Z941,(R Z4440 u103 103),Z7628,Z941⟩,⟨Z1546,Z5131,Z1546,Z1546⟩,⟨(R u49 Z2598 49),Z6137,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R Z7050 u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R Z4728 u120 120),Z7766,(R u24 Z1080 24)⟩,⟨(R Z1896 u38 38),Z5320,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6414,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z481,Z3880,(R Z7177 u82 82),Z481⟩,⟨(R u26 Z1236 26),(R Z4833 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u122 Z2179 122),(R Z5496 u120 120),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3110 122),Z6677,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z706,(R Z4160 u103 103),(R Z7287 u82 82),Z706⟩,⟨(R u26 Z1409 26),(R Z4959 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z5954,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3257 127),Z6813,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z6960,(R u1 Z39 1)⟩,⟨Z973,Z4496,Z7652,Z973⟩,⟨(R u24 Z1623 24),(R Z5191 u120 120),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2665,(R Z6189 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R Z271 u38 38),Z3721,Z7105,(R Z271 u38 38)⟩,⟨Z1110,(R Z4751 u72 72),Z7849,Z1110⟩,⟨(R u102 Z1975 102),(R Z5360 u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2958 113),Z6482,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3992 u72 72),(R Z7200 u82 82),(R u79 Z551 79)⟩,⟨(R u26 Z1293 26),(R (R Z4876 u72 72) u103 103),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2225,Z5652,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z6721,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z723,Z4208,Z7368,Z723⟩,⟨Z1447,(R Z5000 u76 76),Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z5999,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,Z6833,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,Z6987,(R u1 Z92 1)⟩,⟨Z990,Z4548,Z7683,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5215,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6222 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7125,(R u79 Z340 79)⟩,⟨Z1168,(R (R Z4776 u72 72) u103 103),Z1168,Z1168⟩,⟨Z2116,Z5406,Z2116,Z2116⟩,⟨(R u63 Z3024 63),Z6551,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4044 u72 72),(R Z7234 u82 82),Z618⟩,⟨Z1363,(R Z4904 u76 76),Z1363,Z1363⟩,⟨Z2258,(R Z5725 u103 103),Z2258,Z2258⟩,⟨Z3201,Z6744,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),Z4272,Z7458,(R u79 Z748 79)⟩,⟨Z1496,(R Z5046 u76 76),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6050,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,Z6854,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3639,Z7028,(R u36 Z159 36)⟩,⟨Z1048,Z4670,Z7727,Z1048⟩,⟨(R Z1817 u103 103),Z5266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2778 u38 38),Z6287,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,Z7147,(R u65 Z437 65)⟩,⟨(R u24 Z1191 24),(R Z4797 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2149,Z5448,Z2149,Z2149⟩,⟨Z3088,Z6595,Z3088,Z3088⟩⟩,⟨⟨Z671,(R Z4104 u76 76),(R Z7254 u82 82),Z671⟩,⟨Z1393,(R Z4935 u76 76),Z1393,Z1393⟩,⟨Z2341,(R Z5823 u103 103),Z2341,Z2341⟩,⟨(R u63 Z3232 63),Z6774,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4318,Z7585,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1514,Z5081,Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3445,Z6891,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z6915 u82 82),(R u65 Z26 65)⟩,⟨Z951,Z4450,Z7635,Z951⟩,⟨(R Z1551 u90 90),Z5141,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2622 113),Z6150,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,Z7058,(R u65 Z227 65)⟩,⟨Z1085,(R (R Z4735 u72 72) u76 76),Z7784,Z1085⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5325,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u24 Z2874 24),Z6434,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z507 u76 76),Z3884,(R Z7183 u82 82),(R Z507 u76 76)⟩,⟨Z1261,(R Z4838 u72 72),Z1261,Z1261⟩,⟨Z2189,Z5508,Z2189,Z2189⟩,⟨Z3114,Z6690,Z3114,Z3114⟩⟩,⟨⟨Z710,Z4168,Z7321,Z710⟩,⟨Z1413,(R Z4965 u76 76),Z1413,Z1413⟩,⟨Z2381,(R Z5962 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3265 63),Z6818,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,Z6971,(R u1 Z43 1)⟩,⟨(R u24 Z977 24),Z4512,Z7657,(R u24 Z977 24)⟩,⟨(R Z1653 u88 88),Z5196,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2682,(R Z6195 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u102 Z282 102),Z3735,Z7110,(R u102 Z282 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4756 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u122 Z3002 122),Z6499,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4004 u72 72),(R Z7218 u82 82),(R Z562 u76 76)⟩,⟨(R u26 Z1300 26),(R (R Z4881 u72 72) u103 103),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2238 u111 111),(R Z5660 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3164 127),Z6728,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4230,Z7413,(R u15 Z730 15)⟩,⟨Z1470,(R Z5010 u76 76),Z1470,Z1470⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6014,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3321,Z6837,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z6993,(R u65 Z117 65)⟩,⟨Z1016,(R Z4624 u103 103),Z7694,Z1016⟩,⟨(R u102 Z1756 102),Z5236,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2732 113),Z6242,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3800,Z7131,(R u24 Z359 24)⟩,⟨(R Z1177 u88 88),(R (R Z4781 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,(R Z5416 u120 120),Z2130,Z2130⟩,⟨(R u127 Z3045 127),Z6559,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4058 u76 76),(R Z7239 u82 82),(R u15 Z634 15)⟩,⟨Z1370,(R (R Z4918 u76 76) u120 120),Z1370,Z1370⟩,⟨(R u112 Z2274 112),(R Z5730 u103 103),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 Z3209 122),(R Z6749 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z754 79),Z4288,Z7481,(R u79 Z754 79)⟩,⟨(R u26 Z1501 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2528 113),Z6062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z6869,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3645,Z7034,(R (R Z188 u72 72) u76 76)⟩,⟨Z1058,(R Z4684 u120 120),Z7736,Z1058⟩,⟨(R u36 Z1826 36),(R Z5290 u103 103),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2789 102),Z6314,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,Z7158,(R u65 Z447 65)⟩,⟨(R u24 Z1195 24),(R Z4802 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u122 Z2165 122),Z5453,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3094 u58 58),Z6615,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z689,(R Z4120 u76 76),(R Z7260 u82 82),Z689⟩,⟨(R u26 Z1397 26),(R Z4940 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2345 u111 111),(R Z5831 u103 103),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3237 63),Z6782,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4342,Z7591,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u26 Z1518 26),Z5089,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2545 49),(R Z6103 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,Z6896,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z6902 u82 82),(R u1 Z8 1)⟩,⟨Z887,(R Z4360 u120 120),Z7600,Z887⟩,⟨Z1530,Z5097,Z1530,Z1530⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6119,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3656,(R Z7042 u82 82),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1072,Z4704,Z7754,Z1072⟩,⟨(R u36 Z1834 36),(R Z5304 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2801 u120 120),Z6338,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z459,Z3873,Z7164,Z459⟩,⟨(R u24 Z1200 24),(R Z4811 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u122 Z2172 122),(R Z5461 u120 120),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3100 122),Z6654,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z695,Z4138,(R Z7267 u82 82),Z695⟩,⟨Z1402,(R Z4947 u76 76),Z1402,Z1402⟩,⟨Z2358,(R Z5850 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6790,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z6935,(R u65 Z31 65)⟩,⟨Z964,Z4470,Z7643,Z964⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5169 u103 103) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6159,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7072,(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z4743 u72 72) u76 76) u103 103),Z7792,(R u24 Z1090 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5346,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6455,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z512,(R Z3978 u72 72),(R Z7191 u82 82),Z512⟩,⟨(R Z1283 u90 90),(R (R Z4851 u72 72) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,(R Z5630 u103 103),Z2214,Z2214⟩,⟨Z3124,Z6703,Z3124,Z3124⟩⟩,⟨⟨Z716,Z4186,Z7339,Z716⟩,⟨Z1438,(R (R Z4988 u76 76) u120 120),Z1438,Z1438⟩,⟨(R u112 Z2386 112),Z5983,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3273 63),Z6824,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z6977,(R u65 Z65 65)⟩,⟨(R u24 Z983 24),Z4534,Z7673,(R u24 Z983 24)⟩,⟨Z1659,Z5203,Z1659,Z1659⟩,⟨(R Z2697 u100 100),(R Z6210 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z293 102),Z3746,Z7116,(R u102 Z293 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4766 u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2107,Z5372,Z2107,Z2107⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6518,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z585,(R Z4024 u72 72),(R Z7225 u82 82),Z585⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4892 u72 72),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2245,(R Z5695 u120 120),Z2245,Z2245⟩,⟨Z3185,Z6736,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z737 15),Z4252,Z7432,(R u15 Z737 15)⟩,⟨Z1481,(R (R Z5034 u76 76) u103 103),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6845,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7004,(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),(R Z4644 u103 103),Z7703,(R Z1021 u88 88)⟩,⟨(R u36 Z1772 36),Z5251,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2744 113),Z6262,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3817,Z7137,(R u1 Z411 1)⟩,⟨(R u24 Z1184 24),(R Z4787 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2137,Z5437,Z2137,Z2137⟩,⟨(R u127 Z3057 127),Z6579,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4076 u76 76),(R Z7245 u82 82),(R u79 Z648 79)⟩,⟨Z1381,(R Z4924 u76 76),Z1381,Z1381⟩,⟨Z2315,(R Z5744 u120 120),Z2315,Z2315⟩,⟨(R u122 Z3216 122),(R Z6755 u82 82),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4302 u120 120),Z7570,(R u15 Z761 15)⟩,⟨(R u26 Z1507 26),Z5062,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z6876,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z6907 u82 82),(R u65 Z19 65)⟩,⟨Z938,Z4424,Z7624,Z938⟩,⟨Z1540,(R Z5124 u120 120),Z1540,Z1540⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6130,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R Z7047 u82 82),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),(R Z4723 u120 120),Z7760,(R u24 Z1077 24)⟩,⟨(R Z1892 u38 38),Z5314,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z6406,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z474,Z3877,Z7170,Z474⟩,⟨(R u24 Z1204 24),(R (R Z4830 u72 72) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u122 Z2176 122),(R Z5491 u120 120),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3107,Z6667,Z3107,Z3107⟩⟩,⟨⟨Z703,Z4146,(R Z7280 u82 82),Z703⟩,⟨(R u26 Z1406 26),(R Z4953 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5866 u120 120),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3253 127),Z6809,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z6943,(R u1 Z36 1)⟩,⟨Z969,Z4486,Z7648,Z969⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5181,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6174 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z259,Z3716,Z7098,Z259⟩,⟨Z1094,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7843,Z1094⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5351,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2953 113),Z6470,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z529 15),(R Z3986 u72 72),(R Z7197 u82 82),(R u15 Z529 15)⟩,⟨(R u26 Z1289 26),(R (R Z4856 u72 72) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2219,(R Z5644 u120 120),Z2219,Z2219⟩,⟨(R u63 Z3140 63),Z6718,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z720,Z4194,Z7359,Z720⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z4994 u76 76) u103 103),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2390 112),Z5994,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6829,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3574,Z6982,(R Z87 u82 82)⟩,⟨(R u24 Z987 24),(R Z4543 u120 120),Z7679,(R u24 Z987 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5209,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6218 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,Z7122,(R u15 Z309 15)⟩,⟨(R u24 Z1136 24),(R Z4771 u72 72),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2112,(R Z5400 u120 120),Z2112,Z2112⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6538,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z589,(R (R Z4038 u72 72) u120 120),(R Z7230 u82 82),Z589⟩,⟨Z1343,(R (R Z4901 u72 72) u120 120),Z1343,Z1343⟩,⟨Z2252,(R Z5705 u120 120),Z2252,Z2252⟩,⟨(R Z3198 u58 58),Z6740,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z744 79),Z4266,Z7450,(R u79 Z744 79)⟩,⟨Z1493,(R Z5040 u76 76),Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R Z6035 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z6851,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3632,Z7013,(R u36 Z148 36)⟩,⟨Z1044,(R Z4662 u120 120),Z7723,Z1044⟩,⟨(R (R Z1812 u100 100) u103 103),Z5262,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2768,Z6282,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z424 1),Z3830,Z7142,(R u1 Z424 1)⟩,⟨(R u24 Z1188 24),(R Z4793 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2143,Z5442,Z2143,Z2143⟩,⟨Z3068,Z6590,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),(R Z4096 u76 76),(R Z7251 u82 82),(R u79 Z659 79)⟩,⟨Z1389,(R Z4930 u76 76),Z1389,Z1389⟩,⟨Z2338,Z5752,Z2338,Z2338⟩,⟨(R u122 Z3222 122),(R Z6762 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z784 u48 48),Z4308,Z7576,(R Z784 u48 48)⟩,⟨(R u26 Z1511 26),Z5073,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2537 113),Z6086,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,(R Z6884 u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z6912 u82 82),(R u65 Z23 65)⟩,⟨Z948,Z4442,Z7630,Z948⟩,⟨(R Z1547 u90 90),(R Z5135 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2608 49),Z6139,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R Z7051 u82 82),(R u65 Z221 65)⟩,⟨Z1081,Z4732,Z7771,Z1081⟩,⟨Z1897,Z5321,Z1897,Z1897⟩,⟨Z2860,Z6415,Z2860,Z2860⟩⟩,⟨⟨Z492,Z3881,(R Z7178 u82 82),Z492⟩,⟨(R u26 Z1238 26),(R (R Z4835 u72 72) u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u122 Z2181 122),(R Z5500 u120 120),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3111 122),Z6679,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z707,Z4162,(R Z7288 u82 82),Z707⟩,⟨(R u26 Z1410 26),(R Z4960 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2377 112),Z5955,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3259 127),Z6814,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z6961,(R u1 Z40 1)⟩,⟨Z974,(R Z4502 u120 120),Z7654,Z974⟩,⟨Z1629,Z5192,Z1629,Z1629⟩,⟨(R u36 Z2666 36),(R Z6190 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3722,Z7107,(R Z272 u38 38)⟩,⟨Z1111,(R Z4752 u72 72),Z1111,Z1111⟩,⟨(R Z1998 u40 40),Z5361,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u122 Z2992 122),Z6483,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3998 u72 72),(R Z7215 u82 82),(R u79 Z555 79)⟩,⟨(R u26 Z1294 26),(R (R Z4877 u72 72) u103 103),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2230,(R Z5655 u103 103),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6722,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4210,Z7389,(R u15 Z726 15)⟩,⟨Z1452,(R Z5005 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z6834,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z6989,(R u1 Z104 1)⟩,⟨Z1004,Z4550,Z7688,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5219 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6223 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3794,Z7126,(R u79 Z343 79)⟩,⟨Z1171,(R Z4777 u72 72),Z1171,Z1171⟩,⟨Z2121,(R Z5409 u120 120),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6554,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4046 u72 72),(R Z7235 u82 82),(R u15 Z621 15)⟩,⟨Z1364,(R Z4905 u76 76),Z1364,Z1364⟩,⟨(R u36 Z2262 36),(R Z5726 u103 103),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3202 u58 58),Z6745,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4282 u103 103),Z7459,(R u79 Z749 79)⟩,⟨Z1497,(R (R Z5048 u76 76) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6051,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3641,Z7029,(R u36 Z160 36)⟩,⟨Z1051,Z4674,Z7728,Z1051⟩,⟨(R u36 Z1820 36),Z5267,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2779 u38 38),Z6298,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,Z7148,(R u65 Z440 65)⟩,⟨(R u24 Z1192 24),(R Z4798 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2151,Z5449,Z2151,Z2151⟩,⟨Z3091,Z6607,Z3091,Z3091⟩⟩,⟨⟨Z680,(R (R Z4110 u76 76) u120 120),(R Z7255 u82 82),Z680⟩,⟨Z1394,(R Z4936 u76 76),Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R (R Z5825 u103 103) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3233 63),Z6776,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4322,Z7586,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1515,(R Z5085 u120 120),Z1515,Z1515⟩,⟨Z2541,Z6094,Z2541,Z2541⟩,⟨Z3451,Z6892,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z6921,(R u65 Z27 65)⟩,⟨Z952,(R Z4458 u120 120),Z7638,Z952⟩,⟨(R Z1552 u90 90),(R Z5145 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2623 113),Z6151,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,Z7060,(R u65 Z232 65)⟩,⟨Z1086,(R (R Z4736 u72 72) u76 76),Z7787,Z1086⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5326,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2880 u40 40),Z6438,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3885,(R Z7184 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1273,(R Z4842 u72 72),Z1273,Z1273⟩,⟨Z2191,Z5601,Z2191,Z2191⟩,⟨Z3115,Z6691,Z3115,Z3115⟩⟩,⟨⟨Z711,Z4170,Z7322,Z711⟩,⟨Z1414,(R Z4980 u76 76),Z1414,Z1414⟩,⟨(R u102 Z2382 102),(R Z5963 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),Z6819,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,Z6972,(R u1 Z44 1)⟩,⟨Z979,(R Z4524 u103 103),Z7661,Z979⟩,⟨(R Z1654 u88 88),Z5197,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2688,(R Z6198 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u102 Z283 102),Z3739,Z7112,(R u102 Z283 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4757 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2084,Z5367,Z2084,Z2084⟩,⟨(R u122 Z3003 122),Z6502,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z579,(R Z4006 u72 72),(R Z7219 u82 82),Z579⟩,⟨(R u26 Z1302 26),(R (R Z4882 u72 72) u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2240 u111 111),Z5661,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3165 127),Z6729,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4236,Z7424,(R u15 Z731 15)⟩,⟨Z1471,(R Z5011 u76 76),Z1471,Z1471⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6015,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3322,Z6839,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z6995,(R u65 Z118 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4626 u103 103),Z7695,(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1762 u100 100),Z5240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2733 113),Z6246,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3810,Z7132,(R u24 Z365 24)⟩,⟨(R Z1179 u88 88),(R Z4782 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,Z5417,Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z6562,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z643,(R Z4060 u76 76),(R Z7240 u82 82),Z643⟩,⟨Z1371,(R Z4919 u76 76),Z1371,Z1371⟩,⟨(R u112 Z2280 112),(R Z5735 u120 120),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3210 122),(R Z6751 u82 82),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4290,Z7486,(R (R u79 Z757 79) u111 111)⟩,⟨Z1503,(R Z5056 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z6063,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,Z6870,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3647,(R Z7037 u82 82),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1063,Z4688,Z7738,Z1063⟩,⟨(R u36 Z1827 36),(R Z5295 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2796 102),Z6315,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,Z7159,(R u65 Z449 65)⟩,⟨(R u24 Z1196 24),(R Z4806 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2166,(R Z5456 u103 103),Z2166,Z2166⟩,⟨(R Z3095 u58 58),Z6618,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z690,Z4124,(R Z7261 u82 82),Z690⟩,⟨(R u26 Z1398 26),(R Z4941 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2347 u111 111),(R (R Z5835 u103 103) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3239 63),Z6783,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4344,Z7592,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u26 Z1519 26),Z5090,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),Z6106,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39988 ok39988)
