import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s18055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495497772) (lf 57349) (lf 57349)) (node (lf 35738222026781) (lf 129755190755384) (lf 35738222026781) (lf 35738222026781)) (lf 6778560549) (lf 3342667)) (node (node (lf 1237015) (lf 1116994970222854202) (lf 1237015) (lf 1237015)) (node (lf 1035945575865442498) (lf 81366276538380) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 68727597867061) (lf 100060054863916)) (node (node (lf 532513) (lf 1117010363386036310) (lf 532513) (lf 532513)) (node (lf 925775) (lf 81369766494228) (lf 925775) (lf 925775)) (lf 68726792364093) (lf 7516553240)) (node (node (lf 33538661834773) (lf 14965997604) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 7231970447087142141994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 85769423519772))) (node (node (node (lf 2617368583) (lf 4832362542) (lf 2617368583) (lf 2617368583)) (node (lf 68723570745373) (lf 945863686705791044) (lf 68723570745373) (lf 68723570745373)) (lf 13282196222757368004680) (lf 3473761)) (node (node (lf 1269787) (lf 981896874993221696) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 93461307244556) (lf 120410416455883) (lf 120410416455883)) (lf 139104664461493) (lf 98966985834548)) (node (node (lf 56628540137479) (lf 107764957872140) (lf 56628540137479) (lf 56628540137479)) (node (lf 8929206034056095482002) (lf 9003001981259928535060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104127525053) (lf 100060390408216)) (node (node (lf 134702859460787) (lf 122609640030246) (lf 134702859460787) (lf 134702859460787)) (node (lf 139103053766861) (lf 1098976173398753330) (lf 139103053766861) (lf 139103053766861)) (lf 3227941) (lf 9297996768450533867548))) (node (node (node (lf 9887797112474035109892) (lf 1135006070465888308) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564859) (lf 1099000917913403462) (lf 1564859) (lf 1564859)) (lf 110016824868412175078228012) (lf 3482023)) (node (node (lf 33537050976269) (lf 981897974504865864) (lf 33537050976269) (lf 33537050976269)) (node (lf 42336231399437) (lf 134148203675660) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 7516741696)) (node (node (lf 59926403964941) (lf 122605478920212) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106587207) (lf 1098976173398310948) (lf 48934106587207) (lf 48934106587207)) (lf 2056415) (lf 136347495432216)) (node (node (lf 135252682399894) (lf 1004413778987139114) (lf 135252682399894) (lf 135252682399894)) (node (lf 942181) (lf 120952453791800) (lf 942181) (lf 942181)) (lf 3195187) (lf 1116978477548830748))) (node (node (node (lf 14161207443) (lf 1116992771199598646) (lf 14161207443) (lf 14161207443)) (node (lf 11953940561512800755778) (lf 120959097602136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7584194665) (lf 3383707)) (node (node (lf 270359) (lf 9298086866831360507980) (lf 270359) (lf 270359)) (node (lf 130306960629963) (lf 846758097832935444) (lf 130306960629963) (lf 130306960629963)) (lf 8389615707) (lf 810733698323546136)) (node (node (lf 92487031319405306755432466) (lf 1098983322371915796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973401625) (lf 129749620555812) (lf 5973401625) (lf 5973401625)) (lf 8657969217) (lf 113257214492696)) (node (node (lf 94902964506261946789871642) (lf 122607492595762) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 891820485338775620) (lf 1990891) (lf 1990891)) (lf 3506497) (lf 1135007169977434156)))) (node (node (node (node (lf 548871) (lf 1117004865827602476) (lf 548871) (lf 548871)) (node (lf 33539064438813) (lf 882810542942093372) (lf 33539064438813) (lf 33539064438813)) (lf 134156258156740) (lf 3293523)) (node (node (lf 12282159251) (lf 1135009369000837178) (lf 12282159251) (lf 12282159251)) (node (lf 5973286983) (lf 81369766199308) (lf 5973286983) (lf 5973286983)) (lf 13724936101522781798452) (lf 13086818348)) (node (node (lf 352291) (lf 14966128703) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1098959680723943444) (lf 1728595) (lf 1728595)) (lf 114852675792886373586534460) (lf 7516569624)) (node (node (lf 64324987412501) (lf 129755190755364) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869901) (lf 9002857878166480322602) (lf 6241869901) (lf 6241869901)) (lf 3326229) (lf 810733699129049116))) (node (node (node (lf 4765048839) (lf 112157702848558) (lf 4765048839) (lf 4765048839)) (node (lf 139100905971869) (lf 1004423676336767044) (lf 139100905971869) (lf 139100905971869)) (lf 7181262891) (lf 3195235)) (node (node (lf 10537361555) (lf 113257214492736) (lf 10537361555) (lf 10537361555)) (node (lf 120410416439435) (lf 882798990016725004) (lf 120410416439435) (lf 120410416439435)) (lf 8121147479) (lf 100066497462326)) (node (node (lf 58827831894059) (lf 122609640030220) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400389) (lf 129749620146212) (lf 16443400389) (lf 16443400389)) (lf 9445872513899808129212) (lf 100063074762776)) (node (node (lf 134153036538034) (lf 122610311200806) (lf 134153036538034) (lf 134153036538034)) (node (lf 14832738461) (lf 103361072824376) (lf 14832738461) (lf 14832738461)) (lf 3162407) (lf 1134992876326354972))) (node (node (node (lf 3154239495) (lf 1116991671688036404) (lf 3154239495) (lf 3154239495)) (node (lf 96718788228421268288241696) (lf 1004423676739420234) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1135037413930598604) (lf 3342709)) (node (node (lf 85835946946058649289785356) (lf 981902372551442504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6241755205) (lf 103361072824332) (lf 6241755205) (lf 6241755205)) (lf 66528305946681) (lf 117653516124195)) (node (node (lf 59927477723149) (lf 1004406080929234964) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104419557713690646) (lf 5906038820) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2023615) (lf 117653516124184)) (node (node (lf 35737953558553) (lf 1004423674591936554) (lf 35737953558553) (lf 35737953558553)) (node (lf 942147) (lf 129749620686904) (lf 942147) (lf 942147)) (lf 3424567) (lf 819754091852234796))) (node (node (node (lf 1220629) (lf 100063074910262) (lf 1220629) (lf 1220629)) (node (lf 11953940561512599404548) (lf 129755190755416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7852679219) (lf 10939334680)) (node (node (lf 10551816850932691550222) (lf 9298122895628379537484) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 129757137707210) (lf 81370840072212) (lf 129757137707210) (lf 129757137707210)) (lf 8255266875) (lf 963856087935844376)) (node (node (lf 133603213631667) (lf 105014769303588) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901705) (lf 846770192460890150) (lf 8120901705) (lf 8120901705)) (lf 3162371) (lf 117655261069336)) (node (node (lf 103916399648923) (lf 1062972119552196658) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 8707854102468317904964) (lf 1990819) (lf 1990819)) (lf 3195205) (lf 102262098051116)))) (node (node (node (node (lf 1597579) (lf 1117010363385823276) (lf 1597579) (lf 1597579)) (node (lf 35738221977629) (lf 105015977639996) (lf 35738221977629) (lf 35738221977629)) (lf 7449927719) (lf 3277145)) (node (node (lf 31338296188949) (lf 1116994970223247418) (lf 31338296188949) (lf 31338296188949)) (node (lf 7047028805) (lf 93461307228172) (lf 7047028805) (lf 7047028805)) (lf 139104664576181) (lf 119857706909740)) (node (node (lf 10773132750418740527108) (lf 12818104332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12470512451469747699730) (lf 8707709960891962720276) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 139105067180221) (lf 918833285130780696)) (node (node (lf 31339638464533) (lf 105015306240038) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 846774590507515954) (lf 8389369933) (lf 8389369933)) (lf 3375389) (lf 819740898920677404))) (node (node (node (lf 5033517067) (lf 819754092523339828) (lf 5033517067) (lf 5033517067)) (node (lf 138551150198940) (lf 1062972120760156228) (lf 138551150198940) (lf 138551150198940)) (lf 15906726059) (lf 3211625)) (node (node (lf 12550627475) (lf 138546787516480) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 1098976173398310924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130791) (lf 102265520717882)) (node (node (lf 128654337392778) (lf 122610311200780) (lf 128654337392778) (lf 128654337392778)) (node (lf 14832672917) (lf 93464394285092) (lf 14832672917) (lf 14832672917)) (lf 14093889000144529899582) (lf 918836583665713176)) (node (node (lf 1499191) (lf 134155384815654) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 107758045659192) (lf 1827035) (lf 1827035)) (lf 3162411) (lf 981870486714122268))) (node (node (node (lf 3422724115) (lf 918833287546896436) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 1099000918181838922) (lf 581699) (lf 581699)) (lf 1135037413930598604) (lf 3506553)) (node (node (lf 85837127663781805736230924) (lf 1117012562409111624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6241755149) (lf 1062957271447273484) (lf 6241755149) (lf 6241755149)) (lf 113643749955258445145505848) (lf 138549404860488)) (node (node (lf 11142328850567594852366) (lf 1004413777510744084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 134148203675684) (lf 135804116066455) (lf 135804116066455)) (lf 8658067577) (lf 138546787188760)) (node (node (lf 66524816023605) (lf 1099000916034355242) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 990895278289256508) (lf 1925349) (lf 1925349)) (lf 3440955) (lf 981883680853491756))) (node (node (node (lf 10182728842672787832836) (lf 927841586313281590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 47834057990151) (lf 122610311299164) (lf 47834057990151) (lf 47834057990151)) (lf 16577896691) (lf 89620667007004)) (node (node (lf 1564823) (lf 1135019264605814860) (lf 1564823) (lf 1564823)) (node (lf 5302214727) (lf 6936741465019331723284) (lf 5302214727) (lf 5302214727)) (lf 16980599003) (lf 1134992876326060056)) (node (node (lf 8929061900174174208146) (lf 14965735460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900403601495359512) (lf 5906038822) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3285391) (lf 1117012562409111576)) (node (node (lf 7010609527555859234970) (lf 107764957872184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 1098999263142838360) (lf 7852597349) (lf 7852597349)) (lf 3342661) (lf 112155286831148)))) (node (node (node (node (lf 4630618117) (lf 138546787516460) (lf 4630618117) (lf 4630618117)) (node (lf 68723839311901) (lf 1062954528037240892) (lf 68723839311901) (lf 68723839311901)) (lf 66528037642313) (lf 3318163)) (node (node (lf 84628054252200188107210772) (lf 119852807815232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 50033081294923) (lf 5905874956) (lf 50033081294923) (lf 50033081294923)) (lf 16712114405) (lf 138549404860460)) (node (node (lf 88255274414894044026257412) (lf 122607492284428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430134419) (lf 9002920916466635718676) (lf 14430134419) (lf 14430134419)) (lf 141304224653501) (lf 98963563118616)) (node (node (lf 64325524299813) (lf 107764957872166) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492372788972978204) (lf 882803390479368242) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3490079) (lf 837755296893321244))) (node (node (node (lf 111062084173963) (lf 98960878862388) (lf 111062084173963) (lf 111062084173963)) (node (lf 532543) (lf 122608834773062) (lf 532543) (lf 532543)) (lf 1941613) (lf 3342701)) (node (node (lf 14698373275) (lf 112157702848584) (lf 14698373275) (lf 14698373275)) (node (lf 7315497035) (lf 5906038796) (lf 7315497035) (lf 7315497035)) (lf 16577880247) (lf 113260637044800)) (node (node (lf 24741897609229) (lf 129757338238988) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184259220) (lf 846774590507466788) (lf 134155184259220) (lf 134155184259220)) (lf 2105567) (lf 113254932676632)) (node (node (lf 135801968418967) (lf 860290894329774122) (lf 135801968418967) (lf 135801968418967)) (node (lf 1056861) (lf 108857557303352) (lf 1056861) (lf 1056861)) (lf 3408175) (lf 7600977378459460927516))) (node (node (node (lf 10403094675) (lf 100060390490166) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 122609640210514) (lf 1630403) (lf 1630403)) (lf 7449731119) (lf 3375485)) (node (node (lf 990895282651873428) (lf 1135043453861691464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928551661581) (lf 1062970465587003404) (lf 59928551661581) (lf 59928551661581)) (lf 16712122612) (lf 113260637323342)) (node (node (lf 32439284424723) (lf 1004423673115541524) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 1062952873400696868) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034801) (lf 112157702848536)) (node (node (lf 11511308765289750364184) (lf 1004410480989077554) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925351) (lf 990895279094595644) (lf 1925351) (lf 1925351)) (lf 3375425) (lf 100059853537324))) (node (node (node (lf 10182836931263069331460) (lf 1116992771199991862) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1035945575865442498) (lf 129757338239080) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846315699) (lf 1134996726765027356)) (node (node (lf 4362346525) (lf 9150566958536455831630) (lf 4362346525) (lf 4362346525)) (node (lf 130856783569098) (lf 801722103438393364) (lf 130856783569098) (lf 130856783569098)) (lf 70926889558125) (lf 4295327768)) (node (node (lf 31339638579237) (lf 122608700391460) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 93464394399786) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3350935) (lf 1135043453861691416)) (node (node (lf 9224227823600260169882) (lf 12818513976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315693637) (lf 3342663) (lf 112155286896684))))) (node (node (node (node (node (lf 90117) (lf 138546787188780) (lf 90117) (lf 90117)) (node (lf 68723839311931) (lf 129757338239032) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3162451)) (node (node (lf 3691192343) (lf 1135009369000771642) (lf 3691192343) (lf 3691192343)) (node (lf 4899528773) (lf 81367618715660) (lf 4899528773) (lf 4899528773)) (lf 13724936103172250681444) (lf 102265520603180)) (node (node (lf 1335331) (lf 1117012562409291866) (lf 1335331) (lf 1335331)) (node (lf 630857) (lf 990873288056438804) (lf 630857) (lf 630857)) (lf 114852675792889672658419772) (lf 136347495268376)) (node (node (lf 64325524299827) (lf 122610311200804) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 8117414162626811232298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 1116978477548273692))) (node (node (node (lf 4764852231) (lf 7516717102) (lf 4764852231) (lf 4764852231)) (node (lf 103916399665309) (lf 1004418178778546244) (lf 103916399665309) (lf 103916399665309)) (lf 1925227) (lf 3490145)) (node (node (lf 3959660571) (lf 112157702848576) (lf 3959660571) (lf 3959660571)) (node (lf 129206509478091) (lf 129749620146188) (lf 129206509478091) (lf 129206509478091)) (lf 16980549813) (lf 918833285130903604)) (node (node (lf 10847144912192639614982) (lf 111063492804620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832787653) (lf 1098959680724336660) (lf 14832787653) (lf 14832787653)) (lf 9445872513900345131228) (lf 918834384642424856)) (node (node (lf 134702322573461) (lf 12818513958) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733389981) (lf 882808885621522488) (lf 121510733389981) (lf 121510733389981)) (lf 3260709) (lf 85766739329052))) (node (node (node (lf 9887797121270128132100) (lf 918833285130944564) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564855) (lf 1004418179181199434) (lf 1564855) (lf 1564855)) (lf 110016824881924623227781164) (lf 3539313)) (node (node (lf 51129237020685) (lf 113257214492744) (lf 51129237020685) (lf 51129237020685)) (node (lf 59929625469003) (lf 882808885621522444) (lf 59929625469003) (lf 59929625469003)) (lf 66528440295481) (lf 138549404860480)) (node (node (lf 33538124849165) (lf 1004396185324437524) (lf 33538124849165) (lf 33538124849165)) (node (lf 65426915254355) (lf 103358120001572) (lf 65426915254355) (lf 65426915254355)) (lf 2056383) (lf 138546787123224)) (node (node (lf 35737953558581) (lf 1004418177033715754) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 6980042808) (lf 876647) (lf 876647)) (lf 3309875) (lf 98959536537644))) (node (node (node (lf 12013756563) (lf 918834384642572342) (lf 12013756563) (lf 12013756563)) (node (lf 11953832472922519257092) (lf 122610311200856) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13577380161132323242088) (lf 3408255)) (node (node (lf 270351) (lf 8043744298613848326220) (lf 270351) (lf 270351)) (node (lf 130306960629957) (lf 882786895388770324) (lf 130306960629957) (lf 130306960629957)) (lf 8389615675) (lf 85766202163224)) (node (node (lf 102816619602099) (lf 1099000914557960212) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 134148203937828) (lf 66526426882121) (lf 66526426882121)) (lf 1056833) (lf 1117005965339246616)) (node (node (lf 94905178124558541550665754) (lf 1004423675128807474) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 8707773037675025088580) (lf 1925315) (lf 1925315)) (lf 3522881) (lf 102258876825644)))) (node (node (node (node (lf 155659) (lf 1135019264605519916) (lf 155659) (lf 155659)) (node (lf 68723570860077) (lf 1004410481660166204) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3342675)) (node (node (lf 14429642899) (lf 918836586081779770) (lf 14429642899) (lf 14429642899)) (node (lf 7047028807) (lf 990873288056143884) (lf 7047028807) (lf 7047028807)) (lf 16712114419) (lf 112161125400620)) (node (node (lf 417827) (lf 105013292728332) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 7231970434992514236436) (lf 63228026216531) (lf 63228026216531)) (lf 139105067245805) (lf 819754091852234776)) (node (node (lf 33538930286629) (lf 129757338239012) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389369947) (lf 8707746001783609655338) (lf 8389369947) (lf 8389369947)) (lf 3375385) (lf 810733699665920028))) (node (node (node (lf 1138699) (lf 1117004865827602478) (lf 1138699) (lf 1138699)) (node (lf 103916332548252) (lf 107764958167108) (lf 103916332548252) (lf 103916332548252)) (lf 16040960235) (lf 3260771)) (node (node (lf 10537361547) (lf 1117005965339246656) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478226456770) (lf 93464394285068) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8121147447) (lf 100066497790006)) (node (node (lf 90068884532266470469812234) (lf 12818513932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14161584277) (lf 93462246801444) (lf 14161584277) (lf 14161584277)) (lf 9335178535360133824700) (lf 1116992771199516696)) (node (node (lf 134152566751380) (lf 12818645030) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353181) (lf 1098981670956531768) (lf 16980353181) (lf 16980353181)) (lf 3211559) (lf 918820090991411228))) (node (node (node (lf 5301723143) (lf 1135006070465953844) (lf 5301723143) (lf 5301723143)) (node (lf 11806492703664705601568) (lf 111063493050442) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 138554371817700) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 117655261069384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7315497029) (lf 1062952873400696844) (lf 7315497029) (lf 7315497029)) (lf 70926621024345) (lf 119857706909768)) (node (node (lf 25841409253391) (lf 882810540257738772) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 120952453529636) (lf 135804116164807) (lf 135804116164807)) (lf 1958111) (lf 119852807815192)) (node (node (lf 66524816023607) (lf 105014769811498) (lf 66524816023607) (lf 66524816023607)) (node (lf 942115) (lf 1099008059235991608) (lf 942115) (lf 942115)) (lf 3277113) (lf 837768490630152236))) (node (node (node (lf 15944596496403) (lf 1116992771199664182) (lf 15944596496403) (lf 15944596496403)) (node (lf 15369609413) (lf 129757338239064) (lf 15369609413) (lf 15369609413)) (lf 7986896979) (lf 136350381572120)) (node (node (lf 1269911) (lf 981896876469731404) (lf 1269911) (lf 1269911)) (node (lf 1062970472097464516) (lf 1098959680723779604) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8255135803) (lf 981870486713761816)) (node (node (lf 6863008549520194945170) (lf 122606955348004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973286937) (lf 1062942977795899430) (lf 5973286937) (lf 5973286937)) (lf 3187075) (lf 1117010363385823256)) (node (node (lf 103916399583387) (lf 1099000916571226162) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 1098986069003403332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973) (lf 1116994970222805036)))) (node (node (node (node (lf 106663500726410) (lf 119854284357676) (lf 106663500726410) (lf 106663500726410)) (node (lf 68723839311925) (lf 1004423675799896124) (lf 68723839311925) (lf 68723839311925)) (lf 6912794663) (lf 3359067)) (node (node (lf 48932092846101) (lf 112155286896704) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745221) (lf 3758391308) (lf 57730333745221) (lf 57730333745221)) (lf 16443662517) (lf 10939662380)) (node (node (lf 10773348927599370608674) (lf 14965587980) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12470512453668770955282) (lf 9002857866071852417044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141304224719085) (lf 927840484519739416)) (node (node (lf 64325255864357) (lf 122607492284454) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241755165) (lf 97862440910898) (lf 6241755165) (lf 6241755165)) (lf 3490077) (lf 7527091322972686172188))) (node (node (node (lf 11476885643) (lf 819754093060210740) (lf 11476885643) (lf 11476885643)) (node (lf 1135011022429913244) (lf 1098986074036666436) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16040943787) (lf 3178861)) (node (node (lf 14698111123) (lf 927853678659469384) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 103358120001548) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 102265521045562)) (node (node (lf 1053944578863022218) (lf 12818645004) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 93465468026916) (lf 16443482261) (lf 16443482261)) (lf 2105595) (lf 102262098051096)) (node (node (lf 31339772796967) (lf 1004400584847409194) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 990899676335603768) (lf 1827031) (lf 1827031)) (lf 3244331) (lf 85769423749148))) (node (node (node (lf 5570207763) (lf 9298077846437966217268) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 115461539430482) (lf 614467) (lf 614467)) (lf 138554371768524) (lf 3539321)) (node (node (lf 121508719730837) (lf 1135026961187029064) (lf 121508719730837) (lf 121508719730837)) (node (lf 7315496973) (lf 1062960569982205964) (lf 7315496973) (lf 7315496973)) (lf 140754200477940) (lf 927853686511222860)) (node (node (lf 91277957943849737030778894) (lf 1004418175557320724) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 882808885621522468) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067569) (lf 927853678659469336)) (node (node (lf 66524279119897) (lf 122607492333618) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 103361073053756) (lf 1990885) (lf 1990885)) (lf 3473723) (lf 98963563118636))) (node (node (node (lf 10182836931263069331474) (lf 9150512902146787754038) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 98531217785703672605851654) (lf 1062972122370768988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443662547) (lf 810737553593761820)) (node (node (lf 1826967) (lf 963883577471844430) (lf 1826967) (lf 1826967)) (node (lf 7449731143) (lf 9002776801278559600660) (lf 7449731143) (lf 7449731143)) (lf 16980598971) (lf 98959536521240)) (node (node (lf 8929061901273685835922) (lf 105015977410596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 6936777505910978658346) (lf 1794139) (lf 1794139)) (lf 3293443) (lf 1135026961187029016)) (node (node (lf 9224227824150620029098) (lf 122608700391480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 129749620686936) (lf 7047258181) (lf 7047258181)) (lf 3162439) (lf 7516717100)))) (node (node (node (node (lf 2483200005) (lf 837769590141796398) (lf 2483200005) (lf 2483200005)) (node (lf 33538661785629) (lf 1004411581708681284) (lf 33538661785629) (lf 33538661785629)) (lf 108807751488355205487820872) (lf 3375457)) (node (node (lf 10330573028832560988180) (lf 7516782656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 58829979639883) (lf 120952453365772) (lf 58829979639883) (lf 58829979639883)) (lf 136905641205941) (lf 10939334702)) (node (node (lf 30239724199943) (lf 12818251788) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309248211) (lf 990873288056700948) (lf 16309248211) (lf 16309248211)) (lf 139104664527069) (lf 1116991671687872536)) (node (node (lf 64325524299797) (lf 122608700391462) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853197) (lf 9002893911361545863218) (lf 14832853197) (lf 14832853197)) (lf 3522847) (lf 837755297430192156))) (node (node (node (lf 24740957888523) (lf 918833285130879028) (lf 24740957888523) (lf 24740957888523)) (node (lf 516155) (lf 1004423676470984774) (lf 516155) (lf 516155)) (lf 68727060930605) (lf 3285391)) (node (node (lf 1286173) (lf 1117004865827602504) (lf 1286173) (lf 1286173)) (node (lf 5167996941) (lf 120952453529612) (lf 5167996941) (lf 5167996941)) (lf 16577781975) (lf 119857706909760)) (node (node (lf 59926403964965) (lf 134153237331980) (lf 59926403964965) (lf 59926403964965)) (node (lf 134154513055892) (lf 882803388063301668) (lf 134154513055892) (lf 134154513055892)) (lf 2105535) (lf 117653516058648)) (node (node (lf 104465887019158) (lf 1004406082405629994) (lf 104465887019158) (lf 104465887019158)) (node (lf 729121) (lf 108858631045176) (lf 729121) (lf 729121)) (lf 3457327) (lf 918820093407363100))) (node (node (node (lf 12013707411) (lf 918834384642506806) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 1062972121699680338) (lf 1663171) (lf 1663171)) (lf 16040943823) (lf 3391869)) (node (node (lf 120958896808090) (lf 8043708269816829296716) (lf 120958896808090) (lf 120958896808090)) (node (lf 59929625468941) (lf 129749620686860) (lf 59929625468941) (lf 59929625468941)) (lf 17181909238) (lf 119857707090010)) (node (node (lf 92484965266054652776169490) (lf 105013293416468) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798001593970114710) (lf 1098981670956531748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056889) (lf 1117004865827602456)) (node (node (lf 1531963) (lf 1004413779524010034) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 8707854098070271393852) (lf 1990887) (lf 1990887)) (lf 3408193) (lf 100060390408236))) (node (node (node (lf 10537312403) (lf 102259413745722) (lf 10537312403) (lf 10537312403)) (node (lf 117661570228418) (lf 134153237332072) (lf 117661570228418) (lf 117661570228418)) (lf 16309182643) (lf 98966985670700)) (node (node (lf 270365) (lf 1117005965339525198) (lf 270365) (lf 270365)) (node (lf 130856783569094) (lf 801722104512135188) (lf 130856783569094) (lf 130856783569094)) (lf 68727329366109) (lf 4832198680)) (node (node (lf 31339638579221) (lf 122609103093796) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 93465468141610) (lf 121510733439179) (lf 121510733439179)) (lf 3178765) (lf 810733698323677212)) (node (node (lf 1548349) (lf 14965997624) (lf 1548349) (lf 1548349)) (lf 7315693605) (lf 3162443) (lf 113254932742188))))) (node (node (node (node (node (lf 155653) (lf 981896874993221676) (lf 155653) (lf 155653)) (node (lf 33539064504349) (lf 134153237332024) (lf 33539064504349) (lf 33539064504349)) (lf 15906676933) (lf 3227987)) (node (node (lf 5838675991) (lf 918836583665827898) (lf 5838675991) (lf 5838675991)) (node (lf 48933166964805) (lf 846758097832804364) (lf 48933166964805) (lf 48933166964805)) (lf 112434676557187077582389300) (lf 10939269164)) (node (node (lf 303139) (lf 14965792806) (lf 303139) (lf 303139)) (node (lf 925773) (lf 81370840236052) (lf 925773) (lf 925773)) (lf 114852675792889672658288700) (lf 4832215064)) (node (node (lf 29140480991253) (lf 12818645028) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 846770195413827626) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077) (lf 918820090991198236))) (node (node (node (lf 2617434119) (lf 112155286896686) (lf 2617434119) (lf 2617434119)) (node (lf 139100906021045) (lf 107764958036036) (lf 139100906021045) (lf 139100906021045)) (lf 7315742795) (lf 3514795)) (node (node (lf 6107144219) (lf 1117004865827602496) (lf 6107144219) (lf 6107144219)) (node (lf 113813212455051) (lf 93462246801420) (lf 113813212455051) (lf 113813212455051)) (lf 9298276040563618513076) (lf 927840490224205876)) (node (node (lf 32438747504683) (lf 122609103093772) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443482323) (lf 9003074038853966594068) (lf 16443482323) (lf 16443482323)) (lf 9445872513900345131196) (lf 927841584031383576)) (node (node (lf 134702859460757) (lf 14965997606) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053766813) (lf 945859281344233528) (lf 139103053766813) (lf 139103053766813)) (lf 3309861) (lf 85769423683612))) (node (node (node (lf 81000834017453136196747268) (lf 927840484519903284) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11806208975238779568160) (lf 111063492919370) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104127639757) (lf 3277173)) (node (node (lf 51131384569877) (lf 1117005965339246664) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132458688525) (lf 103359999082508) (lf 51132458688525) (lf 51132458688525)) (lf 66528306077785) (lf 112161125400648)) (node (node (lf 59927477723173) (lf 1004400583371014164) (lf 59927477723173) (lf 59927477723173)) (node (lf 48934106587159) (lf 107756703383588) (lf 48934106587159) (lf 48934106587159)) (lf 2023663) (lf 112155286896664)) (node (node (lf 31339772813337) (lf 105014769680426) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 129749620555832) (lf 942183) (lf 942183)) (lf 3326259) (lf 100059182383148))) (node (node (node (lf 14161240211) (lf 927841584031531062) (lf 14161240211) (lf 14161240211)) (node (lf 97926681079912863791333380) (lf 12818645080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990771) (lf 3506559)) (node (node (lf 221207) (lf 963882477960216652) (lf 221207) (lf 221207)) (node (lf 120960038027460) (lf 81369766330388) (lf 120960038027460) (lf 120960038027460)) (lf 8255332443) (lf 85766739034136)) (node (node (lf 100617462112403) (lf 12818104356) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106505241) (lf 129749620686884) (lf 48934106505241) (lf 48934106505241)) (lf 17249050873) (lf 1135020364117164056)) (node (node (lf 94905178124558541550600218) (lf 105015306682418) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 945863680867319876) (lf 1925283) (lf 1925283)) (lf 3547567) (lf 102259413696556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113257214492716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723570860061) (lf 1004413780195098684) (lf 68723570860061) (lf 68723570860061)) (lf 7047274567) (lf 3424599)) (node (node (lf 14429905047) (lf 9150503897146556252218) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745223) (lf 1098959680723648524) (lf 57730333745223) (lf 57730333745223)) (lf 136905641320629) (lf 113260637044780)) (node (node (lf 1400995) (lf 122605478772748) (lf 1400995) (lf 1400995)) (node (lf 50033618214931) (lf 846758099712180244) (lf 50033618214931) (lf 50033618214931)) (lf 139105067245757) (lf 98960341893144)) (node (node (lf 33538930286613) (lf 134155384815652) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869853) (lf 1062942977796276266) (lf 6241869853) (lf 6241869853)) (lf 3424537) (lf 8043591149838238384156))) (node (node (node (lf 2885787659) (lf 136347495825454) (lf 2885787659) (lf 2885787659)) (node (lf 138551150198964) (lf 122608700686404) (lf 138551150198964) (lf 138551150198964)) (lf 16846266603) (lf 3342691)) (node (node (lf 12550643867) (lf 119854284357696) (lf 12550643867) (lf 12550643867)) (node (lf 8043708269824413548682) (lf 93465468026892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575) (lf 1135007172595253302)) (node (node (lf 102266058326154) (lf 14965997580) (lf 102266058326154) (lf 102266058326154)) (node (lf 16443400341) (lf 846770192460890148) (lf 16443400341) (lf 16443400341)) (lf 9445872510601273245884) (lf 1135007169977434136)) (node (node (lf 1098981675319574676) (lf 129755190755366) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 139103053652125) (lf 891820483057057848) (lf 139103053652125) (lf 139103053652125)) (lf 3309863) (lf 927827290380369948))) (node (node (node (lf 5301985295) (lf 7600977391653600460852) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705568800) (lf 122609103339594) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 130307833233612) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 1117010363385823304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5167947789) (lf 909834881834975244) (lf 5167947789) (lf 5167947789)) (lf 66527500640313) (lf 10939662408)) (node (node (lf 61026049810471) (lf 1004410478975811604) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 6979780644) (lf 118211661586583) (lf 118211661586583)) (lf 1958079) (lf 7516782616)) (node (node (lf 66524279136281) (lf 122606955855914) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 882808886963765308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035) (lf 98960341893164))) (node (node (node (lf 29139004497941) (lf 918834387058524214) (lf 29139004497941) (lf 29139004497941)) (node (lf 125358017388738) (lf 134153237332056) (lf 125358017388738) (lf 125358017388738)) (lf 7986896947) (lf 136352529055768)) (node (node (lf 1564827) (lf 9150566957436944203852) (lf 1564827) (lf 1564827)) (node (lf 129757137707204) (lf 81367618863124) (lf 129757137707204) (lf 129757137707204)) (lf 16980599027) (lf 85769423388696)) (node (node (lf 8929061901273753084066) (lf 122607492284452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901657) (lf 1098976173398310950) (lf 8120901657) (lf 8120901657)) (lf 3219847) (lf 1135024762163740696)) (node (node (lf 138001394393259) (lf 105015977410616) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 108858631192646) (lf 1876069) (lf 1876069)) (lf 3260741) (lf 1135009369000722476)))) (node (node (node (node (lf 1409392645) (lf 1135026961187029036) (lf 1409392645) (lf 1409392645)) (node (lf 35738221912093) (lf 105015977771068) (lf 35738221912093) (lf 35738221912093)) (lf 16040911047) (lf 3244381)) (node (node (lf 10330428900450345598996) (lf 113254932742208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7047159881) (lf 103358119837708) (lf 7047159881) (lf 7047159881)) (lf 16980582645) (lf 136350381572140)) (node (node (lf 10773348923200854310916) (lf 105014769303564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698602707) (lf 9002893894868871446548) (lf 14698602707) (lf 14698602707)) (lf 141304224719037) (lf 963869282075574296)) (node (node (lf 64325255864341) (lf 12818251814) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 1098976173398360114) (lf 8389369885) (lf 8389369885)) (lf 3359007) (lf 819740901605031964))) (node (node (node (lf 13624369291) (lf 9150404814656219037748) (lf 13624369291) (lf 13624369291)) (node (lf 138551150149788) (lf 1099000917779185732) (lf 138551150149788) (lf 138551150149788)) (lf 16846250155) (lf 3244397)) (node (node (lf 12550627467) (lf 963882476215304264) (lf 12550627467) (lf 12550627467)) (node (lf 5167996997) (lf 107756703383564) (lf 5167996997) (lf 5167996997)) (lf 16712130743) (lf 1135009371618508858)) (node (node (lf 1053944578863022218) (lf 14966128652) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443285653) (lf 1062942977795899428) (lf 16443285653) (lf 16443285653)) (lf 2105591) (lf 4832362520)) (node (node (lf 30239992635415) (lf 105014769418282) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 107759119401016) (lf 1827023) (lf 1827023)) (lf 3326251) (lf 1116978477548503068))) (node (node (node (lf 5570453523) (lf 927840486801653812) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 122609640079442) (lf 680003) (lf 680003)) (lf 1957999) (lf 3187075)) (node (node (lf 103364630364308) (lf 136347495825480) (lf 103364630364308) (lf 103364630364308)) (node (lf 59929625468997) (lf 120952453791756) (lf 59929625468997) (lf 59929625468997)) (lf 140754200477940) (lf 112161125695564)) (node (node (lf 1466419) (lf 105013293285396) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 103359999082532) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056893) (lf 963882476215304216)) (node (node (lf 66524816023577) (lf 1004406082942500914) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1062952873400926268) (lf 1876163) (lf 1876163)) (lf 3506491) (lf 1135006070465789996))) (node (node (node (lf 10182836929063844724740) (lf 981884781841825846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 1099000919389798492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443662515) (lf 837759151358033948)) (node (node (lf 122058542629014) (lf 9150548944137946316878) (lf 122058542629014) (lf 122058542629014)) (node (lf 61028197556239) (lf 801722101290909716) (lf 61028197556239) (lf 61028197556239)) (lf 16846119099) (lf 100059182366744)) (node (node (lf 1482805) (lf 122608163455012) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 846770192461004842) (lf 51133398278219) (lf 51133398278219)) (lf 3318163) (lf 136347495825432)) (node (node (lf 9224227824150620029082) (lf 122608834625592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 1099008059235991640) (lf 7047258149) (lf 7047258149)) (lf 3260743) (lf 136347495432236)))) (node (node (node (node (lf 4630683653) (lf 100059853537326) (lf 4630683653) (lf 4630683653)) (node (lf 68723570810925) (lf 909834889686761540) (lf 68723570810925) (lf 68723570810925)) (lf 13282196226605860044900) (lf 3408225)) (node (node (lf 10330573028833030774806) (lf 136347495497792) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 99740291179273090748661770) (lf 6979616780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712114357) (lf 10939662382)) (node (node (lf 56628540203047) (lf 14965735436) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 81370840498196) (lf 14698569875) (lf 14698569875)) (lf 139104664527037) (lf 1135006070465789976)) (node (node (lf 64324987297813) (lf 122608834625574) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353243) (lf 1098976173398622258) (lf 16980353243) (lf 16980353243)) (lf 3178789) (lf 837755300114546716))) (node (node (node (lf 42334217805837) (lf 98963563216948) (lf 42334217805837) (lf 42334217805837)) (node (lf 516151) (lf 122608834904134) (lf 516151) (lf 516151)) (lf 110016382146554406048989228) (lf 3375473)) (node (node (lf 15944730714125) (lf 1135019264605519944) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132458688581) (lf 6979780620) (lf 51132458688581) (lf 51132458688581)) (lf 16577781943) (lf 7516717091)) (node (node (lf 33538124898317) (lf 122605478903828) (lf 33538124898317) (lf 33538124898317)) (node (lf 134155184144532) (lf 97862440861732) (lf 134155184144532) (lf 134155184144532)) (lf 2056439) (lf 119852807749656)) (node (node (lf 135252682399922) (lf 882810541734133802) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585337443753328672) (lf 111056580591672) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3506479) (lf 927827292662120476))) (node (node (node (lf 14161191059) (lf 927841584031465526) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 1098993770618060882) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 3416479)) (node (node (lf 120958896808084) (lf 927853680941187148) (lf 120958896808084) (lf 120958896808084)) (node (lf 121509793849541) (lf 801722100888141844) (lf 121509793849541) (lf 121509793849541)) (lf 17181909236) (lf 1117012567442522202)) (node (node (lf 92487031319406406334308386) (lf 122605479460884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5973401673) (lf 1062957271447273508) (lf 5973401673) (lf 5973401673)) (lf 8658034753) (lf 1135019264605519896)) (node (node (lf 33539064487979) (lf 1004418177570586674) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1098981670956892220) (lf 1892547) (lf 1892547)) (lf 3440961) (lf 100063074762796))) (node (node (node (lf 12147990677) (lf 918836583665762362) (lf 12147990677) (lf 12147990677)) (node (lf 126457663250626) (lf 134155384815720) (lf 126457663250626) (lf 126457663250626)) (lf 9224480056519836713138) (lf 98960543219756)) (node (node (lf 4362346521) (lf 1135020364117442638) (lf 4362346521) (lf 4362346521)) (node (lf 647245) (lf 846758097833099284) (lf 647245) (lf 647245)) (lf 68727329366077) (lf 112155286667288)) (node (node (lf 64325255864371) (lf 122609640030244) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 1062942977796014122) (lf 121510733373595) (lf 121510733373595)) (lf 3244301) (lf 85766739165212)) (node (node (lf 35738222026805) (lf 12818645048) (lf 35738222026805) (lf 35738222026805)) (lf 7852564549) (lf 3244363) (lf 117653516124204))))) (node (node (node (node (node (lf 155655) (lf 112157702848556) (lf 155655) (lf 155655)) (node (lf 68723570860085) (lf 134155384815672) (lf 68723570860085) (lf 68723570860085)) (lf 16443547845) (lf 3277139)) (node (node (lf 5838921751) (lf 1116994970222919738) (lf 5838921751) (lf 5838921751)) (node (lf 57729259987013) (lf 882786895388639244) (lf 57729259987013) (lf 57729259987013)) (lf 13724918087124272316468) (lf 10939334700)) (node (node (lf 319523) (lf 122610311200831) (lf 319523) (lf 319523)) (node (lf 925769) (lf 1062930883168108564) (lf 925769) (lf 925769)) (lf 114852675792889672121417788) (lf 112155286683672)) (node (node (lf 64324987412517) (lf 14966128676) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 8707709972986590625834) (lf 1810525) (lf 1810525)) (lf 3293461) (lf 6862999529118679597084))) (node (node (node (lf 4764917767) (lf 136347495497774) (lf 4764917767) (lf 4764917767)) (node (lf 139100906021021) (lf 122608700555332) (lf 139100906021021) (lf 139100906021021)) (lf 7315742763) (lf 3162467)) (node (node (lf 6107389979) (lf 1135019264605519936) (lf 6107389979) (lf 6107389979)) (node (lf 120410282221707) (lf 846770192460890124) (lf 120410282221707) (lf 120410282221707)) (lf 2023543) (lf 1135006073083625524)) (node (node (lf 58827026571307) (lf 115461539381260) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832787605) (lf 93461307244580) (lf 14832787605) (lf 14832787605)) (lf 9445872513900345000124) (lf 981884780365135896)) (node (node (lf 103366241173652) (lf 120959097602086) (lf 103366241173652) (lf 103366241173652)) (node (lf 16980353229) (lf 103359999082552) (lf 16980353229) (lf 16980353229)) (lf 3326245) (lf 1116978477548437532))) (node (node (node (lf 5301723147) (lf 98963563282484) (lf 5301723147) (lf 5301723147)) (node (lf 11806492703664705601592) (lf 122609103208522) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104127590605) (lf 3309941)) (node (node (lf 51131384569869) (lf 1135020364117164104) (lf 51131384569869) (lf 51131384569869)) (node (lf 59928551710733) (lf 990895278289027084) (lf 59928551710733) (lf 59928551710733)) (lf 66528306077753) (lf 113260637044808)) (node (node (lf 59926403915789) (lf 122605479067668) (lf 59926403915789) (lf 59926403915789)) (node (lf 12617969311018801217558) (lf 108856349229092) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 2023647) (lf 113254932742168)) (node (node (lf 66524279136309) (lf 122606955724842) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 134148203937848) (lf 942187) (lf 942187)) (lf 3359031) (lf 4295344172))) (node (node (node (lf 14161436819) (lf 981884780365283382) (lf 14161436819) (lf 14161436819)) (node (lf 11953940559313576148996) (lf 14966128728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852679251) (lf 3539327)) (node (node (lf 221199) (lf 9150548943038434689100) (lf 221199) (lf 221199)) (node (lf 129756131049668) (lf 990873288056274964) (lf 129756131049668) (lf 129756131049668)) (lf 8255332411) (lf 927827290380009496)) (node (node (lf 133602945179827) (lf 14965588004) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882073) (lf 134148204068900) (lf 66526426882073) (lf 66526426882073)) (lf 17249042680) (lf 981902372551442456)) (node (node (lf 103916399648939) (lf 122607492726834) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 107759119564868) (lf 1990851) (lf 1990851)) (lf 3178821) (lf 918836583665713196)))) (node (node (node (node (lf 1204363) (lf 117655261069356) (lf 1204363) (lf 1204363)) (node (lf 35738221977645) (lf 1004418178241675324) (lf 35738221977645) (lf 35738221977645)) (lf 7047274535) (lf 3490135)) (node (node (lf 117659959222418) (lf 9298077849736501100602) (lf 117659959222418) (lf 117659959222418)) (node (lf 5973286981) (lf 2550431756) (lf 5973286981) (lf 5973286981)) (lf 16980549875) (lf 117658683621420)) (node (node (lf 1466531) (lf 12818087948) (lf 1466531) (lf 1466531)) (node (lf 12470404365078690807826) (lf 846758100785922068) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 139105067180253) (lf 98960878764056)) (node (node (lf 64325524332597) (lf 105014769303590) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 1062942977796407338) (lf 68725718605853) (lf 68725718605853)) (lf 3490073) (lf 9297969746852769595420))) (node (node (node (lf 5033271307) (lf 6863008549512073887796) (lf 5033271307) (lf 5033271307)) (node (lf 1135011022429913244) (lf 1062957277017636932) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 15906726091) (lf 3178857)) (node (node (lf 14698127515) (lf 136347495825472) (lf 14698127515) (lf 14698127515)) (node (lf 8634058123378647646346) (lf 1062942977795899404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130803) (lf 102265520652346)) (node (node (lf 128655344099490) (lf 120959097602060) (lf 128655344099490) (lf 128655344099490)) (node (lf 16443482309) (lf 882798990016725028) (lf 16443482309) (lf 16443482309)) (lf 1007727) (lf 102259413696536)) (node (node (lf 134153036538004) (lf 129757338239014) (lf 134153036538004) (lf 134153036538004)) (node (lf 1135028616763637916) (lf 909834881834975288) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326247) (lf 963856087936204828))) (node (node (node (lf 1204243) (lf 8043699249423435006004) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 1062972121162809418) (lf 565315) (lf 565315)) (lf 138554371817676) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 119854284357704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7315628109) (lf 990899676335603724) (lf 7315628109) (lf 7315628109)) (lf 113643749955258445950812216) (lf 136350381572168)) (node (node (lf 11142328850567594852390) (lf 1004411578487455764) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164759) (lf 129749620293668) (lf 135804116164759) (lf 135804116164759)) (lf 9445859000902036996286) (lf 136347495497752)) (node (node (lf 35737953542169) (lf 1062972119015325738) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 882808888037507132) (lf 1892581) (lf 1892581)) (lf 3391803) (lf 98960878764076))) (node (node (node (lf 83417800140907063963435012) (lf 9150503894947532996662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630279) (lf 134155384815704) (lf 1630279) (lf 1630279)) (lf 7718199347) (lf 138549404860440)) (node (node (lf 1826971) (lf 1117004865827897420) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 1098959680723795988) (lf 1695823) (lf 1695823)) (lf 16980599019) (lf 1116978477548142616)) (node (node (lf 8929043885775664726162) (lf 12818251812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426767385) (lf 103358120001574) (lf 66526426767385) (lf 66526426767385)) (lf 3252619) (lf 119854284357656)) (node (node (lf 102816351084699) (lf 122608163455032) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 120953259130968) (lf 7315726437) (lf 7315726437)) (lf 3293509) (lf 4832362540)))) (node (node (node (node (lf 2483134469) (lf 136347495825452) (lf 2483134469) (lf 2483134469)) (node (lf 68723839311917) (lf 122608163815484) (lf 68723839311917) (lf 68723839311917)) (lf 16577781959) (lf 3277149)) (node (node (lf 10330573015638421454868) (lf 117653516124224) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663051) (lf 107756703219724) (lf 1663051) (lf 1663051)) (lf 139104933028021) (lf 136352529055788)) (node (node (lf 10773348927598900822020) (lf 105015306240012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16309215443) (lf 9002902902068126203924) (lf 16309215443) (lf 16309215443)) (lf 141304224653533) (lf 981883680853491736)) (node (node (lf 33538661720085) (lf 122608163455014) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 9002857882564526833714) (lf 68725718491165) (lf 68725718491165)) (lf 3473695) (lf 9150404801462079504412))) (node (node (node (lf 13624500363) (lf 9297996781644673400884) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 1004418178912763974) (lf 1564735) (lf 1564735)) (lf 15772246187) (lf 3260781)) (node (node (lf 14698111115) (lf 981896874993221704) (lf 14698111115) (lf 14698111115)) (node (lf 6241755211) (lf 111055640920076) (lf 6241755211) (lf 6241755211)) (lf 16577880279) (lf 10939334720)) (node (node (lf 33538124898341) (lf 129755190755340) (lf 33538124898341) (lf 33538124898341)) (node (lf 134155184259268) (lf 97860293378084) (lf 134155184259268) (lf 134155184259268)) (lf 2105583) (lf 112155286831128)) (node (node (lf 93696104730989123407855638) (lf 122606955462698) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761945) (lf 1062957271447273528) (lf 761945) (lf 761945)) (lf 3359023) (lf 1134992876326420508))) (node (node (node (lf 10134659219) (lf 1116991671688364084) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 1004423677276291154) (lf 1614019) (lf 1614019)) (lf 7584210991) (lf 3219847)) (node (node (lf 120956816408724) (lf 138546787516488) (lf 120956816408724) (lf 120956816408724)) (node (lf 51132458639373) (lf 129749620555788) (lf 51132458639373) (lf 51132458639373)) (lf 140754200477940) (lf 112163273179212)) (node (node (lf 32439284441139) (lf 122605479329812) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 103361072824356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067521) (lf 981896874993221656)) (node (node (lf 11511308769138242404404) (lf 882810542271004722) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1876131) (lf 1098981670956761148) (lf 1876131) (lf 1876131)) (lf 3350935) (lf 837769590141796396))) (node (node (node (lf 10182836931262867980292) (lf 9150566945342316298294) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127008023109831) (lf 129755190755432) (lf 127008023109831) (lf 127008023109831)) (lf 16577880243) (lf 89620667170844)) (node (node (lf 2214830105) (lf 981897975981359182) (lf 2214830105) (lf 2214830105)) (node (lf 122059683872966) (lf 7231925398996240449556) (lf 122059683872966) (lf 122059683872966)) (lf 2072701) (lf 102258474057752)) (node (node (lf 33538930286643) (lf 107764957872164) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 882798990016839722) (lf 67626072694859) (lf 67626072694859)) (lf 3326211) (lf 138546787516440)) (node (node (lf 9224227824150619963546) (lf 122609103093816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 1099008059235991656) (lf 7852630117) (lf 7852630117)) (lf 3293511) (lf 138546787123244)))) (node (node (node (node (lf 4630814725) (lf 1135007169977434158) (lf 4630814725) (lf 4630814725)) (node (lf 68723570810909) (lf 1004413780731969604) (lf 68723570810909) (lf 68723570810909)) (lf 13282160193960349040712) (lf 3440993)) (node (node (lf 10330573028833030774804) (lf 138546787188800) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 99740291233316286277107722) (lf 129749620129804) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16980549861) (lf 98966985769012)) (node (node (lf 56628003266567) (lf 105015977410572) (lf 56628003266567) (lf 56628003266567)) (node (lf 16309182611) (lf 1098959680724205588) (lf 16309182611) (lf 16309182611)) (lf 139104664395965) (lf 100059853537304)) (node (node (lf 103915996995733) (lf 115461539381286) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832853149) (lf 9003001997752602951730) (lf 14832853149) (lf 14832853149)) (lf 3195173) (lf 9150422815860589019164))) (node (node (node (lf 9887652997285959254020) (lf 1116991671687970868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516143) (lf 1062972120894373958) (lf 516143) (lf 516143)) (lf 110016824881924623630434348) (lf 3457393)) (node (node (lf 18143888187405) (lf 963883575726948424) (lf 18143888187405) (lf 18143888187405)) (node (lf 59928551710789) (lf 129749620293644) (lf 59928551710789) (lf 59928551710789)) (lf 16577650871) (lf 10939662400)) (node (node (lf 59927477723179) (lf 105013292875796) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 97863514603556) (lf 1761367) (lf 1761367)) (lf 2056431) (lf 7516717080)) (node (node (lf 1107989974220161174) (lf 1004410480452206634) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876645) (lf 115454627168312) (lf 876645) (lf 876645)) (lf 3162419) (lf 8043744272225569259548))) (node (node (node (lf 12013723795) (lf 100063074844726) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1099000918718709842) (lf 1613893) (lf 1613893)) (lf 131407344877774) (lf 3359103)) (node (node (lf 270363) (lf 9150512914241415659596) (lf 270363) (lf 270363)) (node (lf 130305886871749) (lf 81367618846740) (lf 130305886871749) (lf 130305886871749)) (lf 2056315) (lf 1135043456478969976)) (node (node (lf 92487031301390908245950482) (lf 1062972117538930708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901719) (lf 1098986069003108388) (lf 8120901719) (lf 8120901719)) (lf 1056881) (lf 963883575726948376)) (node (node (lf 32439015923739) (lf 105015306551346) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 891820484265033796) (lf 1892515) (lf 1892515)) (lf 3473729) (lf 1116992771199516716))) (node (node (node (lf 98966516703378) (lf 102262098100282) (lf 98966516703378) (lf 98966516703378)) (node (lf 126458200121538) (lf 1099008066416705644) (lf 126458200121538) (lf 126458200121538)) (lf 2007157) (lf 100066497314860)) (node (node (lf 270361) (lf 9150566962934502342742) (lf 270361) (lf 270361)) (node (lf 647241) (lf 882786895388934164) (lf 647241) (lf 647241)) (lf 68727329235005) (lf 117653515894808)) (node (node (lf 33538661834789) (lf 12818513956) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 1098971775351849002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260685) (lf 981870486713892892)) (node (node (lf 35738222026797) (lf 14966128696) (lf 35738222026797) (lf 35738222026797)) (lf 7852564517) (lf 3260747) (lf 7516782636))))))
set_option maxRecDepth 524288 in
private def p18055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a4006434b820a0fdc1a541e1847607820f1c23b03c5079611d81e4853f094c14f431384aa0c4a5dfc101177d1fae12087ea96e309045b844dd8ac613722b8c47b0ae130361fd8c2c89b308ec26c4861874a2182096c10d025904c60868130825f0434097426d84ae09b21bfc3b106fd0ac612d82b0855b096c15642ab84b60aaa17bc3b505ed0bee1da82fa837b090c0de41c1848607020fcc24103f107ce12081f283e309040f8416b821e05aa0b7c10f02dd0c8612e832084ff096413f435b87660d6a1acc3b306b10d5e1d983568377090c0dd41bf848606fa0b9c10f02e505b6087816c82e3043c0b84135821a04d213ec25904f909e612c827884f7096413d42af84b60aba1a9c3b306a50d561d98354870b0ec41c2438187620e021c1c3b1070504ce086813286f70ecc1bd43cb821e0f2a605c243181d1636327858c8c1f189430745c98c9e1722323c48704ce17bc3234267849e099a5dfc56307792ee607c82010146032a440c10111011fae27981f28c9b193c326479f8a6a14f429145b7849e007403a85b704cd1e0e3f587a70f3e07fc3c148818ac60ef42b7824a8fd722043fa82010fd507d612081f48b6b175c2da415f8216057a440c209042a22025b8c4f303e920fe11383ad106107de12081f6906b090427981f6906302b406d4133886e00dc099470d87e610821b8c34106e104ae084802d0255181e0a086068e171c7c385870d1062075441a470d8392073441f470b8e3e1c6c38581cb0e191a8e475838b11e118d616282c117d1188e00c826987f209a2303c2d907f2109c1278109005a006460845ef8c3217ba2fdc053003606742fd858500e9161e30c85868b7f100c28e84a48b6f17c42c4c5d70b1116c61fb84fd088116a627685650a9d0a0612c83b507660a022bac6550b7d15c60338320836f08f40db44dd84721372277c6610b6d13b627784ed07d515be2f0856b8c4a188a26ec1010499136627580a703c5102624a8526879711ec033816e87930fd408b434b8332051408c400980122f0a130c4dd0a6a136208acc1b0b41004627d82db088100263038bc707ae0f541e983cf13f20454007802b00120f141e383cb08ce11a45df8b9304c22ec42028b49178a30240088bbd006e2de455c8017182616742b585a90b6204ac0ed8b7102e606c40918029177209fc1a6834b0381004608a8261176210140088bc484c300241e483c7022a0fb42048bbd006e2de455c8c0b059a0a442b88261178a17ac230856f0c6a10f2204cab904be181c16085710811002655c857500122f1420282cd176115d60048bc5157215c61f68607178e04542028bb10cae0dcc2f785750b4a2d240828c21001e0f5c1e9857116f22fe408b814302ea061c5d38c0d172515c62f785750b4a2d242028c0717610dce127826080132d2421c81150c0e10240048011884a0ae40084009977a2dc408a8ab9002e00dc5bc84270872181c2048c09020a00ac0078bc707da0f5c1ea83d3079e103c5fc859d0ad616a42d8862702560f340ed800904a209540918bb9177e06c413e8173054a2e4c0c3832b05a606ac35141158c0e2f1c1f683d707aa0f445a48105184e30945d88405178a004c6158b01003630c45b8840f022a16742d1856b0ae2189c3228c2f17820dcc129842507990dce5de82dd06e530c62338469177e019c5c94c2f89f612221b9c373055d30ae3038bc71692309c1eb83d5184a2ec4009805b172611a41f68405178a30ac55c8c2d820a005c0a381189857168c2b88645091213ec1988bc09853109421e4c2787ae0f540ce818716022e4c02d8012984b30942d285750bde2d2400f824f07da0a441334c259692007c08283ed022d308e1278268984310145a4801f1761307e1328441183b17ac60dc64b0c6904560838607178e0fb41eb83d1080a2d245e28115022e04ec0a2818716f204cc5d381e71725181e5a484071762007c1278403178a0fb43038c1b0cae099260dcb4908062f1460484071762007c1f68c198bde15d460bc5a517f1181e16c8ab886e7181c3228373091213ec5e04c158ae219142444c1387da2fe2608c12b0b6215ac2f38268981f12fc04681be981b079c0b84c0b82722d2232bc291178500462028bc5169230245e183ed079e00ac1298461002210f432b829c9813051c55c401180220bbc178827d1771301e00c81090272100408a4bfd80a601da2fdc3ff033a04621bdc4bf011a0d5a1b9c37306f62efc12a846700a60c4a2fbc0770b0b168c296c63b0b09110e2fd86550af510fe2c786250ca10efe22183bf087d0b0e21282c30881016602c805701e914ae29585330a5916be08781a317f90be61da82f88af315e42d745ad8b5a18642fb4c058caa17ea2f9c56b0be5300e32a85b08c6315c4303456d8ada18c232bc5fb0caa18ca2d5c6570b55300632a85a88b67192c2d944538116004a227c45307a2113a5ffc0890025218627880af07011cae1d882a105f1092e11c824a8e3f1cac43081d3038e1c7a430c72b10c207143a0472b83a2070c0e7872a97fb016c23a816e97f703ac06d48e78eb60d844734bcf852a2f3a5fcc10502292e5e5fd8bf917fa2d6c0bc8b9697f72fec0c7817703162d025fec17d03262ce25fccbf917f72fec0c18199166d2fee5a8817f17292fe65a18b91030e2eaa131c24f04c5) (ReplayFast.packedGroup 6 0x24ea674c14717f10046213801099cf0dd414f4ce585220992671c1750791045608a843c99bf10342308cde99c301141c782c299bf0a2c20f4cdd924204e44de4a4b899a1082491c427084a272c64e8a4a922b245464e8922927f140449f4cdb822e30cc1324cd990b2073444e4a5d80a609041218cbd02e611d452e4cd7805a00bc4de8c9d143933560e681d50fb1334e66983f507e625da669ca2b08022612668c3cf07b21132667c2410486333602d81729997131c4244cc987c21292663c51d1959312e00f8c4b022d331609d8bf8996f09041218a33196e275a661c1a1141132fe0168042994b15b420f4c9d848204ca502c60f0c55189e3138420935b109c2cd49ab890e32741e449a788520a724d1c75b13332664437499f8b3a045a4ccc1c9039a22924c8c3f1031226422fac275062218c42fa4995809a03a22c2c051030a16124c8c469197d263e2b985a492cb25944c78a6d098e29924c7c4cd099229ea4b2c9f913fa131450249119222269c1db89a2927f0fec08c8115058524464b28ca502ea263c49f89990802007c08c85a50bde265449f8999059a244249fc991066224fa4cac265052226aa4c8c965003626446528175132a267a4c7c965135a263c09c8910933f259400d899f12ca0fd44d5499f92ca32940ba8116932b16942c38995133e01d2660c29104cd32fe2628486935b259465c89ac933f024c4d1499180a601444cf8991197b0904121806780ce11ec0b94449885e112260ac117182a168a659ccb3008532ee45781cd10bd1f7e3fa81c90fbd32e61208c34996f11d40b64cb5805a0112659c57d0b4132c606a80c1195f1e243c382030f1d32b6120822c8b0b01d42c283c89957006c03a8ca98b0a045a653c46f00aa0c42652c243132a1c2c651c53b0a92136a419c8330e1e072441c4ca18a76152426b4c9f8232121c64ec63b0b4526b64d68147122108ee11d84e30c51326e00f8c1906e5326600d8110992f0a4c3864c95817213d41c04c938aca320624a84d698cf155463341e38146138c0f1416597fe004c0b281be918b3204183830111891ef618382ff0f792fde18087b2819b03ec0664bcb97962f242648bf6979713142668bca9913239c6444c91818a031c5444c8f87160e543bf48e786d6239a646c43b0a111bc61c586f0991703fc04e4c89990e23341b68748990f0d7c1b0874e91cf0da41ae876a815302a406a406586da239a030c06500c203d2642c0fd0426155c0e782489907090405680f48ef31de41c587709903235417f88fa98a704c422d8c5298ff02ac6074c7d854a0b9263dc17518d62e5a63cc1e518e6092a63bc1010cc304940ff84eb014e198463ac1e518e7173c2ed4c7188f223ba62dcc5b04c9310e1138c4298c704043304479860a0c1c45d40cd814613ac1c681e518c603321e5c3cb016605aa1e5c3cb08f205b2283c4e10a0d11e623c838098df02240dd4c6d815201ec06b44d982ae1362635c05b02d531a6046835898cf0ef430e850487070a9c05b838298cb0a8429b82f898c7164c2ea46278ada189a630c31506f5317e0218c5d8b0617c262dc42118b315b42f44c578c3a0ef262ac58d0bba0932629c43705f1314620b827e989f10c409842ed866a0bb2626c5930bc1312e6198266989302a40558012988f020c04e4c45815e036a621c0ad106914a629a853d0a5131060228441187f160c31c4c3d896e153a61dc45902a130e62b6859e986f11a42cd4c258432309261ac431025d215e12585070c8a176a424c84910ad304e0578c1290930c1c4244c338b4e17c2618c249185f163c04e4c2d97fe07021c2c4f50709021e2568087069130ae05384eb03c92aae55581471719309e042809c984b155c1254c21815e0e0a60fc0ad0459304e15083829823051c60681150881303e15280388cbb18f427785cd0cba0542333c0b909ea0e0a332c0f90cc7158412546618ac6092a321c5d70c85197e2b485e68b1f163c2f0465d81ce079232dc6310bd919561de85070c3b191430e464f8c52186a325c0e90c550f3631d83cc8c830c9c1bd46358aaa18961ca83bc8c47019c23d817087ef093c60f401187ee004230cc2c70c6917ee16c86228bcb04142fd4269849e09a21e4c105079110262b2840882b7042c0ad4111820a0442126c2390499054611f815084eb094413a4123820e048a14ec2530539054e11f8152829f08fc0a74117820a045a089c10502250466082811882c3042c0b0415d82160572124c2390491091e11c8246848b08e41224265849e09922f1c01d04c50c4612a831084e70944139430f84aa0c3a2cac5e50b29175e2f285e281d3189407445938c4a164a2c7c6250b1d00362eb800c8b4f175c2d345838bae160a2e2c5d70b8915ce30c85728b0318642c046098c32182231fc6410c7d16ee32085ba8c1b193c30646458cba196a2e7c65d0b9d18a633086288aef19842bb46138cc2184a2e6c6610b99171e33085c68c7718ec32246178c76185a308c63b0c21172e31d85ca8c2b192c30a45fd8c9617f22bec64b0af9166e32a859a8ad319542b446038caa180a298c6670a6118b633185308c57199429846298cbe14c21e6c62b0799189e31483cc8b37189c1e645998c5a0f32074c59901d1165e2cb80e88b2b166c07445778b2a03a2006c577001915ce2b9800c8ad3)) (q (ReplayFast.packedGroup 6 0x17c42c4806507660ec41ba8a5904ba15c419689e712ba014406182f500ed087e49a8a4d053227341a18a2d0032087c538873d14f20b6413485f10b061cb239ec2e119e51cb601680190282010a10fc935053227340168613068628b400c83fd04c617c42c1872d12ba087c53c83f90282109c022838f07ed087e1fe8935053227340168343145a006403283b1076a10bc10f82b1008a003c05d80c700fe069450b472d87fa24d41a18a2d0032030c10f8cb48c270d0c3098a2c8dcf0c04465466d866619b21fec343145a0acc15e8d2086870194533832f068509ce014841304e5019603282b3126a0aec1698a4d19e629e2032c3fd145a299c2a3853909a61b9c3968a4d0096019416e834280cb0ecc032472d8e3628f4025872d14e20c8c52c834105e20ecc1da836d11e91cb6025837514b20cac336c95d012627fa1fec3fd003e261a1feca7d07fa1d0c53343fd94fa19b423383fd184617b431d848714fa348c4ff471381a608d2336ca7d07fa308c2f6863b07660ec452c825d0ae2279c2348a670e2619b4243471386da012a373c04b0a720ecc2a383b114ce134c1b6836111fd17f61b08a6680070afc21286050c6217f42f6829f000609a2336c187130d184e53382858e360a1451e45918582308a1bcc2e306e710141364345984630cc4974343876e29c2008c14100210c2e1d983b1076a0ab4155800f07c20c8217ac185130d0a661d883b5006e10dc158421f8272261a025ca670dce0a641d983b500960c8c52c834104f628f2025c04b0dce0ea4159872d070e0a6448485390a8e28b439e8a7d0e26134c1fe84e10e7615541af835d0dde19b41b980a501f617b431d830b090e087c3a98a5906760d141a180690196164430985770c520bd41bc475387660ec42b8832713ce06244ae430b87660ec4185846914b215c44f34743899227fa39ec6e705320c9452c83410e3628f239dc3b50e751cb6396804b80960bf4180875880970ed43a983050ec1011e023804b0ad11cee1af87628e270ec414c85390a8e299c26987128e5b1b9c1d383b50eca0c043bb46eb80fa1baa393cca900dd1c761d983b11a351c6e1d983b504f51c5e00f8cfe8e2b0b5c611471386be1dc2374c4a30a4d1b9e53885410a72151c1d886e909aa1c54293871304521b9c3b8838d0ddd1b9e53889ff0a72151c37487150a821c4c293822901e60ec4373873d0396070439346e7876a0e3437383010dd91c4e3748a7d13fe348c1da871306021c6238ac5390a8e1ba426a8a7d14e20ec438a87790e360e2c24087168e3727fc691871c8e2b29c41d886eb01de01f406b46e994e20ec437487150e36128c375c6eb071a0e543b9471b8dd21c544ff8a7101de1c6c03e80d88e3703cc2a383b1045206840df871b0e4e1cf40e5849d0ee11c6e1d8838b0e861cb40e5849d0ef11c56538829907621c5c1c5871d092a1c6c1af8a668dd327fc0798547130e06440bc895d13ce178e0e085ae85330ecc1d889ff0ece0a64538838d07161ba43b68715092a128c2f1876a8e2b150429c83b30a8e1354293876b0452178e38a81d10e750a666938a2d05320acc1d989ff0a72151c53384db11ce1dac2648a7d06660c944ae8a59003a014c2f185f10b12349403a4299876a0ecc3af83b10ece1d5414c8d219a422932693c9ff0a720ecc2a3832f14fa135453384c90ed530ee0268c3a9a4b06444c348e987660ec4471838b11d1348e0c989869a4333cc49a82d914f1347e2b082469a3b01741904d1b84ba15c2679c3b1076a30be21782aa8a1315542844bf7810a15740ea8c2f0499215e2ab84e110ad1ef621283f919e51eb61128b708de31ef45fb87ac8dd71bc43754a4b85260fcc5254ce7805e0b146734d198b3a2fe2659c2c71965305e2c08c16996700bc6594d038286340a304c3e10269170e30485c29a2f0c4400382749a2b06640a1811897fb066c0608bfc9a2710c42284d1188621132687c3f517f1340e0cb80c10bee046261cc3ef19be30e45fc4d0185a6118421e4cf5805e0b1c021429d805e109414e4cc5884e0504095429d858e0a72497c01f0231249e02a817f02c2340408c42d5922e340c0bf891f045e24bc16a832d124d0b560bf891f02ea100400f8cf5198e24dc66282d519fa196e32d8c22998b05d40bf891f198e24dc200801f06ea331448a4d038802007c488832d124e11bc02a891b0366340a686cd01022d08be0d2824101a608ba512c28f05222992485ca25121e3304200801f1215342e2008d09803e045a485c9171216246c0288185022e16942c38075012624aa67ac5a50bde33d22ebc5d7099d28964878cc113ae28944a54d07836627c2512ca25003606140288cd3022e16942c38075012627c2682c3ff08d2340e08b815f1a0315d42ce4ced880233b267ec05519f933fe60c8c22845f147c1174cfd88de0c4a67dc2bf084a11023bdc2410f961f34100877a83b306cc0ec465384061f322ebc5d70ca518de31d86368b3305842e2859899f3157426786530bae093267bc0bb045533d61648c229983243c6608401124133ce6118c1d087933c623a81a102d93306660893294bb013c52e4ceb823a04a42cd4cc18482090c490801f19d631ac0ba8cc099df131c2434ceb921624846758ced803e33061e485a50bde3302675c241048605d40ce816d08ea) (ReplayFast.packedGroup 6 0x17d61d983b111fe0d741e345c587620ed452a837511f20bfc4684343809600ec02e85010656002c1a184c514aa0dd41d883b50b8a2304178871b1471171600585b58e360a2c51c434394de297c1ba83b307620d7c1b488c8858b0b141a18a6e8a030edc52343c78766321c466430d878e0f0c68b4271861a09c42b4429b881e266a02ec04b0076002c29c83b30a8e0ed4269805d143e28d451384c5133614041ba829b14460a341898a1b07b609e2280c99b01e60ecc2a383b10dba0cdc2b889d9037e21dc1fec1b313e50a6e2078107098a0fc4129837514460c4c14d84650c4d01762a3803b0a72134c025800b07fa0174162c4c7098a27ea02ec2c500b90ff600583fd08a3103c4d843fd801629bc2a3853909a601741a1c4cd140d0b161f983c5081e26c419b801907660ec412e85710e2a17b431d84871326061c4b3405d85ae00641f9824f07660ec402e8a5114de1c542f38c05058a0cdc12e857113d6042c2cd829b05ca23b214dc3b3076a0a6c47a83610e750c4e1d983b11a390b161d983b1078e11946738d1d14bd017600c83f30e2a17b431d805d066d031e02d817080bb0fcc1d983b104ba15c402e832108ca0f841e98483090e13dc27d80c7030e112c4f440c78896262a025c03b0016292453a83f10096031c1628a290582308c2f4856d14c6131464b42c5801629d429c85470656295c2698a63098a0b141468262858b087c1a082638e3628ea10fc3b31199031e0258001000a0064514832b0e36295c5318a3b08ce0d0414685f48097103c4d4403b801603bc01d895912a2035c162802f0096257c10f831306860ca44a683f300321c542f385f10b060114063826312910d0e4ac80ef01ae254c1ba83b10efe031c64789490a3a2052189c02f058a05d41898603127a0fd400b82c30b4a16042f780451846031c4a68949065206844a9828512890c4e0ba859d127a0b0e1fa80170231087e01d895912a203bc06b804b12be002c161859d043e05d449e80170791087e4ac80ef01ae012c4af83130a3a08cc0ed821f12a60d0c4a281e7128604e449e434386ea01542378cfd0c1617140b0893d02f2251a161c2c3062725240a1893c8587180c20180ef01ae25444ac851d04c6068449e89450272250c68982e50652254c142c37519f9098e28e8603180a08cc10f895306ea339c67e8429128a079c4a1421f8a3a100c2a083b301de0ec412e857103f20196218844a809700bc162800b07de109402589530652253400c8c230bce17c42f58c050b06306c14f8263043d012e212825300160dd467385ff180a18c42f3863319fa17ec4a2894d080e012c4a1806504c7051c49e406587de0b0c27b85011292079c0d08232809711d400583ef0a72151c0a082c309ee14044a481a109b6129201dc00b066a0cb401d804b021201945318a57149228a412a842907e600641608c230bce300c301826300d6278c02a846f0622166c1a0840b050228ea131c1db025604e44c1406580160cd4196803b0096019450f83f300320b5c61185f10b4e301c4bd406588520194511837519ce18042ff85b50c6233f44ec806b03b604ac09c897880cb10a416283f30032308c2f38c0519ce25f409c806480d711d402d81a302e1012e2a080ef137e27044e189c713920fcc00c82c106ea0a4c2c885e70be217a42f58c050c06160c2b68c1b19ce33f413183c31366273c23a805b034605c40fb85bf09821c3201dc32d066a14e41d98547076200ec175806b050a289c5118a1f14520dd430c804a850b002c142898305eb093c2fd814700c90a1612785fb0bd6306c2f885830bce301416c801900160fbc1318a4705260a1464d897a850b051c4bd4263805e1094673829f043e051c4be421f805e3382035c2eb0a720ecc2a383b1149e29cc5358a5b14620b041ba804b91c60d7c26d88ec80770cb419a800b01de0ec401d8979130625f44bd83f300320b5c38a8375005e179c2f885ed0c06160c30b8cfd12da11d402d81a302e2079c06d8975018e01141cc821d0f1900ee2018335001600ec19a832d009603bc1d880db00d6288c50f8a2914160dd4063877e80d7005c1fa806504ce1c541498a6280cb005c1fa8c188097005c1fa81430096282c5098a0f141a0dd438a85e7180230143018ce719fa0f0c1e389d5062616bc00381b10246265a025c40300771474025400b80ca0d0c49a800b007625741998987028604e40a38a17139a29e428e82990806012e1728d12807700ec10f804b076603bc1d8806900d6035c2fe87be80d70d0c51682f50802261a01dc00b043e0d0c516893500320194025803d0076261c20081430272051c6118a17139a29e42f382990862100c28e8c050c062934228829f078e0b94199832512ba2964035831280170d0c5168065130e1004005895d066629c453383fd050a326a005c00b068628b44c38401126a0064025806d04d2169453385ef050a099a005c343145a261c200800b12ba098c17ac21f068628b449a801900ca012c1928a5914ce014c14282670bce180c17a4263843e0ecc1d8800b01de035c3df85fd0095002e10f8343145a24d400c806500960cb41998a5914e2299c1fe828504c6179c2f886030b06011400582f586c20c3a134c401125d087e10f8a7100ca299c336804a843f0d0c51689350032184c10f82c104c6))) (q (q (ReplayFast.packedGroup 6 0x7dc1d983b506da106c1b08301117d0ebe160828d00d20ecc07783b1070e0ebc464838d01ae1eba1d7c2c1051a0fcc1d983b10682268412e8571132601441b085b7030a259a193c01f12cd0c2e4c9899113610b6e160828d00d214e41d980ef0a8e0ec416d89a91226035c06187af0f620d7c1c5805d19021eda16dc2c1051a14e41d98547065e134c16188cd06460d044d042c3936213144d242c18e36267214dc01b1a050a0628e844a83ef102c207840d05022672095c01b00e9042e07985470bc50426008890c81a704241f789ac80ab073c025c0990087163c124403b80aa11bc2cc40118076010c008873d13060edc4c040118022255c00880d30076002c29c80ef0a8e04ac4b184d3098a012c4ac80d70b89012e14c8943084e04242fe83ef04b6042c191850112a60954025410b87660ec44a6833b049e17ec2b885e702162512095c03b0022002c069812b064a254c12a82991286109c0a083ef065e25340fb85fa825700441db89588023034c021803b0532002c4b5829b130604ac4bc832b12fa26040088335131900461f784c508ce004431b82c082572604095898d00320b6c2138141005a0fbc14983f704ca181c2f385f103b6180c2c1806b008a25b41c78cfd065a25f214dc29912d6109c0a083ef066225e400c82d913020a4c14d42c189f6120a156c293192e3164132429b84ca07de15685ea8257093c0088c1d0bf5034e4c5804380760a6412d800b07660ec41fa801700860a6c06981f712be0b04193812b14b615c4195830b13d228c419682b304ca29fc2f881870b4e0b0a193c40f135d04ae1d883b5020a0fd414c829b064e04ac21182ab05660d2e00b8bf90b4a160465f432785320a6c00b83f51a3101fe007807e82570954601859b025611bc23381db13d201ac53f42c18e3628fc1468a6a855b306c68041f78076010c069800b084e0a6414d83f51a02005c1fa832681a700ec14c804312860a6400b829b139e002c06982ad058227240fb83f508c20e541df83278c72169c67442c180160fd414c82c105ba26fc1488c9a85830a641d883b505560ebc211833109ee26fc4e3829307ed0ab616d82d913920cc44df41f7802e0fd41d883b50581034e00b83f505320ec41da80bb01a602ec00b83f50532150407780db03ee26ec15685a5181a0d2c0bf89d100d626ca156c2990b0217bc15682b305ba33944df42ad85320ec41da82ad0056011419882d9137d034e06989c905b60b0616085a50b42160460d804500560ac42118d008583005c1fa8ce88537051c09c89ce8087005c01d80430272050c0058cf305660fd416f8299137e33942f885a7137614e42a389b719c6045c0c9817913a226cc23a84db0b7d010e1d8803b076a10bc158802b19e6005c00583f5182e0acc00b804280b7016c03f416180aa0582119c2f104e5087e62c8266807700ec10f800b04660ff421482c108a20b1c2b78331053625e423087bc853710a421282c100160fbc193810519d2094c2ce85a50bde16445118a350536119c2cd456f80760ccc10f4451858210a44bd8333064e290c00583ef14a2119c00589f7098e064c64f44298852005c4c54429801610a42f885a71a1e262a214c00b066228c41f985f487fb08cc01d821f08520b041998331001628c41fe898b0bea17c42d38ce31406002c29c854714fe13542638193109110a60a3897b058e08cc01d821f00160ed4230833105ce237417f88b885830cc42144233843e00ec19882c1046610a600b860084671144305800b06620ff4193897d0ade034c290833312e2263421482c50522119c323817502fa08cc0f3896c8adf182c228832712fa002c19883fd12ea0ccc2fa898d0bda119c31d856f090e0874241456f898a2602228c333028604e4305800b06620ff42fa85e90ada15bc53782c508a2325a2b7c5ed0c7617c42d3800b06620ff419385390a8e13546718613141e15bc4f7461381a6148411982c51092064c0c389b703ce274a305c00b06620ff41938a2312f20ccc51a8a2708ce13144d5819313e50ff61fa860a858300ec10f833100160b0430083fd0c170fcc4bc4601803225e21fec03b043e0b041988979059a00ec10f82c107fa17c42c1897b005e010a2ffc43102690ff619883fd0bea0aec50f43fd85820cc40058ce512f10b061938333002e002c1fa833105820ff451a42c1802e002c1fa82c107fb30642fa42c180160b041988a2313b201542378187058616742ba815f07fa266a2fac2cd184510a64bc898d12fa25ec4b5824f07e600642338591021210a42f3859b081e259a160c5f50662002c4bc897b07e6006401782c118be16422fac3330662002c1fa801717f2168c31d85a50bde1c742fa8591148627dc2b78a508beb0fd451a8a2313e615be233819319dd0d0e0808563049a15bc5df421f8076002c4a88343043e25341f9801905820a1c13285e70be60bc413989408217042c2cd846f08d2254c1928962843f002c29c85470bea0cbc4b1895709a61314191821f0682254a2fac28d12ad012e2fe832f12c6255c23384c50c4d00ee077803b0096256406b85f48bfb103c4a045f592c6002c29c854712ae134c26285c58bea0174280c28d06871c6c4a7405d871a1ed2025c03b0096017428083430656002c29c854709a6171419585f506ea0f1c146871b146d) (ReplayFast.packedGroup 6 0x10ac1d3809f05022f041f88bee813f14fc29b86e8807b10ac22686370a8a00f404f80cd08f21dcc3e0409f87ce027c2a584d10f06318a2a5c79718c608543ef8702819b17842b58bbf08f21a943ba409f848a09342b08900807b10ac22684050942151401e8521013e07540e58729037a067c19e409f807a07ec11284a10c6e002464480e5066e0c541b68369019a1c1201ec55d07ce128429f85370a8a149c1c3854b03aa072c0d7872900d21344376890d049617842c986411772027c072803d0e61243610a82010ded1bb637686e48c8315ac1de454b8a7e14dc25085270c6e0f5c1e9854b035e00243208c888a97152c3b881a88a9715741f3824d0bba17242c6854a92130db43a2454b86fe15342a580b1035e06a407a806902aa02040db80950e511bb618386ec8e531c84183872891ff23fc2318295120b0db437248ff8d4a1bb2072c36d01c91e563ca830711fd24063e08215102d23fe37287770f211e5637687770f291e5e3cb81c90ddd1dc63b281728e5b1cb43b847a98052048a312c07d01b9081e2a8836d0c49081610282070f51034603680d091f72bf45c88185168523e63b2801291bf237c39a40c981ee01b406448df83a620e20b0c46902c120f6572801715111d1e18387468e872ffc2a6854b0a8a06fc3a180f48ed30c1444947658a9a152c02f8764816302d4058466b8d9e0dac3354743821e018c009437f84b20dfa1afc74306da0d7c3b447a188ea05ba1bfc25b05ee0dfa396c3050602237a328c72903961cfa30cc7af197516f647883950f7516de44d88d503aa1d321f3c10101f603fc37142138e5a20f20fec1fd0422084c3d043dd83aa074438742498aba158446a40d18422092462680d0863f14fc2a283e708fa0c7c009437f87ba0dfa274c03301e913460b187790f590fc62638bf0879b18641d74153895608fc02685b70b7a1944315815309a2133c27384e9023a0fc41e6484f87220e2c4274433886604ba3a3c3010e8d1a26344868707d5092607c8211049123d60e7884891cf128c3c644a5894a2e5a471c0b50261175e1d385228903075464284810bad117e18b835686ff0f8c22f431b86360a841bf48cd8856112a465c0ad0446058c0fa48c987520372460c10f037921de29f85370a4e14941d3842b08990dc622e837090c31e0410c88188097073c07e804a902b14fc2a28317092611f2025c06d0422012a408c7ef03921f6a3efccd50fbd1fee29b854509b51a5e34a869707d51fde0c48b3c8fe30da41ae8810819b1d14372872f0e96049401e80cc8f9b021438a46f38f9a07540e886f28f9b1be40e987cc8fdb079c09747bf82c6302a3dec0f70aa20e541b68c570a111db629b854509a50fde1fb876d16ce06240ce8b3e8ebf020c3af47af83aa072443c478d8756149a3bfc1630f591de607581be8eef020c0db4773872623ba3b8c8fb05fa23ba1a4c4a90691026604180988edb0fdc57443cd879a12223b5c01f18451d9e1b5836d1139010e07e806d0422010c04d476580c603d23afc36b0ebb158c38a443f813a10fc2674755811a0702364c0630d9103860368094819f079c0d5409f819e037c068409b813e038404d4753833a0d123a1c77506c2240239ec7451126075445d40b18162004a39dc55d0e291cb639f81d3115d1c5607e8c308dbb02e40fc46a18d421d32364c1e902e11a961b586a186da2352336c367184d193e40081d50fdd191e0e586f48c6f14dc2a2849b09a918c60f5813481cb0da437d40c9813203940644627898e2fd230cc4eb0c9d134625584d08c27184c10981fd0fd9184e3f182070fed184640587e704061fc2305c05f02dd00ee12a803a855b0fcc156446f88de249a303c3f119dd0b5666082d486c70d8c5fb4605830e3412300c3ef1a01161600d85848bfb154c64643af81f60eba2fdc01719d101c600d80708503100c1404591803216422fbc40f149517d600a8bfc8bc7006438a45c587de337a2dfc3f919f516de11f89948997100426541e3841a078a2ccc0f9184915c61d18c128adf093c2fd42478ac6091a280c3b110c1132e00f826489071a9417f86a088d7043c086822d046a02b40fc434588020d12228c2a505ed10a61f98d08883712fc63441d982f20762206c39f081906de25581b6881b0c54205c0af07010ff607580d687ef0fdc5d0819d15f50fde0c3818516450b5616a8920878f0ed407a43bf81fa02621d7c38d07790df615e8375050a0e6430a860486e3116c1f542af806a0df41574345803e0d12193c56509a50c8624e8260861f03ec065430d85720bc446e430b8646298a179c46902bd0b6e0ce818912d90b0e1c5875c85830c043fd428d80a601444ee427587660ec4239832084cf11d4252425d803617dc08b410b880610c414040718322045a023c9a5008e266c16d80111225011e160828d03ee14e42a383f3064e011c0848967020a01c44d0832d09a60b0c1e3407184a20d0413385e70be6180c186859b08ce11bc4d8810b1325011e19383f305820a34482825103ee0ecc1da82670bce17c42f685e90be6180c2c4863b0c2215b41d789a907ee09744d0834106220c3c36488bf04ea11ac2728047004e0efc146807106e2132c05280fb01d20bcc315425d87660ec412e8571064a0c2a1fbc3b30762014c02889a11a36264a1dfc2c1051a)) (q (ReplayFast.packedGroup 6 0x28ec00b8253020a2fe4008804714ea20ac129801717f2168c31d85a50b0e00bc1288105120e12640ce8573195601dc244879d004e008c07b80bd0aee186c10340478b4a1c6c51d825104c612642b98029008d2176498801704a610045fc85a50bde16445248c230ade0acc6798a72905b0b7c617425384a629cc0a3893084c70cd44ac425384a624c409c81431392042c509425384a6272409c893084a729d414c8a49105a24c4017819d003612641ff8105133e0a6452482530ad226a40148262905b0044498449980a6014424c482b88d2119c24cc9e30e3a295a224c40508910d4e25983528917126424583ea816702dc05940d1839e0342411c2e1089109de22e827705f51f9612d84030fc902ce0598012902b32cc606438581720e12404c3ff09fe066437c47e5885e0faa2d8c1450b610576234818702b910ce219813305f11f5612184b50a9d1f06114852a8f5f1ebc0ce818715ed1ebe571818916751e761ff8c9e89e713cc0fc479b842e092a258c9fb13f203d2257c4b1095e0faa3cbc5dd09b90d26042836706911e560ea84dc8f1b246c16689f08e4f0d3413f466389660d6230ac6150731010e0e780428ca7105c2a745b980361c9a1ecc3df04f90dee271807882a30f3c1ec844a81cf1f2c32987d481c714cc29e8c8081bf302c311837a80f307fc092856108ae01e40a880e301ce31e203cc5b909de173c2ec81e501be198a023c047001501ce03c800500e51e0e4c781108abf157c2aa88b08b17162c5da82831775117e25b845e8bf70fec2fd4755897e1d52138c25104e11dde25181ae8edf069c28e81aa85731dbc16582b88ee71dcc16582d315691dce5db82cd157d1dc60a38b2a894304fc25042b985720b4c56647318e62051c0a08b2e8e632aa409d8a96827f04fc398464f96ca193c56d476f8ede0aec1668be28edf2b4415a8ad2827f052409f814515211cc63988a9502762a9a398c1470e611da6183830305fe23723b2cbd305222f323afc3010d991d0e5ab8ac902722e122c7c58f0489185630a85ea8e4b100400f8cda8dfb1bf409b814315511c8e39287228e7f058c3f542c185821ffa399cb4f157e04e45be47318282052459647258bae2cc40a08a988e472e3456b813916c10d1e04283468e131d1c3a6436381fa0d8a18dc31b117100c601889a68e0f11543f946fd965e04f454b42d785ae0d12001c00319f91be623384888cc31bec39a872f0e0a19843a546d586060c1c36a42fd85fa230a374c90911751b060e587248c9f04e45c745d782762aaa04fc10f11f100f601e85d7013d191e200834a8baf14fc29b84a30bad18fe23088b88a4b14943d187ef041221ea2efc7df0df1027e29b85450e52027a292c525042a08043f245258efa07fc3cd44d1839a21721cec7df0c8e1c0a04fc03d013e0fc429f85370946149429181fb044a0e1c1ce84d08b8f2f240a38b4c8b170a441458bac89a30f9c44084d1060a162c404836d0df9162e2c5836d11da2234330882a8b171d5c39886610e0d1346268836d0e021ccc38486610edd134648188171122198441644a195962e1c09c8b5889230fec1a544558bbe1e040ff879c879b049461d43838c9e1bea187c0a5071a0c3a1bfc3f506950c7e2008c9a86370c04459423d83960754391416590d20c04432409f845214fc29b88e6812f03f404b403d8c7e14fc29b803d04520eb4374403d8c7e0dfc01e842b0a8a027c26888c1025e1d0c0b282a502a7054c18383011129054e44d82ff1151027e04f863f088e0dfc01e853f0a6e115418d83cd07ce156c1d384a102a60c0418388950d6e21641b8823d0956020c0e68491013a149c2c582250b8e18a443d877709d6055444c8383063d054e30c84a3074e054c43b46bd845201f40d7463f807a0fc61f883070ed10f361b684a0863722bc183889c82a7156c07f822509ee05d429f84551046217c35f86c10d7a1fcc3d2887f047e12ac04180a3024a0f340a988ad063622a2250c73f060e1cd21f8c8a30606226a01ec03d04520fc41d6862487e300f4114842b089a128429f85370f1905960e0816501d600e2153c63f08c5059e2b08462813f14dc2a28728807b027c01e844706fe14dc2a282a7074e136c3358c890eaa128c43b822502ce20541f846cf8e060dac40042a7813e00f4223837f0a7e14dc2a283a70946135429381fb11022314153845d071a1b3c3aa88c10e8609fc22846cf918a14fc3af83070d9e234418dc31b06e11d7e3ba88d510f21ebc3af4729892e135a376c2a105ed19062b084630c86198a2efc21504021fa21f8c37111890a9e3e083070f69027e2ae83e70a8a027c126824b03aa0fc437684d11219027e260855d007a10e429f853708aa15142f085df0b2618fc04f8c8911fe1d5425183a70a4e08940b381ab00d20db41b4872f076e2ee20b3c771033e11ec19c409f8bc215ac2ae803d088e0acc1bf842b0a8a027c26888c1025e07040758089037a004c0b3803906e20b7c153864103aa1bb41d787470edd19065e18b7915722ec45a4854b87e60d2a04fc5dd0b9200f4159837f0856027c1f88bc316922ae42a583f506962de4097822501990d2e09c834a8a970e1c29f810f02aa1d943ca8013071a0e0c2a583070e961ddc433454b90ea1ddc3b743f183aa072c39440cd8fd6238c5b8409f807a) (q (ReplayFast.packedGroup 6 0x3c412080ed048607743eb81b3096101ae0a2813700d629a2002c0f101da25fc00281a50962029c534806f028e24aa053c97f01da03c400284b1034a01bc048ccb9138a01d609c892a80df152429d84d7004b090c0ac4005925625fc0128a691972271409c8004804b25fc4958147000b055407880ed048612c40d5849d02b1000e495800314d20014012851d00de05d4656406f800629a465c89c512fe04e403782d714c101be4bf800314d2001465c89c50272100400f81190b4a17bc01285910a3a100c4118a44800b00944bf800513be007c200800314d22844495806f00d6050c0ee846f064a294a037ca6112fe00144ef817f02860b5a012c97f004a24aa035ccb9138900960018a6914da00144ef818719722714010c139004100362908cac800b0904121800514da00340ba819d18d62552006ccbd000a097c1208243001a31ac19d400d84be3304006819f1422050c010c2cd0689003665e800504be0cea002c25f19821004120824308fe01ac23a895502da29740d0829b1421000e12f8241048601d4536800313be330423a897f05b205b40a381750689000e00189c5125625fc16c84908007000c00c892a8007000c50882410266291415f807514da0fe4002892b12fe00bc0a4842502fe303460885a50b020114106832d08de294a002c003142209040998a4512aa060415f83f91256052401780c1008a16042d2811912fd000e1208133148a0afc03a8a6d07f210e412f824f1222041c121892b003200bc001895500a20014138851f05d6298406187850f26164408d865e800b01d4536824102662914488892b0006255400681fb01e208dc07680bb01ae147c25881b3059600140a3897e800b05ec0d98051005e006415f842507f2093c08380450af615fc2c18575180a166c2b4852d0b9618e40ad829f053a13942368025004201bc2df80a708b20244002864a801b0904099800312aa014449581fb148a0afc03a8a6d0872097c488822f0a3e0034090811f059500361208133148a00bc00c82bf07f2093c4888107001a17c461142cb870e0904121881b103e2074271810118cd09c61208230845f2554495891101da090c17580d714c2030c3c2811d0f25000e522807514da08bc530832d14a60dd4001407587f2093c1208243059627140998a45084a0afc49580190ade00bc2f385f10bda30142c4863b053e0a741ce895500ea05d40c4819b13be28440b683e10fd901d630184251222041c11b82f313be32f4529846700a60c4437c837704e2166c243807509520d2427c841114090bce2ba810708d201442cd856902420bca1cec5a712fe09041218c0d02ea061c1ce42cb859625fc120824302760d140ba83c1833a061c4aa839d98d6277a0abc15717210b561d98c3c83c3028c0f041e983d205ca15dc3ff1a290ad630c877484c710042f1425581d607d2129c2010cca028c63a41df89d204b20ecc1d911ea1d6a0ecc1d103aa1c4204dc09b01fa31520ebc2d1059e2b420dfc2d5121d05ae0b58ab5056a2ada0b5c2cd05762eba0afca9f026e2aba020c2cd0032099462e8040817b0b2c05e415d82ba202c10187e682bb085c0ff888e82b30e742ef414d8f5e2e6c0c28b14822b005c0a388148223051c3fc40d5896a06fa05fcc4901a901263988b8b16ba04e456840058aae15440eb400192ee090c00080050092248466b8017029a252c05f89d7196e067408a87c8817f24441218185017e04443e4414d92ee248400b8cd7000a012400089110482090c63589d7017e04440ae87c88223041c0ac8157023619f43c140bf84861f0c0ab87c4800b00144904049924205d44bb8017022216746008049000e09541298910809316742ba8977002e335c12182550fb21a043e2816b13ae05d40008911020e08dc0af856905e60f041e284e708da01240128a3313e228ac0a689bd03ba02fc50481a5129505364bb8017048204cc65c8a1d196628ba05fc59f0ada168c2e581df029a02fc0ec841d0122158432540bf8aba335429885b9017e165212ac16b13ae341c488416b82ea00044bb8911020e090412180671982288400b825502d6252c0cf8ccf034627c4504846507c228cc09783ff022226f42ce85a30c76098c2428ceb0f8d121610181cb0909098e0ba82430fb2080c2428cd50de905ae121824100ce28844bb8cc102ea014c66989f102d61f7c2dc85e50182330c519416b848605d408a87d9000214ec2a484d50342125c50482030fc10456121824100ce288412a89771222330400b8cd700a6041c088859d0b4a15a42c3811b0f8e27c40e4812a8003000412081150fc627c40e486f6822b24440028cc11a0e275a000c24104861f5c0028cc1121600044eb400592ee051c66e8cb9145d0006002824304821f5c08a8a0912ee24440b58175034a056c51985c10c0a16ac00082538246103c515416b848609044bb882f02bb05e44f84005848609043eb8115141205744eb800513e1057602782410486019c0b5819f1442014c4a5400592ee0014120824300a205e44a5882f034a28cc1ff8d0d02b904564bb8145026e28bc65c89bc820b0fec08a85fa817b0b341648ad8808f109c2204023930624c442e8a290e3628ec0118a49004e29cc2fd859f0ada1714005402787620ed4416402380460fd40054023926200bc42e8a290e36) (ReplayFast.packedGroup 6 0xf1405080e9068a08fc1eb83e5021a113425086850d261a3c34a869108ae158425484eb0c52176463140e9814203a401d810f021a1fac0ff86b7060e0e72065c0cb0d2d040e01d83ab001b0034074c3e907ae0f941ef8693060e1a22006c00d068a0494050c10f021a00ec3f58102801b0474050810f021a00ec3f583450d0a19c4349820104a6003418284df09d61764345869109de30ec074868c823b0284087810d00761fac34140a1821e043401d87eb0142040e35983070d610286050810d041200ec1eb83e50942113408186bf023a1aec27880e906021ae208ec10d021e2dcc051803b09d60e340f28b830baa146c2c98b89035a0c3a081c10d04120f941eb84a1089a028c01d834518c631dc2ec85cd03ca137c08180e90db60c1c36540e9954e0e840748b8301862bc2081c34518c617642778c3b0db20c1c36340e987423194150852701730cd417240a1814207fc33b40a1821a2cb40878b7300762dd40bc8673094606a2028c051030a097201dc03b01720f5c1f2810d0896128201dc03b0172043c086821704420ebc1418676807702e4087810d0d8600ec0ff82150d6a0a0c33c403b81720d14361810f021a052c09286b503e207cc05680a10d5a19e407c803b0d4e070c07485e1048900ee08783450172052c09281270352127408781a9034e1ad4196817503e61ab4361834502061b7c0e5833517222d0c5b78ba517460474200803a82971b0c087810d16d22dcc5ba81b30d5a0f1436f81d50cdd03a61a2823f021e04340e18b9116de2dd40da814b01d102e608786850d32155c1de829f0ce216642f085db0b2619140ab867b034e06a4034847f03f21a4405c868309c62ee42818387072e10e4176868a82af1a1434c83bd053e19c42cc85db0c8a043c5cb83cb08fe0a6c0fc867f0d22055c05c8682853f0f543418699077a1a14087829f0cf60f2c0ab829b0cfd055e0e1815687ab043c0868282877b1a14087810d077a08640f880ad0ce10f2e1f4810f07ae05d425243bd877a1a120d6c47f021e01a40c481ad0d3d0f16087829a83e7043c08681f303e214f43bc40cb821e032a1e0c4a30f810efe279822a82cf059c3218d1e877b080c3414201877a19c41008682877b07fc10a8674875f1a14361820b0d5d0e7634986bf03fe1aca1c7c4b319250dde09c8b74853f043c03e81a683f30e3c14f40b9817207e21a2c69d060e1a6a165c12508ae1974231425b86c20b2a12cc40f07ea10820fcc10f021a13d40fc425784b2096c17b83d507c6095c12d8345089a112c1d382e4868b095c12d82b905ce1b5c18086d2864b159439443118a7e149a179c55507790bae29e852685c3155410b8bbf0c3a141a16bc55b075d0b2e04283be858f075439d42bd852a2f8215dc49504c1032e24e81a8814b03e405280ca853f13842ab850483c731cc0f1429d828e2d52142c01f08020af432d8284853712d40de4283815a07c2138c28305222fb212ac28b17cd08de2008716845f0ea419b420582c606f40dd853d04a907f620987a881ab058c06a40cf819e06ba0eec4030899069628b850f0a9d068e1b4836d0e1d060e17082f882ff126c130415b8382056620b84bf04fd053653b82d9126504c601a82b08253105c259827e807f1ebc01f4121885610b42a7411f86da020c0e68c8a82372c7c572818715f104660c9818b17ad044e1e88cc8820f189c5f940d981160d5a053c2cd00320992048c01918bd01d65a684c516a101be23987e480d71004625403f829a2d7a017c037086e04c2006c2010cc900160e48c46800724ac00189c5005a25fc00b800d14d2051c05380050b4a160401f400592fe00342fd8a6880070034534897f028e005c1fd806f014e000c5088005048204cc522822d005e0b1c27b8c40801b25fc0018a11000a331c536800d07fe32e44e2834b125500360018a11000a01ac0068a6080d729b403583ff197227140028911020e0904121838700ea02443e5867d0f920e24094811d0fa2044c1e5859d186e277a03ac0051972271403a87c2814f000c5088005048233da037c241084e10944e28133148901ae002824104860f02001c003000203b40fd806b12aa01bc06c80a7018a0cbc53040d9865e0362053c0a7000a09043c3878903fe1dea053c06b12aa065c4bf4077995e07f4102879880df01ac4aa8a6d033601bc4bf806b12aa29b40cd81fb000600042a1853b09ee149c053832314a501be035895503f6001412080ed196224aa035c00300020cc41208005048631ac4ef806b14da060c0fd85430a7603b4530852709fe20dc420820101b61e3a035c003066a0002002c175000a277c65e8a5300de298408c8a1100ee25540d1897f14da20241ff86490b4e01ac089407792fe00144ef8cbd14a601bc5308119142203140298175003601dc29685a300d6326208cc00513be32f403781a1033e0ce2037c00513be32f4529817501e203b40378a6d08ce0464508819f12fe255425883ff0036045c2d1863b0c0e2992053c467014d04660378a6d000a277c65e8a5300060004495833112aa00542fa852d0b460aec4bf40a787fe006c60a4005800a25fa037c003065e0002002c005142205d40018001048201ac03789c5197204cc0978a69148a108c49583fb058e005c608893f09fa29841978a6c80df0014508806b1222))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9a02cc0590895032e2b180ca84d30a1c13487a2850f085c10a87b684eb2eac0ce8afc80b30a7c02c42698442227a133c19516b5098e410870503aa209a056c0ad01ad081e103852284a30ca41aa424583462122059c0b30701077e18381de843b186432882b483ef22ac0e4887283bf0bfc4384115822a0bfc08a830710a906960a2812b82862b5a090c11b033a06145ce4115908e0c044224109872a0e2c3d8410386a2314207ac1c903aa21ba079c31507363252077c033004d038607c81cf01c103462a2841705f209f2005c00b05d9031600581208127002c0d240738016077a038c00b0fa901860058c8280bb002c030405980160912029c00b00b1013e005854e804f002c07a4023853e135a008c02f0ccd002e0118011025633b4005402380e2009c011837900e2009c011804f05ba014c02e898080a701cc02985390a8e0ed400584d3098a2312039c07300e2009c011804f05ba1c6c02983b3076a290453f8a5106820bc4005846111e501ce038802700460c8c03880270046013c16e801114b6290c494811512f9013e027853900a6151c269800b076a01cc2308a7f098a1cb2039c04f0a72014c2a384d307660d7a027c071001607dc38d8053004e0ec41da830b14de28e452a8a6b04a2119c230830d148e0a6415589c7125a108c0a0804e80e301c4513404f81a6013a038c0530a720ecc2a384d71911014e13483b31912014a02ec01114d6291c08a892c80a7009c011832f144d013e31986008023013c0298a0712e206740084053809e014c4e98175004e008c07983b30a8e0ec41da8475001607042d7816d02de003c03989710a3e079c4db805d079e0f44203840304f20ac44f98a0313ea27dc15f813b050e0c7a02ec5390a8e136c133405380a60614027897080a7013c4a3802700460ccc027821d140d013e2a380f3038214e426d871e804f151c079804f0382009c13483b31912098a027c2690766013c0298c8914de064c4c0404f804e09a400582c5109201f4134800b07660ec464485b500b9009e01382b70e3a0c242a3853909aa002c16d81ab058a2122013c0530212013c0498981009e042402980930a8e03cc0e0800b03ee040c15983b107ea006c03881910b3e0b0c2b68a2706521c6c2da802708420734433405381e614e41d980ef0a8e014a027c0f30a720ecc0778547009e014e26d8c8909610046008891c809f151c07983130382002c09581f702060acc027810904d20cd42d780d1099a014c424817913b2007c156405386260ec425186ea809f151c07983130382002c09583f500e2064465585a5009e161c13a828d00a611d406243138a8e14e426a800b07660b1464485b50e9d04ae29c83b30a8e136c6448980818b04ac027828d034205ba039c073018a251c0c58948818b06440cb89ee80e725c449e818d12e9014e095807300a60312131c0f301de12c44c083350b5e034608182b3144e278420081790585009e51c82630532009c53580d11871017602e88d085b70ec41d982db1a360f144a942c38ed630cc68542b7870e0ce2142cd0b080230cc3b542698a72151c26d41d983b2229439b81d31075098e523837514a908760c389708207040c05d83e282070e8c03482b707620f8c13186a30796040c161821d00fa0eba10ec2b711d202141b083b1076a0f5407f838b043a0154450426389ee0f8c1d182b7070e0ec41da807d076e0fa4131832d092a26045138a55003e100461185ed0c2e0e641ba8a4719e60a641558a6b04d2271a131c387056e0e8c1f1807d076e0fa403d84f70a8214e41d883b50a46149c61783a5044e0ef4189817104c625f44b6897906fa25ea131c263030e297c51a828514a1098e48c89dd13b6276413183750c290fa603d85410a720cd4291852714de26041d28227077a05c40c389e085870b0c3ab43a3856e0e1c07783b101ae0e8a1f1c2b707620e8a1d7c2b70762213c42943a3875e0e8a1eac30111c10f2e402838b10150f1652f819d12f90b6e16d8963127a061c4a243bd876a0ef216dc2db13d606144c643bd90a20c0442643af86021eec1c688ea874b0f841e9844c87470adc1d883b511b60e343dc40c5818a283a15bc3a3056e0e921d1ccf307450e96168892487470b3c1688938874301a419c439d8a8a14dc22e845b09ae126c24681f282af055c3584397833a2bd21b3c3670f990dc61d180af01ad0d161d4830f84ba035a071c0e3081109a609d83fb0be217ac2d38c1b04d2011c0ba84f702250bb620a865284af095c24540b384ae02ca05fc257017d0a7e12b84ae8507095c616409f84ae027a058c2570161097612b8c4884a7095c1b8424584ae16a2103c25709d9080612b8bfe83f3095c229401384ae004a0f9c25707d507c614880a683d31d7c36341e58276051c55041b5951e050459341ad96d604e45514157868a1adc63b86ca829711ac006412780c607a208ec2df0891040e2b1855e81d3089439f40d18872175a065c0fd01a102862ab8480807703dc103400d814203a40068345047e0fa41eb83e507be00ec081811d0d0a1a4c33f84570ac2318c2ec85cd01b602bc34884eb09b218a433d84ab019504761a280a1024a0434074810f16e62da401d8b7503661aac18386a88077003401d811d074a311208ec00d0076043c08e83ad17f606ea08ec10f1816) (ReplayFast.packedGroup 6 0x30c5e844ab89561df2258c3070f7512be181830710a112ae1838780894b1ba418286a089430c143ff430d86060c3216ac5190a22111416a449b860e0bfc4794499918a0db4216416182c22e62186c307100d01562b0805483df302c04681ef004d0046008830c892f21843f9448d860a1d320f7c03303de182422a435f86be1fe2245c7b3060a1eaa10dc21b0efa08443f7421b841e086c3d143b5989e0ed2162c7d3060e1f3a0a0c1e7058a1fb209dc64f028204ec3274489882e09e218cc00f06320f12243c6fd16a51216360873888170fac33140ab815621220fbc40b03ed0e7e63d818e85fb1da417e431d873e0c72240c5570f350afe08682be877b08941de4271839209c223ecb8102722b0a233c20108cd102e0ea84d087d703ac20543118622233201cc03900f701ec00940cd888a033213ac431019a30d2133c431186a0664066419b956a01ac549418f833611f40c7826715c1063e0c7818d15d5066e13a83eb16a2066c56f43858a6a0e1223ec1910316064c589407780ee0a1a055c78903aa1b8201cc0ab007111ee17c82f708ba09fa21fc47b08c90da62558083087d0c6e1b4836b0eb50bc6178801281e703cc46842fd86360c1417e447391ae0c04463443d88ae18aa188c53706210bae29a82ea881700e40fc41fd8b5a07f21c2c53d0a8a152416a416f944a0002031c06302dd0996132843c84330c340178384838b0a6c0b1888481cf09a410c407780ee039a0e1c83303861cd40e2885887d3204437d43dd88160f741f488488817237c44e4265983a09920aec15d0c210c7618e840a82e72ecc3928b4a81b305cc03380d888df06a466681ae88db171c55e419980be05ba08cc119033111ae195835488cf0b6c0e0427b8eaa09ea081c1bd020606ea19ec3a900fa0cf21c0c38105cd0bb616d81bc854f0edc573428980be05ca110c2ed158100ee21d80ff0ab60e5401d82210f7a0a2431084c70a5e0a9a232c25305f1116626e85db0c8a085c1db85fc823304645aa818f16c509d613a8b4283332d245d38199178d115602f817088130f84204429d8686224a0d2c3050722235a0afc765051e2f3a095c12b02be06920ebcbd508c22f4a05ec0bd03ae2fa41698ace82bf052414e413f827e057a229ca9b076e2a62225c58f0129112617f880c855f0bdc17d845b055d10de087825c886b090c02f8c6e87c7004c02fc05f07c50a7e22a829f0e0d0316062844e873302bc1cf80d682db1e8423a806380c6017c1cc816c885b1c243a382ff0ec10c6e3b4831a81230244053442b84f609fc22e82f8884b075447a41138a36044a210c91b05b2280220ec01f0839008e2b28022843308643f740c195aa030458d4093807a024a15ac1af056a06aa00ec0190039107600b801b150d104e2a284118a7e11f4129413382660b9a204c3d3089510063f282e487ff094c17d43fb880a0b7c13640c58806144c062844c86cf15741b342b1807a0ac21fbc83d002a2a621b3c1d506cd02fe00680be81f703ec31a405581fa0152082c14702090fae0cb81991611049e0d58127035d01b639a806d0f450a0e460828287d3073c3a743cb91b21d440ea889e85930b241e582d115690f96335836d06d219a20e1c8330386073c39043e380c6009a1ebccf5187e30a21eac39511790f2e1648bb2826b02c409a43c583f20d5a1adc01303f201741ad43518ece0d4439a4135806604d21dfc6f30e0623d43fa42d585aa013a073c61301cd03e607c824c877b058c0664219900608643be435d877a0d741b586fe877b1bec1b087fc876b0efc11a43b395720b4c5e240e581ca1b3a1d8c00b04fd02b6056822c80c309a403081fe821304243db838d11a50ebe006825d01b50e8e5d38b4902862ae2100c0eb0072080215eccb905790e6e4f689b5026e25ba1bbcab306ee2d0a0dfc1bf12150af64b9891f027226e2144c5550ca909c6041875c84ab0a24138825517bd0a2614782890579007600e8a80864b0a3c32b408b81160c92164c2c9059a2aea1ccc241004d06b60d68b28827704ec0a38aac82bf12840af813d02862cd20d2ca99034a2b121c0c26d06620ba2095cbd502562d821bec40704d9050654e814116650dd6399837502821dc21baca9302762a92104cbc518122d2203bc20900ed05760ae887d0416229a104c2150442082444141ff83fe227c105887a83ff085c0ff8888839708f43a7872103961cd21afc8b7104a224c63b8884847b33640e481d510d503d64d180f5047a1cda07ac0f513310d461b48740868300cc318412d801e04b2192c31906a90ad60b1823082c305842e18ca680e70ad403941ed886a07b2189c6a50eea0da43a6430d89ea1b72089c4030226112a185c3e507ae112a0f6c1ed025d0bc615282f883132d4459b818915bd0b8625a832480e3159403842d585aa12ec0f9412187160b8208dc11b02421fdc5b1403f87ee0a4401f408f88fa017418b808e820f2f2c08342ed9572131455e40f581ea073442d42db897a12e40f942c587c205ca161c2570ed90a6614c8abc857f10c40f942b7801e023a0f5c1eb006617fa15ac1eb004d0ac62888519009d0ab601e88cc80b30314225803d00b10aae01c8012853f1e94104887e850f0a1c14f8bdd09922f4a14fc4c7099a2f5a14cc29115690a365bb829116f50a1e5d58ba9098a)) (q (ReplayFast.packedGroup 6 0x194285851300be0afc00583ff00cd017e23a827480b322f41c588b680af04fc15e890f027a25a2019c40507f61192015c05700560acc0338033001e10d462980590002104415e818b0e490166029805f017e03340d381c306ed00ce02b802b001a019c17880130a6e14fc2a6845107621d543fd800d05e2153429f81cb00660ddc63f80968067072c15282e5186a00cc0fa8289074e0ea40cc826902ea01aa02bc02b00ce01f4627802f08a211ec17c80d10eaa14dc26d815f0286010414c402b80ce015c627802f08a211ec17c80d10a6e00ac3aa83e309b60106183821c8057015c61a8c4f0066019c01782f90a7e07d429b845101a211ec015800d00b20104046816900c2111c232404189b6072c5a68a9307462d141f98041042a0d4202cc00d0eaa2d0c0e1839d0395015e0068067090e01bc148805705e2004c2a285370a7e153422e82a518fe303c05b80b508a20ec41f583e7012e19840ad8377047a070c31b805880af10d40458097075e02a41d6805700c1025e0068269041a1492045c97306ee014c02f81a7038501f603e86fd026e050c1488aac80fb1d0c148847c80df2a74599813d0e85019e04b807d00ce01540ef808b013a162c0f48261071e0d4c2018151081201bc205409d84fa0e3c0a8408b85fa0acc26a82e7058200bc1f18299051a0dfc118407d80fa025a033c09700ce01f613d841a80ef13245a64067918a10b40a9855b03be03f412685dd0b1a126404e808302c9015602a809705fa10b403b8067022a01f4040823302a6038407e86f107520ebc1fe81fb00d2112a03ec09700aa01dc033835907b20bf41ab8329065609841a280fa80ef023413d835880cf0c84462842d00ce02040a981df0ab603f412685dd0b1a126404e4067812e0c84462805506b20d5c194832b035625940334055812e12fc0ef8097097609f425988c5096e12fc17e805500fa028419182dd06620cbc1d38355011603ac03b81ab019e043c15540a185fa025c25f84b7097609f402a807d085a054c07e84b3118a156c2a4824d0bba163405080b3004e11ac09340b381020d3c1d080948143176c32285dd0c9a1bc404b84b3118a14f4253842d08fe0ca425184cf01ca0f941b786a5042a02cc23981090bf901f61d4807d01ae0ff4128812680ab10b40a980fd012e12ec13e84b3118a12fc25382fd04d6045407d83a9093202840f58055085a054c07e855b0596067467c41eb8966231425d8535094e0bf40f48473070a111467c847f040d03ee24c84d6812f07ac0ef842d02a6075446281cf022a0b8411b82970de209e404280fb042216642ee858d012e01a4170849d056903ee0f581df085a054c0ea88c5039e04541708237052e1bc423985990bc215ac07d429782a60a5c0f482fd03d610b413c808501fa073c0ea81df022a231411b82e108e60b0424085dd0b1a025c0348344852f10b40a980fd04f210b41b282fd03d602140e781d503be045446282e104220a2c24082170bba163404b806906e20c1c17f8881071623da145c307089107ae216815301fa09e426e85dd0b1a07aa13cc49b097108de1908c88846710b40e7815284230bfc18388fc81c303f4108858f01c107ae1b08c26822f156c2b1889c80ab2d341458b46805300a402a8b14806300c4221827880532a341198b2506e607ac58c8b23022e00a2119c1eb16322bac00b8b23028e32cc68741eb96460fec592846105a62bac0a381eb16420b7440341eb9646118457582d107ea17ec082859f078615b408b841e8223051c11b405584662bac59180550566132c2f88583151a09e45798111164a00a40178b18822311840a387fe80ab2c8c1198aeb07ea258454682cd014e04443fc85f1164a04e40a185a7089e2bcc589852103d62c84013808108520edc02a423385222c8a014caeb151a005c1598b23052e2bbc5848029162e2c245758b2308560dfc3aa8af30386033c61a402987ea00a208bc295163d00a601481170465044616c811088c7210c0e7874487c72d141488b4c80d701ac5d143db924629da165c42d02a6077c04d42b7860a0872144c409074e0e9213cc017027232fa033c10f004e02c4033875509120702033c28900ce0f6c23b835704f10a6e0878c9d006e0f8a11dc18f109108c65bd8abd169a12445e4420d816220d2105c43b0ab2115c10584e3041a130c165420d89c6156411d863d0cb2118c263850281df0adc07741c784fa0952023c047038e2e6a023cb4117422db4207829107ea2ac405385e90ada1c340238b94838f2e840e382951739071e0e38b9503560f7414d81c2838f0cc45ce83b7173d011e2668b9c808b00b42d9857d18363314022820d008d045e20785f90be615e42d3862f0246045c0e3825880ab1d1402a889280ef08c42378076899304e45bd407580ea13342648b66841f084410784aa89cb037406084aa89b32c0458f8b1d04c2332a132c4610522099226bc153085a231437881150ab6010a0eec42f03b9135617384d3805e0dd200ec41d0039078e0f1859888170afc20544118002246c4b786471369016e0ba818f172e016c1d480da83bf10b40a981c902cb077c0b2409f8a8a027c20844d188be11ea1dac9050f6901fe03f83b480ab015445c44b98dce22fa066c0e7019a149225ac30d09421fe2060c4b51922030225acb0d158a) (ReplayFast.packedGroup 6 0x145c287809307ba1c2c12a800b80161d5413f4007843a0adc07a81830602001a048c3a70a36098400484a506f201560048325052a2ed2018c863060a21a2016c48d0e8900265e18b49157203641fa802b16f204e401680091762195c1668090801303640158b79157200245a4826d07f60acc5de803105de015206ccb491572005c5e18bc507de11841d9820907ae2ef41a5802f16f102b605680dc81a7113c0a884090801017e02f8338818f07940d640b595062b7c05a8b0705a62c141f784610bf604142cf83c3194a0364582404f8a26013a05acaed15be034c57f80b501be132c2f4856d0e4a2c14063825881bf0a4458240d9852a2c02069c37305c62c0c1db8b00818f2c042608175098a00a408983b7160502d61668a828133079c0504045882e06f2007c2bb01a6003c2a284bf097a09fc01cc2fb00cd003e06380d30132037c06c83bf0072003c46081bd044e0eb405a862302e208bc02283e1025e1c8c1fd8466818f0a0c0694039875a00e406340df875a037a06cc099075a036406fc2290c4903660698099107e037c64440c797f6070201cc52900720baa04cc3ab01320f0404c83ab03b2036406380d3037a06ec3cf80eb01ae0cd405e40c78756089c05a8623086e035c063833707a609b204cc0d3074a03641148099097e1464288808d07ba0dcc12a409981b208a40158c43013206f206cc3ab075d034e38584a30d7903462ee858d0cd903362ee858d023d0316258848a81731f3c425843b108d02de09584e4816b11d40d080b50c1602da05ac0b508ea068405881b9016f1b2401340b588ea043c033849f04a502ce37786e303a21b82052c51d0a360eba01cc51b0a3a037405984710a8a003428580db0072111405282fb026202e2059c51d0a36140419680dc807307742018d110a361474006803901b902c628a850d009d02a636683050d89029e2c68004814b100c2898445001607ca04bc44f012e0c9a050c189014200a40c280468143061c1cb400180020f1a04ec00105a90266000845481270004049409780020312047c00106b501ce0008072811b00041d8400b8002002a02ec00100b9014e0008052809f000402740278002009a002c0fd000901fe07b809880c302142b183610095015e18d86e8808b09ac19b4025805e0bda010c02116220094542814715c100960108b11161e11843ff82951619008601082b306e62c2c1668a8480432a145708b0f00560dfc578401f84361f3c41c82150f1500660c58177031a2b72001c23f0879000600c800101e214ec2a484db06460d5c64480028033328c00080f1048203b412185490006322422f835701b20ca419581ab048a035c115839e800f07dc24287628003001c49980070032256c4fe802500fe2794000898502f2342c2d285ef19a605bc0534019800e00944c2800101e2006403089fd1396064401040198002001c0128985029a29dc0a3875314f600644f281850509001e003891b000e25bc000801f08420444500401f800e25bc012800101e201844da878d0a950066120824319e1001e488840f0002090c0228175000e0064166829100ae13040e540079222103c0008cc1037e243c00f83c90b3a24ec48b8c010366001a02bc3f318b50116121870b194200941208495045900960228cb9004a00044fe896f0736007c68785a50bde023c48d402580ae28544e58985026e328c012408b8bee0a4c10f4057808a10e404580570002090c14883e88117090c0df8ca1198206a438540578116015a022c045011a025c0458988812f05240a38972811b243c48f8145126d01164888045081e0004127808d198206fc487801f1a1e16742d0893b123e245c49b8c1b09fa11a42df80d3122902360008019008a02344c48d0f0b4a17bc047c3f303e102360228001048202342118427025e0bd44b4408d80020b6400c804507e60992022c0010482285453b83db07f2261400f814517f2168460d808d0b62110453d84f7037e05740228133139502360a680008117050c15e8a1880ff0904121819f18d501f62b080f880df0e141e2406589f60b3c47840078c0a001c091401d84be007201dc36d0075017e087843e80b707f4139403f80ce1cac29f8570806f2a4c18f8ab4805701bc0158065007e0434218805f04c2016c64483850632004c01b8cb9056214842888341004e0b940f787ed011e00ce019806680b71484218834103f6098465c810d004e30d43f68081044a20fc176807f0e16046c26c8b4917822e4c5e18ab91092030c2c282c70f1100fe015806500de0e9c015805f062200bc035402b80be09840378447079e1014218802b068207ec65c8c4f006e0b940138081186a1fb40ed805b01de0cfc03384510e4e0864045807d02ea1c4c01f408b870e072c004835107520cec0808247076a01a42ee85e10b1a164c04a80a50e9501f6130807d0082002203ec295051e2f940b08bea80b71d5423d8066805701bc02f807d080a10c408681350056016c162407d880a01bc02f833d080a01bc223805f00fa039c183802b092d01f6202817f050e057c015880080df043461a80b100be34441d28cd1089e32e4013826106e600bc0378255038e09fc1a682f90eaa00f41338521066d01be03783dd0efe072a037c00902d61ba2035c2f900cd018665c807280bf042c201810d1972))) (q (q (ReplayFast.packedGroup 6 0x23544138079110d00ce39a874d00f21cba00ec89d003a2352011c525001e07fa010c1cb0382056c2a280388023008c0e583dd00421efc0ea87490952058c1318101005a1d342168383002211ec3a882a30779008e0e583dd00421efc64488d5118a0e0c23c847b005e0a8407488d111b210ec090402184c60f740e5802103aa221c46a88c508f2008c4688c771001008e376872b0a6e14fc01e808d0ae2236460587b502aa078a010c10107ba1d3c397802d004210b43a8803d0e561982008c2170876115c2ae81d50472092c32085d90bb6131c31486450a1213841c380110e9500860ea874d04c60dec1c1401d86f6221a00cc3730042006c0d58019080a0b7c222801d10921db401182f90905007601984c10032006c0d581a300fe106400e800880ff0f74004403385be006c0d58019080a01fc08a82c5005600ca03fcabd013a0452019c09d00ed008608e801b03560064202830b0041006e00c801b0ede124c185803280370cbc03f851d014a125412280090182006a03fc405023a01fc00680218812119408a401982ea028401480190042147403fc32f00fd028619a82610656101413682df00ce0be4209809d07ca002200cc019016a065c0c08b36813b0be42a282ad0eda06f438540998572027444986c505fa000404c82f880030004440409d8572095436a83f105fa0be422d8415058602dc02b8c7103aa02241388755060e21b204cc0d900ad01b603688388113322400440878356033c096814080ff02b411a406f8ac201bc3fa407b835a031c0da401b815602cc0e9801a8097073c06583b7019100fe1d480d7183e2322018c8d503aa226a002c3070039000e00280bb0006201c1c98030800b1fcc2558003100e00fc0078819072212ac01f800f1032155c38080fd039e1f4c0e487dd00961fa4101824b0bc215ac002880f06c20bca025c223040900fe001800100f5000e3f980030e0203fc002880f03aa03443ca4003902e000c3f98701007e07ec025807b001e073c0e488190fa61f7410182050fd1012e01f81fb00060e1c0258c451025012e1c3838b01c6206201fc0030fe6158c002880f0e020d840428881007e204c1c58819001e1c5201fc03f00071fcc2b18005101e1c041b080850956012c3e98031072a0e3440c8003102500c63f98005101e1c041b08881006201ea002c7010fe6001440b87950bba16343aa811f0fb900163f984b3000a073c19087d2800b1ffc1b584dd051612d42ee80910b1a00143ee407d839a0da203dc3430ffe0dac38040318fe6083c3e9829f092e1fcc3ff803101d61c041b181c9102e03543ee40318fe61dfc3ee81c90e0100a60508029032600c2038cbcb020e0022030c163037901660e780e0808f111c04e40438132063a018c17d032a2b72014c029008e05ec0504003800200f4395806680030164000800309e20184016848b07260fc402181cf03921cf442180710061010e1c3805900060184000848b07260fc445c802d05fa0ee41db807d0bba1834021803d09460bec137807b00d20ce41848315068e22d203dc059076e0004030802d09160e4c1f888b900fa17742c6825b00fe22d463080308087010c421406187e2000418180c5060e1d64001805900c221b40e4879706060c1c02c800300020314030886d0eb20edc053406186060c1c278806118c22392030c303060e1d640308363095e23bc038c03d00e1000e0008003060e0c0c2de40038002122c0d283d480030e1c17e805900020bec29f831d010e0aa400986d50151000602c82fd070e021c15480af0002000c2788501063a1c9c1ef801280070bf41c38059010e0aa400186d500f60e62001c38705fa016404383b9076e037c0d28002810f0be429f8c20800722e4057826f05fa000415480dd002622d418e808909be00c404384ad104a183c00140df8da20e4436240dd83f2000202cc05901ba0c0c18388eb071a03141c383f1096a20a463b888b044e20c206ec3b701be22dc1c680dd0189037e1828389119d016602c830507220c0c46b405980b20c1c35140dd801e002205bc759060e1d12045c37d04c100d61f9808a803b084c212871903a21dd200dc6ef039e1e9a00bc013006a0be200ac0dd002e007405b8261065e006c00a84528037007405b8261065e0a9c00bc01b002e007405b8261065e0edc54540dd907a006c1fb40d98eda116c22e8256816f107454b801515c500d601a802681231d5414182a508f501be2ae85590fe501ae1d4826c80cb019c037840700ca0cc4048406580de101c135806b0a5601945e88bdb158e2f6416982950c7d019605b8065076e2f5205bc3b717ad019603283b703ad01be006826d01b20a9415180dd065201bc19a82dd00d602dc06f835c81bb003413680d9054a0a8c048832b00de01ac130828701ba037e017813e81bb200440b87f103ad0366136806b07020ba4197809080d701ac0068379080a2334188848f04a6019a035c3fb00d5024e2688464812306bc14382610475008601088fb032205ec59c404f8a16013a003c51b04c2001c217844507c20f44290800d08ca0bf2003c0910a42146c06c83cf088e001c04983dd06060762003c545000e12fc644811901be03740d440df895e0f7206ec4bf0372009c13f82af05f903660488521001a113406c854505b6001a06cc2e30122) (ReplayFast.packedGroup 5 0x45c00e824d042a006c2ee85e1033616342c9804a803b22741f8835110b2047c1d3858d05ca187c15082d71131006e00d83b706da015c1d3817310d6020c02c401b8686030c04d4017822e003c00286fb0fde039425084ab01360d0c0618036801f0014007825500ce005c00f875502b23224215827f012200bc66887228017019c002800b04aa00e401282f70a8a003c0448755004e0dd4227830b054a023a005c00b002e008c013801b11aa1d3444d886911ae0c4c0418217058d006e00d846101120c140048351076e0eec02b801d098a0db422c8750803b2364413821710ae03cc00e4027822e1bec3f7880101ca200c3ed80ff068601f427f82708047005c00cc00500a9005e020800e8017019c3aa815902060224644847b04fe024414d800f02a21c8c18640058016006400b8005002e00f4033801f05f20fec017802906261c8a005c0230ace005c0138067003e002c1838312801704ac39181ed00160092014c307002d009e011802b07f6101418582010126019a011c0170082006600b80190036007e183800280372af403b802b08d9006614a8008802f0064007801706a2002200bc00904920cd400b874d0df61d3c38280750442115c0a381390286059c03884c500562dfa00bc06901fa09342ee858d012a0204029832b0112019c1f283570a8a005a00cc00f003e02d400d80bb00321ffc34387ef100201bc12e830f00d60fb420386fb01fa092c2ee85c906ce1ff4013875501021f6c38a81b700a201d200cc01900ca003c1ba810d00e60c3c040806b07a2101c09780cf044e010c05c884b108e1c3c41c88490aa62f2c38a401980320de421b80d68037003c00f8065006202d404480670eaa008c0368235003600cc1e9826b00c600040148244806709b41d3803307f6017c00c401b880e05b400d40238046101c0d0801b865e006c136803389a60ba2011c1ab0046043c1ba83fb080a0fac04940318df61fbc40083670ffa1d543ed80e504e1007e0fd80bf01ce1ddc00f400f801e0f72011c087035d0086024829302750046024813b0e4600d403d400f8396098c1c185b708ae00cc01883cb001e0084011801103621cd43d180f710f60494051803b02aa07842e885d30c1a16ec0a78c3b00b61d541a488968077302c44b80850076225401e82fb008a09fa01dc23f009a0f342dd8596804300c41e581cb02c61eb40758020806316dc1c1803304c600c40e5820b00221cd443d88cb00761e8a018c1cb0a7a0184018403380222272018c263047e0e0c26f81cb0066008c03c803103aa115c2ac887b024a082c1e584f1113230ac2e7862d09521d5444b4079913a)) (q (ReplayFast.packedGroup 3 0x5400884b4800307ec0028129011602640178005096a0004649800501160dd40108006800300041f840078ff222e405b88bd112620940e4846306f60714431400580ce0014005800f000e006400b801b070e0eb402b829c8037002c00780890eaa006400b801b000a001c1d7822708660dd4288840d18da0d7c0ab8c7d0025006e37d86870fde03943ed84b504e209741d681fb01b500660078018802f0014005800f000e02243aa801700360072003c2c9000e1dca00ec08904ee19a439a802d0dca085426a802b000e111c222837705ca0a040f98047054a0c5c04f401b822e0f9c00d87a30f6a1e44066824c8037) (q (ReplayFast.packedGroup 2 0x17426d8565078a000c1ae849d007e08d409f40038e460024001830707d1002e0028007007204a400680b1001614cc190814a801704a426d40078ff60012000c001000a1fec01c400180020014094809700ce12d409f802f0ff60be2000c0050252025c0008005011607ec04c802f0ee602f400282610666) (ReplayFast.packedGroup 1 0x282610002019c00382f90546001401c812900060fec1408183009e0034069400380ce00040028007007204a404882f9005e0a94005801300a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18055 : (runProg 6 (evenMask 217) (s18055,get4 s18055 0) p18055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h72 h84 h86 h88 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u80 := (R u88 (R u72 (R u68 Z396 68) 72) 88)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u84 (R u72 Z1214 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1225 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1227 72) 84) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5380 u86 86) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1503,(R Z6486 u92 92),Z1503,Z1503⟩,(R u49 Z2551 49),Z3670⟩,⟨⟨Z512,(R Z5661 u96 96),Z512,Z512⟩,⟨(R Z1817 u67 67),(R (R Z6884 u70 70) u82 82),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2978,(R Z4263 u86 86)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5860 u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z7113 u92 92) u108 108),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3197,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩,⟨⟨Z1294,(R (R Z6216 u82 82) u108 108),Z1294,Z1294⟩,⟨Z2344,Z7434,Z2344,Z2344⟩,Z3378,(R (R Z5085 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1520,Z6546,Z1520,Z1520⟩,(R Z2671 u20 20),Z3761⟩,⟨⟨Z618,(R Z5720 u96 96),Z618,Z618⟩,⟨Z1899,(R (R Z6917 u70 70) u83 83),Z1899,Z1899⟩,Z3009,(R Z4382 u100 100)⟩,⟨⟨Z937,(R Z6062 u70 70),Z937,Z937⟩,⟨Z2135,Z7169,Z2135,Z2135⟩,Z3223,(R (R Z4981 u76 76) u100 100)⟩,⟨⟨Z1321,(R Z6272 u83 83),Z1321,Z1321⟩,⟨Z2382,(R Z7631 u116 116),Z2382,Z2382⟩,Z3491,Z5137⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5541 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6600,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2778,Z3830⟩,⟨⟨Z688,(R Z5763 u100 100),Z688,Z688⟩,⟨Z1931,(R (R Z6981 u70 70) u92 92),Z1931,Z1931⟩,Z3071,(R (R Z4543 u96 96) u120 120)⟩,⟨⟨Z1086,(R Z6108 u83 83),Z1086,Z1086⟩,⟨Z2191,(R Z7226 u82 82),Z2191,Z2191⟩,(R u127 Z3255 127),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),Z6320,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2511 49),(R (R Z7678 u92 92) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3555,(R Z5190 u120 120)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5606 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1733 u42 42),(R Z6674 u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u40 Z2871 40),Z3881⟩,⟨⟨(R u15 Z727 15),Z5795,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1958,(R Z7042 u82 82),Z1958,Z1958⟩,(R u63 Z3127 63),(R Z4907 u76 76)⟩,⟨⟨Z1260,Z6166,Z1260,Z1260⟩,⟨(R u48 Z2249 48),(R (R Z7285 u82 82) u108 108),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u63 Z3273 63),(R (R Z5033 u76 76) u120 120)⟩,⟨⟨Z1468,(R Z6432 u108 108),Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z7738 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618,(R Z5351 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5388 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1508,Z6494,Z1508,Z1508⟩,(R (R Z2593 u82 82) u116 116),Z3704⟩,⟨⟨(R u79 Z550 79),(R Z5671 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1823 40),(R (R Z6896 u70 70) u108 108),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2990 u42 42),(R (R Z4276 u86 86) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z7117 u92 92),Z2083,Z2083⟩,Z3203,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩,⟨⟨Z1298,(R Z6226 u82 82),Z1298,Z1298⟩,⟨(R u48 Z2350 48),Z7443,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3420,(R Z5104 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5478 u87 87) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1545,Z6556,Z1545,Z1545⟩,(R u49 Z2719 49),Z3767⟩,⟨⟨(R u79 Z645 79),(R (R Z5729 u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1912,(R Z6936 u70 70),Z1912,Z1912⟩,(R u63 Z3024 63),(R Z4430 u100 100)⟩,⟨⟨Z1038,(R Z6080 u70 70),Z1038,Z1038⟩,⟨(R u106 Z2170 106),(R (R Z7186 u82 82) u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3227,(R (R Z4988 u76 76) u120 120)⟩,⟨⟨(R (R Z1336 u82 82) u92 92),(R Z6280 u83 83),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u106 Z2392 106),(R (R Z7640 u92 92) u116 116),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3498,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z5549 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1629,Z6616,Z1629,Z1629⟩,(R Z2800 u120 120),Z3849⟩,⟨⟨Z692,(R Z5774 u100 100),Z692,Z692⟩,⟨(R u40 Z1935 40),(R (R Z6989 u70 70) u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3087,(R Z4565 u100 100)⟩,⟨⟨Z1096,Z6128,Z1096,Z1096⟩,⟨(R Z2214 u47 47),(R (R (R Z7233 u82 82) u92 92) u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3259 127),(R (R Z5015 u76 76) u100 100)⟩,⟨⟨Z1400,Z6336,Z1400,Z1400⟩,⟨(R u49 Z2521 49),(R (R Z7685 u92 92) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3575,(R Z5327 u86 86)⟩⟩,⟨⟨⟨Z459,(R (R Z5614 u100 100) u120 120),Z459,Z459⟩,⟨(R Z1737 u42 42),(R Z6682 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2921 49),(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5806,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z7050 u82 82) u116 116),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u63 Z3139 63),(R Z4915 u76 76)⟩,⟨⟨Z1274,(R Z6174 u82 82),Z1274,Z1274⟩,⟨(R u48 Z2259 48),(R Z7296 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3317,(R (R Z5044 u76 76) u120 120)⟩,⟨⟨Z1479,Z6444,Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z7764,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3633,(R (R Z5360 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5406 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1512,(R Z6514 u108 108),Z1512,Z1512⟩,(R u49 Z2607 49),Z3729⟩,⟨⟨Z577,(R Z5705 u120 120),Z577,Z577⟩,⟨(R u40 Z1830 40),(R (R Z6902 u70 70) u82 82),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2998,(R Z4294 u86 86)⟩,⟨⟨(R Z885 u20 20),(R (R Z6038 u70 70) u83 83),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2107 u42 42),Z7126,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3212,(R Z4970 u76 76)⟩,⟨⟨Z1302,(R Z6242 u83 83),Z1302,Z1302⟩,⟨(R u48 Z2362 48),(R Z7567 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451,(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5510 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6564,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u113 Z2733 113),Z3794⟩,⟨⟨(R u79 Z656 79),(R (R Z5751 u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z6970 u70 70),Z1923,Z1923⟩,(R u127 Z3049 127),(R Z4474 u100 100)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z6088 u70 70),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2180 106),(R (R Z7197 u82 82) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u63 (R Z3247 u47 47) 63),(R Z4993 u76 76)⟩,⟨⟨Z1341,(R Z6292 u83 83),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7647 u92 92) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517,(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5556 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6628,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2804 u86 86),Z3863⟩,⟨⟨Z697,(R Z5781 u100 100),Z697,Z697⟩,⟨(R u40 Z1939 40),(R Z6999 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3096,(R Z4586 u100 100)⟩,⟨⟨(R Z1153 u24 24),Z6140,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,(R (R Z7237 u82 82) u92 92),Z2235,Z2235⟩,(R u63 Z3265 63),(R (R Z5020 u76 76) u100 100)⟩,⟨⟨Z1407,Z6348,Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z7723 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3593,(R Z5335 u86 86)⟩⟩,⟨⟨⟨(R Z481 u42 42),(R Z5629 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1783,(R Z6692 u116 116),Z1783,Z1783⟩,(R u113 Z2940 113),(R Z4126 u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z5815 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1978 40),Z7071,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3153 127),(R Z4920 u76 76)⟩,⟨⟨Z1286,(R (R Z6188 u82 82) u92 92),Z1286,Z1286⟩,⟨(R Z2266 u42 42),(R (R (R Z7338 u83 83) u92 92) u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3324,(R Z5049 u76 76)⟩,⟨⟨Z1494,(R Z6454 u92 92),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z7845 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641,(R (R Z5364 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5416 u86 86) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1516,Z6526,Z1516,Z1516⟩,Z2664,Z3756⟩,⟨⟨Z588,(R (R Z5712 u96 96) u100 100),Z588,Z588⟩,⟨Z1873,(R (R (R Z6912 u70 70) u82 82) u108 108),Z1873,Z1873⟩,(R u106 Z3005 106),(R Z4310 u86 86)⟩,⟨⟨Z889,(R Z6052 u70 70),Z889,Z889⟩,⟨(R u106 Z2113 106),Z7151,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3218,(R (R Z4976 u76 76) u120 120)⟩,⟨⟨Z1306,(R Z6254 u83 83),Z1306,Z1306⟩,⟨(R Z2373 u42 42),(R Z7594 u116 116),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3465,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5532 u96 96) u100 100),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2753,Z3817⟩,⟨⟨(R u79 Z660 79),(R (R Z5758 u100 100) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1927 40),(R (R (R Z6977 u70 70) u92 92) u108 108),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z3057 127),(R Z4522 u96 96)⟩,⟨⟨Z1082,(R Z6096 u70 70),Z1082,Z1082⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z7216 u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3251 127),(R (R Z5004 u76 76) u96 96)⟩,⟨⟨Z1383,Z6306,Z1383,Z1383⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z7655 u92 92) u108 108),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3538,Z5157⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5598 u96 96) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6664 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2826 63),Z3873⟩,⟨⟨(R Z720 u80 80),(R Z5788 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1943,(R Z7032 u70 70),Z1943,Z1943⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z4638 u120 120)⟩,⟨⟨Z1247,Z6156,Z1247,Z1247⟩,⟨(R Z2240 u108 108),(R Z7246 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3269 63),(R (R Z5026 u76 76) u120 120)⟩,⟨⟨(R Z1418 u20 20),Z6412,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2530 113),(R Z7727 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614,(R (R Z5341 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z485 u42 42),(R Z5650 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1812 u100 100),(R Z6704 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2956 113),Z4186⟩,⟨⟨(R u15 Z761 15),Z5830,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z7102 u108 108),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,Z3188,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨Z1290,(R Z6196 u82 82),Z1290,Z1290⟩,⟨(R Z2319 u47 47),(R (R Z7429 u92 92) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3328,(R Z5056 u76 76)⟩,⟨⟨Z1499,(R (R Z6474 u92 92) u108 108),Z1499,Z1499⟩,(R u49 Z2547 49),Z3651,(R (R Z5373 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5381 u86 86) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1504,(R Z6488 u92 92),Z1504,Z1504⟩,(R u113 Z2572 113),Z3697⟩,⟨⟨(R u15 Z518 15),(R Z5662 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 Z1819 40),(R (R Z6889 u70 70) u92 92),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2986 u42 42),(R Z4266 u86 86)⟩,⟨⟨Z811,(R Z5866 u120 120),Z811,Z811⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z7114 u92 92),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z3199,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z1295,(R Z6220 u82 82),Z1295,Z1295⟩,⟨Z2345,Z7440,Z2345,Z2345⟩,Z3380,(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1532,Z6548,Z1532,Z1532⟩,Z2700,Z3762⟩,⟨⟨(R u15 Z621 15),(R (R Z5722 u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1900,(R (R Z6930 u70 70) u83 83),Z1900,Z1900⟩,(R u106 Z3010 106),Z4387⟩,⟨⟨(R Z941 u20 20),(R Z6070 u70 70),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2167 106),(R Z7171 u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3224,(R Z4982 u76 76)⟩,⟨⟨Z1324,(R (R Z6274 u83 83) u108 108),Z1324,Z1324⟩,⟨Z2383,(R Z7633 u92 92),Z2383,Z2383⟩,Z3493,(R (R Z5138 u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5542 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6608,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2779,Z3832⟩,⟨⟨Z689,(R (R Z5765 u100 100) u120 120),Z689,Z689⟩,⟨Z1932,(R Z6982 u70 70),Z1932,Z1932⟩,Z3080,(R Z4550 u96 96)⟩,⟨⟨Z1093,Z6112,Z1093,Z1093⟩,⟨Z2192,(R (R Z7227 u82 82) u92 92),Z2192,Z2192⟩,(R u127 Z3256 127),(R (R Z5011 u76 76) u96 96)⟩,⟨⟨Z1395,Z6328,Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3560,(R (R Z5313 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z5608 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1734 u42 42),(R Z6676 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2881 u24 24),Z3882⟩,⟨⟨(R u15 Z728 15),Z5802,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1967,(R Z7043 u82 82),Z1967,Z1967⟩,(R u63 Z3128 63),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1262,Z6168,Z1262,Z1262⟩,⟨Z2250,(R (R Z7286 u82 82) u108 108),Z2250,Z2250⟩,(R u63 (R u48 Z3274 48) 63),(R Z5034 u76 76)⟩,⟨⟨Z1470,Z6436,Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z7746,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3619,(R (R Z5352 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5389 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1509,Z6496,Z1509,Z1509⟩,Z2594,Z3706⟩,⟨⟨(R u79 Z551 79),(R Z5677 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z1824 40),(R Z6897 u70 70),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u106 Z2994 106),(R Z4278 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6030 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,Z7118,Z2095,Z2095⟩,Z3208,(R Z4966 u76 76)⟩,⟨⟨Z1299,(R Z6228 u82 82),Z1299,Z1299⟩,⟨(R u48 Z2351 48),Z7451,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432,(R Z5105 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5479 u87 87),Z194,Z194⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6558 u116 116),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u113 Z2727 113),Z3771⟩,⟨⟨(R u79 Z646 79),(R Z5730 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1918,(R (R Z6941 u70 70) u108 108),Z1918,Z1918⟩,(R u63 Z3025 63),(R Z4458 u120 120)⟩,⟨⟨Z1048,(R (R Z6082 u70 70) u108 108),Z1048,Z1048⟩,⟨(R u106 Z2171 106),(R (R Z7190 u82 82) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3228,(R Z4989 u76 76)⟩,⟨⟨(R (R Z1338 u82 82) u92 92),(R (R Z6282 u83 83) u116 116),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u106 Z2393 106),(R Z7642 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3500,(R Z5148 u100 100)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5550 u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1630 u24 24),(R Z6618 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2801 u86 86) u120 120),Z3854⟩,⟨⟨Z694,(R (R Z5776 u100 100) u120 120),Z694,Z694⟩,⟨(R u40 Z1936 40),(R Z6990 u70 70),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3088,(R Z4570 u100 100)⟩,⟨⟨Z1141,Z6130,Z1141,Z1141⟩,⟨Z2229,(R (R Z7234 u82 82) u92 92),Z2229,Z2229⟩,(R u127 Z3260 127),(R (R Z5016 u76 76) u100 100)⟩,⟨⟨Z1401,(R Z6338 u116 116),Z1401,Z1401⟩,⟨(R u49 Z2522 49),(R Z7687 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3585,(R Z5328 u86 86)⟩⟩,⟨⟨⟨Z460,(R Z5615 u100 100),Z460,Z460⟩,⟨(R u106 Z1755 106),(R Z6684 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2926 49),(R Z4114 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5808 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1975 u70 70),(R Z7052 u82 82),(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u63 Z3140 63),(R Z4916 u76 76)⟩,⟨⟨Z1282,(R Z6176 u82 82),Z1282,Z1282⟩,⟨(R u48 Z2260 48),(R Z7305 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3318,(R Z5045 u76 76)⟩,⟨⟨Z1481,Z6448,Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R Z7767 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3635,(R Z5361 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5409 u86 86) u120 120),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1513,Z6520,Z1513,Z1513⟩,(R u49 Z2610 49),Z3733⟩,⟨⟨Z581,(R (R Z5708 u96 96) u100 100),Z581,Z581⟩,⟨Z1832,(R (R (R Z6905 u70 70) u82 82) u92 92),Z1832,Z1832⟩,(R u106 Z3001 106),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R Z886 u20 20),(R (R Z6040 u70 70) u83 83),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2108 u42 42),Z7127,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3214,(R Z4971 u76 76)⟩,⟨⟨Z1303,(R Z6244 u83 83),Z1303,Z1303⟩,⟨(R u48 Z2363 48),(R (R Z7573 u92 92) u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3456,Z5118⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5511 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1551 u86 86),Z6566,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u113 Z2739 113),Z3810⟩,⟨⟨(R u79 Z657 79),(R Z5753 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R (R Z6971 u70 70) u92 92),Z1924,Z1924⟩,(R u127 Z3050 127),(R Z4502 u120 120)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6090 u70 70) u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),(R (R Z7199 u82 82) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3248 127),(R (R Z4999 u76 76) u120 120)⟩,⟨⟨Z1343,Z6300,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7648 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3521,(R (R Z5154 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5558,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6654 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2805 u86 86) u120 120),Z3864⟩,⟨⟨Z716,(R Z5782 u100 100),Z716,Z716⟩,⟨(R u40 Z1940 40),(R Z7014 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R Z3118 u108 108) u116 116),Z4592⟩,⟨⟨Z1155,Z6148,Z1155,Z1155⟩,⟨(R Z2236 u108 108),(R Z7238 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3266 63),(R Z5021 u76 76)⟩,⟨⟨Z1410,(R Z6404 u92 92),Z1410,Z1410⟩,⟨(R u113 Z2527 113),(R (R Z7724 u108 108) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3594,(R (R Z5337 u86 86) u120 120)⟩⟩,⟨⟨⟨(R Z482 u42 42),Z5630,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1788,Z6696,Z1788,Z1788⟩,(R u113 Z2946 113),Z4134⟩,⟨⟨(R u79 Z753 79),(R Z5825 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1983 40),Z7081,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u127 Z3154 127),(R (R Z4938 u76 76) u86 86)⟩,⟨⟨Z1287,(R Z6190 u82 82),Z1287,Z1287⟩,⟨Z2295,Z7412,Z2295,Z2295⟩,Z3325,(R Z5050 u76 76)⟩,⟨⟨Z1495,(R Z6456 u92 92),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R (R Z7846 u108 108) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642,(R (R (R Z5370 u86 86) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5431 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1517,Z6536,Z1517,Z1517⟩,Z2668,Z3758⟩,⟨⟨(R Z589 u4 4),(R (R (R Z5714 u96 96) u100 100) u120 120),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1885,(R (R Z6913 u70 70) u82 82),Z1885,Z1885⟩,Z3006,(R (R Z4330 u87 87) u100 100)⟩,⟨⟨Z934,(R (R Z6054 u70 70) u92 92),Z934,Z934⟩,⟨(R u106 Z2115 106),(R Z7163 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3220,(R Z4977 u76 76)⟩,⟨⟨Z1307,(R Z6256 u83 83),Z1307,Z1307⟩,⟨(R u106 Z2379 106),Z7596,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3467,(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z255,(R Z5533 u96 96),Z255,Z255⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6588,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2768,Z3823⟩,⟨⟨Z671,(R Z5759 u100 100),Z671,Z671⟩,⟨(R u40 Z1928 40),(R (R Z6978 u70 70) u92 92),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3061 127),(R Z4534 u96 96)⟩,⟨⟨Z1083,(R Z6098 u70 70),Z1083,Z1083⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7217 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u127 Z3252 127),(R (R Z5006 u76 76) u96 96)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),Z6308,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R (R Z7657 u92 92) u116 116),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3540,(R Z5162 u120 120)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5599 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5791,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1944,(R (R Z7034 u70 70) u116 116),Z1944,Z1944⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z4698 u120 120)⟩,⟨⟨Z1256,(R Z6158 u116 116),Z1256,Z1256⟩,⟨Z2241,(R Z7247 u82 82),Z2241,Z2241⟩,(R u63 (R u48 Z3270 48) 63),(R Z5027 u76 76)⟩,⟨⟨Z1447,Z6420,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z7728,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615,(R (R Z5342 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u106 Z492 106),(R (R Z5653 u96 96) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z6706 u116 116),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u113 Z2958 113),(R Z4258 u86 86)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5835 u120 120),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z7104 u116 116),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,Z3194,(R (R (R Z4942 u76 76) u86 86) u100 100)⟩,⟨⟨Z1291,(R Z6204 u82 82),Z1291,Z1291⟩,⟨Z2326,(R (R Z7431 u92 92) u116 116),Z2326,Z2326⟩,Z3372,(R Z5074 u86 86)⟩,⟨⟨Z1500,(R (R Z6476 u92 92) u108 108),Z1500,Z1500⟩,(R u49 Z2548 49),Z3661,(R (R Z5374 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5385 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1506,(R Z6490 u92 92),Z1506,Z1506⟩,(R u113 Z2573 113),Z3701⟩,⟨⟨(R u15 Z519 15),(R Z5663 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1820,(R Z6890 u70 70),Z1820,Z1820⟩,Z2987,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5890 u83 83),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z7115 u92 92) u116 116),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3200,(R (R (R Z4956 u76 76) u87 87) u100 100)⟩,⟨⟨Z1296,(R (R Z6222 u82 82) u116 116),Z1296,Z1296⟩,⟨Z2347,(R Z7441 u116 116),Z2347,Z2347⟩,Z3417,(R Z5093 u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5464 u87 87) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1533,(R Z6550 u108 108),Z1533,Z1533⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u15 Z622 15),(R Z5723 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1901,(R (R Z6934 u70 70) u92 92),Z1901,Z1901⟩,Z3013,Z4390⟩,⟨⟨Z1025,(R Z6072 u70 70),Z1025,Z1025⟩,⟨(R u106 Z2168 106),Z7172,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3225,(R Z4983 u76 76)⟩,⟨⟨Z1333,(R (R Z6276 u83 83) u108 108),Z1333,Z1333⟩,⟨Z2384,(R Z7637 u92 92),Z2384,Z2384⟩,Z3495,(R (R Z5145 u96 96) u120 120)⟩⟩,⟨⟨⟨Z272,(R Z5543 u100 100),Z272,Z272⟩,⟨(R Z1627 u24 24),(R Z6610 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2787,Z3847⟩,⟨⟨Z690,(R Z5766 u100 100),Z690,Z690⟩,⟨Z1933,(R (R Z6987 u70 70) u108 108),Z1933,Z1933⟩,Z3085,(R Z4554 u100 100)⟩,⟨⟨Z1094,Z6120,Z1094,Z1094⟩,⟨Z2193,(R (R Z7228 u82 82) u92 92),Z2193,Z2193⟩,(R u127 Z3257 127),(R (R Z5012 u76 76) u100 100)⟩,⟨⟨Z1397,(R Z6330 u108 108),Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R (R Z7680 u92 92) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3561,(R (R Z5314 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5609 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1735,(R (R Z6678 u108 108) u116 116),Z1735,Z1735⟩,Z2912,Z3885⟩,⟨⟨(R u15 Z731 15),(R Z5804 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z7048 u82 82) u108 108),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u63 Z3136 63),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨Z1264,(R (R Z6170 u82 82) u83 83),Z1264,Z1264⟩,⟨Z2251,(R (R Z7290 u82 82) u116 116),Z2251,Z2251⟩,(R u127 Z3291 127),(R Z5035 u76 76)⟩,⟨⟨Z1471,(R Z6438 u116 116),Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R Z7756 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3620,(R (R Z5353 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5394 u86 86) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1510,Z6504,Z1510,Z1510⟩,(R u49 Z2597 49),Z3719⟩,⟨⟨(R u79 Z557 79),Z5678,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1826,(R Z6900 u70 70),Z1826,Z1826⟩,Z2995,(R Z4282 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6032 u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2096,(R Z7123 u108 108),Z2096,Z2096⟩,Z3210,(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z1300,(R Z6232 u82 82),Z1300,Z1300⟩,⟨(R u48 Z2352 48),(R Z7481 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434,Z5110⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5506 u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6560 u116 116),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u113 Z2731 113),Z3774⟩,⟨⟨(R u79 Z647 79),(R (R Z5744 u96 96) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1919,(R (R Z6943 u70 70) u116 116),Z1919,Z1919⟩,(R u63 Z3037 63),Z4466⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R Z6084 u70 70) u108 108),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 Z2172 106),(R Z7191 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3229,(R Z4990 u76 76)⟩,⟨⟨(R Z1339 u82 82),(R Z6286 u83 83),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2394,(R Z7643 u92 92),Z2394,Z2394⟩,Z3505,(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5551,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1631 u24 24),(R Z6620 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2802 u86 86) u120 120),Z3860⟩,⟨⟨Z695,(R Z5777 u100 100),Z695,Z695⟩,⟨(R u40 Z1937 40),(R Z6993 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3091,(R (R Z4578 u100 100) u120 120)⟩,⟨⟨Z1142,Z6132,Z1142,Z1142⟩,⟨Z2230,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2230,Z2230⟩,(R u127 Z3261 127),(R (R (R Z5018 u76 76) u100 100) u120 120)⟩,⟨⟨Z1404,(R Z6340 u116 116),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z7692 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589,(R (R Z5329 u86 86) u96 96)⟩⟩,⟨⟨⟨Z471,(R Z5622 u120 120),Z471,Z471⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6686 u108 108),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u49 Z2927 49),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z749 79),Z5809,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z7056 u83 83) u92 92),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R u127 Z3151 127),(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z1283,(R Z6184 u82 82),Z1283,Z1283⟩,⟨(R u48 Z2261 48),(R Z7331 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320,(R Z5046 u76 76)⟩,⟨⟨Z1482,(R Z6450 u92 92),Z1482,Z1482⟩,⟨Z2541,(R (R Z7788 u108 108) u116 116),Z2541,Z2541⟩,Z3637,(R Z5362 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5411 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1514,(R Z6522 u116 116),Z1514,Z1514⟩,(R u113 Z2632 113),Z3745⟩,⟨⟨(R Z586 u4 4),(R (R Z5709 u96 96) u100 100),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u40 Z1835 40),(R (R Z6906 u70 70) u82 82),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u106 Z3003 106),(R Z4306 u86 86)⟩,⟨⟨(R Z887 u20 20),(R Z6042 u70 70),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z2110 106),Z7136,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3216,(R Z4973 u76 76)⟩,⟨⟨Z1304,(R (R Z6246 u83 83) u92 92),Z1304,Z1304⟩,⟨(R u48 Z2364 48),(R Z7577 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3460,(R Z5124 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5519,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6568,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u113 Z2744 113),Z3813⟩,⟨⟨(R u79 Z658 79),(R Z5755 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1925 40),(R (R Z6972 u70 70) u92 92),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 Z3051 127),Z4510⟩,⟨⟨(R Z1075 u87 87),(R (R Z6092 u70 70) u116 116),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2182 106),(R Z7200 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3249 127),(R (R (R Z5002 u76 76) u96 96) u100 100)⟩,⟨⟨Z1355,(R Z6302 u92 92),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7649 u92 92) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525,(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5563 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6656 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2806,Z3866⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z5786 u100 100) u120 120),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1941,(R (R Z7027 u70 70) u108 108),Z1941,Z1941⟩,(R (R Z3119 u92 92) u116 116),(R Z4610 u120 120)⟩,⟨⟨Z1235,(R Z6150 u108 108),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R (R Z7243 u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 (R u48 Z3267 48) 63),(R Z5023 u76 76)⟩,⟨⟨Z1413,Z6408,Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z7725 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595,(R Z5339 u86 86)⟩⟩,⟨⟨⟨(R Z483 u42 42),(R Z5644 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1789,Z6700,Z1789,Z1789⟩,(R u113 Z2947 113),Z4142⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),Z5826,(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨Z1993,(R Z7095 u92 92),Z1993,Z1993⟩,(R u127 Z3166 127),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z1288,(R Z6192 u82 82),Z1288,Z1288⟩,⟨Z2300,(R Z7423 u92 92),Z2300,Z2300⟩,Z3326,(R (R Z5054 u76 76) u120 120)⟩,⟨⟨Z1496,(R Z6460 u92 92),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z7848 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3647,(R (R Z5371 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5432 u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1518,Z6538,Z1518,Z1518⟩,(R Z2669 u20 20),Z3759⟩,⟨⟨(R Z590 u4 4),(R (R Z5715 u96 96) u100 100),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1894,(R (R (R Z6914 u70 70) u82 82) u116 116),Z1894,Z1894⟩,(R u106 Z3007 106),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨Z935,(R (R Z6056 u70 70) u92 92),Z935,Z935⟩,⟨(R u106 Z2116 106),(R (R Z7164 u108 108) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3221,(R Z4978 u76 76)⟩,⟨⟨Z1308,(R Z6260 u83 83),Z1308,Z1308⟩,⟨(R u106 Z2380 106),(R Z7626 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3488,(R Z5135 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5539 u96 96) u120 120),Z267,Z267⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6592 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2776,Z3826⟩,⟨⟨Z676,(R Z5760 u100 100),Z676,Z676⟩,⟨Z1929,(R (R (R Z6979 u70 70) u92 92) u116 116),Z1929,Z1929⟩,(R u127 Z3062 127),(R (R Z4541 u96 96) u120 120)⟩,⟨⟨Z1084,(R Z6104 u82 82),Z1084,Z1084⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7222 u82 82) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u127 Z3253 127),(R (R Z5007 u76 76) u96 96)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),Z6310,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7662 u92 92) u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3542,(R Z5169 u120 120)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5600 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z5793 u120 120),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1955,(R Z7040 u82 82),Z1955,Z1955⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),Z4704⟩,⟨⟨Z1257,(R Z6160 u116 116),Z1257,Z1257⟩,⟨(R u48 Z2247 48),(R Z7255 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u63 Z3271 63),(R Z5028 u76 76)⟩,⟨⟨Z1452,Z6428,Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z7731 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616,(R (R Z5349 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u106 Z504 106),(R Z5654 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6708 u116 116),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2961,(R Z4259 u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z5836 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z7107 u92 92),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3195,(R (R Z4943 u76 76) u86 86)⟩,⟨⟨Z1292,(R Z6212 u82 82),Z1292,Z1292⟩,⟨Z2330,(R Z7432 u92 92),Z2330,Z2330⟩,Z3375,(R (R Z5078 u86 86) u100 100)⟩,⟨⟨Z1501,(R (R Z6482 u92 92) u116 116),Z1501,Z1501⟩,(R u49 Z2549 49),Z3665,(R (R Z5376 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5387 u86 86) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1507,(R Z6492 u92 92),Z1507,Z1507⟩,(R u113 Z2575 113),Z3703⟩,⟨⟨(R u15 Z531 15),(R Z5670 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1821,(R Z6891 u70 70),Z1821,Z1821⟩,(R Z2989 u42 42),(R (R Z4274 u86 86) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5938,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z7116 u92 92),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z3201,(R (R Z4957 u76 76) u87 87)⟩,⟨⟨Z1297,(R (R Z6224 u82 82) u116 116),Z1297,Z1297⟩,⟨Z2348,Z7442,Z2348,Z2348⟩,Z3418,Z5103⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5471 u87 87) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1536,(R Z6552 u108 108),Z1536,Z1536⟩,(R u49 Z2707 49),Z3765⟩,⟨⟨(R u15 Z634 15),(R Z5724 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1906,(R Z6935 u70 70),Z1906,Z1906⟩,Z3018,Z4418⟩,⟨⟨Z1027,(R Z6078 u70 70),Z1027,Z1027⟩,⟨(R u106 Z2169 106),(R (R Z7173 u82 82) u83 83),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3226,(R Z4986 u76 76)⟩,⟨⟨(R (R Z1335 u82 82) u92 92),(R Z6278 u83 83),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u106 Z2391 106),(R (R Z7638 u92 92) u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3496,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5548 u100 100) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1628 u24 24),(R Z6612 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2796,Z3848⟩,⟨⟨Z691,(R Z5767 u100 100),Z691,Z691⟩,⟨Z1934,(R Z6988 u70 70),Z1934,Z1934⟩,Z3086,(R Z4558 u100 100)⟩,⟨⟨Z1095,(R Z6124 u92 92),Z1095,Z1095⟩,⟨(R Z2211 u47 47),(R (R Z7229 u82 82) u92 92),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u127 Z3258 127),(R (R Z5013 u76 76) u100 100)⟩,⟨⟨Z1398,(R Z6332 u108 108),Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R (R Z7681 u92 92) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3572,(R (R (R Z5316 u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5612 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1736 u42 42),(R (R Z6680 u108 108) u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2920 49),Z3886⟩,⟨⟨(R u15 Z732 15),Z5805,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z7049 u82 82),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,(R u63 Z3137 63),(R Z4913 u76 76)⟩,⟨⟨Z1265,(R (R Z6172 u82 82) u83 83),Z1265,Z1265⟩,⟨Z2252,(R (R Z7291 u82 82) u116 116),Z2252,Z2252⟩,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z5042 u76 76)⟩,⟨⟨Z1478,(R Z6440 u116 116),Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R (R Z7760 u108 108) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632,(R Z5354 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5405 u86 86) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1511,Z6512,Z1511,Z1511⟩,(R u49 Z2598 49),Z3722⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5679,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u40 Z1829 40),(R (R (R Z6901 u70 70) u82 82) u83 83),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u106 Z2997 106),(R Z4290 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6034 u70 70) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2105 u42 42),(R Z7125 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3211,(R (R Z4969 u76 76) u100 100)⟩,⟨⟨Z1301,(R Z6234 u83 83),Z1301,Z1301⟩,⟨Z2358,(R Z7486 u116 116),Z2358,Z2358⟩,Z3437,Z5114⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5509,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1549 u96 96),Z6562,(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R u113 Z2732 113),Z3793⟩,⟨⟨(R u79 Z648 79),(R (R Z5750 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1922,(R Z6944 u70 70),Z1922,Z1922⟩,(R u127 Z3045 127),(R Z4470 u96 96)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z6086 u70 70),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u106 Z2179 106),(R Z7192 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u63 Z3238 63),(R (R Z4992 u76 76) u100 100)⟩,⟨⟨(R (R Z1340 u82 82) u92 92),(R Z6288 u83 83),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2398 u112 112),(R Z7644 u92 92),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3506,(R Z5151 u100 100)⟩⟩,⟨⟨⟨Z406,Z5554,Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6624,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2803 u86 86) u120 120),Z3861⟩,⟨⟨Z696,(R (R Z5780 u100 100) u120 120),Z696,Z696⟩,⟨(R u40 Z1938 40),(R Z6997 u70 70),(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3094,(R Z4582 u100 100)⟩,⟨⟨(R Z1151 u24 24),Z6136,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2231,(R (R Z7236 u82 82) u92 92),Z2231,Z2231⟩,(R u127 Z3263 127),(R (R Z5019 u76 76) u100 100)⟩,⟨⟨Z1406,Z6344,Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z7694 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591,(R (R Z5330 u86 86) u100 100)⟩⟩,⟨⟨⟨Z480,Z5623,Z480,Z480⟩,⟨Z1765,(R Z6688 u108 108),Z1765,Z1765⟩,(R u49 Z2932 49),(R Z4118 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z5814 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z7067 u83 83),Z1977,Z1977⟩,(R u127 Z3152 127),(R Z4919 u76 76)⟩,⟨⟨Z1285,(R (R Z6186 u82 82) u92 92),Z1285,Z1285⟩,⟨Z2262,(R (R Z7332 u83 83) u92 92),Z2262,Z2262⟩,Z3322,(R (R Z5048 u76 76) u120 120)⟩,⟨⟨Z1490,(R Z6452 u92 92),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z7843 u108 108) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3639,(R (R (R Z5363 u86 86) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5415 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1515,(R Z6524 u116 116),Z1515,Z1515⟩,(R u113 Z2634 113),Z3746⟩,⟨⟨(R Z587 u4 4),(R (R Z5711 u96 96) u100 100),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1871,(R (R Z6907 u70 70) u82 82),Z1871,Z1871⟩,Z3004,(R Z4308 u86 86)⟩,⟨⟨(R Z888 u20 20),(R Z6050 u70 70),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z2112 106),Z7144,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3217,(R Z4974 u76 76)⟩,⟨⟨Z1305,(R Z6252 u83 83),Z1305,Z1305⟩,⟨Z2368,Z7587,Z2368,Z2368⟩,Z3464,Z5125⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5531,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1553,Z6580,Z1553,Z1553⟩,(R u113 Z2745 113),Z3814⟩,⟨⟨(R u79 Z659 79),(R Z5756 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1926 40),(R (R Z6974 u70 70) u92 92),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u127 Z3056 127),(R (R Z4514 u96 96) u100 100)⟩,⟨⟨Z1081,(R Z6094 u70 70),Z1081,Z1081⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7215 u82 82) u92 92),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u127 Z3250 127),(R (R Z5003 u76 76) u96 96)⟩,⟨⟨Z1364,(R Z6304 u92 92),Z1364,Z1364⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7650 u92 92),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3536,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5584 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5787 u100 100) u120 120),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1942,(R (R Z7029 u70 70) u108 108),Z1942,Z1942⟩,(R (R Z3120 u92 92) u108 108),(R Z4612 u120 120)⟩,⟨⟨Z1236,(R Z6152 u108 108),Z1236,Z1236⟩,⟨(R Z2238 u108 108),(R (R Z7245 u82 82) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3268 63),(R Z5024 u76 76)⟩,⟨⟨(R Z1416 u20 20),Z6410,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2529 113),(R Z7726 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R Z484 u42 42),Z5645,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1808,(R Z6702 u116 116),Z1808,Z1808⟩,(R u113 Z2953 113),(R Z4146 u96 96)⟩,⟨⟨(R u15 Z759 15),(R Z5829 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2025 u71 71) u104 104),Z7097,(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,Z3177,(R (R Z4940 u76 76) u86 86)⟩,⟨⟨Z1289,(R Z6194 u82 82),Z1289,Z1289⟩,⟨Z2312,(R Z7424 u92 92),Z2312,Z2312⟩,Z3327,(R (R Z5055 u76 76) u120 120)⟩,⟨⟨Z1497,(R Z6464 u92 92),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R Z7852 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3649,(R (R Z5372 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5442 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1519,Z6540,Z1519,Z1519⟩,(R Z2670 u20 20),Z3760⟩,⟨⟨(R Z591 u4 4),(R (R Z5716 u96 96) u100 100),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1896,(R (R Z6915 u70 70) u82 82),Z1896,Z1896⟩,(R u106 Z3008 106),(R Z4378 u96 96)⟩,⟨⟨Z936,(R Z6058 u70 70),Z936,Z936⟩,⟨(R u106 Z2119 106),(R Z7166 u108 108),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3222,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨Z1320,(R Z6270 u83 83),Z1320,Z1320⟩,⟨(R u106 Z2381 106),Z7629,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3489,Z5136⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5540 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6596,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2777,Z3829⟩,⟨⟨Z682,(R Z5762 u100 100),Z682,Z682⟩,⟨Z1930,(R (R Z6980 u70 70) u92 92),Z1930,Z1930⟩,(R u127 Z3063 127),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨Z1085,(R Z6106 u83 83),Z1085,Z1085⟩,⟨Z2189,(R (R Z7224 u82 82) u116 116),Z2189,Z2189⟩,(R u127 Z3254 127),(R (R (R Z5009 u76 76) u96 96) u120 120)⟩,⟨⟨(R Z1390 u92 92),Z6312,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2510 49),(R (R Z7673 u92 92) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553,Z5178⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5605 u96 96) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,(R (R Z2855 u87 87) u120 120),Z3880⟩,⟨⟨(R u15 Z726 15),Z5794,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1956,(R (R Z7041 u82 82) u92 92),Z1956,Z1956⟩,Z3124,Z4730⟩,⟨⟨Z1259,Z6164,Z1259,Z1259⟩,⟨(R u48 Z2248 48),(R Z7256 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u63 (R u48 Z3272 48) 63),(R Z5030 u76 76)⟩,⟨⟨Z1464,(R Z6430 u108 108),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z7736 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3617,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u76 76),(R (R Z5660 u96 96) u120 120),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6712,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2965,(R Z4262 u86 86)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5855,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z7108 u92 92),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,Z3196,(R (R Z4946 u76 76) u86 86)⟩,⟨⟨Z1293,(R (R Z6214 u82 82) u108 108),Z1293,Z1293⟩,⟨Z2342,(R Z7433 u92 92),Z2342,Z2342⟩,Z3376,(R Z5083 u86 86)⟩,⟨⟨Z1502,(R (R Z6484 u92 92) u116 116),Z1502,Z1502⟩,(R u49 Z2550 49),Z3666,(R (R (R Z5379 u86 86) u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18055 ok18055)
