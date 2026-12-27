import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s29634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 801734196187250730) (lf 57349)) (node (lf 16040452263) (lf 7379562399781945344016) (lf 16040452263) (lf 16040452263)) (node (lf 67626072694859) (lf 8855401031261475225664) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 1044942878508122180) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 107214463729704) (lf 990907372917112892) (lf 13624270987)) (node (lf 35737953558569) (lf 85768350105628) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 12818284552) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 882782497342062600) (lf 1056887) (lf 1056887))) (node (node (lf 10256777044238822162438) (lf 837769597188259894) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1630403) (lf 113255335444520) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 1004393987374891044) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522845) (lf 738667308461096972) (lf 3522845) (lf 3522845))) (node (node (lf 15369412773) (lf 1080977173353726030) (lf 15369412773) (lf 15369412773)) (node (lf 7315431437) (lf 900818887963639860) (lf 7315431437) (lf 7315431437)) (node (lf 1657395039200706664) (lf 1062972119015325738) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293523) (lf 909817289648832548) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1138823) (lf 837759150552727568) (lf 7748515314347014651954) (lf 1138823)) (node (lf 92484965266054652776169490) (lf 900805692213231644) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675162) (lf 1117002666804412488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 990900776048754758) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 702640716170477700) (lf 13087014952) (lf 9002920942854914785348) (lf 702640716170477700)) (node (lf 94905178124558541550600218) (lf 927837185984806952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 122610311200776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 91263223513096) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 1117024657037197352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 1004413778584485924) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 76969840934924) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981061849222) (lf 119859854442586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174882961) (lf 1135006070466150452) (lf 16174882961) (lf 16174882961)) (node (lf 1990771) (lf 1062947375842844722) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 9002893903664964468772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155205) (lf 1134996725959720976) (lf 134148203708472) (lf 1155205)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 53332555767837) (lf 1117012562409111636) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 1044957722653294666) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 900827139535339566) (lf 8707809069770579001418) (lf 18143082815497)) (node (lf 35738221977629) (lf 1116991671687872552) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 1004396184787566604) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 127550328602632) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 927847087293972544) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 864786791604420654) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 860285396503117862) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277117) (lf 8117450174931155845132) (lf 3277117) (lf 3277117))) (node (node (lf 10994520702000933650442) (lf 6420169578360718196752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102157552558725185994768402) (lf 1116992771199762486) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 127556167467064) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 7231889380094826070054) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40134926016521) (lf 89620667334684) (lf 1062970465587003448) (lf 40134926016521)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 105012755791880) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 1044957723861254236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466515) (lf 878301994975412276) (lf 1466515) (lf 1466515)) (node (lf 1581121) (lf 1116994970222805032) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 945860934504169484) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 990900775847247880) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 1116999922857476160) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 9150404814656219037748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 1004423674323501094) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 6272640672762163413028) (lf 3227975) (lf 3227975))) (node (node (lf 1351821) (lf 1134986279256391696) (lf 1351821) (lf 1351821)) (node (lf 47834326425623) (lf 9298140900131284402234) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 127556167467068) (lf 139104664461493) (lf 139104664461493)) (node (lf 3252619) (lf 1062940778772758566) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 107214597963811) (lf 1044928579018129450) (lf 548869)) (node (lf 1433745) (lf 864770299735310352) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357895706) (lf 1116998268757999680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1062957271447494724) (lf 16577650871) (lf 16577650871))) (node (node (lf 7453250302387237781643) (lf 107214866432040) (lf 1098999263142838332) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 963856088607408156) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 122608700391432) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 1044912086343319560) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 927841589735833654) (lf 6107144219) (lf 6107144219)) (node (lf 5704851525) (lf 6443139112) (lf 5704851525) (lf 5704851525)) (node (lf 136904835899593) (lf 105014366765092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 8117306059743079727116) (lf 3178789) (lf 3178789))) (node (node (lf 25841275035655) (lf 119857706909780) (lf 25841275035655) (lf 25841275035655)) (node (lf 1695823) (lf 9150512901047276126260) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 122607492366386) (lf 16175194345) (lf 16175194345)) (node (lf 3408215) (lf 1098968476816965668) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 864770297789153296) (lf 9002902918560800620594) (lf 1335435)) (node (lf 102816619602099) (lf 85768349745180) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555817045) (lf 981894676372734024) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 1062958376529264710) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301739535) (lf 136350381572136) (lf 8707854102468317904964) (lf 5301739535)) (node (lf 138001260044443) (lf 1116988373152940072) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258181) (lf 129749620613128) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 990883183660941320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875817996) (lf 963877535123947578) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113812943986823) (lf 810743596075876398) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 990896932388569124) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 945832893065134092) (lf 3359023) (lf 3359023))) (node (node (lf 57727112241189) (lf 131952334995552) (lf 57727112241189) (lf 57727112241189)) (node (lf 16107815056) (lf 7084387493895012302902) (lf 16107815056) (lf 16107815056)) (node (lf 8255332403) (lf 14965768248) (lf 8255332403) (lf 8255332403)) (node (lf 3514795) (lf 8117477209723059650596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 990899676335603768) (lf 13221798021)) (node (lf 33538661834789) (lf 8043591149838238384156) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369941) (lf 138546787385428) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 1098989367538212938) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 963877534318641198) (lf 8707908148962381332554) (lf 1224996691971784712)) (node (lf 11658630518499585720348) (lf 900819985864507432) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15369543845) (lf 76972189745164) (lf 15369543845) (lf 15369543845)) (node (lf 17249018049) (lf 108856349261832) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 963875884313002048) (lf 188431) (lf 188431)) (node (lf 13490512069) (lf 95663954755630) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 105014501015590) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 8560181039900245147660) (lf 3440961) (lf 3440961))) (node (node (lf 11745452171) (lf 9297861653864642740240) (lf 11745452171) (lf 11745452171)) (node (lf 981902380672499858) (lf 7379562422871689527354) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 134153237332024) (lf 66528305913909) (lf 66528305913909)) (node (lf 3285391) (lf 9002776811174164250662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 981891931620196380) (lf 891820483057057852) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 864776895999770652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 90166329114632) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 1099000919389798492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 900827139937992756) (lf 14161436819) (lf 14161436819)) (node (lf 11806208975238779568160) (lf 105558753935400) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 990868890211549196) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 1044946171204288520) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 109964249694280) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 837768492375031860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1098983323579875366) (lf 16040943823) (lf 16040943823)) (node (lf 3424585) (lf 7453232293481722200100) (lf 3424585) (lf 3424585))) (node (node (lf 129753781928076) (lf 8855220860888101011472) (lf 129753781928076) (lf 129753781928076)) (node (lf 12618104422856248573974) (lf 900825484228100160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980596) (lf 891820491177246788) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3506553) (lf 1044926379994873894) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 878287698908119056) (lf 97860561862706) (lf 155659)) (node (lf 1974465) (lf 900799096754339856) (lf 1974465) (lf 1974465)) (node (lf 138003542139083) (lf 9298276011418640646208) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946263563) (lf 109964249595944) (lf 7748524331441874059332) (lf 1946263563)) (node (lf 11511308765289750364200) (lf 1116978477548699676) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990887) (lf 111063492804616) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 90163980304392) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 981891933365026870) (lf 10537361547) (lf 10537361547)) (node (lf 125357748953282) (lf 117654187327528) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117020816129425608) (lf 122606552842276) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309861) (lf 6272640659568023879692) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 131954482479188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 1116991671688134708) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 1004410480989077554) (lf 16175177961) (lf 16175177961)) (node (lf 3359067) (lf 1044925280483246116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 963877532305375248) (lf 9003001997752602951730) (lf 7158066364012550996100)) (node (lf 133603213615283) (lf 6641611578635998052380) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241869909) (lf 113256140800078) (lf 6241869909) (lf 6241869909)) (node (lf 2056315) (lf 1098987168514957382) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 138551552344104) (lf 9003074065242245660740) (lf 9731956871)) (node (lf 1126004372998013082) (lf 864790088797028392) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 134155384815624) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 93462515236872) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164998020239958028) (lf 107214866743354) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8486466157489772093634) (lf 9297969756748374245422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 1044925280483532836) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 1098955282677432332) (lf 3227955) (lf 3227955))) (node (node (lf 31338833158153) (lf 138549404860512) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 864791190456238134) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 108864469516344) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 8560280132286187012132) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4765048839) (lf 837759151358033948) (lf 990900775847247928) (lf 4765048839)) (node (lf 64325524332597) (lf 9297969746852769595420) (lf 64325524332597) (lf 64325524332597)) (node (lf 105181121531399715726983196) (lf 981902372954128470) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 70926889558077) (lf 1044950575089516626) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1187981) (lf 107214061436974) (lf 9003002015344788996178) (lf 1187981)) (node (lf 532543) (lf 1080963973643681832) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 882810539720867852) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 134148203708424) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 105559559241763) (lf 1826971) (lf 1826971)) (node (lf 1646789) (lf 1080959575597514798) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 1004410480183771174) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 8707773006888699510796) (lf 3547567) (lf 3547567))) (node (node (lf 102816082649227) (lf 837748699420753936) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 9150449853951027707962) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 107758515421244) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3482023) (lf 7453286337776762372134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885787659) (lf 1080971123422527516) (lf 1044942872669356092) (lf 2885787659)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348640) (lf 122606686879752) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139104664527069) (lf 1099005865245966440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286277) (lf 98966986031156) (lf 1286277) (lf 1286277)) (node (lf 11806492703664705568800) (lf 1080969471201902632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500755017) (lf 1044957718492545036) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 1098993765584617480) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 1117002671837872200) (lf 1400995) (lf 1400995)) (node (lf 6241738821) (lf 7379562419573154644020) (lf 6241738821) (lf 6241738821)) (node (lf 16040714415) (lf 882810541734133802) (lf 16040714415) (lf 16040714415)) (node (lf 3408207) (lf 9002758795676143108132) (lf 3408207) (lf 3408207))) (node (node (lf 61026049810447) (lf 810727103401459728) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951430) (lf 9298059838636526469184) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447)) (node (lf 3391869) (lf 8117450189224807006246) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 878297594512916496) (lf 1062947375842558002) (lf 1138821)) (node (lf 1466419) (lf 810733698323644444) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 963880277192114248) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 945864786217418822) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246859) (lf 117660831105064) (lf 7748542345840383574084) (lf 10537246859)) (node (lf 67624059232307) (lf 810743593928343592) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925315) (lf 115455096930312) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 990882084149297160) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 1080971125167358006) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 1117012562409111592) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 891817740586237988) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863))) (node (node (lf 127005875298439) (lf 117660831187030) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 981883681256456244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 990896933328093234) (lf 17248952553) (lf 17248952553)) (node (lf 3539291) (lf 7748515306650433257508) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 107212048171024) (lf 115454224334904) (lf 4630585349)) (node (lf 8929061901273753084066) (lf 9150368772665060474908) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241869853) (lf 117654187327572) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 990902975072010314) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 837765199141748782) (lf 9003002008747719229510) (lf 11745222791)) (node (lf 68723839311931) (lf 963869282075574312) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 860278797688422412) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 107756703383560) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345229) (lf 1116999922454822970) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489704943750) (lf 7084387489496965791790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1098983323445657636) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 1044912086343712780) (lf 3522871) (lf 3522871))) (node (node (lf 10920940888539839889416) (lf 1135039060579942512) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 50033618214931) (lf 9150485880549023481910) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 115461539381304) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 9003074047650059616292) (lf 3178857) (lf 3178857)))) (node (node (node (lf 108862792384647) (lf 864776894858919964) (lf 990907372917112888) (lf 108862792384647)) (node (lf 16443154611) (lf 7084387479601361141788) (lf 16443154611) (lf 16443154611)) (node (lf 138553297944732) (lf 1135039055815114848) (lf 138553297944732) (lf 138553297944732)) (node (lf 68726792364093) (lf 1062964968028889170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422773267) (lf 1116999921649516590) (lf 9003074078436385194076) (lf 3422773267)) (node (lf 1581247) (lf 900822184887795752) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 891789698409218060) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 990899676335603720) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 1080971125838446656) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 6863008549512073887796) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 8707854071681992327180) (lf 3293509) (lf 3293509))) (node (node (lf 1941675) (lf 79170474672144) (lf 1941675) (lf 1941675)) (node (lf 1531274456545771588) (lf 9298059835337991585850) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 139104664576181) (lf 115461539381308) (lf 139104664576181) (lf 139104664576181)) (node (lf 3228021) (lf 882796790993584166) (lf 3228021) (lf 3228021)))) (node (node (node (lf 10403029131) (lf 1135014318951071772) (lf 945866977925742652) (lf 10403029131)) (node (lf 1107989974220161190) (lf 900805693824106524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 122607492284424) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 1099008066416705644) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966516678788) (lf 1116991674574110772) (lf 98966516678788) (lf 98966516678788)) (node (lf 581699) (lf 109957605818408) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 1098983321835044876) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522833) (lf 1062977062656868360) (lf 3522833) (lf 3522833))) (node (node (lf 10773348927599102173218) (lf 981897981551394894) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6241738765) (lf 8855301945472603127860) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 7231925407792333471780) (lf 3539279) (lf 3539279))) (node (node (lf 11745452199) (lf 9297969740255699828752) (lf 11745452199) (lf 11745452199)) (node (lf 2040009) (lf 1080969471202066496) (lf 2040009) (lf 2040009)) (node (lf 16712130803) (lf 1004418178778546244) (lf 16712130803) (lf 16712130803)) (node (lf 3539325) (lf 8707773021182350671910) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 7231925411090868355114) (lf 90117)) (node (lf 131403384971431) (lf 864770298930003984) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961290) (lf 9150548936441364922432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880247) (lf 1044942872669577284) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 100066497314856) (lf 1044950569250865212) (lf 11476885643)) (node (lf 66524816023607) (lf 1080949679992766492) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 14965768200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 891789696731021320) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 878304194132918326) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 113256140750888) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 860280998322323492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 738667308729532428) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1117005970372755534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315628045) (lf 9150485879449511854132) (lf 7315628045) (lf 7315628045)) (node (lf 132507192107241) (lf 1098983323848310826) (lf 132507192107241) (lf 132507192107241)) (node (lf 3391829) (lf 990882084149461028) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 878304191582781456) (lf 8117450195821876772914) (lf 1204359)) (node (lf 92487031319406406334308386) (lf 927827290380107804) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029609626) (lf 1135017065582329928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 1004423676470984774) (lf 16712130805) (lf 16712130805))) (node (node (lf 1171471) (lf 131952334995496) (lf 8117513256112264724548) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 95663149137960) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 127556167467016) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 91263491948552) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 900827140340645946) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1135039055815114792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 945860936114782244) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 882782497342423052) (lf 3260715) (lf 3260715))) (node (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107815112) (lf 9150666023434607001652) (lf 16107815112) (lf 16107815112)) (node (lf 7852679251) (lf 1062972119552196658) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 7453376408669798318116) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 89620666974236) (lf 891820483057057848) (lf 13221601413)) (node (lf 33538930286643) (lf 7600869292068403839004) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389402717) (lf 1135026961187029076) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 1062960575552520266) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 927848737299611694) (lf 8560280153176907939914) (lf 10035172900632860393480)) (node (lf 68723839311925) (lf 1135006070465789992) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 801717705861644300) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 129749620293640) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 927848738507571264) (lf 778273) (lf 778273)) (node (lf 57729259970569) (lf 864786792409727022) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 1004400584578973734) (lf 16175177963) (lf 16175177963)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 10994736874783047434250) (lf 6641530507245635469328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 1116992771199860790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 127550328922168) (lf 66528306159701) (lf 66528306159701)) (node (lf 3244397) (lf 7453250308979743342630) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061023700435124228) (lf 107212853379100) (lf 1098999263142838328) (lf 9740061023700435124228)) (node (lf 31339772796951) (lf 9150422815860589019164) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 76972189384712) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 1062970471157170268) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1728659) (lf 878304193998700596) (lf 1728659) (lf 1728659)) (node (lf 35738222010401) (lf 1135009369000722472) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911015) (lf 945832893937762316) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 1062958370958917640) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1135012670153392192) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 9297978767246163886132) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1044940128051331110) (lf 16175194343) (lf 16175194343)) (node (lf 3260743) (lf 747687701855387684) (lf 3260743) (lf 3260743))) (node (node (lf 1941669) (lf 7084333429808762830864) (lf 1941669) (lf 1941669)) (node (lf 12618104422856248672326) (lf 1135009369001033786) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982863588) (lf 129749620613180) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3424633) (lf 1098969576328593446) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 90119) (lf 13086916643) (lf 7453367404769078444074) (lf 90119)) (node (lf 1974447) (lf 8855301925681393827856) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 1135012667535917120) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 1062972120760156228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155085) (lf 105564055535656) (lf 1062977062656868412) (lf 1155085)) (node (lf 66524279119913) (lf 981870487116922908) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 108864469516296) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 1062926485121237000) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 927848737836482614) (lf 3959644171) (lf 3959644171)) (node (lf 6778691653) (lf 131948912214056) (lf 6778691653) (lf 6778691653)) (node (lf 9150666052579048063176) (lf 90166329278500) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 8560027917512914272268) (lf 3195173) (lf 3195173))) (node (node (lf 30239724199943) (lf 119859854393428) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 981883680853753908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 882803388063408178) (lf 16175194345) (lf 16175194345)) (node (lf 3424599) (lf 882795691481989156) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 878307490117713936) (lf 8117477217419641045042) (lf 1597579)) (node (lf 100617462112403) (lf 1080949679992406044) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510321755) (lf 1080973869248675912) (lf 6510321755) (lf 6510321755)) (node (lf 16712114409) (lf 1062958370959122502) (lf 16712114409) (lf 16712114409))) (node (node (lf 3154239495) (lf 136347495456808) (lf 9003002007648207601732) (lf 3154239495)) (node (lf 855786745484361882) (lf 1135002771930857512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 129757338238984) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 1044926379994693640) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958042) (lf 981886984287633466) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127008023109831) (lf 810743596881182766) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 990882084351082532) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 990868890009927692) (lf 3506479) (lf 3506479))) (node (node (lf 31338833174537) (lf 131954482479200) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955221397648) (lf 9297996782744185028662) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 107764957872184) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 8707773020082839044132) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 810737553593761820) (lf 1044942872669356088) (lf 1105927)) (node (lf 64325524299827) (lf 810733701276532764) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820701) (lf 1117024657037197396) (lf 6241820701) (lf 6241820701)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971768328) (lf 981880387217866798) (lf 9003074068540780544074) (lf 1224996691971768328)) (node (lf 11658900736126696767540) (lf 100061195714600) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9003074085041038983332) (lf 122604942196748) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952513) (lf 115454224334856) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 963877535526600768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646791) (lf 1080959575597416494) (lf 1646791) (lf 1646791)) (node (lf 16980517101) (lf 122606687060006) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 7748542315054057996300) (lf 3473729) (lf 3473729))) (node (node (lf 15772016811) (lf 783705503087001616) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771729391762) (lf 864793388674187322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 134148203995192) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375473) (lf 801731996895559718) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205152083120300038) (lf 89620667432988) (lf 909834881834975292) (lf 9740205152083120300038)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 122606552645640) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 1062977068226936936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286291) (lf 107214463991860) (lf 1286291) (lf 1286291)) (node (lf 11806492703664705601592) (lf 963875879145439272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1004423672578670604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 1062960569982205960) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 981894683016511560) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 837768493180338228) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 1099000915765919782) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 8117315080136474017828) (lf 3244363) (lf 3244363))) (node (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 900825485033406528) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748852) (lf 891820484734795844) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3539321) (lf 1062940778772791334) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 89619861667856) (lf 882803388063350834) (lf 286739)) (node (lf 1974417) (lf 1080943082922999824) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 927851480038883400) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621024313) (lf 909835989198389318) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1140957189) (lf 113262784528424) (lf 8117459212916736180292) (lf 1140957189)) (node (lf 1531963) (lf 1134992876326617116) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 111057050353672) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 882795691481792520) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 100066497658934) (lf 12550643867) (lf 12550643867)) (node (lf 109964384813188) (lf 1080981565829988392) (lf 109964384813188) (lf 109964384813188)) (node (lf 1117024664621465800) (lf 882810541331480612) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326245) (lf 747674507715854348) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 136352529055828) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893197967) (lf 1135006070466052148) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 891817741525762098) (lf 17248952557) (lf 17248952557)) (node (lf 3391835) (lf 1098968476816998436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 981874338628845584) (lf 9003056040948131495986) (lf 1089541)) (node (lf 102816619585683) (lf 783712102706954268) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605909) (lf 8043744299713359953998) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 1099000917913403462) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 810743601377476654) (lf 8707773038774536716358) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 900818886352863272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 860277698176778252) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 882803388063301640) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361549) (lf 1080966176089964602) (lf 10537361549) (lf 10537361549)) (node (lf 7896134315035445444742) (lf 6863008546213539004462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 1062954526426628132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 882782497342455820) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999397) (lf 138551552344160) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757764691) (lf 8855301946572114755638) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662515) (lf 122608834625592) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 9003001990056021557284) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 878304192388087836) (lf 1044943972181000248) (lf 11208351879)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 1117012562409160794) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 1044950569250971730) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 9003056058540317540434) (lf 1204243)) (node (lf 516155) (lf 1116992771199516712) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 882782499154460684) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 891820483057057800) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 105564055797824) (lf 1564815) (lf 1564815)) (node (lf 15638012101) (lf 1116988373153349678) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 891817740720455718) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 9002920912068589207564) (lf 3178821) (lf 3178821))) (node (node (lf 8633913991695749628042) (lf 864770297587630096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 9298023806540972556346) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 108864469516348) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3506545) (lf 8707664934791293583398) (lf 3506545) (lf 3506545)))) (node (node (node (lf 5033271307) (lf 1116982328255512604) (lf 1062957271447273532) (lf 5033271307)) (node (lf 104465887019174) (lf 9298023790048298139676) (lf 104465887019174) (lf 104465887019174)) (node (lf 12987084341976450695200) (lf 105014769303560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 1099005860212703327) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1482909) (lf 107214464090164) (lf 1482909) (lf 1482909)) (node (lf 17181450430) (lf 1116998268757737512) (lf 17181450430) (lf 17181450430)) (node (lf 66527500738633) (lf 1062954524816015372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408145) (lf 1044956066809085960) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 7315480645) (lf 7600923348458071916596) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 882798991828877354) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440975) (lf 765702100633337892) (lf 3440975) (lf 3440975))) (node (node (lf 11142328850567594852390) (lf 810727104206766096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711868617) (lf 927847082797678656) (lf 16711868617) (lf 16711868617)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 810737552788455440) (lf 1098976173398392882) (lf 1204357)) (node (lf 32439284441139) (lf 819740897712603164) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 981894675970031688) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872496543863466164280) (lf 945864779774967878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 119857706909736) (lf 8117477227315245695044) (lf 86321394720901)) (node (lf 67624059232299) (lf 837765192095219752) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925283) (lf 122609640030216) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 1044925280483049480) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 1135007172595253302) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 131948912312360) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 891802892548751396) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 8560036924712169029644) (lf 3326247) (lf 3326247))) (node (node (lf 819750800901554310) (lf 1080981571400237142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174932169) (lf 9150566944242804670516) (lf 16174932169) (lf 16174932169)) (node (lf 17248952553) (lf 990889780932476978) (lf 17248952553) (lf 17248952553)) (node (lf 3342685) (lf 8117450188125295378468) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 120952453562424) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 9297942725255005323292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1004423676739420234) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 878304193596047406) (lf 8707908146763358076998) (lf 13892706439)) (node (lf 33539064504349) (lf 981883680853491752) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 747674510333100044) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 108856349229064) (lf 8657969249) (lf 8657969249))) (node (node (lf 120956816408716) (lf 1135009371618508858) (lf 120956816408716) (lf 120956816408716)) (node (lf 1646665) (lf 837765193840148526) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 1098968476817285156) (lf 7584194661) (lf 7584194661)) (node (lf 3277113) (lf 1062926485121630220) (lf 3277113) (lf 3277113))) (node (node (lf 1400875) (lf 1135043456478969976) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 9298059833138968330294) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 115455096930360) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 6567806593440074252326) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541129293831) (lf 878307490923020316) (lf 1044950569250865208) (lf 22541129293831)) (node (lf 16443154597) (lf 7379535384781250838556) (lf 16443154597) (lf 16443154597)) (node (lf 138553297944732) (lf 1135043453861691488) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570256915) (lf 1135002774548742190) (lf 5570256915) (lf 5570256915)) (node (lf 1564859) (lf 102260219002920) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1004411577950584844) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1044942872669356040) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 1116998268757737507) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 7084369478396991160372) (lf 6107553867) (lf 6107553867)) (node (lf 7449960495) (lf 945860936248999974) (lf 7449960495) (lf 7449960495)) (node (lf 3342661) (lf 9003001976861882023948) (lf 3342661) (lf 3342661))) (node (node (lf 11476967565) (lf 79171279978512) (lf 11476967565) (lf 11476967565)) (node (lf 1531287651155091538) (lf 1080966172667183162) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 139104933028069) (lf 122609640030268) (lf 139104933028069) (lf 139104933028069)) (node (lf 3277173) (lf 891803990382542886) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11476770955) (lf 95668450738216) (lf 990902974870536252) (lf 11476770955)) (node (lf 35737953558581) (lf 9150485866255372320796) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 12818251784) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 747674506507681800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691175955) (lf 1116999922052169780) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 1080973869248479272) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 1098955282677751820) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293463) (lf 1099005860212703240) (lf 3293463) (lf 3293463))) (node (node (lf 10773348921001831055364) (lf 113256140750883) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315480589) (lf 9150449850652492824628) (lf 7315480589) (lf 7315480589)) (node (lf 1657386792662171752) (lf 1004423674591936554) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 9002812838871671652388) (lf 3162451) (lf 3162451))) (node (node (lf 11745452175) (lf 7084369458605781860368) (lf 11745452175) (lf 11745452175)) (node (lf 16644751560) (lf 1116998268757901376) (lf 16644751560) (lf 16644751560)) (node (lf 16712130791) (lf 990899682979577924) (lf 16712130791) (lf 16712130791)) (node (lf 3359103) (lf 8560280133385698639910) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 9002812842170206535722) (lf 155653)) (node (lf 8781505959233624260750) (lf 7896071233846752313360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104575551798932480008470554) (lf 9150566950839874437184) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 1044957722250641476) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 107214597963816) (lf 1044956066809086012) (lf 13624369291)) (node (lf 66524279136297) (lf 1116978477548601372) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 107764957872136) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 909804095508938760) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 1080977167783411752) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 860285396368900132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 7231862344203410636812) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 1135020368882270286) (lf 1368103) (lf 1368103)) (node (lf 1495254456089526340) (lf 9298059832039456702516) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16175194349) (lf 105015306289202) (lf 16175194349) (lf 16175194349)) (node (lf 3424597) (lf 1044925280483213348) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 864770297587589136) (lf 8560172053591711318066) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 85767544438812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 8043744296414825070664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 1044943978019749958) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140973575) (lf 131954482479144) (lf 8560235113882099269700) (lf 1140973575)) (node (lf 102816351084699) (lf 95663954444328) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 127550328922120) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 882796790993436680) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 927848738104918074) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 1135043453861691432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 945846088077295652) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 891789696731381772) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174565) (lf 1117012567442522202) (lf 31338833174565) (lf 31338833174565)) (node (lf 13826064528) (lf 9298239976024551850036) (lf 13826064528) (lf 13826064528)) (node (lf 7852679219) (lf 1098983324385181746) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 8560181053094384680996) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1351813) (lf 107212853018652) (lf 909834881834975288) (lf 1351813)) (node (lf 31339638579237) (lf 810733700471226396) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 131948912312404) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 1062960569982378058) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224988445433233416) (lf 95668451049518) (lf 8707854105766852788298) (lf 1224988445433233416)) (node (lf 68723839311901) (lf 837769590141796392) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 1004400582834143244) (lf 16443547845) (lf 16443547845)) (node (lf 17249050817) (lf 134148203675656) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 105564055699520) (lf 221207) (lf 221207)) (node (lf 1477237857281687620) (lf 9150449847353957941294) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16980484331) (lf 105014500982822) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 8707745985290935238668) (lf 3375425) (lf 3375425))) (node (node (lf 10994736881380117200906) (lf 7084252365015470014480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 9150666024534118629430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 129755190755384) (lf 68727597867093) (lf 68727597867093)) (node (lf 3260781) (lf 7748398214159633039398) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9740205138888510980100) (lf 963877533110681628) (lf 1062977062656868408) (lf 9740205138888510980100)) (node (lf 65424767508531) (lf 9297996768450533867548) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 122604941836296) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 1062970465587028060) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 864790095440904244) (lf 12013756563) (lf 12013756563)) (node (lf 70922862567481) (lf 900825483422728232) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 1098987168514752520) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 7084387492795500675124) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 1062954526560845862) (lf 16175194319) (lf 16175194319)) (node (lf 3293511) (lf 747687702123823140) (lf 3293511) (lf 3293511))) (node (node (lf 1941645) (lf 783705505637187600) (lf 1941645) (lf 1941645)) (node (lf 12617996332616565440534) (lf 9298239979323086733370) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982863540) (lf 129757338239036) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3449251) (lf 882796790993616934) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 10939531331) (lf 7748542331546732412970) (lf 155655)) (node (lf 16174669969) (lf 9150449830861283524624) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139091) (lf 9150666030031676768320) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 107215269134376) (lf 1099005860212703292) (lf 15944059559947)) (node (lf 66524816023593) (lf 9150566931048665137180) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 108858027065352) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 747687700647411720) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 107214598209590) (lf 6107389979) (lf 6107389979)) (node (lf 5704818693) (lf 136347495596072) (lf 5704818693) (lf 5704818693)) (node (lf 1117024664621465828) (lf 122606552809508) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227941) (lf 8707601870102859120652) (lf 3227941) (lf 3227941))) (node (node (lf 56628540203047) (lf 10939531348) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 98962489638964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 882810542271004722) (lf 1974511) (lf 1974511)) (node (lf 3473751) (lf 909817289648865316) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335443) (lf 927831143100301328) (lf 8707773027779420438578) (lf 1335443)) (node (lf 133602945179827) (lf 1116978477548240924) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725987057755) (lf 1117002666804510792) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018089) (lf 1062972120894373958) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301985295) (lf 136352529055784) (lf 8707908145663846449220) (lf 5301985295)) (node (lf 1126004372998078634) (lf 819754091852234792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 134153237331976) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 1062940778772611080) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 8855247898978539700270) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1004423674189283364) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 1044912086343680012) (lf 3522863) (lf 3522863))) (node (node (lf 57728185999399) (lf 136350381572192) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107765904) (lf 7379562420672666271798) (lf 16107765904) (lf 16107765904)) (node (lf 16577896691) (lf 107758515421240) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 8117513238520078680100) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 1062957271447273528) (lf 2617319431)) (node (lf 64324987412517) (lf 8855247889082935050268) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718556701) (lf 1135039055815114836) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 990907373118521426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 981891932828155950) (lf 8560280157574954451026) (lf 9731956877)) (node (lf 11658900734477227950108) (lf 963870381587218472) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892455) (lf 76972189777932) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281792) (lf 120952453562376) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1269903) (lf 981890282822516800) (lf 1269903) (lf 1269903)) (node (lf 15638012103) (lf 1116988373153251374) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 882810541465698342) (lf 16980484325) (lf 16980484325)) (node (lf 3506497) (lf 8117477196528920117260) (lf 3506497) (lf 3506497))) (node (node (lf 12550758539) (lf 810727101253877776) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 864793389479493690) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 134155384815672) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3441009) (lf 801731997163995174) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205152083120300036) (lf 107212853477404) (lf 945863679390810172) (lf 9740205152083120300036)) (node (lf 93696104730989123407855638) (lf 864776896805077020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 105014500835336) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 1062977062656868447) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1482899) (lf 981883680853491747) (lf 1482899) (lf 1482899)) (node (lf 96718788228421268288241696) (lf 981890277923356712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1044940126306500620) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 990907372917112840) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 109964249792584) (lf 1351843) (lf 1351843)) (node (lf 1053962173196812426) (lf 8855274923874838855732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 105014769418282) (lf 16040911055) (lf 16040911055)) (node (lf 3391821) (lf 8560036937906308562980) (lf 3391821) (lf 3391821))) (node (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650899) (lf 8855337980866691924032) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047712272) (lf 1098976173398360114) (lf 77978150488493595035746308)) (node (lf 16174817425) (lf 963849491537641488) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139035) (lf 7896134315027861192776) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515496) (lf 909835982755938374) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946296333) (lf 13086916648) (lf 8707755023276515573828) (lf 1946296333)) (node (lf 33539064487979) (lf 9298239962830412316700) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 122609103093768) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 891802890870751240) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 107214598307894) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 119853210615848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 882795693293994020) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162407) (lf 747674507984289804) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 138551552344148) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 8043744285419708792884) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 945860937054306354) (lf 17248952557) (lf 17248952557)) (node (lf 3473755) (lf 7305793448880598712356) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 981891930814890000) (lf 9003074055346641010738) (lf 872488965)) (node (lf 133603213631667) (lf 783712103512260636) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 963883576398102606) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 945866978798223434) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 819750800632234030) (lf 8560280150977884684358) (lf 11745222795)) (node (lf 35738222026805) (lf 927840484519739432) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 738667311078342668) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 1098976173398310920) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345243) (lf 1080971125435793466) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 819750795330633774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1062939679261450276) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 909804095509331980) (lf 3309875) (lf 3309875))) (node (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834460741651) (lf 9150449851752004452406) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 111063492804664) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 8707908128071660404772) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 864776894657355804) (lf 990902974870536248) (lf 13355835527)) (node (lf 64325524299813) (lf 7379517370382741323804) (lf 64325524299813) (lf 64325524299813)) (node (lf 16913244378) (lf 9298276025712291807322) (lf 16913244378) (lf 16913244378)) (node (lf 68727329366077) (lf 1044957723190165586) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422740499) (lf 1080971124630487086) (lf 8707908158857985982556) (lf 3422740499)) (node (lf 516151) (lf 1135007169977434152) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 909834881834975240) (lf 3219847) (lf 3219847))) (node (node (lf 122058542629006) (lf 107215269396544) (lf 122058542629006) (lf 122058542629006)) (node (lf 15638012101) (lf 1135002771931267118) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1004411579695415334) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 8117513225325939146764) (lf 3195205) (lf 3195205))) (node (node (lf 1400997) (lf 900799095143464976) (lf 1400997) (lf 1400997)) (node (lf 64327135158341) (lf 900822186498523194) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 122608834625596) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539313) (lf 9002812839971183280166) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033517067) (lf 1116999920441557020) (lf 1098986069003108412) (lf 5033517067)) (node (lf 135252682399922) (lf 900805693018800156) (lf 135252682399922) (lf 135252682399922)) (node (lf 12987084341976450695200) (lf 105015306240008) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 1099005867393450088) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1482885) (lf 1080962877555081268) (lf 1482885) (lf 1482885)) (node (lf 1597507) (lf 1135012667535654952) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 1062926485121916940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 1062970465587003400) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 113262784577614) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 864790090139303988) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 1004410480452206634) (lf 1974385) (lf 1974385)) (node (lf 3457359) (lf 801730897383931940) (lf 3457359) (lf 3457359))) (node (node (lf 11142328850567594852366) (lf 8855247882485865283600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761481) (lf 9150512907644345892928) (lf 1761481) (lf 1761481)) (node (lf 7986798647) (lf 945863686705791044) (lf 7986798647) (lf 7986798647)) (node (lf 3441021) (lf 8707745999584586399782) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 7305793456577180106802) (lf 1335429)) (node (lf 32439284424723) (lf 837755296490520604) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 109957605916744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259417144) (lf 1004418178912763974) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537279629) (lf 119859854393384) (lf 8560199085085080240196) (lf 10537279629)) (node (lf 32439015923739) (lf 864786790262095912) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 120959097602056) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 1062939679260966920) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 1135014320695902262) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 136347495694376) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 1004411579561197604) (lf 8255266859) (lf 8255266859)) (node (lf 3424553) (lf 7453286323483111211020) (lf 3424553) (lf 3424553))) (node (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893181585) (lf 1080962874132398132) (lf 13893181585) (lf 13893181585)) (node (lf 1974505) (lf 1004423675128807474) (lf 1974505) (lf 1974505)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1080971122617221136) (lf 127550328635448) (lf 4630618117)) (node (lf 8929061900174174208146) (lf 6862999529118679597084) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321749) (lf 119853210615892) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 1044946177043005514) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 864786796906020910) (lf 9003056051943247773766) (lf 13892968591)) (node (lf 68723570860085) (lf 98962489376808) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1004393985764278284) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 115454224302088) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 1135014320964337722) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 837765194645454894) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 1099000915631702052) (lf 8389533805) (lf 8389533805)) (node (lf 3359035) (lf 7305793435686459179020) (lf 3359035) (lf 3359035))) (node (node (lf 32438747488267) (lf 1135043458626453624) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 963870381587464246) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 122609640030264) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 765703199876530214) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133315338247) (lf 900827138327379996) (lf 1098993765584617528) (lf 40133315338247)) (node (lf 134152566751396) (lf 837755298235498524) (lf 134152566751396) (lf 134152566751396)) (node (lf 138553297944732) (lf 105014501302310) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419772) (lf 1044956072647655516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 102261024309288) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 909804096918732812) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1062957271447273480) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 1116998271643877440) (lf 4362346513) (lf 4362346513)) (node (lf 7181295691) (lf 7379517383576880857140) (lf 7181295691) (lf 7181295691)) (node (lf 7449927727) (lf 1004418176765280294) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 8707908114877520871436) (lf 3162439) (lf 3162439))) (node (node (lf 15906201765) (lf 1080943082922639376) (lf 15906201765) (lf 15906201765)) (node (lf 1531287651155091524) (lf 1135009369000935482) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 139104933028021) (lf 120952655151164) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309941) (lf 990883183661088806) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624254603) (lf 107214061027368) (lf 1062960569982206012) (lf 13624254603)) (node (lf 31339772813353) (lf 9298059818845317169180) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 6375800840) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 76969572139016) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838659603) (lf 1135006073083625524) (lf 5838659603) (lf 5838659603)) (node (lf 680003) (lf 1117002666804314152) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1099000914021089292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 1099008059235991560) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 113260637192270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628101) (lf 9298023803242437673012) (lf 7315628101) (lf 7315628101)) (node (lf 1657395039200723052) (lf 1044940128319766570) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195219) (lf 90163980468260) (lf 3195219) (lf 3195219))) (node (node (lf 16040452267) (lf 9150404794865009737744) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 1135012667535818816) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 990899676537126980) (lf 16712130775) (lf 16712130775)) (node (lf 3383707) (lf 9003001991155533185062) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 13086556195) (lf 990885382684344362) (lf 286725)) (node (lf 1581231) (lf 8043645186436697161744) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 1080969471202164800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1062957277017636932) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 102265520603176) (lf 1062970465587003452) (lf 13624500363)) (node (lf 35737953542185) (lf 1134992876326518812) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 107758515421192) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 990868890009567240) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 900827140072210486) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 119852807913512) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1004400584444756004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 7453223273088327909388) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 117660831105108) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495254456089526284) (lf 927840485727911988) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194349) (lf 122607492333618) (lf 16175194349) (lf 16175194349)) (node (lf 3359063) (lf 1062939679261130788) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 864780748316999696) (lf 9002893911361545863218) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 981870486713860124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 963880277863219272) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1044943972181205062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 136347495235619) (lf 8560280149878373056580) (lf 3154255887)) (node (lf 138001260109979) (lf 1080959575597105192) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 129755190755336) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 891803990382395400) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477261) (lf 107214866645050) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768159698950) (lf 6862999539014284247086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 1004418176631062564) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 909804095509299212) (lf 3326251) (lf 3326251))) (node (node (lf 22542605918217) (lf 1135026965952036954) (lf 22542605918217) (lf 22542605918217)) (node (lf 131955221397648) (lf 9298276004821570879540) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986896947) (lf 12818284600) (lf 7986896947) (lf 7986896947)) (node (lf 3490145) (lf 7748542328248197529636) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 783715955829489692) (lf 945863679390810168) (lf 1613957)) (node (lf 64325255864371) (lf 7896017197248293535772) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057693) (lf 136347495694420) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1062972121162809418) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784716) (lf 107214061338670) (lf 9003002010946742485066) (lf 1224996691971784716)) (node (lf 68723570810909) (lf 864791188308672552) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 105012756152332) (lf 16443547813) (lf 16443547813)) (node (lf 17249018097) (lf 107756703416328) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 107215269298240) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 900815589428756526) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 122606687027238) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 9002893890470824935436) (lf 3408193) (lf 3408193))) (node (node (lf 12550791339) (lf 702640713149677584) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970954113218) (lf 9298276005921082507318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 129757338239032) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309933) (lf 8707628905994274553894) (lf 3309933) (lf 3309933)))) (node (node (node (lf 79791760605864921497911300) (lf 981874339434151964) (lf 1099008059235991608) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 7379562406379015110684) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 105014366601224) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 1062972122370768988) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 878307492533633076) (lf 14161240211) (lf 14161240211)) (node (lf 70922862567457) (lf 927847081589604392) (lf 70922862567457) (lf 70922862567457)) (node (lf 16577781927) (lf 990896930777956364) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 990902974870536200) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 109962102210632) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 7379535397975390371892) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 1062972118746890278) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 7231871364596804927524) (lf 3342663) (lf 3342663))) (node (node (lf 15906152589) (lf 783705506442493968) (lf 15906152589) (lf 15906152589)) (node (lf 12618104422856248672278) (lf 9298276008120105762874) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498612) (lf 134155384815676) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3473785) (lf 990883183661121574) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286727) (lf 734172510832263184) (lf 9003001993354556440618) (lf 286727)) (node (lf 1581201) (lf 9298023783451228373008) (lf 1581201) (lf 1581201)) (node (lf 121510733439131) (lf 9298239982621621616704) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295481) (lf 1098986069003329604) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140957195) (lf 109962102112296) (lf 7453376426261984362564) (lf 1140957195)) (node (lf 94300641436780481776877608) (lf 9298140883638609985564) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1925351) (lf 122608834625544) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 90163711868936) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 981884785264377910) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 138546787287080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 105014366797860) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260709) (lf 9002749775282748817420) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 13087014996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 1080962874132299828) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 882803389875388466) (lf 16175177961) (lf 16175177961)) (node (lf 3490135) (lf 990882084149493796) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 107212048072720) (lf 9002920932959310135346) (lf 1597587)) (node (lf 102816485367955) (lf 1134992876326158364) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555816989) (lf 1135017065582428232) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 1098987173548294214) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956875) (lf 138549404860456) (lf 9003056050843736145988) (lf 9731956875)) (node (lf 1126004372998078618) (lf 837768490630152232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 134148203995144) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 1098969576328445960) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164998020038606860) (lf 102265520914490) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007486173319) (lf 9150395804158429397038) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 1044940127917113380) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 1062926485121597452) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241161) (lf 136352529055840) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 864791189650931766) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 122608700391480) (lf 16846332147) (lf 16846332147)) (node (lf 3195235) (lf 9002956954059747770404) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764803079) (lf 878301993364799516) (lf 1098986069003108408) (lf 4764803079)) (node (lf 33538930286629) (lf 9150395794262824747036) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389369885) (lf 1135043453861691476) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 1004423677276291154) (lf 2072701) (lf 2072701))) (node (node (lf 1187983) (lf 95668451147822) (lf 8707854110164899299410) (lf 1187983)) (node (lf 1564735) (lf 100062001020968) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 122604942229516) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 127550328635400) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 981891934036115520) (lf 1564827) (lf 1564827)) (node (lf 15638012103) (lf 1135002771931168814) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399416036) (lf 882796792805621798) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8560199054298754662412) (lf 3522881) (lf 3522881))) (node (node (lf 15772115115) (lf 819734300642836496) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 8855301948771138011194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 107764957872188) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3457393) (lf 7231925408891845099558) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1812045835) (lf 1080953531236483100) (lf 990899676335603772) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 8855301932278463594524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922204) (lf 91265840758792) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224653533) (lf 1062977070374420584) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12147990675) (lf 981891933230809140) (lf 12147990675) (lf 12147990675)) (node (lf 11806492703664705601568) (lf 105559559241768) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 1044912086343999500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 1062964968028782600) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 1080973874818842696) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 9297996781644673400884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 93464864194602) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 8707610890496253411364) (lf 3359055) (lf 3359055))) (node (node (lf 61026049810471) (lf 7084360451406527102992) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650887) (lf 9150485886046581620800) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 909834889686761540) (lf 8121147479) (lf 8121147479)) (node (lf 3219847) (lf 7453367402570055188518) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 783715955024183312) (lf 1044932977064640562) (lf 1106053)) (node (lf 131954281660560) (lf 783712100156768284) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855819) (lf 927851480844189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1004413780866187334) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887580933094851559428) (lf 117658683621416) (lf 9002902928456405270596) (lf 9887580933094851559428)) (node (lf 33539064487963) (lf 9298275991627431346204) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990891) (lf 115461539381256) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 909817289648668680) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 1080963977066709046) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1080983764853276712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1004410480049553444) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 7231871351402665394188) (lf 3227943) (lf 3227943))) (node (node (lf 127005338427527) (lf 981902379597906006) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893165199) (lf 963869282746941492) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 1004418177570586674) (lf 1974509) (lf 1974509)) (node (lf 3490139) (lf 7453367401470543560740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 89619862126608) (lf 107756703416376) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 8855220867485170778140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369947) (lf 981897974907617358) (lf 8389369947) (lf 8389369947)) (node (lf 8255332411) (lf 1004418179181199434) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 878301994572759086) (lf 8707854103567829532742) (lf 13892706443)) (node (lf 35738222026781) (lf 98961684070440) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 1004392886252634124) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 4026990600) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230797) (lf 1116994973108994106) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466154191170060422) (lf 819750796135940142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194667) (lf 1062972118612672548) (lf 7584194667) (lf 7584194667)) (node (lf 3424567) (lf 990868890009960460) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999369) (lf 1135039058432458864) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026200147) (lf 900819986669961270) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 122609103093816) (lf 16577880243) (lf 16577880243)) (node (lf 3539303) (lf 9003056033251550101540) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 1062960569982206008) (lf 13356032135)) (node (lf 12148170917) (lf 9150404801462079504412) (lf 12148170917) (lf 12148170917)) (node (lf 14832844956) (lf 1117024657037197408) (lf 14832844956) (lf 14832844956)) (node (lf 68727329235005) (lf 1062964973599031378) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570224147) (lf 1116988376039227438) (lf 9003056064037875679324) (lf 5570224147)) (node (lf 516143) (lf 864793387331960872) (lf 516143) (lf 516143)) (node (lf 108203214782563847118569510) (lf 891817738975625228) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3285391) (lf 945863679390810120) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 1080969474624847936) (lf 2214830097) (lf 2214830097)) (node (lf 1908937) (lf 9298276001523035996206) (lf 1908937) (lf 1908937)) (node (lf 7584211023) (lf 909832139229970470) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 8560280119092047478796) (lf 3260741) (lf 3260741))) (node (node (lf 1400973) (lf 927820693310341136) (lf 1400973) (lf 1400973)) (node (lf 64327672045637) (lf 9150485882748046737466) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 122609103093820) (lf 136905641320629) (lf 136905641320629)) (node (lf 3178869) (lf 91263492096038) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9597722763) (lf 1134996726765027356) (lf 1044943972181000252) (lf 9597722763)) (node (lf 135252682399910) (lf 8043681221830785957916) (lf 135252682399910) (lf 135252682399910)) (node (lf 1585337444088922144) (lf 97862910623752) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975708) (lf 1099008059235991647) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147990661) (lf 1080971125033140276) (lf 12147990661) (lf 12147990661)) (node (lf 565315) (lf 927851479636181032) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1062972117002059788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 1098999263142838280) (lf 3490065) (lf 3490065))) (node (node (lf 10773132748219717271556) (lf 963883583041880142) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315628107) (lf 864790090944610356) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 891817740988891178) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 801730897652367396) (lf 3490127) (lf 3490127))) (node (node (lf 11142328850567594819598) (lf 9150395787665754980368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040023) (lf 105559559405632) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575)) (node (lf 3506557) (lf 8560181054193896308774) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 878301992559493136) (lf 7453367409167124955186) (lf 1597573)) (node (lf 63225878470707) (lf 864776894657396764) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 1080973869248577608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125199416) (lf 990900782491205702) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537246853) (lf 10939531304) (lf 8707773037675025088580) (lf 10537246853)) (node (lf 94905178124558541550665754) (lf 900815587817930792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 120952655151112) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 1098968476816801800) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 138546787385384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 909832139095752740) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 9002812825677532119052) (lf 3162411) (lf 3162411))) (node (node (lf 1035923583015338118) (lf 119857706958938) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932113) (lf 1116991671688233012) (lf 16174932113) (lf 16174932113)) (node (lf 2105585) (lf 1044940128856637490) (lf 2105585) (lf 2105585)) (node (lf 3375457) (lf 8707745998485074772004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 1116999919636250640) (lf 129749620326456) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 7084360458003596869660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 1080983764853276756) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 1044946171204460618) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 878307492130979886) (lf 8117513259410799607882) (lf 1187857)) (node (lf 68723570860061) (lf 1080962874132037672) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 765688908842614796) (lf 15638241445) (lf 15638241445)) (node (lf 8657838145) (lf 120952453529608) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 900827140743299136) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 860280998456541222) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 7453367388276404027404) (lf 3391803) (lf 3391803))) (node (node (lf 58827831894059) (lf 702640709391581200) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1080963973643927606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 122610311200824) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 765703200144965670) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133315338245) (lf 927848736091652124) (lf 1044956066809086008) (lf 40133315338245)) (node (lf 1499191) (lf 837755299040804892) (lf 1499191) (lf 1499191)) (node (lf 16913244316) (lf 107764958093380) (lf 16913244316) (lf 16913244316)) (node (lf 114852675792889672658288700) (lf 1044956066809110620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 1080966172666970152) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1004413776973873164) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 1098986069003108360) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 1116998268757762112) (lf 6509830161) (lf 6509830161)) (node (lf 7181393995) (lf 819754093865517108) (lf 7181393995) (lf 7181393995)) (node (lf 7449731119) (lf 990896932522786854) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 9003074034455920082956) (lf 3211591) (lf 3211591))) (node (node (lf 15906201741) (lf 1116971880478474256) (lf 15906201741) (lf 15906201741)) (node (lf 1761367) (lf 981886979791339578) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 122610311200828) (lf 136905641205941) (lf 136905641205941)) (node (lf 3342709) (lf 1044926379994841126) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11476787339) (lf 98966985670696) (lf 1098989367538040892) (lf 11476787339)) (node (lf 66524279136309) (lf 981870486714220572) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 14965735432) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 76969840574472) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 1135014320561684532) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 1135017065582231592) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 860278799299035172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490077) (lf 6125057699778824273932) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 113262784675918) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241689613) (lf 900818887158333492) (lf 6241689613) (lf 6241689613)) (node (lf 1657395039200723048) (lf 1062942977796333610) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277139) (lf 882795691481956388) (lf 3277139) (lf 3277139))) (node (node (lf 11745419407) (lf 7084387473004291375120) (lf 11745419407) (lf 11745419407)) (node (lf 51133398278219) (lf 963875879816708160) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 1004423676336767044) (lf 16712130743) (lf 16712130743)) (node (lf 3408255) (lf 8707908129171172032550) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p29634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0419a433186020cc2199c30106650dae181836a86db0c0c1b643cd860a0f32212c469084910862348420883f11a420f442388d2108a879c30321e5475618091d4a32b0c148ca5173898e45ca2cdc16d0b35448616e9120a217010c8855107808e441a38ec7e50e391e3e3d4878e8e6f1f9439b51e3838e0aaa8f0c19b033a005c2428182a3bf17448eec30f0e421f728edc053016a067a8ecc4e709be18ba8ebc5410a8e128288dc11d2235475602b84e9067102e60b986410c7608fa05ac0b9016a00c2187c2f7061d474e2498025033d474616e85ff04e9473e23086bf08e5438e08d90e2a39b0adc8e543cb860a0f2a8e5c441237947260ac82b7238f041c09551c5823a02bc0aa47898d6e11948dd83b10f221e4c3fe87f30f3e1e24239813f07cd470e25c8510a3831adc22091ad237f056c3d5812b0e031d4438051bd82c2467a8ddc10d0c720ec420351b98c820ab223bc46108ed46de23583faa36b137c28851b38ac61584250427385ba09ca8d8c4610d6e11cc30a91af8f461f8e3f287e2a35b11840ad844108e546a6422888d114246a444451ab82b22b6c58491a9856e467a8d3c4df0a1946961b983811ea50f2e2de83caa3471b0c8d0c54b0ce90f2e07483caa33f118435f8473228e0bba202c109076210128cec961056e24e2157c2db055d466e28d80710906070c3da87278e861c9a8ccc0e30799074611f803103a2465e08d82b0a32b11a423583c6a327139c27186a8844b05ac1125191860a038c1e5518f8c820aba8a0c6c322810bce36282f2a31b0c141e5518b899e013c8c4c50100d21ef4373c79d0dcd461e35186a121cd4616180834f09ba0cd28c1c16f09be06723aec0a705aa156435d91510afe1ca63ae87288dbb029c0fb44d389a6169c135848303221b743da42b185b60ac27acc2db0c820ac27a6c113027515be25485008ad715bc2b584a09e8b05a403881c49ddb3bb47a28f4106e63d627a2ceed1e9a0dc47a24f51868612a41874f4d86ee3bb67a88f4d06fa3cfa3d8c37906ea42a23acc16900ea0712390c79d0eb1166e26480490305162e2cd858b0d511c5e7768ef707aa3b6237ac37d06fe3a2a370c4e90dc117ce362867881f7057c35d84610ab20b5c05382930f3e1e943fe87d10e061ca43fd86f50f9e46040fb80c7019215f42bf81bb09a2013403880350a3612940e287250e421e743f086d90f621c5c00a8483032203ec2f9814b0d16040c31882b0a303156416b80a703e945fe35982ec88eb118435d8474a2fb026433e8053006145ce0b6825b22e545ee2568037224d45e68af86c10d5145de180846d08d60ce28bac07503851cbe3f6872ea2e701140c15171a2e212d425890b0a2e33e7c2568fa0a2df12842ea854ea2db03a41e7426d85aa09b28a2c2d1228945ae03e8368a2d304540888368a2cf1ff4394516588c211d409491638f421bf63f986fca2c31d743b7515f8c7a18ec250419f82de067a8aec07d06d51b860b786e0a2b70b641795159828e031a8abc63f08a619e28aac1090811454e2ac857ea2a315640c381f6a29f01f41b6514d88a619ea8a5c6c10d5218ec29684a0a29311840b0914508ea451e3a687a78f521e9a8a2c16105e1450e16d864922831584354513f88d20b6c32586a8a27b16b425085fb0bcd44ee255817ca273020c24a8493091e074c08b8030a26f069c7bb87ef80ce1b9638587ef0dc944d60278068a267059438487530f7205f418785c90a0144c632086a8a25f012c034512d836a3dda895c6d10ea544a60b2803b02fd449e0b2912584aa05fa3e1c7e10f85448e12a86550ba54486304827482f700f40b484b702f50c6624e84890631447e2dd864b0479447631086270d510c560218314a23718fc21051198c4a18b43545117860614c4043836aa22b037c0aa50f788da15c41cc431385fe0c4a33ec13302a919ee33d868d0cf91c6e0b9825921ed1b7636e871a8e331c643b2c79d0ec91d763fe87ca8da31b443ae511385fe132418c51118eba1fb43dc477f85fe1dfa38fc7ed0e3d443e26183188eff0d441894007800e000c28d81c28daf1b5c3bf4009801200043ddc4cf06451b5636a87ba8e671b5c399475f8daa1d7a18bc2ff062d443617f8318a21712f4884c2ff06a60c52883c2ff098a0c62882c59d0a1d440e07080f8a2030bfc1a583168e2b1fb438a47318e621f8439050ff81c603e287ec7a521f71f4437a50f98c7e04542104bb5814e0322370c05703410bbe16882ee8dbf156435d8463014e057c23a879f0f4a1b8436f87910dea1f3c20480c706f615f22f5c07f03f6074a2f2c5eb0912179213fc27f051209ec1438ad284ff09fc5da827d15e509fe13f828b158d43de07085b3047543d687a904906ea415287ac37906fe4112879c111022a0db2878d0f120ae0e0482250f186f60dd482650ef86060bfc875d0eb20fa43b61c0906aa1d70dec1ba9072a1d31a5434990e7826a0552872c16f004a124c0d150e1829a04ea82ed06304aa3e0a80dc3d707a241727c9cf931e760dfc8434f9387020df479b4f7782ca05ea7bacf7521c23ddc7c982452035438e34a868d039a0ac27bacf7504a2090c1278f7a9eef091c1298f76a1c343847bad0e3049609547ba50e39f12092480a50e19efa40441269040a1bf014c0aa50dd808203e286dc16105d9) (ReplayFast.packedGroup 6 0x15f247cc1131eb119f633e89f7173e057c929821104162dec5608b2f0d7e029c5cd91eb0ffa1e7c3d2916721f6032403081ab17061b741cd92228cfb2e7c5d186bb24a649ac16f820715822dec1d483ad08da02f4873867d11f22e443fe48f9817a23ec47c828116c203c4075813b022200c4194819300b11b7e08686390dbd49b634786970cf149ae5978b9f17461aec4fb815f158249345c891e8a4d3074c0f45267a49a47a25d3c6b3057248a25cdc44308562e9c5cd86c30a96455a300c6010d5149961ad92638abe0e2a930c645055e16de2db86a8a4bf157c0fa525d8a02496e36a870aa4b314bc0e952578c920ac28c5d18b027545be053855922dd4876162921ca4a727dc527809502ae2e7c2229255174608445bd86bf23d61e941059252a4ab111404a81570d7647a43d290fb018e051c4025253965e43ec928522f82ae452415f922ea4a3029c063524f8d3e0812926c7a50f9e43ec3cf9167014e15648a986dd035e032291bc2c5246d492e2358154a4931acc17786610f921d1a923c0f101d600c2922c78b07d147f68fe857ca487010c18952178d7a485a920c147245148fe389875aa47b459c378523b8c720d6c2045239815a0e3291bc159088e467a91ac64b084948ce2a484a0a4630c742fb80ff07d148be083844702b61e8437e8095025948162ab9204a45b029c914522b80820282914c2ef2422031a90bd217244f1f542be5225821a1022911c55f1711488626f819ea43f130c188521d8d660bba211c1150845486e03080c8a43313a419b45818c6610222bdc5810d0615ea90bc159242b1af417752138cc21a1c2be52118dee1d325c8c43d1721483e0b0920d8d7e0bbc905c74d0f4e11da904c6bf05dd481e3d3872aa40b02a41c5520389761442900c7cf0afd47fe096916323d51f563a787d4a3fb47d423b51fb821218cc1d88406a3f3155c2bf51f7a3d647d63d387d2a3e7084c1048ba3165e13e48a951f18abe07da3abc6d70ead478e3d1878b07cd477e3e487a0a3b747a487e80c8a38b1c9c38251bb808a466e25f8182a31704545cd517f8db21c0a8bec4b90a1945668ac812ca2eb052c3d7516f818e15f437cc6f90fa9459625991dea2ab18cc3e8514b815203228a4c6b1088e47aa8a0c0e90b7a08f289dc017004603e289bc65f095a198207dc2db01f507460b981d0a26701048be5127896644ca891c3032295436e0b4919a9ea313048b746df88561b7a3c4c5ef0f11134e0b384d2976b0d048c5480582b64592401c037226d20060b791da880b118c20244738d6e11ca3ffc4b522451ff616891488ff70b6c8f147f388d247123f8c46323751ec61bd87b08fdb00e47a847e58c7a450236ec2d70db91f86168917e8fb7147c8ba47d188c645523ddc2f90f751ea625a91268f3b059489d422182d608820bbc16502ed0bc616882f083eb0b5c0fa41c582d207120e1c16903850d8617d83608f2f05745da431f85f20c7a192c2f9064909be16a826e8323059c0c8418f82ce063a0fbc2d703ed07ce16b81f282fb05940be417982ca05e20e0c169038105fe0b2817e844f05ac113422382d6088a3a8c2d121b50bb616882ec85d70b4417542e985a20ba2190c2f906410c8e17c8322864f0be419343bf85fa0efa1e2c2fd07890f0617e83c08813118c204438b88ce0e2a201c46308051bee3a886fa8e9f1d443a747398ea21ce2396c7510e591be63a886f882971ea40a546ff8f521bfa3bbc7a90eed1d0e3d487968def1ea437b40158e860052389c7430e251ba63a186e882031e7408046d98f3a1b62377c79d0ddd1e063ce87808f9f1f443e747758fa21dd23c2c7e50f091e2e3f2878a8ed31f943b447c98fe61fc23c9c7f30f251e0e3f987828edb1fcc3b6473f8fe61cfa3d6c7fd0f591b6e3fe86da8f231ff43c847878ffa1e1a3b7c7fd0edd1cf63fe873c8f6f1f243ed47418f921d0239dc7c90e751dae3f0876a8ddb1f8437647078fda1c1a367c7ed0d9d1dee3f6877a8d17200434547b5900a1a2a3d9c7ff0d151ebe401868a8f5b1fec34544d78f6e135a241c7af09051c1e3d684828e0b1ed424147038f66120a0a5c70502951bee383814a8db71c0c0a541018df6040200ac6db00291b6636c80148da71b4c00a46cf8d9e00528f7c38f06dd44960b284ad224947b6023910c85470b4c151429f85a60a7a150c2d30541101e231840687c711941f143e788ca0f9a1f2c46507c90fa623283e8871b119c1c643c385fa0f0a8f5c46108e511be230846e88e31184238510f85fe443a88dc4692235473e0b091cea3730b6c8dc42f385b20bca8c7c2db231d46661829198a3d3057c23a51458d7e45123acc51f0eb145a61819168a2d70c0c8b5516d8b7a45b28a7c303229d447e0b9911ea2bb0c0c8ae431585fe0c528f3c043221943e622990f8a3cb011c3bf420585be08120c1c16d03050e662368398883b11a420e431185fe0c421b7c30306dd0da6181836886cf0c0c1b3427785ba09da13cc2dd04f10f1e18283c685670b6c15942ad85b60ab2155c2db055506860b781a0833b05bc0ce41a382de068a2f5c1710bd508de0b98236847705cc11d43cf860a0f3a1e4c3050791066e0b7819a866f0c0419b43f188d60fc213ac2dd04e908fe0b9823e847305cc11c423d82e608f20e9c17103a50ce61808338866b)) (q (ReplayFast.packedGroup 6 0xda262ed1e508ae353409c8c5c83e707cc5d58cff04ca090434e814f095635946ad82fd23ca353401f817f0e121c44385872f0e421b5496283d51ad209646a28d491a8206cc06e85ab044e089414a82831a7e4b2c6a992d5084a4bae0798456a5ab0e3c88b52c58fda31b26b2cbab19fe099412084ab258a47b46a6803f02fe1c2436892e701c6359465c8d57081646641e4849707be0fac1b38d5307124b36267831e9acb0d0c6364cb9975609941b983751aca32e409c845f0ce20972962cbab19fe12ac1328241091246448f28d4d007e05fc38486d125aa31b262ec37519711ed61fa91908e63102c8a74613856e0b145ee460f898a479a14cccb903ca35920f9cbab19fe1ed46b184ab04ca090416d82df05b235140d981790e1a1f0c97582591a92350496286130c1e2b5c54e8299052a03cc50f82bf1a7e2eac67f87b51ac612ac62e82cf03b207cc6b287310a7d4b16962826525d609646a08d49052a4bb42ef92cca5db2eac67f87b51ac635140d982d915e54bae5d58cff0f6a358c6a281b30d2a1a8c16c8d690c5e184457952e98b62178a973c2db05ba4b9607485bd047d4b8e292854e8f6b2eac67f826504820b6c16e8d490f6a350412c80e11ad208fc25a85a125be4b9c0bf870f0f6e4b8c97285d0a5cf2eac67f803718d94b7e16d82dd01c208fc2de8d5b04ca096496f8d68a5cb099416d82d90b8a2f2c15f80f314d14b8e16d82dd01c208fc2de8d5b0b422eac67f826504b235a425a82410ba64b7e1ea8b891a991cc628d92df1a7d000e0018005038a1cc411347b5975633fc63680371a92099412087b503ae079469f8d65052a12c428d817f0e121c3c38f872f0e821d640e282c90596355c00881230c9e19641138d5f0b56356c205845c8f6b32e43da92c585b60b646368bab19fe2b5c0d88d448f6b352414a8d3f0f6a07646b247b58702353425e92c483e715640f9872d0f692eae132869d05b61a5416e82d904b6095c6b48d451a8235240f181d51aca19d469f8655052a2eac571828117a54b862d9823896df0adc5b752df85b60b7c28b851903a6021c6ab52dd852a4b6e28d8f448ddb1bb438652d98272437296bc6710bc928f651f8a3d0572294296ac3df07d6354c968c341099e013c19252cb867a133c2b752c787d64642132c2db05ba09949418d4084cb4b2c67f826505ba4b1c6b4824d155a4b446a252c7a59633fc96392cb19fe099416e8aad25aa12ec6b181b31a894b561328d4905ba0b6c5ac8295259b34fc0ec81d71aca32e4962d1ed070235325c4c4bd23d91ff605f8b8884cb4b3434a86a30ffa18bc1fc82651a9a478e25e831084cb0b649628d45259a1ff496983f71ad24b2c67f82db05ba0f541eb92831a8231b4131826503622ac455c91e315794b4e55b828116e91ff66a292cb19fe1ff4968c1b118d91ff66a282dd05b64a0c6a0826504c61ff2967c5b123311ff616c92c515624b3431583f707f2358c6368ab9157a2acc0b086bf06821ff41f451e3a3c6473a965d173258a4b2a966d2c505b219f46a28283050a2ac2965cd69008a060c25f8d63259219f43088d44a5931a54351862ea58f4b0c9638d40a58b4b0c6a092c519fe4b1e1248d48a58b4b0c6a091731ad2091c6a252c385b60b7494152c18ab215f295fc2d30c6a1eb295ed2bd16e20ae45b352bd857a0b0c5e452298d7a0574914523fa47e3dda2dbc5bb0b6d4aee31a8660a4c702b4931528982be02a494484768f1b02a43c687870eea1e7c1c6868325514ae601b81b1096a094c95bc069256b1b940be52b3823e192c21052818d624a02958c0af016200c2908d21105e14abe0838635053d4ab6358842d23d54aae0af8b9ea553057c23b52a78bee03fc1374663a3be198a39cc7390f5508ae018822b04e94a9627a8b1aa3f313dc8fc52a38bde1862862ceed0f62426c1c090c4a543039c0aa4a8f888611142158a8ea53f0e641d1529d8886111421e8a86a5370b6c0898154a533044c158527d81fe49f294bc24125063dd239fc73f0e8d48260b09208a52b044c8c74b7b8b66179a47dc1570d5e02545bd45158f5a23ea289c513090a14528acc1570dee1bfc8ac5149812a4522933c1570d761104933514982ae4524949d0fd018d4a460898b2e832301340c8528f82b64522946c6330cc14a2e92680faa5130e2c943c7750f494a16139860304794a0e0708236a50347ac8ef865ea4ff0c14181841ea4fb17dc1365245a48a1dca93dc1c5009a1b6439252798086443a324c649039e0ac2930c2db24c149de8ef91eaa4eb459c0f95273823e0aba938c487092e179a119c1cd046549be3c587a2a4d712ec2f35253a3d643f49285223830607a28f9c7930f41462e17790e7825a2e8e37f874c973f02a40634b898aea085a5c1d23f061d2dee29e916e8ffb1e1c3cf84768cfb19f410987fc846708cc0184b2f838e3d623fecb9f0cfa1ff40b0820f16f52b062be87d30f4e11ba527c55922a21ca42be47fd97462e7c35d867d23162dec5978a4f01a2439c8f587fd0f3e1e948b387cf158219f2087c10f022200c2597d18b16f61aec33e844523d61ff43cf87a522ce1f3c560c209165e2b042ac91f322a606b45c181f7073a02b45c4518b841e19f2873c4270856462a5cdc11502752e462d8919096c30ec418490a293ef1e4c3b848fb8f96) (ReplayFast.packedGroup 6 0xf5469192e71a0a05ac2d2870718ba346416e82df1b32068c248919123320f7c205831f06ba347a6ccc51700960084191838906ba0dac68f4d6985ba0b7c338931f0bc52e8e26086710bc52dfe3068c5d1a3234bc6848c67007206dc5da4b5d848e1ff462e82dd05b22e8c6898d2f1a320cf46b48d990c1a34241fc8b7116ba2dfc140830d176a319a6ccc7fd0982317468c8d131a5e0cf498a8d0505b60b7416f8d090bce124424b81a31a1e008497681d31a0535a66978d39259219f43088d089747091c3fe8c5d0d2a1a8c5d18d691c4a38bc3178c5d0cfa18446d84d6985ba0b7c6b48d991ce2066c0258ca31b820cfc95c4e43807e390c0be4d99867a00fc34a86a30c5e19f4648804f25e93246656861118f52e8e2e082470ffa36645d18c9125e60cfc97d8dc1260207646be5301a5da378297dc33f009e00fc97ac1b5256d4bce2e08ba30ffa317471283431c2635dc62e8db11ba64bb616d82dd05b20a545b28b5916ce0a0c893c3f90cf9384e0ef92c519af335c1ba8e12992331746518c8b1b3232440d98c7a99230cf497c803f05ee13040b2869d029e0b7416f817d0e121c2c36886d5259618342f285e70ce212442d084970b62068c383842100960084191836d06ba32426cccc5d1bd235a67008c85036a00dc1a0804f256d1ff612093150ffa344c97a8d8c8ffb1ff412093151a0a35a46844d958d9e1bac04b4d698486343a3fec2410ffa2e8c12482451b4d2e8e98a8c5d1b4a4c4c6cf8ba3036a31d25d1c03f1eee0cf426087110e161c8436a830f259618342f385e50b6219c46ca83d11b311ff61209315049a094c6c242479ad21ff412093151746091c697824d1b3d091e1209315224e34141238d08a24f090498a8c5d049a4c5c6c94ba39a2609346c647fd98ba0b7c16c8ba31bd2380468984cf190a013c1a081b5006e05f4388870b0dce1b5403387fd09fd38a692d84fc974735a462e93190b4a4c1c5d18d191c52449c0da92faa24f317471483732602324428d92c51aed2e8e98391271a662e8c6534e438e161b549654ba3807e0cf426785a502d60bdc02781b525da4bcc3688707061e0c8c1eb83d507120d747318e571c86102c5d15127a60e0cf426785a502d60bdc16d82dd05be449c633804f03360674010848f03a6340c28d83730e06347c3b2930306d5449e2d282db05ba0b7c89381b5033606749808021091e146c0e98c72a6334c649858d9ea6334c2c98c531b970605f2985c2db05ba0b7c990819aa24f00fc0b2833d099e0bdc0be91270e221c2c39086d5061e4b2c27f85c30a6e1c1a6b4c2db05ba0b7c6b4930b26324c6c990c023047e4c7e248819ca63b4bdc0be531b85ba0b7c0cd531998ba36346c98d05262f00fc63a81b525ee3dda98ac2db05ba0b7c11c82370922008c0d152e185b60b7470692e11b194c4e16d82dd1b264b84717530fa61e37a4988c34119094c3e62e930d867a0d0c645530b85b60b747388d9f261316cc12c82389ad335a470093079a5e39ac6519307070233b2983d30706e638f203dc07b03a54c1e62e8e25067e013c01f8c5d1c4a0b7416f819d260a1d9c389817f04923782982c48f099a4574981c389064535a66b48c85194e0dcc64892c52606146c639530386e6324498085ab05ba0b7c0cd819d0042123c64b836d08160df464e530186e60bdc97c816b09061d7c97fcc5d05ba0b7c0cd819d009600842478c8b19220dac19e83890f754be662e84cf191535a60b58c5d05b60b7416f8d69036a066c0ce8d131a3234cc0258021091e124426682f70686074c681851b06e6347c1b583890f761d7c97c84829ad331746b48de91a3238a497dc343007e317416f82d91eee1c4438586e70daa0e0466b92fb0aea4bf60688216a5f70b7416f84ff099a44bc0d14d69a5e2344c69983731a3e133c17c816b258a340c28d8d690e06168497cc5ab1a460b7416f837d070234a4659840b00fa0f341b68023091e068a6b4c0390682013c6b452f780724bba97ac2491b9d4bce01b923ea5e300dc7bb92ef8682013c6a652ed806e0d0496fc04f25ab1b8c03452c585b60b7c92ec531010e074a8c2cd4d1eed35a6373806898db07cc16e82df18da12140ce4d65899e0be436887070f76147c28d838906d6390a6b1d25b09fd357e28d87069ab7123c1b54c6d98da07ca6abc6d70ec5354e255925d0f39353637280689a931b947bb4cff88ce02b40a54cb98ebe1b4a636c2dd05be443400b819a98bb0b7416f84e900ae068a5d5c2dd05be460a5d1c2dd05be0d9c1b4848f0042068a2dfc525229d07ce0f991e51a990a6601080a083e707cc6af837d06fe0a62132cba3025507ce5d58cff04ca09040f98d631712353425b803f02fe1c443908c5d1aa616fc636830e8b7f07cc6b18c5d06ae4b7c2df81f31ac62e246a68c5d06ae352496f8cb898db0cfc6364d498d46356c1f883d507f618ac6b44cb9a33232e42058d568b7f2e246a682650d3a1a8c6a485bf1972355c20592ea9a931a8c2d8862b1a8b0fc41fd4c5d98ba07cc6b1834d175633fc13282411712353401f84b702fe1c3c3db92c707d616842d883fb1ad2183407985cf0c9e117a69fc4bb220931760f98d630d3a053c69f9185071e355c2128c5c9a7f07cc6b1834d0d3a053c0108d3f084a0e3c6a0c59d074534fe62e8d57071e))) (q (q (ReplayFast.packedGroup 6 0x86427e84b7096a2ed497047ff8922122428845d18036009c05044fd89fa4b9c00482db05ba1c6c6b492830b4209042e88cd11bea36ac0d281790e1e1edc6e78e0d0d3a1a540f28e070cea1ffc1e98dfb0272117a3efc2b90b9d174616e82db2506090401f85d10fbe1c4c0bf45d1807e0b7416d9283048235a424485a109221c6c973800918da33b46708cf9198e0f540d285d102fa1834388872118ea0c3a03dc2db05be01ea636c2dd05b64a0c1208d6909121684248871b25ce32046398c8b18da0f542e78dd90caa079472b4c6d8012322c636804d007e32040be87110dce39c40318069017e0cec2ce83ac991700fc640817d0e221c8418785d1067644147384c81801206940d38c7a98e7183401f82dd05b64a0c1208d6909121684248871b25ce00240be87110dce1c846398c75061e31b4026806898e7090416d8e511ce237841ea85d318e60ae456d4c7586761442639c2d915d131b664b83d519591e761ea8db889fb4b9c00482db05ba06a427e803f0e3635a494185a104821e7438787b718da01341a18d4c98db325c6568c9107aa1742630c6110ba12dfe06880a089fb0b6c16e84fd04824a0a27ec2db05ba4a0c00481a902f200240d484d10e161b546688b7f09fa15d40688b5c96ff2dfc5dac2591c192dfe3088daa96bb0b7c16c821695a70d0489a47fd852a000a351c4cf09fd15be2d8918c83e70a546b8400983e62eac0044527892e074a1aec1390141024603880731ae24b146f7400998da07cc00480911b560244293835d0d4615ba3ddc7650e051a8e0b58c5d261a0bdc16d82df05ba0674247819b0042074c266804b1b6235b48b98dc91b4e169414a86a31b6a0dac1c487bb0ebe120c28d81e31b891a8e28f91c50eb115be9858d850123149c1ae8c5d02de0b7416f86a3033606748f0930b0096008424784cd0122364c63a8039036e2ed4308825b1b49024616d82df03a64c3416c816b0ffa00e40db8ad3012201a437186e90f7e15bc308828315ae45cc10f8cf91c5e360c0f38d6495a70b7456482dd05b22b1c16d8ac501e60fe450d8acb15a62b3c08382b7238102460db803902d60bdc16d82d900d21b8c37487bf0ade0a0c0798ad7143e087404886ce8ffb078463081e30702329a351c527190a06dc62e8de90682013c267835d02de0b6c16e82df033606748f0930b0042123c6c681d302d635c43518501176a1ee401a8cd122e6079c70685a51ac91a8e308825b1c19149e29381e31cd5149e1ae8e0103aa35f40b48c5d1c4a328c19f804f05ee0b7416f851b033606749858021091e13346cf83731c7a0dac1b6838906461d7c24185ab06fa39442058e5c86bb149c70084af1cd60d740ee8d7c86bb149c70084b31ce231747128ca3067e370412d93151b3e0d746f045278952129c8b98e0c86bb090c976400998da0024123c247095612a468942479c0212dc697400998da07cc12387fd00120d7462e8e251c02328c19f804f007e0b7416f819b033a4c2c010848f099a367c16d82df03a635f40bf8de10e120a5438f86d10eb20c8c71e838906d50d760f98c6d00122d7412387fd18ba1a54351835d0c1a18bc26085dd0bae36645bf8de92622149a5bfcd9918ba0b7416f90e502de390c5bf84cd094214940f28cd69783123c2a74b7f807e05f4721870b19161b541a1856e86bb07cc636800916ba091c3fe835d16fe0bdc01f8bc102fa1c4438586e70e421b5463987ed07aa00fc2e08c5d1902133c70c92e704b932061a1856f0c2244d46d84c73848e1ff40048bc10b8231746458c911c852f0601f82f702ca0b6c16e82df036a066c0ce930b25f200842478c7503a616946398bc10e121b44383851f25fd2f063d48c8096ff31b45bf8c6d1ba62f040be4dd383e631746368de9099e1c2c36a8dd3262213fa6e9c70b0daa07cc62e8c6d1bd2133c6e993110a01374e38886e703e631746f484f5190a00dc89a435d83e631b462e930f06b92dfe0da8c848a4f07cc62e8c6d1bd2133c0b2853505ba0b7c0bc87090e221c2c38f86e70daa140427f85750d6a153c24785250a4e068c6f78d7100961f6c6428559006e2dfc033435d83e631b4004835d1b3306cc0da8c7a86bb07cc636800906ba321401b81f318da002412387fd02f21c443738c5d226a37a26bbc4c10bc6125c2a74bc1806e32121aec1f318da00245ae82470ffa317401f817d0e221c3c3908741061e2f047178e131aee09641ae8d931ba6387c14a844b08920b325e0c1f318da091c3fe8009007e05f438886e7226a2f026b4c2db05ba3416070823e978332b41ae8c9d06fe07946304b7fa5821ca436e40099a2634bc00487670dd2317468c833d18ce00e489a81b71a110c7e2ba84fe8013091c6898b7f1a5e002462e8d19063e34a4684835d1a72184496581b718cd0c7e62e8d19063e34e41eb8d0905ba0b6430892cb17f61ef61408bc0863f341462e8d19067a35a4684875b0dd2319c0db91348013317468c8d2f067a1ee43de86d10e420c7c6948d691a720f5c187803d00120dc465983891a3e14948ae4d6998ba346416e82df21ca05bc2608d05061e0f441b8837f1a46347c65985b101c6149403e8041094200c402593049a0b00e4633431f9a5e1ef439087b9063e34e41aec4c11ad10c7e62e8d19067a133c17b831f0fda319a18fc6d105ee) (ReplayFast.packedGroup 6 0x894730838106f637ca0c7c4d1009a06bc0c74e61808a444a17dc035192a0dec112ce47044a0bec01e803b1c16166c69b42fb9956391c112801b05f61d6c3898dd91a6e166c73a4dd9895644b217dccab1c8e08946e9801b1bb234dc0da84ab05f6340a6ecd1730b36398470542fb9bb201cc17d816509561b3c7bb80d30e221b9c3778e6f008e39d61ba8e0a9cdf376423680f90246025c03480bf06760e92112c07305f608926ecc46b08da013c0268c419c5a47546b342258482374c72d801b0d42371c737825b04b2379469b82751b460594255803b1bb203742d580110e121b3c14a872f0096360411282611882359a737c69b0d2611a433a80f308b109361ff824d03c6395c737424d9ba611a4872803b003612ac72b824d1c2239843ad871324823dda126c01b2432395c1268e610eb61c4c6ec82551ce9093600d84ab02ca486472b8df31bf2462c6c882fb0b5609346ec87090e0e147c0ec8d74a433395c00d8db5174e078c0ec8e6f02ca12ac90c87090e221c847308df31c2237e48c58d7505f6168c28f87069cc3398400d5219807612ac7bb9219248306cc6e64e6186ea398290cc03b09563ddc6ec81b304aa36a2900c4d1099e340668091d51a3939be68b83751a412e9e2d98259174d398671b8df3192a392c17e83d50fd939760b086bf05e2451c8e746fb8d261a8472e43ff8df639841ff4db78c2236da1ffce6f0df60dfc1ff51c588d611b426884cf1ab2475470b51c189520d0c0da850087ff006c6f98e1107fe18446d7518b88d611b426884cf22db35448ea8dec988307e40cd43ff9c22374c6fc83d307fe1a4c350862f08d23102898c1b5226935ae235846d1ad64754719510f81c208f273ac24d1b1139c605f8575075139be71d8e6f1cae3952737c37b1ccd398634986a106a2397631791b69c8335848ea8e228df7441c37d8e411cab0dd46ff4e058d7638142384e4186f21bea702d1f50af91bee71d837f1be5030606086fa9bb312ac8944cf18b66038412c823c992f12dc64b4c4388d211b48b5467380a2135419140438086443c33944c388da0d4406883a4863346bc30e401b9bb23904261801b06e6381200dc4c30a6a1a6c3498469220e0c6400d46738d361a4c23483198cea115200dc01b1caa441c73a84c30a6a3764720869b0d2611a4730867307a60ffc3298c42803711ac23483c9232a006c18c44c39cba33c423484c31cc239ae09c8456898739bc6ec8e411ce2130c73550e58ce21152738ce5d19e2376472091e71cd70dc47024e5d9cde395c7028dd906ea390272bc4c323d9009e235846908da0da41b38027092e0f3a6ecc46908da3762728c46908da021c298836e9c8716cc11e4e2f88d2115a712c71b055d387e234846d06d20d9c00c8487221936d623584691b693866235846908da0cc4199848f00420dba709c0ad24bd37ee34d869323da441c26186749bc3056c6d891ea9bb30d9c1b48dd9090e00648868e049bb311a4236916b1b4e33c41c08e6e9b3336641784db98d7647a46d8d1f50afd367e35e82ea9b3348043a54cdb9bb233c46f08cdb1ba633946dc8d99095236c4374875b0f7e0c3c6cf83d10c1a4b5c6754de19ba633946788db91b3212a467e8cdb07aa0c3c3ad86e91b61374e23584691ba5336e01f8cda9bb3376401c8c649bb309046788db91b3212a46658dd9061e1d6c3aa87130daa05f46cf8cb70c22096c67e4dd999e23664254846b08d2376465b825b01da33f41e483d519c93766120817d0e221b9c6d84dd381c60f226dccc65036a336a6dac30522d9336e0f18cb6997b32f466d4db188d611b4632913500d2336c0268cbda3aa32f26d3c46908da369629283669b3f12a4235846d2596336c8ea8cbd09a214046ccc34318c9364e227809502ae1abc16292412315360e325811f056135f602b92189adb118421f85c508e635968d786189aaf1b0c8984d4da542463269ccd57077d34ce31f841c9a5f14941b54d238a620db2037c2fd01b601bc3674d1f88aa045422f4d1988aa117c687c1150849340e3848f7699ff193c22a4cf9899e0d04027832299db190433a4ce1899e0d042804cd78d2e1a3c659c5e10ce932b630483f0994f121c242838f066a328e010836a992f00fc0bf4c91807600dc7404c75839a046c155401181ba09241138c7502fd000e001847d02f21c2438f872f0021000e11180030e661c3c0bb4b7b84b22dea645c5b11903102c8cc4011844608842408011038931d6397870898e705648c54be199fe1eba5d3c67116b313042f447eb8e9e1faa593cb27174e2d625dacbe117c610bc5324ba7830e2aba3eec7eb0e9e0bc23ecc6b905e11f1e24384970bc513f6053815d174d01ee27e8c6d258601ec12c8d388f030e3c1d245cd857e2f2a03dc4fd18da2ed465992c31a2635a4639849700f6340c244849125ce348c1ea85a304820bdc00481670a361e040028d0f0caa174c2e687d70fb21c8438387c3061e135429f8373067634642ba8d1f01a20e3c1d34781892e01ec681851b091212449738d2307aa168c68786550f02173617b800902ce1f1c3ee87030a7e173426a84d10aea183468c8d2f069a142a3c0c78107860ff41b9914f1a3d31ce0f28d3298db0b6c16e825725052ed627e8bb50966344c0f08cd0976b13f416d82dd261234e40f08cf889fb)) (q (ReplayFast.packedGroup 6 0x1012239c46108e5379616b91509bb300dc6ec4c91807e32426efc2bf255d376e0ac921c8fdb0bdc3f647db82d21f6a3a8c6bf0ea1375e23490f89bab37546eb893b056e21da6ebc2b9058a21426eac91f12c60afc42b4dc780e2146c0e14d79a22a03e2630c4a9007e31826b3c4d909b61aa26acc1c71b0535568f592870719198e35d853d0cc64a3a210c1150841354629084b90941352e02a81549a930d0c19f8ff69a8f069c6a480629a8705440a78d378b6e08f2690c46d01660552680c16f060213a48af4ce5885e47aa66dccdb06fa0dcc83d4cdba0de0ddc8354ccf856a0adc5254cbd8a62021c229836c8ad315a42504c8f814e4a4c8f44c79810a104c1b64b958aae36e2476c7f123e611c23aac15b025905ae35b92a2801f003c883847902d623b468b8c89006e4bbc6ec451987f2179a0b5c4ed07fe1464276822502d6332a28cc1b3036e31aa007c4ed001e14643aa81b311da089465b48ed89da0ffa3aac4ed07fe14640078479095213b41128cb7199e1d5401f824f26391d56276822518c9146600784ed064b0894665400f88f2003c25484ed07fe374c6938dbd007e375c0d9817d25ee326a007c47909da003c0f08cdb1a6e371c0d98325049e3792192c33d095213b466d8d37007e05f438886e7226a32aa007c00f02d606cc0db81e118d505ae0f08d0d036a31fa007c1e108f2003c19e84a902d63864192803918d50c9619e84a9061e1d6c374913518d505ae0b5837d064905ae1208535067a12a4122869b0d2600fc28c830f0eaa1b54280860d0cf21792007c47907a205ac00783250a3236fc1278dde8a330904020813922063622192c2410082343469681391a2203e412180e11a0d05ae01c803f18d5003e1e8833d09520be412284690a32323c3688b950e0e003c0b2816b064a341c1d8825911d92e5619e824508d611a41d983b70b560c945ca804f04b231e2647c4690e1205f47358d2c8a3312a428b851919ca34840be92f719292d7e9698b5e8087183c0214c418eca1c4223cc4ed08f20ffc235846d1a0111e623c847f9ba611fa23cc4ed044a32f464780370956059412282fd1a9635ac2d18d4318821c1c38484789883145c6728c411c2d350e6a58d6b05fa350c647846b08da47546a88d550e221c843f68e571a8d35566478037095611e623c8d5c9aa3352c6b585a305fa13b41128cbd191e00dc2558165048a359c6a887070e1237626a8c5170a3233946ac4d4b85fa352c8838d469a97350c64780370fda1d6c3898dd89a8f11ac236916c9a8713b41128cbd08d611a42368dd308fe350c8ea8d471bda0f447358e229a8f13b41128cbd1ba611fc236846b1a8647548838d6b07a60f5471180431bd9350e2768dd308fe35546a18d6b07aa35441a486fa9a8713b46e9847f044a32f4234860f1aa20f447358d609883147c28c8d7903be38b223cc2551a95091626784d108f211ac350846d09da351c6208d6b07fe376c1228dd523aa09dc38d8d429bab11e426784ed07fe376c1278dd4988311e42768253188135760da817c98830ffc6ed447f88d611b46ae91d51c3911e623f84d1099e351c64781b71cb611e434d869309da08941ff8cbd1bb6038438d8259008200dc12f80f902fa04e4387873b052218342f28cdb0cf111fe26884cf1a8e323c0db8e5b1b6a11e426684ed1ad608941ff8cbd1bb600dc0be8e4b0e221c3c62086e70f6e49e4737847f23160f5470e4c61836605f223fc47908fe318272dc6a104ea13442678d4708f2133427683ff044a376c65e81b3191e00dc0be87110dce39bc6aa8e710686396a738c06900960682737c46b08da0cc48bb833b225d323e235846d191e47546384e4b9c96396e261918a9c9711a4236837322d647126a5cdd508d611b48ea8d4a9a8f11ac2368db323aa351a65ec46b08da32f271bc7150dc538be0d481b518e1386601f931a9bb711ac23692009baf374c6de824f1bb5357e67e8d5e9b13375c122824f1b11375e6d482491b0d368e374876699b7089466d8cfd220e335266dc22519fa336a6bac04d256d357e66d8cd499fb11b42cb8bb499cb11a4236807d06dd33162368bb581a20ea21ffc3ff176a330609c8e2e976b0894665801b0d261a848b9862f22e633f43088dd319ca01148898cd507aa2c340db8c648f8305a42528d5e87ff1a6c34981e30cf2078c11283ff03c233ac67b8659199d0ffe11280450d36054423481e103aa33ac1588cc10276333c5da8295198a0bee0708257047a12240c14225844a369c00d82fb044a387c6d18dd3094a3944234846d070235d48c58df902d201c428d82fd07fe1bac3e0845508ae32243278123006a14fc73880969b47387c1c083831bfd36062e48c4c85f70bec00d8d371b02129c70c4d818036089417d8d371ba6396c7288d811bae3104234846d06ce145c70f8e0b007a368c3a9830f07aa38668b98e789b4705a46d14c4188d611b426884cf1881368e17e871f0e0e3d142d585a30526368c6788e789baf0cec70c8e2d068232aa17dc22505f639440ba8db7811607a2401c04d10050ffe28d871f0e0e4b6c2d585a3052636446788e1085f7369c112424d8e5e088a112c3ff049a0894737837b05f608946908db7220e0e046f94db78036392c6eb8dd31c6e168c2528655224a095438787b71b6e173a737c3ff049a) (ReplayFast.packedGroup 6 0x4e3e9c78e9d03523ab29c7c1b5271d4ea61ca83a2a74f13841ca8572a74b4e749b05215a3ee48529d1cc09050a2ec29cdc5510d3e4e7c9cd8277273a4e865778acf05062c729cec16127394e7e13b937ca73b056c50f50f9a73643e2741ce83067a3a2285ec343067e42f28fbc7d526c915e635d91f70af13e2e7c583751f19446e88d8d2e9de30f5c1e88ef0a7374e6c9b08a28a7374d8490b8aeea7333aa474c81a91de54e5e3538699083a1fcc6974d4d8d4e1a946a64a278852289a7f1c1b1034e3f8a9cac1ab1ee13dae7d881af1ed546ae8d58b0708562c225c1cc97096e00fc5c14fb789663eda9c7cf6f035e3ed28d4d1a9114205844464e8f87aa4592746cf6d1d563a6c74681ad1d1d3aae9c781b3034a3aaa9c7d38f1d813db69ca81b7035606c47b653959fbe3d8c0d78f849fbf06d40d38fde895f12bc2548fb4a72712ac25884b721594e46271819ea71f06a4750538d807245928bfc05102ce01d48bf51ab944a46ac574538b8b46174a9c4d3891d9e3a440d48ea2a7134e247c881af1ec94e260d381b51fd14e1e2ee85108c3713dc30d538589b24e0e25c850ea703227c4458ff711454dfe56f82b71455351e0268d46a6db0adc9b6537da2662c829bdcaef14520adc56e47ef806e1fbc0be40e98b7a03a29bcc4af22e14dde49c893112064dd61418e5ca6e31a64348867519664dc29b9c6990d2219e29b8c5d90ad14bee1ce92faa6df1aec6d8536d820e31ca999c45707f61a9c925840f2665186e35c861b05e14dae95083c8a6d313d42bf53678d7a0bc29b2c6bd0af94d8e8fd91f5a3ea15ea905d20b22893d2619f8f48a6c31aec8fe535f8d7a15e29aec6910d3e4d6e2ee862ea6b34d6415c82c514bd4d665f182b715254d5e0e39298a6ab18cc084843b080d4ca6994823ea6a71db43d05351a6a20ae41628a62a6a32a5c15b8be6a1cb1adc872816aa69f14a41c88366a69b051414f534b82be4d2a776c5c5087e4a023d8ceed218a1ec41c1837f213d4d2e04a844523fd186e3f5861aa693283c16389eea68f4504656533d85864cf29a2c42713ed4d0e15d82bd14e54bb621892eca68314842a7533f82c211da99ec2bd179d4cee2a684a0a3171f2432d40e981d20f326aac051231527e63588d548633057c18c49c993920b0c16289c29393272416089f8a6730cb402c5337803a00a405043298652016214cc01705314cd620e8120a6671a7c1f85163820e458a998c37106fe3d3a997c2bb17a14cb615d8bc8a4ef111c93b532b8bb208b412e53298d4e1a948f04089839a0222832d0651e5a0e048255327892a126c2b942ed8d720bb2992ca6d179a0afc60553238572296a990c53d21b14c4e9898b79179e0aec537531f8d6e1ae46034efb8d723bea058c0b100b14c7629581d2a63713841985319981e29bc15f8bce94cb0ad416082c314c94c5e01081d2a62b17148555313a626293415b8b6ca6270b0415a8a60a5f7124c97d53118a520daa85ad0b5067e429a987c6a70d4a4c3603c807702a94c268fa91faa60f03b40185305845209d2981c3052566269a980c44510094a1e18e8477250e48e28cfc289233d4bfe24884970ae54bb62338e4b0c724bb2939cb7b04e908c61189272a5f712642b952f9820e0aec09552f782264bd611482aea5e705bc0b98278a5df1a643488674a5db1e4c3d952e789b21432970c0370fde37622b4c56d0ad14b6e35685c50c313cee83e8f3b20e53e96184904a8d0308b413a461f9f4a0cfc7ce461b8c3e1a0430d52d78bde1872969c11507994b0e35892c2a5970ae431a85c50cbd4b160ad89c4a4cb1adc2e4843d24c94b0e221846ea56f17242e38b0ea2c7458c23852b5a31a10924fbce4b13ee396a916c0ad01fe48b2957c5cb0cf949e62e385c5156d49de93b92baa45b0c742fb922c9fe735247f952659aca11ba211c4530845497e35b8476a4a308a48905245888211c2920c0ff07cd46fe8df91eaa4771adc5905163a2c61d526d1c04f25a2368c033522da48a0e3290ec447058a444a835c6b520d54866184844b1e81463e114918e9fef13d40b08ff6a4031aec23b51fb8d7611ba7cac34306823e52031d2b500c53fde35d8ff708ed47860728154a3ab43c47978f2306e63c9a8e2c6590caa418a774cef91dd20dec744519f8582444a8c5c4d5064d45de08f8117079945b601b8dd90682013c3f75151807e05f285dcef9215a0cfc85d413da1923d741ba90ac8263056416287e0825f04bc09e813099671a643488cb2a28f0a145d9513395e20a0c5684f0d9f3e3c341ba8faa86331adc18c512f80ae067a77dc2ed0fd618726c0c5c71b0135b62f88d6c9dcb3b9477d833d1dbd43e658d90f915e13e8e7ca83731f4544b6070823aa24b0d041a19094a227473c8a38750a1f31afc905875086330c6423b50e5a35e11da835c5770c3a1f8c3e64ff78f4a1f3c2bb4203840615ca7afcf3506e63cca7a2cf451f2e0dec7824f4587020dcc7834f3b86ea3cea73cd0b121960dd47af4e7587224572738c16f2265351e01b8d46802316ac00848ed885223b26b6c6ad1ad939be0ae922c9aa313646a84d4381ca350a672c15b19c9323e0af8c8e9abb12ac6ae4e6b80763dda6abc2db1aad396e05692649c97043491d4e2d82ba494270ec15f233d10d621a91fa9c2f05b48f04405886a)))) (q (q (q (ReplayFast.packedGroup 6 0x145c2ba8ca11c4612dc00d8dbf048a358c6ec4517998a0f266508ceb0076059423584691c824f5c73484b51b3a358471d8e511af601c48848f770e121c4439085171bfe0bdc711830f0d9e0f5406983c91c9d145e01d8f770e120594234846d06ce009c1b48517090e393c00c82fd062e1c1c1a98245003544266df8e551bfe12f4234846d06d200648844e558702369c7334d61a7ae39a425a8ceb27aa36fc0d38d6109be395425e835322094f56720803b08da3ddc1ba87111bfe1b9c11284bd27b202fc9ea53d980ce0cec1884e4188d611b4026804f1c814f5e67593d71c760dd48838dfea7af369c73383811c3e37fa9eac59d06a60eaa711c33b08d611b41a1833f003604747114dbf803606cc6df4d9d8b4a168c6ce8db51c9d4a06223815b25014f4e04e813aa3ff056c8ff411d89ba0cc208cc11d02314f46040836a86930d249e453cf8982153a9e6c7e325b51fae08f864b055d185e3f58616a797123424f85e2a793131418853c78976178a288d11d0a214f0e18184c12785046608c803080d701ac25053c58a061aa291ac63f0849191e08f92348c87190c32384a08eaf12cc3ab5101808e44029e1c52509414f060f181e51969161e2c386a880eb119c23180750a3e0d829dfd17b1ba11d5e1ea830f0eae4ef623184650b460efa966c46708ca4b329ddc04f06414ee601a8066a76f1c246ec53b58ece1c4c6ec4777a40249bc1f44481815a1dda126c1a504c205dc001870909020932919c5d50bb615a286fc2dd0bfe1aa27cac5432465348e0438d229d2b015c74a4e9b8bfa18ba749d0df0345187e7498f950c3d3a5627483349d273a6c749833d1d294ece24784870a2123fe2db82388b8f171c4ca89bd0b9223fa2e3d2af1326171c47552af8b8a4aba9d8c5b90b6a1aa27ccc3d31f313eb61ea8fac9ea73d4c7ad83711e8d4eb62d785ad0d514eae26385e8a3e302b48f8520b8d7e482a9d4c4b90a154e9e2fd85f909414cee2a2933a8d931b248ad51d78d8e475c2fc85d50c5d48460ae921101914aa628293a68fbb1aec954416b8d6e0a243ee816aa74f14248af472989ee1ad405391530e5237929d2c6b525521e8c3d287e30f9e1854036c6890afd01ae014836c800301b4000806aa7470cc498d939f89ca1aa29cccd670a154ade95b9398a6e34af49b844c989920c5a869c3d107ae434a9cdc0f101d60b7c05a81550222491a9ccc67d161a172c592539782de08129c3c15d2429493e9278278a70b13dc81e405580aa0cca9c0c2bd05862f2a9bcc15d05dd4dc65f882b517b14dbe2ac857d0e5207da9b4c6b526d11dde2af92630eee07da836d211018d3b2e836908306863b2a9aec4910a15186e146861aa6b3011c189534d8a5a0d9a999c7490e8a1cdc39e934d04d94ca62ee867aa64f1ae4905c1612415140e283850322bd4c9670992630eef1ddc395400f801e006a913c6bd244e0baa6f0c6bb1bc14c7e15c8a1ca5f7287c57a82bf15ad2a5615c8a94a4734d6499251ab962a2c7c21d8a28944f1104513478988521e228cbc1cd232d12be25b84aea33314d49bc51398d6a4c7a118c64b046144be2af92389abb00dc6ae50f9896239aa340c6030d01108e31f8422a0d7182413b4e7589d244ba6a6c5291ce9293e16b8a4e89b31a6434884d91fee19d42f0938697734dbc9004bad9a9a2ee4142828d17592ee65dc828117dd3fde2c193849ed7266c4d183b113212cee21c8445187928ce59d8b41056e28ca744c58d015d32ce1418aca8a5713dc83540af8d321a4405782090a5632cc33a85dd25ce1a7c12d82591d1a09d42714bc3a7460a041468bc29aa3047c22b452b841202bc35386990d4a1a44290852b073a4bec2b992ff264e35440f191931d1914ae2a68209015e4e140f183a31d1a474c2954ac18d762b02447d3991ed606d40d38ffa8a5715c434f816f09c61a042b444e389c60672101c1e30ce902be05786990d22080c12d86748407078c057c0d10d321a4405786750cf207a42ec85dd0a56082410180cf274e223a6a6cae515fa0a0c564488f8d4e1a7c6a283fb2332103c9254203815e034410481e90a5605c497d9371040603440f48171019e1a6434886750bb214ac65984a109c2082435386a501ea02c489c8154815f083c2a885350a421534057938526ba3fdc1d193a9019e15b46a685d90942223c9c088a89a9b1a6434880f3266619da057d3ab073a148429a820f0d4e1a6435286910aa21a7c0578d4d03b208248d5857323264e7c079939b274a4dea6a6c39d015e19c42ec83f50a9a4eac9738521041e090405f81d90412033c9d38d4d1d1246ac07990f8a35709648dc50f98a6a15449cb91ab21f24e749d68aee815f0fd434c869104ba03cc33b83cb08ae4ca40a680af1a5e1092994c5210d4e1a6435286910d3e07641048d830ae64bfc994919304ed47de8fb93669d133afc7c1905f1d1241427fbc891115a22944468ff711414ebe11491b8a75b28a49d68b1aa1f343e421e937aa75b4dec90b537fa6fe2bc2101c4e304053ffe26c84bf0a1d3be68de8af89d1312ac1a0804f0fdd39ee74481ad1cf53ab67ff8ef9035a3ab27ffc1b703563ffa9d5c35726b93a769d68f8727563a729d6d3ad2756069475653ad9d86069c7f053ab836206ac7b7538f95e2397458d4fb5a71e3ffc7da81a71df1) (ReplayFast.packedGroup 6 0xd8e9da93b719f21c7c3754097870247941bd901f012e020404280031b22055204bc097094a0e048f280031b220e0c811837b203e16d41b18fcf09a23acc01a804d035e1c641ef8725203a0d049688da30da202fc3dc831f07591c962da838f07de4c441d1859f0d511c660018d910e320d0480e838f2746167c1d1471987f618348c445118c460fea1deccf90e32063a1b1d1e507020dec80f83832046000c6c88363091e31e41b5839302a90d8e04b91e507020dec80f8511203a06141b18725077a3aca369cc7902a90ef63b284cf05f212941c1838123ca408c1bd901f006a013c67c92d10712120488b83692006102c0b4807121b640841dd86d886c706141bd838123ca407c1c190230b6a2ccc0cf819d0096008c75986eb06c6400c2988c790a150d8e8f2838106f6407c288901d012e33e43b387130ebe00d41a084cf05f205bc2528383204605a4038851b1bb21b4c2418f790b4230541b183cd204232b41dd83bd18490d8e2d0830308160d8c81084a10b46131c8134c1586d2102c8108cad07763052375c37b0702479480f83890902445c3754b33a3ca0e040f581f90dd7371c80145b58a5a10441b64511871e3a52285c2af24b9141e9d883cc812f0e048f290250a0e025a26dc08107260da204bd1e507023f3c0018d910706408c1bd901f012e104426d91191989136e2c483910745025e1c091e50706408c1bd901f012e136c347859907460e3c288902119021244244850a8a230ebc6a244db812e47941c0837b203e0e0c8118455269e000c6c8851109b61aa49a6838f1a89136e29a869709b6480c33a409787060e048f2902308aa14d436080970d2e188433a4097870247941bd901f0706408c6c88003269e1154360851120420bf469190030a3601c422b812302ce0c0c354852d0cce4d341b69027071e00a425685a3203a2ccc26a83ad0e0e02fc3758eb3006a025a288d3b11901141e1c091e5204a000c6c8838320460dec80f816f09be141c810840b19024d3c24493b10b6a1664285912308a9141e1c091e5204a14442834ca1882604d422b4507a3ca0e0475984df198a4414306838123ca000c6c8838320460dec80f84a3097e32842838f790c5a18941d19013072206c412986a921f2104438784550f6e193c2e74cc58b3a144a288c38123ca409426f816f06f6407c18180031b2216842d18cc5204e1284294852d0a21329e653838f062e005c00c8d5b0669344e1c7833499d713142f44cd188160f32662cca12066441c8124ca1897612f48134c8584824ada639d12123a20fea636c5ff04ed317e2208e5c988708a48e84ba982ae02548b7412d820e0afc0964b39a68e4482599c6c10b124f12593c487092e17a252cc1b522d928f651e8a65268629624fcc0bf042d1f7e25c858f0a9d1ea6020807d02722dfa3cac21b2021180623586008f0716dc11f47758912153a204c35b0c72043472584090f2a05043ba838a8e9307fc0cf472f9286224c1468982818b03140a080ca80db1ad43a4874b0fc61f3c036861c8e4747ac390c3dd0f061e82377c6b3021210ec63946ed88560d6c204d1eb23e61022328c34b073116a60d581af0c39169e054855f13f1147624284910bd1145e8fa91e885c7458472d413f827e031a167c63f0cf10b261469144851f061c05385590dba48f406442698ab2099e35d8db10fb9093624b823d04e9088e93c8ac2844303a465641f38a4a0db20f7c69707e107160b8816d03d107069e5825c831b12a47db418b807605fc3768096824f12e42a780d9891e121c28640d5892a123428640d38932122c2a7409182e24e5a037c2dd23c24742001cdcf05b60b7c11182db00060a546c6806f19e23832037c1bb01aa000c14a8d8d00f6022c0f48d1300760b7416d92e51bea07cc1208009096a1ea42d187090e1e1c543db873b1ad236ac24881a500de024430686111c0216449d4834f190a37a426a819081231f7c147406f81aa344c00182951b1a01ec16e82db25ca37d401d87a903e609046d58009034a1c3c3db87090e3e168c25a82fd0122059c06c806f0e0e06340e1406f85be0b640df8a9c80070b7416d80031b1a4b946fa82fd01aa344c03d803b012207cc120800902ce317c1678dab034a05dc38487110e1e1c7c3778741038207140f781ed0a3a08840c5826904ce1b6403780d3047e16cc706824d024e052c3d782e50ca20b2a126c2cd012e0b24328815d22e9088606a8d13001236ac0d282db05ba2b12001c1f3048203546898009044236ac0d2826102f211ec001422183e6090406a8d1300121c243978dab04c20934002822083e70354689800905b60b7416f81f305c6373c1248b2685c707cc16d82df1b9e0a54111cd7124ba07640eb8def0a2e381a0f9c2db05ba4a0c6c640d985720a0c2e740d598da36343908c5f00120b6c16782dd05b236ac13081e119a2078c0ea81f31b9e381c6b88ba904864b7417182e503de07b439187330442088c06c80d50b52169c8ba47218e4231b46c681f383aa07cc6e747219b560b6c16e82df05b22ccc59c82811535145e1bd8cd08993157c91643c98a2e37fc1e48e3b1886395467543c98a2e37fc1e4837519d50f261e481e11a59012602484c88a2f0f247308d2c87930f2428b84c31bfd145e1e485170e4211a4236916b1c76163c1b98e668e43)) (q (ReplayFast.packedGroup 6 0x4b404e885a8af315e44ac812d10b6320445f8d3914ca253c6c6879f0ede396c4a1839b10bd34e63278d3907fa11526c6d2c312a9362e0538d7b82be4a4c8f54d399a72253a6b4c59d0c5d34e64aa84430d62116c23787a10f921984668c3050606191c490812d10b60af407988e68af325542bc8427190222fc2ac8ac08af315d44aa812d10b6193c532894f085a15e43c6c0d301a229fa2bccc81117e15646b4882a88b70c0c18286350f1910d6223815b0d6210d48f991ea825b193c096859701a504b622d812d0af20e7c4ac412d92aa056c358844f190222fc1818305128647ac3cf87a10ede1bf43e48e5b24c6253c3238921025a0dec668445b92aa056c358844f0246193c01582ff003e0c0c182882b01421ec48f5845b0f42191c37e8d39124115e64aa815b0d62113c091864f190222fc17f830106060c142ac88fb0a7a11d441585790f420e743e4893f19a22484323845b216e0cf48544d7189f215fa640c209190135a60af8e0492d70c0c18289230c8e25aa6b1c915195a2662418c81f195a20c26b0c6b708dd356e6ad89af0d7626d26adc6b50d6e26aa32ccfb5111e19649c4486582be4d82427c84f195a2192699c303060a34ca69cc095025934b63b7879f08e132061058c8090bf217c49f4ced94ca253a446c06111190ed6184894681fb03f41da83e699a30afc95d4c8191d60ea260ac53d0af923ae2b888ea8f1b24843198647129d0c7618e878d246123ae1808303017a0e6242fc1df11d6217a5f2d05f06863afa5e9c301060615941cc45c797a6127424585e305fe0c0418280f30e2e171c85c833f21552d8617f830516c123ae5e9859d11d52f4e5328b6f887a10c44d0485f83be0c0c182886d10be10fc21488791a6621a242fc1df10be00ac17f801f060602845adc5972189217e436833b05fe0c041818305073e217c21e83092126426c18e835b10ca21a41fb841d16671a5c6a24a958c5649aa532c11524fd23ae18488ea944f112421889a691d70bfc18087f9a14e3b64376c3412125079e17f83030b2e1ec20efc863131e079c0ef81151316044c4938a65105e1bb44a38a27132a1fe415e88ea944f289c53f4a6186020c0c2a88557073225d2513c54b040e289a376c1df029a299441781e714fe04544c58113124e18e40818a610dda265253fc2ff06061ec2376c5350d7e057c18083030a96264421586ec94cb079c0ef81151316044c4938639029a040c17f8301060610ac3d88535041e251c0b086bf14c226542a589910ddb1bb44ba83990aa23812530c2b90ff1079e0ef81151316044c493814d0206263c0f3894714c203444174a618d7e058431c8a610dda25d2530c30106060e642b88565144f231c36f899083cf08444c881df029a0344417898f0226249c08a898b06020c0c1d486df03cd077e0ef88eb81e623aa4c3c0bd21ed1fe617f8303085a3cdc837837520f51d464868cad130d079e87b88c683bf04ec24e82410916077c2f4899524fe262c0f382c3128e084421b80d313221b2429e85c721b1079e4c7849d0482122c0ef85e9132a49fc4c582ff060610b484485c703ce336c84341e78d6210b4319853503ce19847c787f904a61d3c3a886c9128d077e120849d0916289c2f3867b14c2190494c81df1e992986120848b093a289c2f3867b005e08f409d81e71ee9289e120927f131612740178a27121a08ec94a89270c72086c36483f7128e261c13d82b5131e17dc9998750944f090424e802f23a208f4320929903ae3d321e3c5b9078d273e29e8e048f833d147864779858a28f23b2ca3d14ca2dba3b1c2b91dd91c9655782b915851c6651391aa8a0f1aa420b85068dd719bc33486a88daf0e3c697411b88b61ec2044c11b01111b4e15c92ba8d8b10ac222843d14fd174e2e98f07007a3e5a2e9c03b007e3cfa290c5210a461aa2241c4b7090512be98c84af14c20b145f244af856e2a52252d393095e3e7c2528f9c8a1717542ed84a0890700fc91f830e87bf0b1c5e943c38d8a33b21ded1dd0ba50eee2d893c28773274c14189ce86c712dc70c41ed8ce24f3a0b4c4451c09059e1428b5a812f057c92f40878c1209e2033c40b01d1004e1c091e51d660e048f280031b220e0c811837b203e004c810840b09b64a8466884970da5004e1c091e50e324094009902702d24074033836322e63de2033d1e507021c648128169203a0e0c811837b203e019c8018531010e445c63c85b50712142c0f583bc80cf0e048f28719204a06bc0b3809702d2407401a833b00e2019c96f804f05fa1b4436783bb25a105a61a5809680cf01340d784d105fa00d43e092d480270e048f2809707be168c1c091e50e3240941c1902306f6407c0338013194203048018087222e16d41c4850b03d607e41de8fce8183013c26782fd006a12940b480710a36120c381875f0db20ed49684067809e133c17e8035094a0dec1c091e5203e0ff4691900302d201c428d84830e061d7c36c83b925a1004e8f283810e32409402784cf0b460bf401a84a5012e0cec6c58d8f06f6407c39283e1002633e41c49117200605a4038851b0f82436c38186e3090207b493186d9035e1de406d80c100cd004e2d182fd094a1d9c3b187650e261b5c1e180130e06146c6ec86eb20051c9669c92d08e330d5c04b46eb83aa3de21efc34b2039) (ReplayFast.packedGroup 6 0x26d44c9843d23f61e7c3b78875107e23e44b889831cb6071c46c497188da02cc94d4771935e22b44da8993087a47ec3cf87910ee2356c43a883f1c0211841808303060a25c44de8423134a392c31c89830f5a0e742f68d4492e326bc45689b5132610f48fd87a50f9e1dc46ad8c14915b20fc1d0830110ea0c1445689a506062ccc68748ad935e20fc1cf8983132610f410a80c3239e1e7c3b78e5b1bd121d641f8993115a115c4d28875073e260c6fa83a112e121d643a88ad134a042470689af132610f46ad8804915b38344568875107e26bc4c9843d06060c14323865f020639046ad91ff041e4672720c9391c1a26bc43a815b107e264c21e9163042a4672706c9af10ea20fc4c98303060a083c0618e0d08ae191c8e689389c1b26bc4c9843d115a20fc10780c3239e1e943e786bf01160bfc18190c50a6a152c4da87710af922b641f845f042637fa41fc9af132610f424e848b00560bfc00f8305107e22b42f18e0d10ea028422f80951e823d541ea8f5a9c1b20fc70689af132610f40af84710f4a1f3c64088d9115a26f435892c1136a1de44d78993087a22b44de91bd1c770b0c711c0f30cf922b664088d9107e38344d78993087a057c23887a50f9e43ec3cf876f0606388c04a88750846269472d89831c76030c35f8797258226d41cd897100c222b271dc83f1c1a26bc0af8993087a08444da87711c09388e41f8c8111b2029c4d78993087a057c94984709c1b20fc70689b51c46082c46c4e239c1a26d44d78993087a057c23887a521f61e7c3b782ff06020c0c05380c9018e0e041bd908f24c616744c1909d07360d044b84e1986060c142128d1f083938364d786bb0ee2264c21e815f08e21e9487d8e0d11b223ac4c1928906f64aaa706cdb90a761aec0af84710f4a43ec17f83010606323c053924d07020dec0649289211e33e4670d11119c1381e17a815f2515380616b8c8111b137fe24e848b0bc626d44c982ff060a26f406984490a7a433c85483d521b137d617f830308620d6c184909a9bdf3b64770833d1de537a610688d8863313ec14283189bbf0c0418281ee82d705840b5495586020c0c4aa4dcf8d6e3392424cc81109104b618083050bde04b26e3c55f250d36fe10688d09b630a346d5c2150185358e18083050bde17c46b1494b8152029c4a54d9d8422153a6c6c2bf238d25de1808305121632b44bb483186020c14418412d8be204b26b4c301060a22dc65688c8909f0c0418285ef0be2213a69cc2ad1a5b1a348ad4be18abe2f824a3c211128d265e4cb8cad122133fe8c587a099db0a1c72e4cd18d7e1acc4d94a61858a1bba4b2c02b003e083c05049618056007c5bf495986020c0c1d183ad12ab02cc1cc494f8aae15644a5c97f11d62342479c0f311e5251e15c80c292870e7c04a883884cb09949bc493f812a323a490c5591301239e1ad91548e7f1cfc6ef415182a21aa245fc4b722a122362ff827890bf044c15543c588ca118c1e2485b8b2e153a3bcc21101851d963bc876486bb00ac00f835c905708a413947d1a3a631b23b9c4b71eed1dc62ac8557130623ac46c4755829a29822bcc45f0f610f7629e88b0876b1b24061438b8d2e19d20f3c6bf0bda1a5c30a85c1234504b648e8cad1339030e4aa81e710b6056c061812d12ca320445f802f003e0c04181844508e21e7c3b7838b129e396c4a180b307323a2407c438b92aa0e2c0f3885b02b6111423887a10dfa0cec061812d12ca0c0418183050c8e197c490814d25f2239c7448399071b084c1d141e7825a259406181e7128611b4059830106060e6494d89210846253c4aa842b073e256435d846f0f3e1e4434f8305128e1fc41f8894a83cf0c0c09689650846253c061838b0676320445f838903ce248432083b507460e3472d91a3128e1dcc3c283dc83cf320445f8303025a259421181e7129d0f8621589f6876b044c9e9438d876a0e2e061893f073a2554230812d12ca320445f82d7060a250c2af80ad0af2253c6eb8d330cbe216c21389470206056c23887a30f3e1e843c2876f0db61bf41c6838b07ea252c1f0812906ea0f622bcc94312aa04b44b28c81117e10ac1ad8e5b13ee1dc43b789210f261e7c2bc885b11f21bce0dd93248af31f4433f8ce483cf27dc21889468187320410b812d12ca20ac06181e712862f4c1cd814d127e197c2bc89468cbf0c0c18292348af32554213815f08e21e8c3c2830907ba0c04182894f0af21a5c1ec83f10762252a2bcc12d234625921eec4270b820f720f3c82b12aa057c0618427190222fc0f38579129d079e096896502be109c18183050c8e375c31f885b012a4aac4908107025a259437990fb0dfa1e9497c875508e6239c8ce85dd2345030e0f3882b0056007c0508947060604b44b28423129e022c64088bf12aa057c32f894301860e6c49f40c3990222fc0538303025a2594211894f12aa057c21884710f4a43ec44680c28cbf10c42bccd2d1cb5116e0af80c6825b04b442d857910be197c22d89470a7a25642e2896106060c14687868d0d2e17046b4485f99fe15e469c865f92aa04b442d8427085a33b222dc5790a6a25543588c81117e217c4aa86b108b63634415815f23d61e843e4865f0c9e334422a4d8d8af2084c29e89589a7314d44aa86b1190222fc42fca7f0116217c6c5882a90bf))) (q (q (ReplayFast.packedGroup 6 0xc0c18290bf21460dd47aa412d820210c43b886b501ae0bfc18183b10c360b542f8812d2056426c83d8fa90ba60c2c008412d88c610041ad892511d604b445d46d391de157c4d0461b86020c144948cad1205157e144926486bf41bc1ea908083bf171499041a3a14e3d0c1bc909c82031dc408089910d6a068c4ca80d7124e0d7c0ef9291118d077e09181df131e109c237879f0ede0c1418186471316202c72d8e0712ea25c4417435f820226440d18995060a0c0c06b89270c8e262c17f88630872263c22b815b0abe19ec3d885c106bd157e4c8853503b238143aa8f5886bf218c3b889650186056430d88948203035c49381a3132a190418283030c8e127424586c30ef2152c8d186790b82179c22b84270ee21ae406b89270c82040497b898f121a473c1418d648347035c49387710d5a193c1af83050606191c4c584370c66118c080898f08aa077c6e7879f0f421e443e488e7251a25d416288eb0186231c16b81a30f590d7e18283030c8e262c21b864f05fe14d429e8991131e11543d881df011600ac00f8123021247fc05082c51b55068e2ac8211132104b62ac851481af068c1af8771025a1ab424e848b01ae178c4c784430abe1d443698863060619541b9838103be04e479a475181ae127424585e306be04b43b886ad0346157c4c7844310c60bfc3a885350a7a19544c890ef1e660274108882f018639bc10588c68ea3263c369c6d30186077c22a8d2d1c311b4e36991df239d157e4c784430c6a0bfc3a8878d2162157c32d478d85fe14f44c8894720e91d4622186350606147c31b853d1322251c83f46378606196c865855f8fee1d443d391cf0185147e221837319fe4b0a0d1c12d093a122c06b85e305261dc401780250056126417a82ff09260c0418183050b8a112431b823f1902074c0d1851f0ee204b422486370abe030c24e85c50916035c2f1879708bd157e2af8d630f191e5e17f83030ea204e43b1478d8d5a157c96589150fea0a0c9e647639cf24694850837b1e8d1d4624584991b39147e86390d1215642e4818900f1ffa16ac06e830b061a135428f917e8c6f18dc1808305195a04b422487710b8a1ab406b8e191a5a030c2af92cb13321fd43f192a3051a228231bc12d08921dc42e2849d0916035c2f182ff060618dc86390ab06ea0dcc7a981e521b118de06b84548b8f24e449088c28abf18d40b0876285a7109c5328a26825b035c4d980d706be21e43a88771025a265416984610d6e157c4d384291ac21e7c3d685510f1a26144aa84550c6e171c1cd89728f1b10a46b0878d0f3d157e3b886b708c2035c1af88790ea204b41698a650f2e109c4c2846f0f3e1eb42af8c8111b91e5e06b835f10f229943b889b30d6e11842138303060a343c3a8812d05a623ac6ef88dd08de1e7c1fd87ad073615644dc478d8f22392a3a8c303060a18c431c8d0f134d0bbe15b82ee89e7119c5f044f1889e112c4ca440999b641f48398371210d0d7e06b8123091600ac24c801f06be028442d80d70246117c53f435f8426035c091845f0f19035e3b880d71a66109c1af840909e2084c10780c302b20adc14691bd1ac626ac27b8efa89e30d7c06b8d33084e0c146eb8293041e46a2204c35f01ae34cc21383051bae1dc443688450d6e213c23787a30f4a1f8c3e7840910e20e8442e84fb1b621872204c4f722a621221afc0d71a66109c1828dd70ee20d7c43688110d6e057c8f587ab0e9e0bcc06182c910890d7e3b8835f0d721de46ad435f81ae34cc213865f02060bcc0618159056e46fc132883883cf0254402410d8d6a2ea2080c77106020c143a840d78ee2102406b89a10d6e084c41a815f08ee1eac3a787790592227206bc87508121de4215810d0c72118c169877102c2473c3cf87ab0f221d3c9128e4b06be1ebc475839f17a60e6c05186db01ae0b2444a40d78c7204348e7879f0f22101c06b87a521f61e8c3f1877105ea0c041828789076e0fec6a28cad26ea202448388311ad2079c27884f30f2e1c0c02e81008f5f1dc44ba87890f5d21d6204898f08621de443a839f12fe27dc6df4875931e10c441c8875073625b44a587710d720c0418283fb195a2454141921100c2228243ac97f13ee082c46847b3876249023d7d37512ed1d462f785f10ea11e4e2ab855912ee23ac6b44409881218de3b88637132226ac4d1878913361a2e1fa83ac8c6f260c43a88eb1ab60b4c3b8863708c618e43d78d63131e253c34587b308621f3c3c993690fe225b41fa89988f5f18e423188eb1ab60b4c3b8842b08de1e9c46687af0ab2231c1d6878907ea2322466c5ef0be235a436f88308c6f0b4c3b882ff06020c0c182898b134223344568835087a118423780a704d215640af8c8f0f3e1e9470291670f5a43ec1bd838103ea18dc064908f018242624c1c3890751102641f88750412102449cc5570abe2352204c4671ab60b4c3b88409131626844d188cd087a47ec3cf87a722ce22b43d7820f018646f414d8e1291b30a0c8a248ad86020c142f785f1132d1026456842b081122b616987711ac64bb44c748759ab60b4c3b8897512fe26044bc84610f1210a431c897708de17c43d387af0ab23204461483f86020c141ce89550d3e35123b8c83f0ee224e241fc8ad06060c14323883f08aa37fa41fc3050606191c4d289af115a) (ReplayFast.packedGroup 6 0x24c40ef8d61124a1e7c3b7820b24c622ea015c2ff06060c1484d90bf07aa431a00fc02f0202035c24582ff06060c1400f909b217e0c2c1868b7b04b640ac7d4801120f5007e2e081010ee2007c01587211ac100ae12080d706060c14498864711e6115a00fc6710482193c0178303060a034c83c90c106060c1401783811e960404184830b018215d406b802b003e04b40508123059a1d0438787c5192e14fc7d3851b03b64032096c0c101ae02741d0845707fa25aa069c101061a0c2c338802f01ae122c1818b7b04b6034c83e902d00223eaa069c381048200bc06b8303025a03742d580d3044e3e34399870f192d04b618184f11e39034e1c08101061a0c241858241005e035c17f8301060603742d58011044e3e8c783873506ba1b9c05f8e97009e0192017c101005e030e2138b6f1a660b4a017c0d706060c1401786471262034c0ef8925060a0c0c32380d71bae214c3b886b708de1e9487d80c10426030c04a88228187084c06140d38ee2035c1828303005e191c49886b708de1e9487d87a10f92030408083011c3224f434b86310b8a196c6a2837b07360e8449280c3a556208a017c0c10202035c3b8849d09160bfc069839b005e26844b580c30612178c22a9315134d00be06080d30736040406b848b005e24c44b68309025a19041348457252a2dec8d14269873625b4180839f00560bfc00f830516c22664656826910da02844a19218825b04043b8849d09160bfc2f18455262a26ca017c0c101a62f4c0a680a307360c041cf80d70ee200ac00f83050d6e11bc3d290fb018611546a283fb0d2e32b4096808b014200bc22d8822805f127401785d3055d04b617f830316b5030e3b886b708de1e8c3f180c117a605341cd812d01860edc0efc0c107360c0406b830507f632b49bb8778825b159423680d70ee20c0418285ed0bde355c1f889288187122c24e85e705e6030c2e087710d6e035c18083050c320a0c146812d120632b41fd412da31e2212069c0c101ae1dc424e848b01a61adc23787a30fc604b4492897903be115c22a87790c820edc2e085e725ee242c2f882830c310ede36186412341077e3b886b70202127424582ff03be178c4c285c50c66147c85541df81ae249406086c30c82152c33c412d86b604b40ef4269893a00bc2e9929483bf24443b880c126ea1de2096c35b03be1dc435b846f0f4a43ec41a80c1020204b44348095255504b6456821101e604b406141df86020c1465680c107420fea096c55f11dd034e4d0835b12fd030608080d70ee20c041818305018224d432389a308c610c46ad89ab01a63dac656891905aa17c4237879f025a10043d6855107ea2562096c77102020304182830301ae24d432380d31ed6268c21881df060232b448c82ff2136115417980c305064112069c0c1060a04b44cd80d302020c0c06b89350c8e268c17f81df21320d6c4c089710d15077e18483f512dd04b606089ab1ab6034c08083050606035c49a8647134610c43b8812d08de1e8c3c283da825b17bc18283030c8e268c2e285c9137223dc32092f712321ecc3c3879f239e0bcc06140d3818226ac06083050606035c49a8647134621c4084810108621dc435b91ad0f3e1dbc0ef88d51cb6260441f81e71079030606b8303060a04b421380c108ae191c429893101a622ec0efc8eb04120ea2069c77101ae15646f084f71111030618182ff01a604b4213810101ae00ac24c8301060a108c0ef857d11d61bcc0e98931125a20fc45d8823191e09a41bd83812132402c76a908f076e0302379c0d30afa23ac4b886d385e6085a2bec0d3025a109c1d4857d0606108c06b820f0412030c3698e5d1262268446888f906b61bca369c0c30ee20a2414680f3110115f64bf820f01861cbc72e41df8606034c21181df025a109c08087710afa0ea41d180bf06760d5c3698ac126c6155c27b88928da70bfc1808303060a25fc4d0835b213e42cc86090c91dd60c341d884f71b4515f63b886b501ae23ac3698ac10afa24c446887cb11f225c48b381bb230220e2369c8eb0ee2253c2ac936309ee21f20efc0d3025a109c06b853503b21b4c22b88f912622b042ac855703bd1b4e1808303060a191c32f8931029a2b042a88557073224920efc92511d622ea069c12d02021dc424e848b05fe0c0c2f180d303be17143b184f181a20d720efc12d01ae0c0c182893d0c8e1152096c1010ee2127424582ff060604b42f180d30f620b4c0ef81d706020c1408082d30eaa035c49e930307622674656849d005e13c408982ab0ba703cc11d44f186060bfc4b087b085a713c422482d310f104b6080812d0ea207640f286d308621e4c2e946d38c820bcc06188f91a6604043b888ad10d2112c3d786770d1e1e3436947af820223e469988690896122c17980c30ee2127417f83030bce4ebc48882830f2f43d47954793825a1d440ec82f3018623e429a81010ee210c41d88301060a1e4c4a7899910da32b40ac8915050647da3c9ce5d15820a0c3c9478d93423974141930512211d4609682ff06061ec4015801f03ae23e45bf412d9a66040406b892d086204b43a8875585fe0c0c18290bf21460dcc86747518202035c699892d06020c141d8892924da0fc2096c1010862035c24e802f06020c1429a81e503c6174c1d8812d125232b411f45d385fe)) (q (ReplayFast.packedGroup 6 0x1004426451f8802243a278c211091602440b681711026228c457815f0ab2110c6478e0509ab14d46db44d382da05bc0b88fbf034e3dca186c211061912760df84d2892705cc0b8881b057a0b1c410885f101d122e4d8848b0926126647881c18d920702249c17302e20af4163892f10be21aa245c89f02de08444d4848b0d9226b406a84f71fd1122e44f809102e605bc0c382731225032e364850c8123032c10480cb0122082c1d4446f89ee15fa0e0c17302da0bcc0e0440182e60ff60b7827287bb03cc1dac87f0502237a1d0c16d02de4e22186c6c901a90c2e276857e8607041c9a542ff90d60adc49742f5904e208415b880e85ab4d7c3ea8d9e859f05749b340af851a13dc05741c59e263c040d38e7c812302f42b880908197032c467412b8a9607a410993368197032c423812b05ea22f40b681710d7e071446d82e30d86152c45c81e901164db4213842f0cf218fc46541c585ea22f435f80cb108e05640b98171058a111c16788b903be0ab446586310dde4924045853503890b3e17a88bd0196211c0ac82d501164db2065c8cf0196109c09584430856236c46586c30a960b3a065c3a1117204ac17a88bd0426205c0ae88cf05aa022c17a88bd02ba1afc8f587a521f604ac0b6816f019621ec2ce8f6c85ab04ac17a88bd038a14d42a588db057218d4924412b861604ac17188b905aa211c18182ff01e622ca17fc2ff05ea22f415a9113119d0bfe0b9816d05fd0c0e462843d119d0b5609582e311720bd445e82b705ea22f41ae88ce82570bd445e88db061a211c0ac83b511660c0c3a686ff0256232c0ef82d5117104ae17a88bd02b20c0c3a686ff058a042421d812a85ab0bd445e82d523910ed6185817302da0972186c30b02e605b418682ff85fe0bd445e816f051209ec46b8c6d11690c3646d88d301e622cc17a88bd074222e415c8d9f0a7a0e8445c863505ea22f415c86bd0e8e1f2432e85cb11890c2e17a88bd0616236c18682c50572211c1d088b886070bd445e82c302e605bc3f0827b06050e860b9817110bd0d7622291bc86170c2c186c16d091a05bc24a887b271218ac286430b85ea22f40b98171237222e415a82b7116603cc423430582e6123424a90172032164428642f582e605bc17a830384e622d217ac6c910f6235c17a82850602234c06a938486031b2c8ad42f582e605b417a88b304ba0bcc36493ca85eb0bd445c82bd05e6236a17fc25d11650bd60b981711a71077e08f81de85c705cc0b891b885ab113446242d38d1e456a168c3eb1af90b3631186290d510ace09c829780fa48aa137c4d1095606a4280426d8bf613aa134c2bf16f908360ad815902ae28220efc17302e2192c159416b82b2055c413412da66e05b40b8810b8b2e07a206dc425083e18fc22f40c381860b0c1608a8681872e4c1628a4481832c245128ae9243a2c3a057c6bd1b31017e25c854e80bb0174763834120e1017619f833d1d9d00ae259830e803f01744c780c312da007c2ba802b09160bfc24988a10a1e13e47d2405d859a0302012c3412085007e061801f015e0094483812d12310096012805d003e02bc24981a10056017c75081871902230202fc01f092600ac24582ff06023ae475d833d220a3b0202ec01f114a030c0968890803f02bc00f83f707f205ac4528891110a226444a88a100ba0e7c1068893099221f202ec0ff0bee119416a8891100e00ac17a8303060a205418e805f00ba057c44988eb17a621f4051814d087a11c43d1879f0f421e2c39b86db0f920fa41f387b304da09bc06d84d50766227432384250cbe222431888b1052e042c35892bf0db244dc2ad870282d7007c1fc8025015e124c0d0816b04d2007c1fc81df12da0ed4166c02b2415077e03081df030e320440c4269920e018440f416b8426007c1fc8025015e124c0d0848b05fe0c044b7850f123205ac0c3820911a9089e21e8e5c83bf00ac17f83011fb60cfc7ec416b9fe635241a08fec825b00ac17f83011d723aec19e859d1d81049675d833d1d81034e19f834320a502be00f8c6d1902474a015c1df0056007c3e8816a805704b406980c102c248043d287cf0d7a00ac00f82e103be085c8e98c6d024a25542a891fd0afe13e41ee888504f602bc440412583be04b406980c102c248043d287cf0d7a00ac09285c71ae1077e01580d30676077a096c02b003e034c19d812d18da474c0efc8eb04120eaa0edc5f70f6505ae01580c1114a0a0448c41258182007c8e98c6d025a1afc0b083f701a621f444c8dc7112500ae00f83f701820b44109820b23a631b4096846102c21afc906933f0f3e1e9487d802b102a21f444c88851c5a029c13d80ff11021b6c09280f3108900ae06080d3050e0a0440f802b243504b606088a105022452080c55905c64d9206bc44125f1034e00f80c3112225b41da801f12d20a1c14088e9120e474411480f31246473442e40c387f2007a060c3b5003d02b6360935a805f1a6433b402b916e238405380ad103e242c1cf8955123215447448cd1122a47f429e891c803f0404061802f0202035c3b8849d09160bfc1818305003e178c015845508be191c70c8931127a18c435b85c50c6e428409c91a4803f0404245849d003e179c06080d70ee20edc49888e30ef217242af816b0be2186a00fc0d7018200bc00f8771076e) (q (ReplayFast.packedGroup 6 0x448dc816d05fe06fc35f812b03d214d40f8814b10dd07c604882b7074224ca095c17302e200448dc80ab05fe04ac0f882b702e605c400891b9110e11141408e5c83e30344055817302e200448dc8851056a212c04883dd10de156417f808b02560bd40f282eb191e2364213932910e505a63a686f71c5904ae09581f102d20844200890483e304ac055817302e200448dc892f10d6254c15d849882d304ac055817302e200448dc816d00520074096816905ea122c22e4169812207ac4fc414b8122156429a91fc825715440b88011015605cc8dc82b708022402055c401015604ac426814b06ba24120a5c17302e200448dc8901109a041c1078211103a087448b412b815606fc0b98171002246e4048816d02de04ac428835d123e083c10888211266221c14781870eba06d47b2412b815606fc230812b01220b5c0b9816f043e3f3414e81690ab207c4131920902961d32131c01107ba0bcc4ab416982e605bc10f8fcd02560a7404880ab037e118416b830d02d207dc395814b8296098c7eb4169815606fc0088091014e10cc29a854b08ba203c0b4883a88bb083c24e443382da05c40b5c16b03d10c36055816d005205c400e845d002214d42a5835d09a5087e055821f061a02440c38432843f02440c3820f0422210c4518813020e087635d934a837f05840af815b10ae083c40740ab8802244c095809102e605c400891b9125e06f443584fd0a3e06fc406864f02da05bc0f2889f030e3f347b28feb043e087410d8ea3096202440c38163036a00dc0bf87090e1a1b3c38387c30156013c2ae85f50a7e379439684d68a3f02440b78f15030e227a27ec011012205b40b8808b03d214d42a589a9012a156441b820f242e254a278d10d1fc9134e0b084d301211356222885689a721bc2ac9214893b024442b89570927056c1d042e9891a05bc24a938918da1432150c15b08e904ae095812d85e60042095c09102da00a40b8801d0256215c4a9815b07ba255c2ac844509163812095c171002205b4095812d05420adc421816d005205c400e886f05d2122e29a845d96fe07a2174c0910ab221ac0b091f705021542150c12d012205b40b781711f7e3dcc22e886b113e041c0ac81a503520ba43a2874b0e7a1f3c1ee82a1135219fc8a9445d82e210cc2698eb088670d7442143dd82e205b40958010874315640b4412d82e605c400891b9125e05cc0b88011237221441d0809103d604b410b43a182e605c400891b9123e02441098933110e15640ad844508ea378472e879f035a49d2186c091030e222a175c74b0f9e1d3437b809102da05c49b284d51c59032e15a80ca83830a7c24e82a0819709ec3ca401187ba032c008859702da05c410981e901164cdc0e089b105d60e8418641c181160704221830d861a46f2065c0cb02da00a40b8801d12c60f742cb81e916fe254c358844306150f76065809103d605b4246849b02e2085c2a780d103d10e860658dd5088624ec15a80f311f90c3635f81610122022c18682b924a62082186c09124a62102185c091011602746c5882685d71afc048809d1cde21020e0c091038224ba0efc28707b9070627e8836802305c40b6801103d205cc0b882ab022605ae014801d16fd004600880cb12c605cc0b882ab022621dc45781c1123607940488187050205bc789848d0936153c1098095108100460b981710556044c0e080cb01220bac18583a1030e004442b828102e605c4155811303be05ac22e816f1fb905ae186886680230244065817302e20aac08982eb061607041d0818703be0a4c0b6816f058a0b1c008816b03d2122c21984931dfd10ce163816f09e210cc38f8709192e395c78b44f1858a124e246849b0a9e02541098826886705bc0b88f110eb23c620b5c1e503be0a4c0b6848d02de05c47b78fc709163fe43ac871f0e1247b464b8ff48023077c06582c5129a10ec163817102da14d432a81e9002210cc0b582130a7a255a008c1df0526127c0b9802d02da05bc0b88f611f763f24258860f1f8200fc00883cd1f8910ce0b681710a6a07a40ef816f08663dc43078f6709160dcc7b4448b803e127c246849b092a01aa219c01f0a3605b40b8853503d2022c0ef8293093e05cc246849b02de125425884331faa183c7e78c970e121c7c3ac806b1fa110ce0ef80cb129a05cc0b882ab02060ab431882930866101c3cc8701025110ce2d587fd00210e8648282c510990c2e44582c510850bae065809106160bac0c383a0861705cc0b882ab02260ab431881c103be05b4482890f06162132175c0cb05d60e860b981710556044c156863103be05b4445889b10860c2e0ac843b0dde135492442eb8196077c0b98171055a18c4155811302de040c246830b10ae219c359828105d61d343a387430f920c34330858106e647b47f2430d88662182185c1df0616113421d8988861705bc7f381df02e605c4155811308b9032e10780ca838305cc0b78171055a1a5c13c40cb842213c40658841136e1b2404889bb0e52100448d40cb89e20844185848d092a032c0b981710742070447a82bd058e24cc42f886e861713c4245830b061a0e840e08492861702442ac86b102da05bc053815f249a47a494792ad084e147c045916f018e14d437b86590fa60c2a28fc091014e05b40b881e90a6a293c28f8b9b0aa3) (ReplayFast.packedGroup 6 0xf2c157439f8b7e0db4296867886bb02ec01843298326493a191c2e9039e335c0c3431982be476a18bc7bb06450c3624a84df09ba0c2e02c8030860b18fc33a42ff97e62d0c5d884c917fd0bf634f86910c5d0bd6127817885db110c4e742eb89c24e7a00fc01f0a150ba600f933a85cf007c3214119803e0462087c01f021d0b5600f92a8853b007c281429b803e475a147c01f274d09e600f939a84d7007c9194263803e3e52119c01f046508ae00f9306843f007c2b4421d803e4ac210dc01f0455085600f924683e3007c2b541df803e20020e8c01f236506fe00f81d0837b007c73841a9803e45e20c6c01f1ea1062e00f913c8313007c8af4031803e00c20c3c01f094101b627b806c82a3053c0a840d582b603520b5c15d05e1035e0ad80d682c717c418c414b85c21d92035c06b1d55050e01f877282831afc99f412d896e0632095c347194d02d600f81eb012202d206ac6b124ed02ae0da92e0810f110c331406b83623f7a016c44b167500a615a9342803b02ec1944011805a004444f859d043d0046008802d0d8602ac2a5915702da05c40f4808b042200741cf814300d610ac01491bd104d00a6215816d02e200b4008854b03d208440968143015602440b9816f02be46f414e888b010e0a3c0c38904803b00b40a180ab002205b4014849b02e20dac21182130a9608440f4808b003a01ac096814301220f8421591bd128101ae048894d10661afc737401d805a00442a580ab093600a41b5842312fa267c096809106b64d140a1907d091a00748868cda805b06fc095812d0156004404882d702e605b40b7817102d6027403581e9084614d4016888b1146220c44d85590d7a021c0c584630c72225c0a588a8805b050c0b6816f01aa04ac01680ab013a05b40b881e90a6a05ac0df8091120a245c35e936f0282077a016c011015604ac0358423013a05ac0a1816d091a00740168f031f1a058c487835b1f1624241ce831682c705b40a182e881ab062c06a9388805b02440c480ab025602740b6817103d214d4008806b084605ac0df80bf025a050c091849f02e600b40b1816f034a06a40f8808703160f3c06a83052106402479c82fd01ba06f401d8d9483e3024448289170ab20b520c5c16f18d905ae096809103e206f409580bf028602ac091817302da12340b7801d013a05ac0c38fcd1eca3c5410d818b096e13c20b5c0ab025602740b6817103d214d412f81bf0286024444588a30ab2489c13d816b076907c60df812b025a050c055801101220b5c0b9816f02e23efc8008d6f030e09ac130888b1146367c03585590d7a1d1421187ad0c72226a0dfc20f0255052e2f78514825b05cc0b880112372052c4108143025a084448f888702ba06fc0f890fb126e1d2c14682ec825b05c40b98011237208540458091029620840538143126648a4096421582e605c400891b9029620840a1809102da07a429a854b126615649c3812d825a247a0a5c17302e200448dc892f012205cc0b8801123720854499820f123e15640558143093605848de9215084e14d404e814a842b05cc0b880112372050c055802909360e7c10a892f06d6247c211892b085646f20a5c13b21e61ec4883867a8287052c0b98171002246e41078213043a050c0ef893312ae0ad40b588f483bf02ac04e801100d6108c0b6817103d214d410780910ab2077c131827883bf02442ac853502e605bc0ef91f684f347dc4a9894d08563812035c01f002202ac24f848d09361254879806b08a64f4a0a1c0910296083c109814312ae156410e8263028202ac04e816d02e207a429a817302de0a6c35d8a4f120a31b413c895d0bda14aa14dc14b041e254a0a1c09102c20a6c2ac81428537052c10989a882870b9c0a0821d0156052c04e801102da05c40f4853502e646e40488a4f028202449b287cb22ce07d4173816102860b5c0b9816f125e244c14d82790bda145210ec14b002205c410781732372221c44582b510fe05ae07980aa829702ac0a5821d02d60ad4079887e82d708740b5888a853b254c4a488ed12890a3e0458091014e057c21580c706161bc434191670db908760b5821d04c602440a5817302de0a3c0c3827312090a3e0b9816f02e23ef414a8fca84c702ac0b9816f04e6241413e80f311c908760b9816f043a077e13981df0155087e0b6816f1d19087610e8091025605b40b8821f228a1d3437b8e2d0116042a10fc21d01220044095816d02e2100448981870a9607a40458e2d02ba1bc487d91670e961b7434182f0843b007c0a5801102561b0c0558091093e123424d84950a96455c0358833102608740c38401103908760b9848d02de007410f82951fa63f441b9835b1f9e0874416421f891a05bc0b8801d1f863f1c1ad8373105a3f0410ec39b062d052e0b5817302e200448dc814b126e2084095891f03e300440b98171237206fc87d874b110e07c48a2892e83e305cc0b78281111a24020a5c17302e200448dc882102d6247c0ae812b0296221c14682f10e9a1bdc0dfc171002202440b6854b03d2022c716416b842204aa0a5c01102e605c48dc86b7125d04b6048817302e200448dc88211266221c20089010e521b2449b412b80220bcc04881eb042d02ae09680ab12a60f744ab816d02e206fc0b580910ab214d426a8e0481570f74055817302e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c834463989d6062231bc6190d2e02b21aac0851a5d09c60c2800906aa09c428f81868c37036c22b46198bba17d636086748bdb1a5c346862e826f04dc08e45d787f2182a2e9d07706863b222e7c3431cfd101e14781a887cb19ac23f43e3821e04720a2c7a30f3e1e2c3c883e307ca1a140a28406883b0b9c20e45cb854a07a22e3c35504750dbe20d852d06dd0aa615481d28b7f18fc09045b7822e00c22d7c08506d916b616e811c8b4b360c07445a381da03d405a4595a2660a348a342d186960b422c5c0530239161e139906b079516062348133023915ae041811c8abf18d415f92808793178c29f85ad0b5e0f2229fd35d0bc505e625881788a5709fc556867d05062ac2007c00f1a950bae00782ea88bb003c22e42cd801e0b32290c00f11fd147e00785208a0f003c2834515801e1baa285c00f223113f6007878280df003c03744d5801e4daa269c00f1a6d1326007939884f3003c13c44c3801e4c3224fc00f276111fe00793ac88f3003c9d1446d801e3a4a235c00f21bd11a60078d7887ff003c6b343c9801e162a1b1c00f1aad0d5600785b6864b003c94d431f801e4a82148c00f24c109be00787e48497003c8c941bd801e06f20d4c00f03510916007911c844b003c8a1417d801e44520aac00f0d510476007815480870454229813a80773b9c76a837f1d09009e0078d4b0669006e24884890a1d003e08e82910076006c08e804319120ffc0078325004e069463884df069e0e046554027823a010c644826f02fa0ffc125836306ea157c0138c94807700ec08e826f196205f41ff83250496091430881b31aa5010e007811d093e0f24235804307f631941aa8224807704741ff849f079200fc01d8c8900863192137c11d09860c7a007c17d023a0ffc192860d08d218ac00d800f09a6320c255826f0f7e1c4c17a446988d2183434986a10c5e0d546e9811d196205f464d855f0b461602234c60d02fa04741ff8dd3193611a43158b89196232242af85a30a5511a6306817d023a0ffc12586930d42006c31784d3048a4f246a9803f191105f608e846b067605f41fd862b063f0894148c47918c905f619d846d1a821bea08ec47f06760c7c19283ff036200dc125869308d61a841fd860d0c5e04745c4851f096a05f438787b70e760a4412f83ff096a092c24f83c908d2115422b864f01e603ac2e785a10476132223fc49f079211a422a8dfb063e0c941ff81b1006e092c26a88bf0e221b9c23f91350a1511fe125832507fe06c4234849f0792115432783bd049622fc38886e7096e00dc2b5913508fd1356234849f07921154327831f064a0ffc0d880370496384426a84b502fa1c4438786e70f6e173c308801b023a44d46f643bd8b460ef218fc3ff220e11e4261801b044a0c7c66a43ff8a7e18341ff8c6b049614542c3801b023a18ac5c48d1d1a7a345c27e83d5067e4e3229fc6a10b0e006c08e8dd30a7d161e1ff84ed044a32dc23cc49f19820f2218fc4b7049611e40da83430fde02fc25b824b08da09140da8d5d0e161b5418f83a88b030ffc6358c890a5700fc29544d387fe006c269800e8afb07e40f445698912143228acdd31a4d142e1258d6b1c2212dc2b5432587fe343463f846b0ad20fec19d83251b5e14546e683570a1515ae01b81a71ae9142e125801b001e142c6ae4325893e0f245c48043064914566e98dbd0676092c1ea8363036a14522b4cdd31b7a00dc125860d0ad218ac08e8b891b9a36cc6d785a3067e3a3a2b4c0370496127c1e4801b044a09140da8ccb1aa6010c1a18dae87ff0ffc24f83c908d24baa2afccb119360f54644455d851a4d422adc3570a25154624885e68a57092c6449165196114561ab801a8a171b94278c037009a069c034424b8a1609041258dcd1b52095468683ffa3760ffa125c50b0496361c35084f1001e061413b871a89e312ec285824b0a2a361a125c50b0a56092c12484f11b9914fe1ab8d448a57142c6d4451f9962384419f8e328a17142c28f82412375147e1ff850a8a2b18ac5bd450b8a2a147c350800f097618ac939850a8a3f1a840c282770a16145628a8d3d04a2344228ac253049e379a285c71b1b12341c1218d108a07137c287434f8b2245f208ec46b08da0d3c08e44fd8b4616946938db51a0d126e24d8a7c89e345cc68644e1851a1ef226bc59d234d134e0c28e2f035e31aa264c5a10b4616948ca8d96898718ac1ab91b6894308441d4449f8942127c26444a1898611b41d1837106ee0de42508e0b19fa3352250c353093e13241bc84a109a6357a250c4a1093f369c24f44c989a613246f98e4706fe33f466f44d3898611b41a883a28943130c2368bb50941130e234846d09a60d9c26b85970942391c26184c888f30134027847889af165c1bb846d08d2134c1b383711c16130c25044d38b2e134a26ac5a30b4a37e46da8d9089a71a9434d849f0a66075c25044c986fa0ddc6f944a1894233dc1bc8e4689430e0c1bb8cde893f11a4236916b1c3e127c705838319a9127e1be837f19ed12760d981b11dd1126e9918a66893317dc920448b85a64c1222ec5950b0d10de2ef85d7030d10ce96881b719c10ef625b803f07aa0ef2215c443086e2e62211c44323790f7635d857e8633029c18c43cf888a24fa1dac09522b10e8608f864b25e90abe08f864b2566) (ReplayFast.packedGroup 6 0x82c73a48b5a7421d0c1dc8751273a0254459c471116343f422d92ab014e2a82381ca2515d21c0c58448af8b5a059a456d04906ee4112050c4c3014122a6826904907063c8a452c20b033d228e1098299066d228681b837d207d227e0e78186913b341412e489b81de06f2448c89115ca2acc1448afc91332c7457782891579217e9a8885e8343068410244e59d2a139244bc65f112b065413b4893808e11a213dcacb15d209ec55b46f18d2e17e437843b98772277a448c7bb17de0a2c5b8488d9cfa3cb40da8f008ef34194441877910160e040d78fe0911702ec910488987fe061a25ec4bd234d1396835833109ca09da443c571017a0812442d257030d220e4418e7b036e06ac78d48839e5a39f40d78f129103360c94c845690ff3f8c7c4487d8b1648820d3c1a71fad21ee2ac936090f31374287423d903608f243bcd83229d21d615d82c717cd218640484af10c213dc42f4873a6ce0bc489c8c5690e32dac15c8ba090bf217c5e882bf18212086061882116e921be4378bf1058e299a41bcbef09ee2fb2309d2a51639173630988370b9a2ff2437c2c3058229f2436caff058a2882435cc1d1cba2fa2434cbcd057a302a433c2b5058639745f14863a57a4dc45c24861901212bc27b93508c27184c41b402d805a2a0242fd35114e121763f5845890af149463c485382321092424cae924162c22372c69f0dc9210e11e92ff09a51e5e87a879710920dc479344f589ea210a428cab124162af2427c5bd195909fe072827f047114b6360862e8a5314a4296484d971a39745ba484b890a2f02424d0f51e45211e2a6864280bf20f402f48459fde3fc41bc8f1689eb13ec27a8c0c908713d457848418d0e4922365c6c10c85149e16e86ca854b151432f8e890a2908fe1528527047d086e2ff821a907f44840338cac8abf2bfc56c8af90abe288241ec48f090e143a41dc441087e29f22b4c4910ad120e61628bc8906f297454382b914d120d65158b231636035456f44f589f213d45794775892e1dd2403c807106a3e6c1bc8f04906b0dc41ba8f08900f3c1c7cb837f1f51171e222880685f7011417d44f38b76171a125c185049509960ab826485af0b5c27948338d6a47e2418c4451bc108ce0b9823284374bcc10d482f88922a4a413d29d100e2a02378c0110de113862708baf050a2fea18ec9d3158e2bac18e8ae69047208c41382c3058a292a1fec3fd0de50e161c2935323d520b63dd8a3f051629c21b4c36706d2123c010819e904f2ddc1638a6c90472a4c60582c1174120865fe82c714d116f62de91772281207e5868cb315d120761b990548ecb1d9408e481b81ca047240cc003102f205c1be837f19e5205e731838119cd20566e280030702331a10ec0110439204e5108aff058a2b92408c87f110609ec445480f94e20a14529480b9d720e04761480990162022141cad7158a0a0c570480d901a203c5bb82bb1799203e66782c116d520365368ccf14bd202e97d82c5056e2b8a404ca2f263e287a403c44b089e3122400c67b060a115a3fecb1f14522bbc162840887bf4cbc33e426984d22d92014c02907bd1fd615b8bd88de3074437847ef853a1bea3f2c7e51d0a0dcc74547e587020dd477547e18106074a3eaca4116e20b145c247d182964bea3e5c443088a29ca3e4cbe520911806300815481ab0afc06a47c58d8619e23e1c08506d11efe2c5819e8f7b103422a47bb850e0a3433e47b78c821bea3c6c78d0c6d1ece8b391f08f5f00640f947ad8f5a06c40d58f648f5b3a440d28ea28f331e643d68f9103623b3a3d6c1b3036e3a423ccd03d1efa06d475b47958f2a3b3c0d58fe88f2b06dc0d68ea28f2700243c981ab034a319a3c9c00918f6069c684478d853617ec05644378ac2158c21b82fc8f0f06140ce824b8012092a3c1c2eb0db11de67ec81af1d711dce57f8af9088e288220fc119083d1dc67c78ecd036a42122e3c2a701ca08fa08bc2b1022e171c15645e38982178a325c64b25691d9608c85ae8ebb111c53a47599d7e417c0da8f828eab112c5144751888a10f4512474d95de2c7456e8a290d724db23a5c64508b90f865578ab5157a2a641f08aba8e8f1814275427f85b604720b3c27f02cd007e008801f0ce9018e01b80628e8728b450d8283143d1cee24284910bc51cd676e8efd07aa3bba399cae5241e2be2397cae524162be208dd34d02351c863908f5e8e5b2acc572827b15911ca658f920f15e911e62f68e9b08f11c861bd90ec8a5740fc7908381206d059e295867d051a059a386cad515ea0a0c5924703888a3972380c059021d1bee36186748de7197c13a46f18a66061a31acadd0c6a2c7a377c6b50c3912ce25984b723323ee2375c07d07311a6e07a822a844b0b6c0aa82250d351b9634b85330cbd127e24f918c8db735f494f46d9801e0cda367c58b033511b6125846c8c37011487f861a8d97197c0aa46a18d423a0c1a18f488d5317fc056446b8d8211aa352c24b03411a8679e8f4306823a0234dc645030d18063008605030d1a4e1a183412122425c1e990928d1738dc0344683803e0bf2219c611086519de18f918c8cc7311c62784471509198654b843f1521197e3038603030d14b629681548b9f3ce42e78f328cbb184483a465b871e45a232cd0bb224a3b7419e8ee28c870a3c31745d380ba)) (q (ReplayFast.packedGroup 6 0x190c1fc85c108be157c060830920de0b5e22485c7145d08ce1088169044a084c00880f30b3a01743c6880900f631b410583f707f202ec07fc5d301fe0e3c22f840881ff2024394823316222b7456789db0c6a0bfc5818aa51452041c2fb80ff02ba1acc16b42258b2e1674109801100ba1e3407986c718da0fdc1fc845f074a0abc11285ed0bf2465c2bc869b063a136c02c4225802210dc3638c6d0c46177c38d822518ea0ccc136439f84663b2c5888b1507622c22199c32f0d350c76964838f08f108ce907831c84633b9485e9097068242ba0b4c59d1d1a078c2ce8e8d01e6017403d8ead0c6e0784451888281bf06b40db8ea88183084c51289d916122c3c9178ada81771cb407988e480f7165c03d409985ce109203dc05d0b3a0c041fc807b0426026439785a7004902662ce877900f70784045805d0c1a084c008821107f2167474688db018203cc04c8133042a0e9405d8851023a01ec46e40c183ae084c060863701a7174486e40c1818223944048d8308b21c643e4405d842600442ba859d00ba084407980d302ce0b7413982770d1e1a5c34f86030c0e03ac07884d304c6044c19292990ff223a40eb81d50466128c746804b01760e9488b833b0f8232447bb87110e161b9c36a80691dd21a8c27f84d11d4d034e2cb80d300ba037c8b981690086468c33d869d026a047426d91d482d3034c454805d084e167406980df0ef203cc10881d510a211546c1852b10ce230a06fc0d300ba037c02181e91a46475206fc59d1d1a034c02e80f3042217944288169190a4194397904f06863b12069c1e500ba1674069813901e6037c04c86c322ae0e7c40e40df8bca037c111cc85044619f206fd067209e0df4831407781d603c409a80b502390176199859d00ba037c108854b06761b0c03b821300220e942b288a90cf249b433d827702ce1ec42f082308667037c19d83330b3a017406f82110a960cec361807704260e9427285870a221a8404a83b91d1a115c31cd17306091446109805d01be0cec1d286c30aca0e3c28883fa8b0f01e43a1451187de0fac22b863f02a21092272c4e500490d9e270881e845f05340a9878281bf0174361801101be0c04117854b175a224483582770c0e335c28888ea84630e3c31c422f8b2e08ba113cd830462445c113422f80ba1b0c1cd830101be01dc1b384570c7e0c14117816704e609dc30185870d3e179c26381e9222e191c6a18424845f167402e86c300ee037c180839b06ce082c22b8305042608bc45a85cfa2e63a321b3c6790c7e18f41b3422f84b209ca113c11f0fd608bc32540df81be0c0402e80770426152c10588a923aa109c397839b11961c0c22b84131eb222c408d8227145202544ed411b943e02544e940df8b3a01dc2cb877880bb165c02e4079901e0a341408a5680bb22b406f807904160844109833b00ee167402e880b0af2046c04a87810d41046e4048743145e287c41582c31431017602e85d30b9e0e3c87540df915a084403b801111ca117c1cd834b0f62445c3fe81e91012037c08d48ad80f2167403b88831d5a228e1c1838108be3b640d58ff08b4f0e94272c38f23a9017619d87290ba6017427293a107721d0c9ce920f088e2a742d38ae691433d3c1b98f428ffb1ff47c988ac8ffb3ccc22f8f9281bf053406f808500b20114018407980ee117c45440778b2e01dc3618079042619e434e88ee80ef078403c859d04223a3410588a111461634109829711da1ff491580770731228e10988a324560b7426148a184261674108807911420b6c477c4c3245522860698809114240ea451c213073622d23fec213071e1ff483582770c0e228a3fec7fd0e1a1d0c1dc840922920b140538a9c91db084c1d2407983ca084c915807700f21744159808b023a4c3c86e869d00f6078412e88ed08be115c2ec83a5084a4b1c1cc48b191621d32476c3f508be115c36183050c7e15bc21247018e0204ea44fc6b70c291fe6148889f0ff101fe03f811c91d7062433a4027801e047401380b7006123a6007811d00fe00c2473c65f04ed239657288130ee63be22b5c07f0ad522162d182048ff30a444424333a0d60fea198c6590d420e0c1c087f8824b0cc4199848f1945034e0f08e8c804b0094069812491c70fb42834701a1c21c021b3c3670f6123862b0836291bf0e4c08e48dd9a1209246c248dba06e3f5c75b903d1efa13446ec925b23811a0e23f93aa8ac300442b085630d051bee2f686fa8de30d644c345f984261b1c31785f90bda07840eb84cb113a1bc494c829691b34714833865720c11bc62fd86f091af14a48a748d587023b62375c0770dd503564ed89bf13c203544e848d381764ce2437c9c9269227123eac86f0fa9202e4e989bf058a27820b5c80b1cf9009682580251d7105a64698e8d04160844109808b073622c44ed8b1d154a2bbc35c816902d522c69058af313a622c404b48d3919607a2468c0810239233e06a8aaa919b2c7c9058af4915322a4466837f07024182466cf2f06fa3caa465d1d50736445a464d2991b064d3208dcd8302360ac2463cf931e6622b6839838320dd207646388ad06fa2072463d04d20c20dc482b48c595d2397458448c395622b5c15e8af4887710ec62948c1a32e0ab411782b1006222f60a68058917700842da48b9a0963ae40da8f7e916f) (ReplayFast.packedGroup 6 0x2122119cca1046506fe28691a70ad2137402c81be8ecb0b7c72b85870b460fd41b3811d0796112c08187650ee2153425c845f0b491dc616f85a3023a395c0ec87711d1a16941008ca109351dc68d392e711091d969d0937d0772079e35d81e68e9715142a6889705d115c62b883a88e8f09441278fb31f420dfc787474382be4b12394d05d20751c9613c824f06bd1c6672b877508be00a48c8835e8e2f44b49418f590ee905de13c8c9102ee1c4437380690a23144438b47159d8a3ae41ea8ebc877b3c047988f23077a3ca22bbc6b50aed1c2e146828513f51c0e02284688df7197c293820104ed1bd62a685450022197c0f1932b05d2225410b45fb8dc2261c2fd457580220d1c2ba83a8896b00bc9a0412d896a04b47d084a71f391326332866b0991198e2558d468997081c14844a38946132a15ec875152e0af4531443b8876316a330c6630cc211042268c5a8db32a6c08688cf142d1b5604a8a1688733b645c18e98886310c460d843914e910c6218844b14ed1b16516809513bd1ace09d8f4d0fc11a8e40488610abe1692341c44b087a29e2339c643214d1946905864a8bb3199433585d90b9d19360c2800911350f1e5b38b71056e2902016c6c5078e00b2325cac126c615645a284f71539191e15a8a1c85772dd45e582bb14d1190e8498a591db118d605983a28a93157c28881b504f1126e32883a884d32c3c5848ae9246e2892040c0811a5d052e24d854910720a4c15f849a805309a451e814b005117ee73a819b09c6014c1cc4269829609a451e4575816e0e621aec57502a902de05b835c8323201c648819089fb0ad452d402f8d2200ba268c81b09f904360868a28844b1ebc1124191900e12d42418f77108a068c38484d10da21c5433981911da504364ed8b1b154a043458e45f9a23636922fbc6711aed177e19587468b9f092c17445bf98f2237a2ddc209075916e681783751e3d16be25c88788b4f04d408e4575849615ca152c2dd0a9a0a922b0c39f042d0a9e2dd9298847b0474153823c896b04b425a84ab215d150e2e688270ae909e62a182790ac1169638b8543036a14822bcc887042d15d63b88f8f090641ba2afd0d30abd15867cc8fa08abf42941e990ae8a931fd45f845439f663eb47cd4521a1ae429c1ea90cc86bf0d7c84445119de23b5c1e98ede8843447c21044ff972610b45c544e5a7022ff415a8bdc89972e342228a4488f3081410b42c388f221a416182b517c500b6362802c88f321c45bb40e99b0603a423c44a3887a112c5254479855a0aac2dc917688b30c249b18b7109ee449a21bc4f70af510ae8538f5706ea430a204c4f722a50f1e218844b15150bfe98582fe8467085c11983a8873f221c1d443339e9a443a18ec42b087a2e8217fc19d0d9e13cc1254291957e2af44e68a9904ff1564432427987ae0f447d740c5812a0312136c0e91ab24502131c5250b5d08ee13f823a84870cec1d64233910e1b844c3423185be0ea41128986845f169497242258a4a0e4c3b241cf85d6061a0bcc375070243220b4c19304f1045e11493050d2e0ab205dc19d0496190405d40c1890a123c248910f0de502ee0c28009033a066c367824b0042008c2df407b8dea3b741c18e8080bb06c40db8fb0804f009c2a5805d0b3a009c37d805d18da03042ce83f9060201ec2e7872d04f6073c2ce807b0602017463680c107f2009c2b081170baa08e42e7872d0bb6188c1fb821300220b340d4863f0cce0f1c136816922e602ea0b4c011074a03c4197839707c502ee13d80bb01fe090c12783091ef103fe5578a19056e2ac205dc213073e0e3c20440278b1a167410880c100f601743638c6d0022009c2a185490c860fe45ac917308fe3a3400180bb061209ea013c59d00ba1b1c1fc83f70422045c060807b18da009c964852101fe05a40f08179046608bc1128659046219541288ac2845f167402e85ed0d8e18bc1fc83f70ba60c741179187081108ce02e8c6d00f61674060811704220fe40bc83f70f2a3ab411282310caa09445b1828116f90896363862f0bda0c7411791870f6105e605d88630f2905a67468f75155e2ac45618abd0572483a07fc59d00ba0fe41fb820b0422045c060807b18da084c0bc80ff1d1a1e540f08a3d10de025444140278b3a017436383f907ee082c1088117018201ec636801122e63a3405d827b01fe03ac0788169004e073e1848002804f2c9c23f82cd0bd219342428115004d05a62e9861f1186093c39240ff84261f4407f41178b3a017408b856102d20eda08bc0c10b3a01743638c6d0022045c08982250522073c1318b590bf618ba112c6991c4a0bf20e7c05d0b3a0fe41fb811702260844060807b0d8e31b400881cf1d1a089431784cb0bf61fe2112c27b0e5a0a4416d86230bd244fc24286d90ba6187c1278abb15622ab455e8ab9028249bc0ed41cf85b61a0c0ea85ed2531045e2ce82db018201743638011022e150c2a48643051e1d2c5ac41178b1a045a0bcc72d0faa1e5208bc2db0182167402e86c718da00440bc85ed022e07540e784cb0c8505e62ce805d0d8e0fe410882db018201ec636860d0aea188c341913f1d1a129422c872d04f61c6418490a920de3e6c7f890a7049e05e42688e2882d3188c1b140c1844a0044079859d042205a402e86c70f1a202411985430a92))) (q (q (ReplayFast.packedGroup 6 0x1a8c0b383670462161c9be8181061219a415087a30ed21e1404483d90cb20ebc29e8d450e1a1a3c30288ea85ff084c28980cf01a2083c8f2838d05fe2eb43978e8d0f2606842fd83459942047217fd1e50426144c10782ff1d1a1b8430f8025036206cc1b383091db50bfe1c683fb00224794067820f0412084c351816706ce08c42c3937d01ea0c24334939d05421aec00187a30e461da43c285c107b202241d78d450bbe1a3c34b869f085e0bfc46084d08113083c118836702ce033c068821306360cb41c7869b01120a0c8e684f506891a8e289843b1f4a2122234c04504ae11a211ec23d04521aa434ec14b0f3108f616e913b2722067c248823d08d61f543cc469189f621aa13ecb5f050e09f45d744fb976e0a045f44425975a109427d84f905022f1220ac0491d1a067424283108553105422b40838106054429782a8887713d406a843a8d0b1f840f4448d892a123428744939612289458584931545088611091208cef0d449214669887a1d5232ec551033d193e336866702a1018e288806304f112ce259917082df40e482083d5206d015e0b780570061190e3ce8dc88c770d9c46245df84ba3dd42ef461387ee0fe417e86da80bb01743ac460b915232848ea45df82ce214220dc41b06d917661c186428b9f14f443d45b7a0d631b41fd41ab8cee4bfc24f40df81be3bcc0d58ffa8aa312142a845a5909e44822c0c45f2565158688b87b08abf0b4c13b454ba65a299a2a4c4130f85150e27f876304aa1f02290cd7d040a221c98d44ff8e423cea265c4b51e863d741be8f56896b12d4856837f21a912d61c18381214d128e09e88a102f30dec0bc449b9e72422c1c0907082f305e484e44598dca09d206ac0d52416109627a883681ab116421280d488b313ec27b8c2a8877482c30944398d3a19d2217c11d103608fa212c4f91859107621288bd10a50f2655891bd15790ef63588476873f057c45943879dba3b541bd8e80839f147c0e7438581e6117a1aec51f06b90dbe230846508ce30d217cc2f911cd00ee1ba803a864719ac332854509821bcc47385b30b9d0c761fc85e4806700cc4044317855631d42db42a3820e0a8a17cc2530de50b8e07580fe85af0b5c5c6844917410b5e21e844317250a462af8520806748e42ae87ca805f165c1fc802f03b200cc6bb82f30522158202ec05d1de606cc74c402f805e13040ec83f90bce17942a582f30cd6085c16f847f04021582017c597005d034e39480d304a2093c7d9402f87f200ba034caaf15860ae4558400d801a01a215dcd77279e18a4311851e83e70c740f942a78a8a19bc423429182de176213fd117119108fe041823e84e315b42ef426d810a0dba0e0c6850381098e35d928a84bf0be418b425382e609c211bc0410b0108d625d83c884670b8c191401f8d82007a118cbc3274108962a985550e0d07ce27f8b8c837f2c642178b1c832306445488a97085a2a320dec10f0275064621d8447085e31520b4c0e102d105de80d904e82d344b41538236824f1974838410195462c1c5858b0102022ba2090c34b130d046e13188d103e50436192910e806700bc0798032805f078c01740ff830a00240de402f806600bc3ba80ff109614d40ec810d22b6081c347868d024e0a4494c910f04ea0674746410d83ca00cc72b810d023604ec08a82630f2d046e10b807785be01da086c1e503b200cc01787750022043419990e1042e059c0b4924e821b03ac0788135042e02d445740ff80223dd488780e1225a03c408985ad016e0ea206acc5724163032069cf8f04a64222017c0330da6151407880eb016a0b7c03b811d005e43cc24d40339cae14d401982070236043407f81270eea212c06981e303ca076416c833b0022117c06a84cb1a72360c8968a8f04be1ca41d4834b07120fd489d9191044a067c3928190823703fc093884b01a6078c01982072276067c74640d38066395c69680ff024e1dd40f1825d01c20904019833b08be456c34883f5231a046c0698549104d034e2d280d28237076401982070a6a03541588d83029a098c24d40d5821a035441a827f0db103fe179803281a710e402e875881730d341cc403383c600cc093845f0eea05dc72b83f52322034c05c821681a71e644118821253a169205cc177006607641fa80b905ba09a41cf82d703fe080438c811d093635641314033842e153405c80110a8a0b740bb8e570de6239c3a580e104da034c8d381950c7608d407c812d003200cc37d81ff0d5619bc08e8121083a0d6407f811b03431d6445c837f1119046e19d884904f21c547bb834b0e221b9c89a90511e4a0dfc82140ff8a6a03fc3dd882d0f3208343a3880d26260aec2518459070903fe44c939d0ea211c43d0876d070e046c362920f051203fa05cc1a10172085a0d0c17702ce1dd422f8127225a3dd442884a30eb102e616f8177227607640df8f75252e038489680b90e2e2204248814d005e06820dfc167094621441ab87591d1a19bc33486a482ef085c12e8e5702ee08b411486f5024e117c19d83f52322150c351835f0f320b5a0bbc25d05be168c1fa811d09e605dc42587750d9a182c2b8815482ef097416f85a3023a13cc07a80a107ea0f2c3b280e10482395c19d80110c9e15341de81bf03b208cc25a88850dc208c4025817711720dfc3ac417782ee) (ReplayFast.packedGroup 6 0xcec1ab835101620344004800305be084c05f88170a6a078c3c98247092619a464e88031a5102c606880330002117c22b842706a2000c1ce82db0d2a053c16e82df05b20fd41fc821305fa1e4c31d80b10a6a17dc2ef83cb0c86161c118937d0506473432540b183d20c1488b8b9101b5000601983510001022628881b104f100060688033073a0d5c05880bb02a20004067811d06aa00ee0d0880703660122000c1510a6a02ec058803304120e741a583570676084c05f80cf092604741aa8669100e022464884b7100e3ddc38886e7000200ea0a8c0bb016200cc1ce8150817702c40198209073a0d5c008821308ae117c31f816f1d1a05f42a6866f0a8a092c05d857305f105f60198357016205bc067839d03d2445c08e860b093a1f020b7c0cf0066115c22f863f084e08241ce834b041e00441fa83f90426066429a81d90a9a17dc440866f0a8a124c0be811d0356215c0b781a301ea0a9405d841c8347059c42183fc82df05bc9bf865126f5066605880cf00660e741ab833b017e07a42529117023a182c3e084ff05ea1c443738001024f1f941c340b1842600cc1fc820f06ae02c409381e3041207548b980cf02fa0fd41ce867b0d9a06ac454870304ae04743d8826d055a0bfc1ec4127816200cc1ab820f00220fe422b845f019e078c0ea8703030204748b982570206104c207830508b21aac3058079178613849808127070205e40db8386824f04f40db8734816300cc1ce8357041e0fe405880cf03c60754381811d22e6095c33d860b0f6209b415688091f26049c330906e816300cc104839d0696083c00883f507f2084c21384570332060411380cf03c6075408e82570fe61a6c20980b108b2061431d860b0b0e4df41418231054247343cf8ae70f662a720ccc0cf0e0505b60df8a2c82a315840f440dfa35e1bba01dc03b1d0d02263398f9a80df18a4311851f031a0aec2b68665059901262159331034500ce1098209041e033c019804900220224037845708be18fc360815101be02ec0cc85ac82a31b04315862502a2080c3c94151907a1b040aa83ff1fee007a06fc6c104423a348b9867480df084c104820f0066012404483a307ee033c06880df05ba01bc8e88c6d0bfe16b41e584691afa0aa411e40df842608241078033009202241d183f7019e03440b682eb0d06037c00d883d0c56189431682a72322078c0ea8fff23760d7c3d8867b04ae052c0a882aa81bf083c1758683041205b41fb805d01be078c70b81850336067427185fb26520024010858b091e1244273815106da4644314811f02960d7a175ca75183a111434840df9d1a078c45484fb0d06037a0b6d1e30829022657c8ae514422a7c57d8733273a0b042ac887b1062204c559853509da18da024c21300660e8c1fb80cf01a2082404482dd00de474463685ff0b5a47941e584691afa066402482a900ba009430f816d0d410ba60d981b11db50aa641e862d2442106c1c682eb0042172c34c93348333117c154846b27223a2489d40498426082401983f7011231b46be80cf05ba474423491e50b5a0e8c068833708360122044c2130066033c068820f0412479404480110332115c22f86c10c7e02ec17482fd83c618e2174c6c104261e4c746811d07fe006c2858ca105d23a248ea87c104fa06c40d283091d4906661d191e5054e078c0ea91730f620e3c17e883d0c4a18b4175819885fb19ec96485ed0d42174c23482ad096a13e425742a787461e4c08e82a7107a189431682eb0f6216bc20d42eb87220542153ce8d00ba06840cd819d068a44ec27380ad1095020e04181e88113083c067803304260e8c8f280d10112078c0ea9173054e115c22f86c106090a9e8b987b10cf60e3c1c882eb22e6174c2f692c9101211a415640898426082401980cf07464794068808905fa14d424980110612000c08e841b054e012220dc83d0c4a18b47fb838d82a20e6217ec0890426083c01980cf07464794068833708ae117c31f86c10c320bf4315830485fb0094350865910220e04001811d08260e6413582fc866f084c10480330746033c06887b107220124175c83d0c4a18b40a88199903204720a8c08508360542024c61f00921a82044c2130412083c01983a323ca0fdc06880bf1afa0e3c04485350b5e124c00883090cd20664153c45f044319c41534199908a201c76c8663214d02268ea87b108ae117c31f86c10c3244ec13d83370612000c1754049842602fc024853509260c243348672809319641c080888067033c068820f0412012416e85ad23ca00cc1c683fb0b6e44843048e7508d20fc411085a5081e047c20c83991d12052c0cc873287b3126c7c981b71d8d066600882dd0426144c1078e8d00ba10c43f9811f0342224407a8681045606641a282e90d390d1603d81b7036212d478540338092479406785ad05ba084c289820f04120e341fd85b72242182473a846907e2009411085a5081e047c20c83990ba63a24019805d10110bfe43082910b9905b60d881b306fe3b6a044c6590bb212d2024c2130a26034410782ff0092078c0448bad0e5e0354832408985fe078c02482130a26033c068820f074602240b680250d421964212838102f212d4001834482db084c28986e1071e220c878842502f23ab2044c213041e0bfc02481e322e60e8c1fd816d0a26)) (q (ReplayFast.packedGroup 6 0x332154c1b101a909e60278cb925a107be0f78d0e8137026c3004137830a002414c8053026d01566be888700aa14820bbc27902ee418a13cc27920b20f548244279a0360f4c823421d84f20aaa0a9c6a705b200040a98009030a0874153c677004d0a860008216820318ac080428383ae3d3410381d284f72364820903b0ca640fa13cc2db029a044c381417d898205f4264426d80020e9a0b4c11302d20aaa123c00107f20044075811305b6047407880b70749070e28e91d8823304641e6411b99ae197a005c00b0096070c0f5819e81b70ec42148145239d02fe01785dd023618da050c63d24d1008600080a08027004c7ea82791ef600840d290148043008481a80bf01a2091a05fc0db1e3e02fc813802104f5036e05f9027004240d406d8373205d036e0109035017e409c1be82b3206102fe05f8f1f01b640a40a1c3472485036e05f8f1f22160a0a05fceb5004240d41bd902f0256036c814402180423ad405f921e81b709e47bd827d171240ca05fc2791ef60d1c1a9902904fa40ca010c02103ca3c7a010d027054240cc01080bf06ae02c2010c2a120663ad404581430e221b9c13685b920521b5c01080da8543050c38886e700263f5413c8f7b1d6a0d0c2784143854240cc13c8f7b054e3c7c87c90350286409c1a9921e854f0a8481982791ef6442c0a19026854309e47bd8dd91d6909b6027833f2771004e150903309be004c1058209054e40d41368b89204d0a9e0179382854309e47bd8eb5036a004c0fc900503d608246ec87090e3e1f6c81782a1054e40d4017825d1eea2aca153ceb5002607e480281eb04f23dec6ec87090e3e1f6c81782a1036a12ac28d81c300160352152c07d0dad0a861a18341204e04ac81440139cea40a40098283a06609e47bd8eb504fb12ac0da92f08027004c78f81e5206a137c0ce91d10b3a12f413690268027137c0ce8013206a47441a7427b870240d213cc1e3206a078412342719cc2009a136c01306fa0dcc78f90310f5240ba123c0131e3d08f62058d22846b12ec3158203278d062e0aa82cd24e2062a094d207230103de0138216813f395c883809e81df07c498e40cf8b660964086409fa5de19ec730867703d232f48f69359090e027402385eb019e0edc94a80e10ae9027633d85a721d210e202bc0f703ca03dc2ce809d013e04a45ae813926e608d402b84bb234e0bcc1d48011016e087202bc0ef00ad08d600886210d820eb41d482d504d6055210ec1d708f107f6347838a825303dc09c867a8237004408d40f7800203dc25f84b90b3a12ec0fe8129047907f607b85090b3a05ba07bc59d043a08d400081e903fa143426e82f3042e07ec0e480f7047b45340f48d23047903de286805701ee03bc186423d85e6085c4c383a8846b16740fe85130443000401741fd8b3a07f4000802f0a0616bc5ae8221034703c40d141fd8d9200042ce821d16ba07a400881fc844f09f413d41fd842e072c0fe84070a0a0eb2110c02f00bd087607991ba840719b4333847f111106fe05b811c8357234c1d341a380221c020ccc887075505f636184bb0cca15042c183e5111105be00083ac82a30d6c902414f829e1aec91d414f96361ad458e4129869a144a08dc2d50be9043e39f8dda820312ec29f40db89ba0d3468940d5806e461203fc0f101d605c4018810f00fd033647683a2817718ac1ab8234816716742ad40b18b2e0eb2055c987073205340f7846c813709c4173408387a63b2a037c5110d260a42031c157012a04a2024ced120ea0d0c846403b9e7a423c1bd90948003018c00080f30426012404e803a809318ac02b403b8076018c8b9910700061e4c00080f305ba0b64123804902ce09ec1fc83090e59018e00080f101e600ec16d82dd00c6466c5c4879306ae000c94b8ab306122ada031c00101e600ec16e82d92592059c6e08dc9094e0274024c03b001231ec00080f3017e351c684859b03c6205201dc0010076026c079804880bf144c41e848d09723fdc02f828f0a2900ee06782130076018c41e800101e603c407591bb023a0c94088830d0a1e12e4058406386ae00ea02bc56924d5012607580cc8077034401d9359000203ac07880b30076033c08e811100ae018c8b98e8d01e60c947218273022a4b3c05582130412083c02486290c4600441d1839500de020a024c21302ce2124024904b20be0f4482d40b380c6000407580f1007602ac06780110e02000407580f3064a390c08e80f10156084c10480b323a2188c314819d09c6123c1c683a2816700442f28551033a09d4191926c815708742d34063800203c4079803b0426018c1d180b31a420c940888011042a0cb44698b39015617ea031c0010076035407980bf019e04741928111022a004410a84d5009602ec6be865b0b6e1ec40f1812d1d1a4a5c0318ab681ab084c31a85a68177000407880f30076084c067811d0b4e004438080ab0c260fea055c11521e6046c69184872445012606a843b0e5d00ee1fc800101e602ec1a8839d019e000419d8325023a169c008800101e2043c025811522d203cc104820f01b6053c29a80490f2e00ec403824f07c1012610980bf0f3204043cb880700922264055843d1d99053e00091690f61036e0f187b0819b087411b40bb819a08da058c2090d0900ce1e3854b058213f2000c0010066) (q (ReplayFast.packedGroup 6 0x2740d9803707ae0f547328ce91c9a078469582510e121b44190837308663882128d17b1bb9050e015806703660aa412881e106fe0dbc1be837b036600dc2318461052e048c6f1865704aa11440a18c9686df019c154813904a207841bf81b3006e39946ee917b04aa1c245c1877b067e102c9de81b308d20df41b744698366399472683730867049471c440b836638841be8e2a86ff06cc695837d1a690aa604e8cd3006e06cc70480671bfa0ddc6f886530056118c23082a908a2048c14b42a9806e06cc704809d19a604e43cd871303c20aa209ccc8700ce04e464f436f9cb20dbc1bd4139836604e21bdc3711c890a560f08d30805700ac068809d18c500ae033809d00560a52154d3bf1a2900ae04e8037055200ac1eb80d119d100ae01c803706e60df471c82ad1c420cfc190912b00550aa604e81b301a233d214ac0d119a5094604e81b319ea0df4674423d993e04e61be8ca880cf019c074c04102720082033c09d19a602740338ce3013a333401b83d5277a1dec3eb809d036633d42568655271609446644067813a019c1548cdc80cf0274666846308c2102c11e8067197e03a4661829517bd0aa604e81b306e633d204ec2a9013a47941bf843308d20dec6f84469819a0e4c650811c88670e04154441188ce11946aa437fa3ca0dfc15483811bf910361bd83811be10dfe1c182a9813a06cc15493591c110dbe1f5838f06dd0aa60d982a91c560dd41568e44855306cc154833f19510aa60d9803d006e02741ba87571c8a3964154835386fe3992154c46308c2102c614409d83660aa41a88e0906ae027473642a986a20d5c15483811c050aa604e8c87006e12b4232834b1bd610cc6d6409d86960d4c01b8375007a06cc1c08e451c560aa41eb8e650816136c22a809d08ad0d4e19d8037007a1d5c0d983811cb10b9e7018341190d02ae1bf8e388137101c04d841105ce103427480aa824b0d2c1f5812485530cf4015912b259906ce00082d882871c4c3cd412b825631a40db8d30825706cc0d88ca481630cf49664037825639dc00080b1195e00dc1a58e30806f0aa473981431a7606d401b833b259a1d9c3748ad28553050c69d833b06a60d346578e0f1c6212dc02782a91b95050e09581e31ced04ae0958d3b0286078467d4143825634ec1c08e611c1d04ae657812b1c1e050c38486d1064238c41b982ad1c910c862338465009e0cfc1904143995e00dc2588f770362372a095ccaf006e12c40958cfb221639cc0da8d03221639cc23386d119f2050c718412b82562e24739412b995e119c6ec87090da233e41bd8e3102563922101d3b30ffe00449e384bb24d61364101445d840e385a0bcc39d005d02ae65680aa827b127409381b702f204f221dc4e516ea2da415c8b9284fb3bdc7d9827d217110e60ae906c886302d408e430186022a8c5a484311682482c9078281050e2cd459485ff260a03cc51944318d920c061808b41042210e2180cb49241610e42188301168110e621c82a0886310c45a642338d02045c119930488732d245a582f3169e110c5a68aa309ee00044f2853d0a2d10c61468aa2885f2e3c6c08c4a82fb00440be4187a4da13ac0c3429f820e0a7a216c597074e07642bc832384220eb2004c0090645061e0048186861b002418642b380120aca04dc009013505f6004817c80430024010442b801215aa0c5c0090315080e0048202846b002411a40bb801202ea1aec00906b902ae00480aa80ff002403f405f8012017a212c009112510760048702839f00240e7441b80121efa15dc00905750b7600482dc882b00242df44138012235a207c0090a51101e00486008807002436743e580120f921ffc0090b15003e004800e87df002422e42cd80120b321f1c0090a0d0f8600484d287b3002426143cd801211fa1e3c00924950eae00483fe863f002418f426f801209ba0d4c00903510916004824482ab00240aa411d801204721d2c0090d8618fc1ff43a3987e31345fc8a6115050e5612c9102871b0e6406641bf801203ac0788135037d0e2e004850a870f00241f14125871e0492124c24922510cce199910286db00042ce835707590d6e97e81e886ab21dc0f443138ace15c216fc0090ce20aea13cc3eb055a0cdc2f6852d1a31002613c82df0626002213cc047001101c6038827885bf0d4400442d9805e02c2004c0010012061416f82d901ed0d3e5d5887c866f0d241a58337068b0fec6be802705fd0cde1a580cd072a0fbc19b8397069200041d6924b18ba009a19bc64f1a3d0c8e1fd80cd05fe1594166424b8cce19b4125430d89820744166430587d615ba0fbc55903ed09fe35a846e830f061c0c4851f0cf108de0709103221e09fc05b810c82e305c41b9837b000647947a14003808205c41b98677046e04e40018020846f05c41bd837306ee429c33b8f5682f305c41bd837302f23e740f08f4282f305c41bd86771cc23c2a0b8c1711e9e14d48f2817882e319dc84e837d218604e40208e3d0041054e0a9823681df05c407742ff87f205ba086c0f3021908fe029874881cb039411f42f982c200043a142f580222302131c15f04c50bae8a2887285bb238c24f40c1892a030216dc633085a100a0dec01103790b5616a86b70d722faa16acc2d0d7e2fba159c7310816125c26d831f07990ab61a582ab871e) (ReplayFast.packedGroup 6 0x19c0018df700120784692803f06421d9c3749135036236ea001c067001200ac0018c87006e1d9c38981e11a2a376470180738c5602ca00bc21f002d01c602b80ba800701c40408241000601cc15487670e260262039c00306ae118457c40038056000c0388081048201cc974846308c201d41ab8d3f0ab60e94614407580e201d46e14073801200ac3158dc305521d9c38980730133002445f8294810301c4001802b0b62179c3158dc3055232943b380390dd244d403ac00900e707840954071800600ac2d884ed0952133c05886d10f7201c42f3804f0c1a14040958d0b238231f2038c071048202c43b3871300e631a46308c7c80e7090405887670e2635740388009011603a4695837d278234d2038c25b0055013e0f080088007013c01584bb09820024736800306fa0acc72f404f805613042438009009e01c4722914f22ba106409c407180120dc40748e64809f00241b9837d009e03a471c404f81621d9c374802b098e130400482b31a5600fc898823c800b0024015860f000900f6258817e800b00141d7831b001203a401e82550efa1d7c643802b08ce1194027803725a20c9c19d8e03099a34fa01ec02b08c611942308d8f0e3633c465692b318a1001600283d1075e00f40388254807b0c6c004802b08ce118c232804101d2366c0b9871b01c233c40678cad256602dc6194005800a1d4c368803c800b00ac231846500e209541e083bf000a11f42d0830f067a0cfc63b8ca504b22a52038c77d0ebe00f6208832118de00f4652833d055100f601584bb06ae18ac8da4019805618ac2c7817d0201005e1f68154801301cc04d800906ea0e0472280170442033200bc009003200ac04d807306ea0e0472286711a3e117c01e807102f2005a038c0110982049404c832b03dd00f62318461187a1194628807307ea0c24614401980e6026c1ba80aa801300240f6802b0a4a01c426080190b624644967841708320044203839101010066015852500e2002400c8179007901c6260866b0b26153a01ec0730056002400c8391002e149426082510cca0044203401788ca118400b8c268033149426085f910b5002665081390056322c004809b00e600f417b846708ca118488b809d019a25ec1c0822106ae38ac72c8da11afe39b465480dd00e1005e2328461061230e2004c09b0056118c232846102e61c6c2d9825919e2002400b8c8b046e00642da8075031a0e441c7839d195a314450a80951512114c16685e4831b15241b5911724ad01d6066802b19161194230838f195a309a00bc02b0e3633c4004846308ca005c0c692b303ba01d4612418d831a00aa00bc02b0e3616cc67887b5002d07b6039809b07020d4a00bc46308ca118495981dd071e07b2004c235005601cc183800919e209642d9871b0486005c00c82490bfe09b42f486410d8211ac207839106d509b601584c1097639b41a18ca884930cec12c85b316f649ac2a884c11a261962121c2590b660cca11ac0730702026a0f6ccad18a10776233846308c230da067c0cf0729063612c85bd019a04e61c9811c80eb0e3c656400984b216cc38d8173191608dc00c85b5066e0cec656800880e701d4039802b06764f2203ac073013601d46fe81ed1c0607746fe859d00560cec00882490976149409c92e30c4e063433283aa83db01d46fe80730676026c64383411bd60aac0eec3791be101d601580751c12130433882350eea07b49a0852303b908d603a85971c11077633882cd0bc501d604d807300ea1034643802b00220cec0ee8e030b1216641e68235091e34fa0eec341055a37aa03ac001048601ce04d8075013a01ca03ac09b005601cc1a48dfd00ea0774124c3831c1107762cb802b00e60d246fe83791be20e3c136407581360d2c039c02b00e6441c6f540738056019c15d84bb03ba1d9c38980751c1201cc2c78df10a4a4b8c0f686650cd600441d583bb278617e41c883e483bb00dc643407580ce321c033802b22e634542588e6b036236b2039c02b0ec21dac3b3871308ce118c039807506c20de46b9847b1bfa07745d38d151ba209246c742bb80ce380c96687670e2600ac6438dd922e63452154d2cd006e329204dc02b0136441c669414389ba0d3469f802a813700ac04d8cf506fa33a419b8cd918c600e4190833f0ece1ba489a8cc90362050a12ac5ab01ba0f120a1d1731969026e015809b0b2e0aea04dc09b0056130433886650cd633a4008837107a23374671852507762e4496784070ada1064040c0810239026e01584c108ce118404d8b910b620fb40a186650cd60554008821f1861050e0158b9107d6336423080bb25d233bc1f9833d1839026e01584c108ca050c66e852501360944332866b0bf200441c88527080e0f940aa8bbd0e364f0c2738cc3197609846644251805613042cb92e2813700ac260846708ca118416f86710b0a163c2c9898d08aa30c404d8c38828700ac260846708ca11841ac837119d20b7c3388d190b0a163c2c9898d08aa30c461c8523013504e6292817d0fbd04962d8867105762e8c3de85850599027619b802a80cf441c015d1e5005500de2338465277500ae04e81b3006e019c0158139028609446698e091bfa0f4c6fb81e11a2a049438493be824b1b4409283771be104960718297024a03fc6f584111a9d09460a1813900ce))))) (q (q (q (ReplayFast.packedGroup 6 0x40b381872242064c1fd821707361f0c3d8400f81e203cc0c1848922e6028417d91bb0b3603ac36491d101020fe40078227004a144414881b700de02ec1af8083009101be364802501d603c40798183091202042cd917301420bec8e8800f044e46ec1fb83f910c60d14037402581e203cc0c184850b36000409a8077083603da007c3f901d603c4079818309120204364848522e6078c0f091bb0b360284008852b0876218c0bb8025026a06fc00780e2814303fc089864900220284108915b0d1a438c1588283037e053e00083a881ff044c07580f101e602d49ab87fb0b5a191411d40a1822603ac07880f301fe060c0ea821d090a05a4050841b04ed03fe00082170b2e03ac079814f01fe07a20a7c001042e044c0788011039a08541ff877f004d03fe0b480ff029d061e942827682fb064c13b4101820209da0bcc27d21ad05ce5bc82b916d905b60b0815f1419053e07580f304e6028413b401d81d603c400880b7003a0e1a0a1c40108b104e617082ea8237004408d413780221a6a092c011062d00de01b8b1c81f714f42248841242900de09c80fb006e081c105812481f700dc51680fb029e04dc00089df02722cbc6ac8103163205b467287a10dfa018a09cc13901f60a8209cc00113be03ec5908037145a081c1e78aa88087010c9824137806e28b4586844115c203ec590800113be47a43d5874f05e62bcc15b920881f708445798037145a2c3422091cf0f4a43ec1088af30426277c01b820b15521b1471640438c0e08ca01bc037164a03ec5908043041e081c4ef8aa90257057c2e74043806e010c59240fb806e2c94108804395e638ec21140378002277c09b8aa9014e03ec3d2803721f62c6422d808b008503ee3ee814102562c8201bc00113be04dc55488ab114e00dc5798211164203ec36f8ae0806f04dc00082e1241e085c2cb80f3006e19f415a8ae0826f081c9488af315c2483c15a8e22825708445794125964a28b40008b2115e6364c4ef410d8d6a102201bd295042600dc3db410184e6180c88740ef83d2014c8e140e78b8e20bc41340e3866a0fcc19c40dd8d1215da067d1170a621052065c001064502ee5598ae51592032c56c40b384961cea058c1750f5a069c75b40ab85f2083453640a18d1e1a5c34f929907c102760a981e88137039c969407f87721c2c03f4099a0763b3484492b91f1d02460e5821681030fdc8c6407f93be283414089fc80bf163c1ab805e80fb0fd42eb40759712009a038c4df0972094a002c01100e214b400281fc80e300442c887ee80cf199c3368154800b0a6c2a08547092200143654053805e07a2020d30907b9002633b802707f20022011c399130e222a00bc193043500262ce859f0416002431785ed0bfe1e1a004c0090416005c2cf858d0426033437580230c9a48aa011c1c3164e08fc0ce819f073217fc13a8023026e0a648a783e30841005e1a591e5004204cc01380171d2900860208020809f00044e6403f8582191a01bccf111f200dc26284850b660384179810d01e2077c0fd80f6807343f43ee4037803216cc07985e68033176c00c8665002200dc2a0828f07dd00de36085dd0032199401b80110bb6062a01bc0190022199433885d50bb61b0434f802b04d6073c1ae81e5034500c600881d0805707ac04881f08033091c8b98623000200ac0f480570d8200442ea85db00fe10ac07781550352199c050820b032e00640c3402b80120bfa00cc32f0751000e00192be802f0e5c08e400d801a30bc53c844d1839003641d875d184500262ed86c7002217540e8800923ce082c34b863f082619040c485dd07f2009c45b80c10336014c1c640098bb600442ea81d105990016332830c8007000c0a180048007000c002802b0c560d5c00482031c410026001800506ae0064715800922160df46f5400580060024015800d000a183c6f5400580060034004800501d23882002c003001a00ac00b830700122e44000801106e20df470a8e2b005e01f400240178006003471380310686013c68d81b51c360f44241400d807e005c0278467013a003472f8dc31ca604ac1e883711c7e0e3c580400d80ce02741a5803f002e00c40048467068606d4038800d1c720dcc0f28e64801b06d41a1803908c6119401b83d10fda1d4c3ad877b0dd200341e04071871e2bda033c09d069600fc00b8031009e0024233846308ca34c46928d2b06860f440208c1312ce306460d832d071e107a01fc02b01c60c1200bc031009e119400b8e031a2a36b40da803f1bee0fac16883cb1a9e09cc6c78261159900fe00b8dad009e345401f824f1ba100fe01580171c0600c40278d15036a11846ae87090ef609546c782591579005e0048017005500c60188003191a027464f8009047a0dc41528c928063000c004802b191a321c00bc4c5068e0c52002c0e30082001401880270355001607180ff2455000e01580030676001403884bb0c56006405d803f067e005c11e403f807e019c6f88003067601c400c8e090056001405d862b0976005c1bb8dfc802f00ac2d880cd0cce19b41fd8011002d01c60388002807f0014001833b007e01c6038833d067e3292038c06705cd00fe000802b0012353403885d105ba16641d640058006019c0028df7067e326201bce3506e600240f28e58800700140018c99000a) (ReplayFast.packedGroup 6 0x52c8de413385c2015c098d20b185d04be04a8b9e823305641774115822a2b6202bc89101e604645d6889107f64944098812f056e015c146873282632b641468bd6825f28841468a7a822f029c08b411991220b545f582131402057c23b87a521f603cc53380950416031c0538b3e822f082c59f405780ae308208acaff021e2882089cdef216a0d0c3764111834a3aba077c611006d0226044817681cf09d41fe91d124da1f1a06ccf131fc20e047ec405f80be03464548221000222a42cb80ef0f2e00044548597074e0e3c1c481e303b203440d0807b1e56414482f90071f063afc67c8c4102f50346454904903c6068403d40bfa72a21fa05cc53d0886145a050c59d01b1008e2ab802280af30b45f78bd7239a29ea011c6b50afd007e25c92ef097e137c02b823f0b3a007c10481f90b7607a414b80b90751007e2ce84bf0972007c24382f324424c5c1ad401f89be190425c8487003e0edc289867b25de0f0c25f8057069a008c05082091aa20d3a011c4bf0972121c06881d707520d54011409980220a74122402fa49a2ada00ec02f0d92312c00e8099189a10bc2f2800f150600745c782c701460a2c820409985e600be0078a83188a11145fc8c45014600746768b8e803b044c61d80bf1896028c088828501ce313435680011426003c5418157188a058c223801d183e026491785c1005e08645ed885d04f5044e08880bf1896028c0008a13188a058c1fa8c1e82232efc088848b17b6039c626800f15060004509922f188904465df80bf1896039c62686ad001e2a0c5fc811102264db41d183a117b5044e0078a83000202545094111801e113c54140bf988a003c5418001088a044460f86c917f246f416280bf189904460078a83188a11140008a130146055c03080c521f61e948f583bd0d7e31341798bf881ff11146bd40e780020bcc5fc80ff01ce312c9938c4481ff003c54180a3051a0a046258bbf0002310c8e88bdb0432043c0738c4c81f3000450140f78cfe1a1c2bf40f1a3d21e9487d815f229606dc5ca40efa706137c21640eb875a001600c800481c7071c44340e1827a4752051c0a3001e28aa051cb0b000227740518adf163648bc07140a381c200dc58580eb157e17240518b13000227740ab812316361104239919f0f462bc43c283db05e60ebc1d88581162d03ae0518b131616048c0758b23163610d458b845f055d03ae58d82f316160384220804326fa4e3a071cb2305e6473457840e18d922c2c58d8af101c2038c55f800113ba055c58580a316262c6c22084710f461e2c0918c4315a2076c24c8b17075e1604073c0bf0759038e5858b1b08821b2407340a396162c6c22080a31646038c55f83f7006e467c1798af081cf2bc416091bc81c7028c59182f315e22c2c58d8441000227740ab91cf0f561d3c1fb80e326fa04e2071c0a316462c6c1798af11616010c070d1cd15bd028e58d800113ba03840ab928f245e2b7c3cf876f157e2c2c008925115a2028c1d783f7006e35b49be915b0d1e1a341f8831b040e465c553912f160a0cb434d40a3a51e1e7c3c8800113ba4d5458b811f078e028c8a440e1963603841fb803681c32c2c1638441000227740ab84730f421bf404a812e8177071c08b40b7823a0c7c08c40af913a08e2050c4df042e07e4077409f87ea0f2a04ec0e1001e03e204dc44f0769026693e873908e5024694e80e681070a3427b80af05e21a2430b407b801e1d4403d844b16110206017867a80f71d4451440778dba49ec0fa407584de19041b18563003d01be0e483d900a501a63c786f707ce052409f4059889e04c416290e6804b01ec0124049a67a05ca012ce8711aa3bd200ed2a3235e11ca009c0010025003e000801d001e004e01780ca801f000400880eb01e2003c05b84a10039003e00e820701e6003c04e811d022a044409a80a101e60074012855f25060844364800f0fc2496406c92710be63dd40f9888f04462ab4831801304c23ff2012c01d001e028407580f305c607a410380250856074a012c48f033a0b4c126401d801e028407880f30002009400e82e300920cec017805903f2085c359813b037a121c24b852f022a012c88785190f8a3dd40f9809900d20d5c02e40598002012401780f301e203ac050801d00b2003c04e404982de165c0244059829a02d40ef80c1080501260b7801d05c6009405080f304160124359848f092e06748878c7280930b8c00781e8803b012400e800100b2066410b40598092007400780eb01e200442cb81e90266047405b80cc80930074007800100920a9c02940498002007407580f1042e02d41898204803b0004024820b00b200741d440598092000410583ac8093075c01286b30002024424380f1037a438402c9101004d009600082d9026a03cc07592d9001e00440f4802507fe10ac10a4025800203ac0788135001e03cc02480a1092e443c2188217084e09cc0138075013e33ac74692970049012600780f301d64b6409a81e9014217ac08e402580d20f22007d17303c6003c33d82f30049003e0008011001e06fc2508024801f03c40798183090e078c0f080a105f6166c870813b037a044408a800f22b61a3c13a845d00b247bc3d8400f81e203cc0c1848903c204ec04d8115037a003c8b981e301420bec2cd80eb009214ac0bb843a8093)) (q (ReplayFast.packedGroup 6 0x2540284169840e2caa030c199008e01845c0408d811a00045d0406180c22af2046c199001e292c07786c91b26006203bc6c9003101360c7804d0d1500e612f83e88007302405b80771822003c538928f088e1e8437e80031b1a2f42001cd5900ee304408881051812003c53884470d7602dc4af895b168a06f40828b450ab201dc60881111812003c538928f0f3e459c223831912b6257c6478035011a1e943e786bb2582029c0fa851b007214e40fb804d17f6499c39e8bd110be07040014077981204440828077001e29c41e78b4502d2047e08f8b2e82d3041435d811117a20f7c181407780ee03cc5384077820a30245fd8111079e2d146ac8bd1181210f40888095020a041c35d8804806f179495790d88053183400080290d9200da002c00500ed0076002801c814700140514049800a01220b2c00505fd04e600281388037001400d4163800a15a20a7c0052271051e0028594826700145264127800a2cb208dc00502c90466002816282270014537410b800a2eca082c005181903be0028b9c81d3001460340df800a2f3a06cc005026503360028ba4819300145a840b3800a28da052c005180101f60028c0e80cf001462c4059800a0a8202bc005028d00ee002816e806f0af433e4027800a053a004c67b0121001602b800d0b2e00148f291d4800b015c052803b036e0164002800d0b2e00243b1861107f200da004c58d0b3e015c052803b036e016400685970f62009c276800506760f341fc80b3001e115c22f80670c7e002403e811b0a66082c0ea819f094a03ac3e0405986a2001201dc00500ae0d4400685970075001602b800d0b2e4d64002803b8b3a128a002c00d00ae165c9ac87b1004e029427681b7019a17ec0028341068600ec19b8d7d0ec6016407740a580ae00342cb812726b2015c2cb800d06a2049a02bc59d00ae03641cd935880af03641cd8027020a167c02b820b001e03a4052845f107e00041fd4057842203642cf839b000a009c00680570192034202bc0d90736015c007800111ca117c06f4105871e0362074c00d0b2e0cc206cc00d222e042c06c820b06d209c206cce61222e082c6c1821106b2009c0c2800f019a0fe405580e9006e01ec06c874d08e20e7c35b87ab031a062c0c3874f023103a62ce800f0b3e037c17e845e81bf00342cb80a98152132a06cc1b50902288c04a81688193082c052c7871176066a033c06708bd00ee00685970075026605280c880bf003c53640519712017c8ea81a91e4a037c02880d906ae0262028c0471e023c8c25b818500a2071406a40df9e4a3c8c19f804681332e24791859d0a06121c25c8f2f06fa0264795404781be3ae402380df0efe3ae206fc0df03663b0a06fc0df0a6a0c1c074816a81bf0df475f40a9804a06dc068405d8122117c02e409998f210549e8811c80ef038c1504039814e041c08280768033003c51f801916f2067492a8b76806313dc016c26724021a2406f4019801e28fc5bb801916fa1ac40188b71005a4a3a00ccb77001e28fc01c8b71003200c201ccb77033a000433e8097005b1e9487d819d005a0312018c00f147e06741cd8b73012a11140548d7a805b0184558402b8bde1ddc0a4803880331adc358867d00022df2004c009220e009a004d13b0aa22292000c3f900121b04000816c80130bfc2ea85db00620b3404c85dd003208441fc8311004e340431f8623001a165c015802d02260024463402b8d9217542ed81bf006200aa0dfc667059906f613191ea836b1b540cb412f82ae04ba0d4c34d055505b60d9880081d7012c06a40398072116a055c1a905f203ac05541478d920a8209ac805028e35ea015c02b054103ae0ae81348003000407540b7800205b2037c00100dd004600880b68103000404041b180220c2a055c0010155014e00080528357000414b407f800201fa0d4c0010419069e008822a834b000441441a3800220920d0c00113e1067600089ee833300044f941978002272a0c6c001137d062e00089d2831300044ff4187800227420c1c001138105ee00089ec82ef00044f141738002279a0b4c00113ad059e00089d482cb00045054163800227d20acc00113b5055600089ea829700044e1413f8002278209ec00113f504ee00089c4826b00044e34133800227a2098c0011409045e0008a088223000450640bf8002283a056c001140d007e039801e813b3a34039809d1d8a044474f409d9fc602fa03ac04504ae027201ec51b02ca1c1c38287090e4e001c01e40598bfa09e2019c287051200da006c00f004100160078211000a00045f58a670156003487d87a5000a49145f4400d800a299c0008beb1402025408b845a8013165c03a8032800b003c17080090c1a015c35c800d000a000413b82751422061410c815d0fb21d148b3873d14f2016460b91f1026501660ae8565012a10e40a38059185e1b0c1b1815517aa18c415b829e801300340028c2d04ea002436382770b2e1674317820b19e209648b988e10b96070c20d400d8bfe18241fd4005a41600341708057000a16742ff80ad11c200cc907400d801e04c41708057001a3972098c135026248dc170800f11ca04ec14391d1148208a40a5920e82770b84472828114a904d672e800f001904ce1058b46826304cc57f82e102620a1c1408b851776310c0798091185e) (ReplayFast.packedGroup 6 0x1c065800d06a2001400f80d0800f048c01c805905160a1400082f316aa2cdc003848b005900e606480d9001e02cc04a86b7006f111409a40318306056c22284750f4a1f3c2bd853d05e605ea016cb3d057e28d2015c00f1469009e5528301032e028c35d800f142e11040da8134804700ec00280f501da0e141798059016a04746508036803f0bcc1c240098caa0b2a002c02300764794013800d001e0884002841d029a0e4c00f87b0800b00ec8f2836d004e003400483f90442003c0008e8d00560c741798003000a00cc01f852a8057009c0048001005a0bcc02c80e300563dd2016c00906da3a3401d83f9001e024422f822302f10026006803b005a47940078031044207a40008009019e150a004c0010012034a018c03b001e44ec110802d0afa0fe432e402d801e44ec022807503aa107409281ff047e030470b402b82024a0a014c0470a220d9a011c34b0075007e1c9861a803b07540fc8e8c8033217c6ac80bb0322006472e807905020b145e3401995220b1462d4015867600ea005c2e91171001e357853d089e00a2001c1650006045c003815700bd001e001805f0006006403b8c0917ee254408b803b067602345ff85ef000e0e24005827f086e154c2aa80150fd21e3c37b805b0a76025403480c70766052401c4015800601dc00c8c0900762fdc0468bff001604345a184370bde048c0a784f70366014496b861517620a2c2e085c50002302c04081fd08ae09dc0be801d02e20d9409b400b8bde053c27b81170f9a1f4c3f186ff00a24b5c30a8bb1051617042e280011816010c0408bcd084e018a003c11700462fca001c0190d7600ec03b80070006044405b8bfb180a10a48f4879f249a1e445a283f518061fc41d88bd1028a0c6c0058bf5017a261c1928359080a29c2005c42923d21e7c3b78150800f006401d807709ee005407c801f1ac21e8c3d287e30f9e04340bb800b017e001c056804100a204f427b86bb0d12187414583f5000204c405d80828017171429e80dd113d001e00a8077003203e400f8d610f4a1f3c08681770f461f8c028813d0f421bf43cf873d0e3a068c0d284f700760cec0d9800f023e02ac09d818901ae2ee49b180f7009e1a242a9853b113e17042e181fd044a1c1413a82770dc61c9c10c8185032a0a8c01e8007001601940dc401f8882003c09d4015802a10f4222800f14d100560af801900ee13dc01d84750a2e36e43d187a50a7614dc34485550f1643ec02d801f01260254047802b051600049d280f314d2215442c85c307ea1c1453580fd002900ae0af8019006201da00fc077003213dc0af802d003201dc01d828b000203cc27b93a50d7604d427b8db90aaa2e540af833b10aa29a42e183f504be00ac535401d803e135a00cc019001e044a00cc077007603a4082814f011a00640a38099003202942f7801d010e0004220811b012e1e8437e815f036e46c42e2809b00f9006605285ef003a021c00084410236025c3d086fd0f461f8c39b801900fa02642d492a70216026e02180df00c7041c03140998236025c3d290fb018902361fa803a810f046c0af828b0b9243941fa80a481071e240c4407795de01ec03b800f143d01de03b8ad7020e028c0f3818a80ef028c0c591e90f421bf403b8d8315da042403140778376062c05181c7153a04a43ee4049869606c201bc121004d00be12e8f75000100a604d87d30fee484a011c12f0df220ca00cc5ef25b5000601481a100020164179801900522e4a00cc00100520c04007802f0092156401186bb1432006439587d30dba15fc0d781ad008d00be011815f009200a435d802f251d006601187a7251e0062000c207000100660148a4480030064043800080330064000802302be19f401b80490046109c01486bb036619ec2e08083156d00de16b80018052012401191e90f561d3c1038019059e00043dd8ab68003008c10380191c3a00040148037048e030a01bc029087500060148ab7040e00a400c884d00021eea014c00f006e026400c8023011a01240a58e1d00ee28c40b084750f561d3c16780a7000229443cf87910052356452483f71432291c07880db0762290c18d86f105b5029e3dd8a18813301dc01b800f040e28c2046c43d004501de011843d00ed021e00082d680ef00dc03b800f029501de02480230d76057c8f4924d001e286201bc03702ca19f202dc05b0131013e27785551bc100de01180370032317c01b80230c1a110400c87bb0046012435d804f00c3025409a403785e6018403b8037003101de62f802280c300dc30680190f76008c0248ac30b8a0b1404340378246008c220845f02b6012423a87a50f9e081c01b8ac3021a2cc201bc60d009206cc29e803680a317c414284f70ddd012601180510cfa1adc02480190232003c0998207024e029c04a80fe80a301dc024c0490cfa008c0a087ab0e9e0b240514049804601248de805100020332024c2e1000203341628049048e04ca028c43f0039008e01180511741008e011800f149603bc0cc88fb02d10146179802380460064046805100c102360468019033205740778ba101f62e32046c01900460004030c7bb157901460008823048e0b0a011c0ef011a19f435a800f149601840cc81b307ea2e5c2f78abd09ee18743f387cf0046454c5c38b2b017a054c212841d20ca))) (q (q (ReplayFast.packedGroup 4 0x27c0378089004200a2009c01102ea008c00482070026168c007811d0206009c00e822f0111009e1038003014606cc35e867b002a059c4368a210ee60992009c0230482004c0d9800f0cf609a2008c175004604b4004820700220cec040800b013e01bc0448511004303ac09b400b84822e0c005800f04d10046114822d02ea008c0048207043200842d1800f01ea0054013806b0112064c0084027800606cc33d81148043090400180130366003c0158a2515b6043c5874013801600545c14009801e0014010802700b2004c0ba8259096609041708c9103d205fc072870f0e8200dc8c186c902c62274149801f02ea3a7404e8009016100de013805902ea100c746801e804f0164245800d00b2004c0ba81e924ba009c36480a10bd61f842d6402780b2004c070802680630f640f4400b82ea002a003c207000d00b60f5804c805719ec2f08cf101cd009e02c801f801e001c05182f3003e009c0c6812b145d009e179801f000e056c0518559004e0bb409f4027879e028a00fc00702b2028c58f800f11f628a2003c027000e007c01586b10886015c0aa800f00c228e2015c0590d92001c5a9401f80b20bcc00380590d922d5a003c039000e13dc00f80b90d6a003c0158a3b012a00da015c2f300b1007e02c800f0061001e0b9802b00b2) (ReplayFast.packedGroup 3 0xc00580ab027245cc011827b0cf6000c90588cd00ce01b462d400b8012003c7c3800b1efe0dcc0d58f80801700247c28059008e0cec029857d1e0200747b18035001500360198002801700b402c400983660024002c24100090026005800902ea01cc017400b8022000407a81750016441c2528023001a07a421581a70096005406a80248023008c006800b220e02a2005c175005e00268f28005001601cc0ba80090b4603d408e8013198a006c00883f7015e13cc0e380550716080417a401386ae002a008ccc50c5a31b410081f9002e01c4018400b800a09640ba812d0012081c011801100260cec040800b07f2)) (q (ReplayFast.packedGroup 2 0x1d412d811d0cf6000c1948143010a04da001c0030b0e08c41b391cb0006161c162870d051a0062004c00f0016000c02c800d0002168c01180f501da002417280130116005405d802b002100562c3807f04620d9c220813480270164037857d00910026004879900f63e3a008c0030aba2022005c351001e) (q (ReplayFast.packedGroup 1 0x47b4054400b8006001c00482f300b9000e1fc8221000500260f5801e8003060400040038016000c0068000800700240ea800f0016060402c85a30046) (ReplayFast.packedGroup 0 0xec1ab800f000a000c00380090442002c0f080010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29634 : (runProg 6 (evenMask 217) (s29634,get4 s29634 0) p29634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z7412 u94 94),(R u1 Z3 1)⟩,⟨(R u88 Z1162 88),Z4849,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2312,Z5740,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6558,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4200 u84 84),(R Z7719 u94 94),(R u65 Z233 65)⟩,⟨Z1399,(R (R Z5174 u106 106) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R (R Z5986 u68 68) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),(R Z6721 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4422,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z6172,Z2671,Z2671⟩,⟨Z3458,(R Z6905 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u86 Z908 86),Z4640,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u38 Z1943 38),(R Z5547 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6344,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3704,(R Z7230 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4002,Z7591,(R u65 Z24 65)⟩,⟨Z1256,(R Z5063 u84 84),Z1256,Z1256⟩,⟨Z2344,(R Z5772 u106 106),Z2344,Z2344⟩,⟨Z3099,Z6587,Z3099,Z3099⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4240 u84 84) u112 112),Z7747,(R Z295 u102 102)⟩,⟨Z1471,(R Z5214 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6016 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4472,Z669,Z669⟩,⟨Z1787,(R Z5310 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z6204,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R (R Z6971 u92 92) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z967 u84 84),(R Z4696 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2075 104),(R Z5583 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2912,Z6443,Z2912,Z2912⟩,⟨Z3759,Z7256,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4046,(R (R Z7642 u92 92) u94 94),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1288,Z5105,Z1288,Z1288⟩,⟨Z2361,(R Z5845 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6620,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,Z4332,Z7806,Z364⟩,⟨Z1512,(R Z5233 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2572 113),Z6044,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),(R (R Z6826 u68 68) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4522,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,(R Z5457 u106 106),Z1828,Z1828⟩,⟨Z2781,Z6242,Z2781,Z2781⟩,⟨Z3602,Z6997,Z3602,Z3602⟩⟩,⟨⟨(R Z1044 u22 22),Z4753,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2105,(R Z5636 u106 106),Z2105,Z2105⟩,⟨Z2965,(R Z6482 u92 92),Z2965,Z2965⟩,⟨Z3810,Z7297,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z160,(R Z4162 u106 106),(R Z7683 u92 92),Z160⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z6692,Z3201,Z3201⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4372,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1606,(R Z5256 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6078,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3341,(R Z6852 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z768 15),Z4548,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6280,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,Z7173,Z3645,Z3645⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2204,Z5701,Z2204,Z2204⟩,⟨Z3009,(R Z6522 u94 94),Z3009,Z3009⟩,⟨Z3854,(R Z7341 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3922,(R Z7441 u94 94),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4855 u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2319,(R Z5748 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6563,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z244,(R Z4208 u84 84),(R Z7729 u94 94),Z244⟩,⟨Z1407,(R Z5179 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R Z5992 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R Z6728 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4438,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1723 38),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2687,(R Z6186 u92 92),Z2687,Z2687⟩,⟨Z3488,Z6913,Z3488,Z3488⟩⟩,⟨⟨Z923,(R Z4654 u106 106),Z923,Z923⟩,⟨Z1977,Z5564,Z1977,Z1977⟩,⟨(R u104 Z2891 104),(R Z6408 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3718,(R Z7237 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4007,Z7604,(R u65 Z29 65)⟩,⟨Z1262,(R (R Z5069 u84 84) u112 112),Z1262,Z1262⟩,⟨Z2349,(R Z5779 u112 112),Z2349,Z2349⟩,⟨(R u108 Z3109 108),Z6594,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4246 u84 84),Z7764,(R u15 Z309 15)⟩,⟨Z1493,(R Z5220 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2544 49),(R Z6023 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),(R Z6775 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4492,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1798,(R Z5424 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2738 113),Z6218,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R Z6976 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z974,(R Z4710 u112 112),Z974,Z974⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5587,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u49 Z2930 49),(R (R Z6452 u92 92) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3763,Z7268,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R Z7648 u92 92),(R u65 Z71 65)⟩,⟨Z1293,Z5110,Z1293,Z1293⟩,⟨(R u38 Z2365 38),(R (R Z5849 u106 106) u112 112),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3165 127),Z6627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4348,Z7815,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1521 u22 22),(R Z5237 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2577 113),(R Z6055 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3297 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4530,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1846 108),(R (R Z5490 u106 106) u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u86 Z2792 86),(R Z6250 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3616,Z7006,Z3616,Z3616⟩⟩,⟨⟨(R u86 Z1052 86),Z4767,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2131 u106 106),Z5653,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,(R Z6490 u92 92),Z2981,Z2981⟩,⟨Z3823,Z7306,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4172,(R Z7688 u94 94),(R Z165 u12 12)⟩,⟨Z1350,(R Z5141 u106 106),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5963 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6700,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),Z4384,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1627 u24 24),(R (R Z5261 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6087,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,(R Z6860 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5525 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6290,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3654,Z7180,Z3654,Z3654⟩⟩,⟨⟨(R (R u86 Z1127 86) u94 94),Z4810,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2214 u44 44),(R Z5710 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u106 106),Z6534,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3863,(R Z7350 u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R (R Z7567 u92 92) u94 94),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4864 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2329,Z5752,Z2329,Z2329⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨(R u38 Z256 38),(R Z4216 u84 84),Z7735,(R u38 Z256 38)⟩,⟨(R Z1418 u12 12),(R Z5188 u112 112),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2531 113),(R Z5998 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R (R Z6753 u68 68) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4452,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5299 u84 84) u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2697 u84 84),(R Z6192 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3495,Z6917,Z3495,Z3495⟩⟩,⟨⟨Z941,(R Z4664 u106 106),Z941,Z941⟩,⟨(R u104 Z2006 104),(R Z5570 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),Z6412,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3733,(R Z7245 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4028,Z7629,(R u65 Z34 65)⟩,⟨Z1268,Z5088,Z1268,Z1268⟩,⟨(R u38 Z2353 38),(R (R Z5819 u106 106) u112 112),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3124,Z6599,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R Z4252 u84 84),Z7768,(R u79 Z331 79)⟩,⟨(R Z1497 u94 94),(R Z5224 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6028 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R (R Z6782 u68 68) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4500 u112 112),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1812,Z5430,Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6223,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,(R Z6981 u92 92),Z3557,Z3557⟩⟩,⟨⟨Z984,(R Z4718 u112 112),Z984,Z984⟩,⟨Z2084,(R Z5604 u112 112),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6458 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3769,Z7287,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R Z7656 u92 92),(R u1 Z104 1)⟩,⟨Z1301,Z5114,Z1301,Z1301⟩,⟨Z2371,(R Z5853 u112 112),Z2371,Z2371⟩,⟨Z3190,Z6662,Z3190,Z3190⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4356 u112 112),Z7839,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R (R Z6838 u68 68) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4537 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5503 u112 112),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2806,Z6256,Z2806,Z2806⟩,⟨Z3620,Z7014,Z3620,Z3620⟩⟩,⟨⟨Z1063,(R Z4772 u84 84),Z1063,Z1063⟩,⟨Z2141,Z5661,Z2141,Z2141⟩,⟨Z2989,(R Z6495 u94 94),Z2989,Z2989⟩,⟨Z3830,Z7324,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4180,(R Z7694 u94 94),(R u1 Z200 1)⟩,⟨Z1382,Z5146,Z1382,Z1382⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5968 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3220,Z6706,Z3220,Z3220⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4406 u112 112),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1631 u24 24),(R Z5265 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2655,Z6092,Z2655,Z2655⟩,⟨Z3392,(R Z6873 u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4584,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1929 38),Z5532,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2852 127),Z6310,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3682,Z7187,Z3682,Z3682⟩⟩,⟨⟨Z1145,(R Z4819 u106 106),Z1145,Z1145⟩,⟨(R Z2241 u75 75),Z5716,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3874,Z7358,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R Z7586 u94 94),(R u65 Z20 65)⟩,⟨Z1235,(R Z5059 u84 84),Z1235,Z1235⟩,⟨Z2339,(R Z5768 u106 106),Z2339,Z2339⟩,⟨(R Z3094 u44 44),Z6578,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4232 u84 84),Z7742,(R u86 Z281 86)⟩,⟨Z1454,(R Z5208 u84 84),Z1454,Z1454⟩,⟨(R u113 Z2535 113),(R Z6007 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6760 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4460,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5305 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6198,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z6924,Z3505,Z3505⟩⟩,⟨⟨Z963,(R Z4680 u112 112),Z963,Z963⟩,⟨Z2029,(R Z5577 u112 112),Z2029,Z2029⟩,⟨(R u104 Z2902 104),Z6434,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3741,Z7251,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u112 112),(R (R Z7637 u92 92) u94 94),(R u1 Z39 1)⟩,⟨Z1283,Z5100,Z1283,Z1283⟩,⟨(R u38 Z2357 38),(R (R Z5839 u106 106) u112 112),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),Z6615,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,Z7793,(R u79 Z343 79)⟩,⟨Z1504,(R Z5229 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2568 113),Z6038,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z715 74),Z4508,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1817,Z5443,Z1817,Z1817⟩,⟨Z2764,Z6230,Z2764,Z2764⟩,⟨Z3579,(R Z6989 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R Z993 u24 24),Z4728,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2096,Z5615,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z6470 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7292,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4147,(R Z7674 u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨(R u74 Z1324 74),Z5127,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5870 u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3197,Z6667,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z423 1),Z4364,Z7851,(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5248 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6067,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,(R Z6844 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z4544,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7032,Z3639,Z3639⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4777 u84 84) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2158 u10 10) u44 44),Z5671,(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨Z2998,(R Z6510 u94 94),Z2998,Z2998⟩,⟨Z3845,(R Z7333 u92 92),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4188,(R Z7706 u94 94),(R u65 Z225 65)⟩,⟨(R Z1393 u75 75),(R Z5153 u112 112),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u49 Z2509 49),(R Z5980 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),Z6712,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4414,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5273 u84 84) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,Z6098,Z2666,Z2666⟩,⟨Z3399,(R Z6881 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R Z886 u22 22),Z4632,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1933 38),Z5539,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2881 u24 24),Z6316,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3688,Z7217,Z3688,Z3688⟩⟩,⟨⟨(R u88 Z1156 88),Z4825,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5735 u106 106),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3045 127),Z6548,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3879,Z7375,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7413,(R u1 Z4 1)⟩,⟨Z1168,(R Z4852 u106 106),Z1168,Z1168⟩,⟨Z2316,Z5741,Z2316,Z2316⟩,⟨(R u127 Z3057 127),Z6559,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4202 u84 84),(R Z7720 u94 94),(R u65 Z237 65)⟩,⟨Z1401,(R Z5175 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R (R Z5988 u68 68) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R Z6722 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4424,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5288 u84 84) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z6174,Z2678,Z2678⟩,⟨Z3460,(R Z6906 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z914 u84 84),Z4644,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1944 38),Z5549,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2886,Z6346,Z2886,Z2886⟩,⟨Z3708,(R Z7234 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4004,Z7593,(R u65 Z25 65)⟩,⟨Z1257,(R Z5065 u84 84),Z1257,Z1257⟩,⟨Z2345,(R Z5773 u106 106),Z2345,Z2345⟩,⟨(R u108 Z3100 108),Z6588,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z300,(R Z4242 u84 84),Z7755,Z300⟩,⟨Z1473,(R (R Z5215 u84 84) u106 106),Z1473,Z1473⟩,⟨Z2541,(R Z6018 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R (R Z6768 u68 68) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4476,Z671,Z671⟩,⟨Z1788,(R Z5311 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6210,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,(R Z6972 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z969,Z4700,Z969,Z969⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5584,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u49 Z2920 49),Z6444,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,Z7257,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u84 84),(R Z7643 u92 92),(R u65 Z68 65)⟩,⟨Z1289,Z5107,Z1289,Z1289⟩,⟨(R u38 Z2362 38),(R Z5846 u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3162 127),Z6622,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4340,Z7812,(R Z375 u40 40)⟩,⟨Z1513,(R Z5234 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2573 113),Z6051,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3292 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4524,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1834,(R Z5460 u112 112),Z1834,Z1834⟩,⟨(R u86 Z2783 86),Z6244,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3613,Z6998,Z3613,Z3613⟩⟩,⟨⟨(R Z1046 u22 22),Z4754,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,(R Z5648 u112 112),Z2108,Z2108⟩,⟨Z2968,(R Z6483 u92 92),Z2968,Z2968⟩,⟨Z3813,Z7299,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4164 u106 106),(R Z7684 u92 92),(R Z162 u12 12)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,Z6694,Z3203,Z3203⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4376,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1618,(R Z5257 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2633 113),Z6079,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,(R Z6854 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4550,Z811,Z811⟩,⟨Z1911,Z5520,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6282,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3647,(R Z7176 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4802,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2210 u44 44),(R Z5704 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3012 u106 106),(R Z6527 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3860,(R Z7342 u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3946 u106 106),Z7445,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4856,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2326,(R Z5749 u112 112),Z2326,Z2326⟩,⟨Z3068,Z6564,Z3068,Z3068⟩⟩,⟨⟨Z247,(R Z4210 u84 84),(R Z7730 u94 94),Z247⟩,⟨Z1409,(R Z5183 u112 112),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z5994 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),(R Z6729 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4440,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u38 Z1729 38),(R (R Z5295 u84 84) u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2694,(R Z6187 u92 92),Z2694,Z2694⟩,⟨Z3489,Z6914,Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z4656 u106 106),Z934,Z934⟩,⟨(R Z2001 u40 40),(R Z5567 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),Z6409,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3719,(R Z7238 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4008,Z7608,(R u65 Z30 65)⟩,⟨Z1264,(R Z5070 u84 84),Z1264,Z1264⟩,⟨(R u38 Z2350 38),(R Z5783 u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3111 108),Z6595,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4247 u84 84),Z7765,(R u15 Z317 15)⟩,⟨(R Z1494 u94 94),(R Z5221 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6024 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R Z6776 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R Z694 u10 10),Z4494,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1808,(R Z5427 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6219,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,(R Z6978 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z978,(R Z4712 u112 112),Z978,Z978⟩,⟨(R (R u104 Z2081 104) u112 112),Z5597,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2932 49),(R Z6454 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7270,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,Z4134,(R Z7649 u92 92),Z88⟩,⟨Z1295,(R Z5111 u112 112),Z1295,Z1295⟩,⟨(R u38 Z2366 38),(R Z5850 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4350,Z7817,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1522 u22 22),(R (R Z5240 u84 84) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2593,(R Z6056 u92 92),Z2593,Z2593⟩,⟨(R u127 Z3299 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4532,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5491 u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u86 Z2794 86),(R Z6252 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3617,Z7010,Z3617,Z3617⟩⟩,⟨⟨(R u86 Z1053 86),(R Z4769 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2133 u106 106),(R Z5656 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,(R Z6491 u92 92),Z2984,Z2984⟩,⟨Z3826,(R Z7320 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4174 u112 112),(R Z7689 u94 94),(R Z166 u12 12)⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5964 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z6702,Z3214,Z3214⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z4396 u106 106),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R Z1628 u24 24),(R Z5262 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6088,Z2645,Z2645⟩,⟨Z3372,(R Z6861 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4572,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5528 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6292,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,Z7184,Z3665,Z3665⟩⟩,⟨⟨Z1129,Z4811,Z1129,Z1129⟩,⟨(R u108 Z2217 108),(R Z5713 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3017 u106 106),Z6535,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3864,(R Z7351 u94 94),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u84 84),(R Z7568 u92 92),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4886 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2330,(R Z5761 u106 106),Z2330,Z2330⟩,⟨Z3089,Z6570,Z3089,Z3089⟩⟩,⟨⟨(R u38 Z260 38),(R Z4224 u84 84),Z7737,(R u38 Z260 38)⟩,⟨Z1447,(R Z5189 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z5999 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z6754 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4454 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5300 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2698 u84 84),Z6194,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3496,(R Z6920 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z960,(R Z4668 u106 106),Z960,Z960⟩,⟨(R u104 Z2007 104),(R Z5571 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),Z6414,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3735,(R Z7247 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,Z4030,Z7631,Z35⟩,⟨Z1273,(R Z5095 u106 106),Z1273,Z1273⟩,⟨Z2354,Z5823,Z2354,Z2354⟩,⟨(R u63 Z3127 63),Z6600,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4314,Z7774,(R u79 Z335 79)⟩,⟨Z1499,(R Z5225 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6034,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),(R Z6808 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u74 Z702 74),Z4502,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1813,Z5431,Z1813,Z1813⟩,⟨Z2750,Z6226,Z2750,Z2750⟩,⟨Z3559,(R Z6982 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z985,(R Z4720 u112 112),Z985,Z985⟩,⟨Z2086,Z5605,Z2086,Z2086⟩,⟨(R u113 Z2947 113),(R Z6460 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,Z7289,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R Z7657 u92 92),(R u65 Z126 65)⟩,⟨Z1303,Z5116,Z1303,Z1303⟩,⟨Z2384,(R Z5864 u112 112),Z2384,Z2384⟩,⟨Z3194,Z6663,Z3194,Z3194⟩⟩,⟨⟨Z406,Z4358,Z7841,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6063,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3319,(R Z6839 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4538 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1856 104),(R Z5504 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),Z6258,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,Z7015,Z3632,Z3632⟩⟩,⟨⟨Z1075,(R Z4773 u84 84),Z1075,Z1075⟩,⟨Z2142,Z5662,Z2142,Z2142⟩,⟨Z2990,(R Z6498 u94 94),Z2990,Z2990⟩,⟨Z3831,Z7330,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4182,(R Z7695 u94 94),(R u1 Z201 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5147,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2477 u44 44),(R Z5970 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3224,Z6707,Z3224,Z3224⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z4408 u112 112),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5266 u84 84),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨Z2661,Z6094,Z2661,Z2661⟩,⟨Z3393,(R Z6878 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4588,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1930 38),Z5534,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,Z6311,Z2855,Z2855⟩,⟨Z3683,(R Z7191 u94 94),Z3683,Z3683⟩⟩,⟨⟨(R Z1151 u24 24),(R Z4822 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2276 108),(R Z5728 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3875,Z7359,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R Z7587 u94 94),(R u65 Z21 65)⟩,⟨Z1236,(R Z5060 u84 84),Z1236,Z1236⟩,⟨Z2341,(R Z5769 u106 106),Z2341,Z2341⟩,⟨(R Z3095 u44 44),Z6579,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,(R Z4234 u84 84),Z7744,Z284⟩,⟨Z1456,(R Z5210 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2536 113),(R Z6008 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R Z6761 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4466,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R (R Z5307 u84 84) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6199,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,Z6929,Z3506,Z3506⟩⟩,⟨⟨(R Z964 u84 84),Z4684,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2062 104),Z5579,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2903 88),Z6435,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3749,Z7253,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,(R (R Z7639 u92 92) u94 94),(R u1 Z41 1)⟩,⟨Z1285,Z5101,Z1285,Z1285⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6616,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4324,Z7794,(R u79 Z344 79)⟩,⟨Z1506,(R Z5230 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6039,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4510,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1818,(R Z5447 u106 106),Z1818,Z1818⟩,⟨(R u38 Z2765 38),Z6231,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3585,(R Z6990 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z1023,Z4730,Z1023,Z1023⟩,⟨Z2099,Z5616,Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R Z6471 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,Z7294,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z147,Z4148,(R Z7675 u92 92),Z147⟩,⟨(R u74 Z1334 74),Z5128,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5871 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z424 1),Z4366,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5251 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6068,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,(R Z6845 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4545,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z5510,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2821 63),Z6270,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3641,Z7033,Z3641,Z3641⟩⟩,⟨⟨(R u86 Z1108 86),(R (R Z4780 u84 84) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z5690 u106 106),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3002,(R Z6512 u94 94),Z3002,Z3002⟩,⟨Z3847,(R Z7334 u92 92),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4194 u84 84),(R Z7708 u94 94),(R u65 Z226 65)⟩,⟨Z1395,Z5155,Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R Z6715 u68 68),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4416,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5274 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,Z6099,Z2667,Z2667⟩,⟨Z3428,(R Z6882 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R Z887 u22 22),(R Z4633 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1934 38),Z5540,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6336,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,Z7226,Z3697,Z3697⟩⟩,⟨⟨(R u88 Z1158 88),Z4827,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z5736 u106 106),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u127 Z3049 127),Z6554,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3880,Z7392,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7422,(R u1 Z5 1)⟩,⟨Z1181,Z4853,Z1181,Z1181⟩,⟨Z2317,Z5745,Z2317,Z2317⟩,⟨(R u127 Z3061 127),Z6560,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4204 u84 84),(R Z7727 u94 94),(R u65 Z238 65)⟩,⟨Z1403,(R Z5176 u106 106),Z1403,Z1403⟩,⟨(R u113 Z2525 113),(R Z5990 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6723 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4426,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6182,Z2681,Z2681⟩,⟨Z3465,Z6907,Z3465,Z3465⟩⟩,⟨⟨Z917,Z4648,Z917,Z917⟩,⟨(R (R u38 Z1945 38) u40 40),Z5550,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u104 Z2888 104),(R Z6402 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3710,(R Z7235 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4005,Z7594,(R u65 Z27 65)⟩,⟨Z1259,(R (R Z5066 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2347,Z5774,Z2347,Z2347⟩,⟨(R u108 Z3105 108),Z6590,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4244 u84 84),Z7756,(R u15 Z305 15)⟩,⟨Z1490,(R (R Z5218 u84 84) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z6019 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R Z6769 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,Z4484,Z679,Z679⟩,⟨Z1789,(R Z5312 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2732 113),Z6211,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z6973 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z972,Z4704,Z972,Z972⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5585,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u49 Z2921 49),Z6446,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,Z7262,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4124 u84 84),(R Z7644 u92 92),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1290,(R Z5108 u106 106),Z1290,Z1290⟩,⟨(R u38 Z2363 38),(R (R Z5847 u106 106) u112 112),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3163 127),Z6623,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4342 u106 106),Z7813,(R (R Z376 u24 24) u40 40)⟩,⟨Z1516,(R Z5235 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6052,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3294 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4526 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5462,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u86 Z2788 86),(R Z6246 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3614,Z6999,Z3614,Z3614⟩⟩,⟨⟨(R Z1048 u22 22),Z4757,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z5650,Z2109,Z2109⟩,⟨Z2977,(R Z6486 u92 92),Z2977,Z2977⟩,⟨Z3814,Z7301,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4168,(R Z7685 u92 92),(R Z163 u12 12)⟩,⟨Z1345,Z5137,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5956 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6695,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z449 65),Z4378,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1619,(R Z5258 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z6855 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4552,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z5521,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6286,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3649,(R Z7177 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z4806 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2211 u44 44),Z5706,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3014 u106 106),(R Z6528 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3861,(R Z7343 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3959 u112 112),Z7462,(R u1 Z9 1)⟩,⟨(R u88 Z1218 88),Z4857,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2327,Z5750,Z2327,Z2327⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨Z249,(R Z4212 u84 84),(R Z7731 u94 94),Z249⟩,⟨Z1412,Z5185,Z1412,Z1412⟩,⟨(R u113 Z2529 113),(R Z5995 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6748 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4444 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1730 38),(R (R Z5296 u84 84) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2695 u84 84),(R Z6188 u92 92),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3491,Z6915,Z3491,Z3491⟩⟩,⟨⟨Z935,(R (R Z4658 u106 106) u112 112),Z935,Z935⟩,⟨(R Z2002 u40 40),(R (R Z5568 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6410,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3721,(R Z7240 u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,Z7610,(R u65 Z31 65)⟩,⟨Z1265,(R Z5071 u84 84),Z1265,Z1265⟩,⟨Z2351,(R Z5784 u112 112),Z2351,Z2351⟩,⟨(R u108 Z3114 108),Z6596,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4248 u84 84),Z7766,(R u15 Z320 15)⟩,⟨(R Z1495 u94 94),(R Z5222 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6026 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z6777 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,Z4496,Z695,Z695⟩,⟨Z1809,Z5428,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6220,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,(R Z6979 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z979,(R Z4714 u112 112),Z979,Z979⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5598,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6455 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7279,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R Z7650 u92 92),(R u1 Z91 1)⟩,⟨Z1297,Z5112,Z1297,Z1297⟩,⟨Z2367,(R Z5851 u106 106),Z2367,Z2367⟩,⟨Z3175,Z6659,Z3175,Z3175⟩⟩,⟨⟨(R u104 Z383 104),Z4352,Z7837,(R u104 Z383 104)⟩,⟨(R Z1525 u22 22),(R Z5241 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2594,(R Z6059 u94 94),Z2594,Z2594⟩,⟨(R Z3316 u112 112),(R (R Z6835 u68 68) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z748 79),Z4534,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1850 104),(R Z5492 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u86 Z2797 86),Z6254,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3618,Z7012,Z3618,Z3618⟩⟩,⟨⟨(R u86 Z1057 86),(R Z4770 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2134 u106 106),(R Z5659 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,(R Z6492 u92 92),Z2986,Z2986⟩,⟨Z3828,(R Z7321 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4176 u112 112),(R Z7691 u94 94),(R Z167 u12 12)⟩,⟨Z1364,(R Z5144 u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5966 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z6703,Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4401,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1629,(R Z5263 u84 84),Z1629,Z1629⟩,⟨Z2647,Z6090,Z2647,Z2647⟩,⟨Z3375,(R Z6870 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4576 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1922 u102 102),Z5529,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6302 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3672,Z7185,Z3672,Z3672⟩⟩,⟨⟨Z1141,Z4812,Z1141,Z1141⟩,⟨(R u108 Z2218 108),Z5714,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩,⟨Z3866,Z7353,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u84 84),(R Z7577 u92 92),(R u1 Z18 1)⟩,⟨(R u88 Z1228 88),(R Z4890 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2331,Z5762,Z2331,Z2331⟩,⟨(R Z3092 u44 44),Z6571,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4228 u84 84) u106 106),Z7739,(R u38 Z262 38)⟩,⟨Z1452,Z5191,Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6000 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z6755 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4456 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1761 u102 102),(R (R Z5303 u84 84) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2699 u84 84),Z6195,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3498,(R Z6921 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z961,(R Z4672 u106 106),Z961,Z961⟩,⟨(R u104 Z2009 104),Z5572,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),Z6426,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3738,Z7248,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4032,Z7632,(R u1 Z36 1)⟩,⟨Z1274,(R Z5098 u112 112),Z1274,Z1274⟩,⟨Z2355,(R Z5824 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z6607,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4318,Z7791,(R u79 Z340 79)⟩,⟨Z1501,(R Z5227 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2550 49),Z6035,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R Z6817 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z704 74),Z4504,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1814,(R Z5436 u106 106),Z1814,Z1814⟩,⟨Z2753,Z6227,Z2753,Z2753⟩,⟨Z3560,(R Z6984 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z986,Z4724,Z986,Z986⟩,⟨Z2087,Z5606,Z2087,Z2087⟩,⟨(R u113 Z2952 113),(R Z6462 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,Z7290,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R Z7663 u92 92),(R u65 Z127 65)⟩,⟨Z1306,Z5117,Z1306,Z1306⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5868,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3195,Z6664,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),Z4360,Z7849,(R u1 Z420 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,(R Z6840 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R Z4540 u112 112),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R u108 Z1858 108),(R Z5505 u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2811 63),Z6260,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,Z7023,Z3633,Z3633⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R Z4774 u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2144,(R Z5668 u112 112),Z2144,Z2144⟩,⟨Z2992,(R Z6500 u94 94),Z2992,Z2992⟩,⟨Z3832,Z7331,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4184,(R Z7696 u94 94),(R u1 Z213 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5150 u106 106),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2478 u40 40),(R Z5978 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3225 u94 94),Z6708,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4410,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1659,(R Z5267 u84 84),Z1659,Z1659⟩,⟨Z2664,Z6095,Z2664,Z2664⟩,⟨Z3395,(R Z6879 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z864,(R Z4624 u106 106),Z864,Z864⟩,⟨(R u38 Z1931 38),(R Z5535 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,Z6312,Z2859,Z2859⟩,⟨Z3684,(R Z7215 u92 92),Z3684,Z3684⟩⟩,⟨⟨(R Z1153 u24 24),Z4823,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5730,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u63 Z3036 63),Z6546,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3876,Z7360,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,Z7588,(R u65 Z22 65)⟩,⟨Z1247,(R Z5061 u84 84),Z1247,Z1247⟩,⟨Z2342,(R (R Z5770 u106 106) u112 112),Z2342,Z2342⟩,⟨(R Z3096 u44 44),Z6580,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4236 u84 84),Z7745,(R u86 Z287 86)⟩,⟨Z1464,(R Z5211 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2537 113),(R Z6014 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z6762 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4468,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R (R Z5308 u84 84) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2718 49),Z6200,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3510,Z6963,Z3510,Z3510⟩⟩,⟨⟨(R Z965 u84 84),Z4692,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2063 104),(R Z5581 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6436,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3756,Z7254,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4040,(R (R Z7640 u92 92) u94 94),(R u1 Z42 1)⟩,⟨Z1286,Z5103,Z1286,Z1286⟩,⟨(R u38 Z2359 38),(R (R Z5843 u106 106) u112 112),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3152 127),Z6618,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4326,Z7795,(R u79 Z346 79)⟩,⟨Z1507,(R (R Z5231 u84 84) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2570 113),Z6040,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4512,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R Z5450 u112 112),Z1821,Z1821⟩,⟨(R u38 Z2767 38),Z6232,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3589,Z6992,Z3589,Z3589⟩⟩,⟨⟨Z1037,Z4732,Z1037,Z1037⟩,⟨Z2102,(R Z5632 u106 106),Z2102,Z2102⟩,⟨(R u113 Z2958 113),(R Z6472 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3799,(R Z7295 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z148,Z4152,(R Z7677 u92 92),Z148⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5131 u106 106),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5891,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3199,Z6690,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),Z4368,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5254 u84 84) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6071,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,(R Z6846 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),Z4546,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1874 38),Z5511,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2824 63),Z6272,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3642,Z7034,Z3642,Z3642⟩⟩,⟨⟨(R u86 Z1109 86),(R Z4781 u84 84),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5692 u106 106),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3004,(R Z6519 u94 94),Z3004,Z3004⟩,⟨Z3848,(R Z7339 u92 92),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4196 u84 84),(R Z7710 u94 94),(R u65 Z227 65)⟩,⟨Z1396,Z5156,Z1396,Z1396⟩,⟨(R u49 Z2511 49),(R (R Z5983 u68 68) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R (R Z6719 u68 68) u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z525 15),Z4418,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5275 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,Z6100,Z2669,Z2669⟩,⟨Z3452,(R Z6883 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z888,(R Z4634 u112 112),Z888,Z888⟩,⟨(R u38 Z1941 38),Z5541,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6338,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3699,(R (R Z7227 u92 92) u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u88 Z1159 88),Z4836,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2295,(R Z5737 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6555,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3881,Z7394,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3906 u84 84),(R Z7430 u92 92),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4854,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2318,(R Z5747 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6562,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4206 u84 84),(R Z7728 u94 94),(R u65 Z239 65)⟩,⟨Z1405,(R Z5177 u106 106),Z1405,Z1405⟩,⟨(R u113 Z2526 113),(R Z5991 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R Z6727 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4432,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R (R Z5293 u84 84) u106 106),Z1712,Z1712⟩,⟨Z2684,Z6184,Z2684,Z2684⟩,⟨Z3467,Z6909,Z3467,Z3467⟩⟩,⟨⟨Z922,(R Z4652 u106 106),Z922,Z922⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5562 u112 112),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u88 Z2889 88),(R Z6404 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3716,(R Z7236 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4006,Z7596,(R u65 Z28 65)⟩,⟨Z1260,(R Z5068 u84 84),Z1260,Z1260⟩,⟨Z2348,(R Z5775 u112 112),Z2348,Z2348⟩,⟨Z3108,Z6591,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),(R Z4245 u84 84),Z7763,(R u15 Z308 15)⟩,⟨Z1492,(R Z5219 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2543 49),(R Z6022 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),(R Z6770 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z685,(R Z4488 u106 106),Z685,Z685⟩,⟨Z1791,Z5419,Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6212,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z6974 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z973,Z4708,Z973,Z973⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5586,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6450 u92 92) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3762,Z7266,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4130,(R Z7646 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1292,Z5109,Z1292,Z1292⟩,⟨Z2364,(R (R Z5848 u106 106) u112 112),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6624,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4344 u106 106),Z7814,(R (R Z377 u24 24) u40 40)⟩,⟨Z1519,(R Z5236 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2576 113),(R Z6054 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3295 127),(R (R Z6829 u68 68) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4528 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R Z5469 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2790,(R Z6248 u92 92),Z2790,Z2790⟩,⟨Z3615,Z7000,Z3615,Z3615⟩⟩,⟨⟨(R u86 Z1051 86),(R Z4764 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2130 u106 106),Z5652,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,(R Z6488 u92 92),Z2978,Z2978⟩,⟨Z3816,Z7305,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z164,Z4170,(R Z7687 u92 92),Z164⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,Z6696,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),Z4380,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1622,(R Z5260 u84 84),Z1622,Z1622⟩,⟨(R u113 Z2635 113),Z6086,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,(R Z6859 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4562 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5522,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6288,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,Z7178,Z3651,Z3651⟩⟩,⟨⟨(R u86 Z1121 86),(R Z4809 u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2212 u44 44),Z5707,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u106 106),(R Z6532 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3862,(R Z7349 u94 94),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3978,Z7485,(R u1 Z10 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4858,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2328,Z5751,Z2328,Z2328⟩,⟨Z3080,Z6567,Z3080,Z3080⟩⟩,⟨⟨(R u38 Z251 38),(R Z4214 u84 84),Z7733,(R u38 Z251 38)⟩,⟨Z1416,Z5186,Z1416,Z1416⟩,⟨(R u113 Z2530 113),(R Z5996 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R (R Z6752 u68 68) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4450,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1736,(R (R Z5297 u84 84) u106 106),Z1736,Z1736⟩,⟨(R Z2696 u84 84),(R Z6190 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3493,Z6916,Z3493,Z3493⟩⟩,⟨⟨Z940,(R (R Z4660 u106 106) u112 112),Z940,Z940⟩,⟨(R u104 Z2004 104),(R Z5569 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6411,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3722,(R Z7244 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u106 106),Z7611,(R u65 Z32 65)⟩,⟨Z1267,(R Z5072 u84 84),Z1267,Z1267⟩,⟨Z2352,(R Z5785 u112 112),Z2352,Z2352⟩,⟨(R Z3119 u92 92),Z6598,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4250 u84 84),Z7767,(R u79 Z328 79)⟩,⟨(R Z1496 u94 94),(R Z5223 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6027 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R Z6778 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4498 u112 112),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1810,Z5429,Z1810,Z1810⟩,⟨(R u113 Z2744 113),Z6222,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,(R Z6980 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z980,(R Z4716 u112 112),Z980,Z980⟩,⟨Z2083,(R Z5601 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6456 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3767,Z7282,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R Z7651 u92 92),(R u1 Z92 1)⟩,⟨Z1299,Z5113,Z1299,Z1299⟩,⟨(R u38 Z2368 38),(R Z5852 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3177,Z6660,Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4354 u112 112),Z7838,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1553,(R (R Z5243 u84 84) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z6060 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R (R Z6836 u68 68) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),Z4536,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 Z1852 108),(R Z5493 u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2800 u102 102),Z6255,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3619,Z7013,Z3619,Z3619⟩⟩,⟨⟨(R u86 Z1058 86),(R Z4771 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z5660,Z2135,Z2135⟩,⟨Z2987,(R Z6494 u94 94),Z2987,Z2987⟩,⟨Z3829,Z7322,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4178,(R Z7693 u94 94),(R u1 Z199 1)⟩,⟨Z1366,Z5145,Z1366,Z1366⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5967 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3217,Z6704,Z3217,Z3217⟩⟩,⟨⟨(R u74 Z491 74),Z4404,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1630 u24 24),(R (R Z5264 u84 84) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,Z6091,Z2652,Z2652⟩,⟨Z3378,(R Z6872 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4580,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z5531,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6307 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,Z7186,Z3680,Z3680⟩⟩,⟨⟨Z1142,Z4815,Z1142,Z1142⟩,⟨(R u108 Z2223 108),Z5715,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),Z6538,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3868,Z7354,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R Z7585 u94 94),(R u65 Z19 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5058 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2338,(R Z5764 u112 112),Z2338,Z2338⟩,⟨Z3093,Z6572,Z3093,Z3093⟩⟩,⟨⟨(R Z268 u22 22),(R Z4230 u84 84),Z7740,(R Z268 u22 22)⟩,⟨Z1453,Z5192,Z1453,Z1453⟩,⟨(R u113 Z2534 113),(R Z6006 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z6756 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4458,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),(R Z5304 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,Z6196,Z2700,Z2700⟩,⟨Z3501,Z6922,Z3501,Z3501⟩⟩,⟨⟨Z962,Z4676,Z962,Z962⟩,⟨(R u104 Z2010 104),(R Z5573 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6428,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3739,Z7249,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u112 112),(R (R Z7633 u92 92) u94 94),(R u1 Z38 1)⟩,⟨Z1282,Z5099,Z1282,Z1282⟩,⟨(R u38 Z2356 38),(R Z5828 u112 112),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3137 63),Z6608,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4320,Z7792,(R u79 Z341 79)⟩,⟨Z1503,(R (R Z5228 u84 84) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6036,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨Z1815,(R Z5439 u112 112),Z1815,Z1815⟩,⟨(R u38 Z2756 38),Z6228,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3575,(R Z6988 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z990,Z4726,Z990,Z990⟩,⟨Z2089,(R Z5610 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R Z6464 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3792,Z7291,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R Z7665 u92 92),(R u65 Z130 65)⟩,⟨(R u74 Z1322 74),Z5125,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5869 u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3196,Z6666,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z421 1),Z4362,Z7850,(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2619,Z6066,Z2619,Z2619⟩,⟨Z3324,(R Z6842 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),Z4542,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5508,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u63 Z2814 63),Z6262,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7031,Z3637,Z3637⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z4776 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2153,Z5670,Z2153,Z2153⟩,⟨Z2995,(R Z6504 u94 94),Z2995,Z2995⟩,⟨Z3842,(R (R Z7332 u92 92) u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4186,(R Z7702 u94 94),(R u65 Z221 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5152,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5979 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3226 u94 94),Z6711,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u74 Z502 74),Z4412,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5269 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6096,Z2665,Z2665⟩,⟨Z3397,(R Z6880 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R Z885 u22 22),Z4628,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1932 38),(R Z5538 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2880 u40 40),Z6314,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,(R Z7216 u94 94),Z3686,Z3686⟩⟩,⟨⟨(R Z1154 u24 24),Z4824,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5734 u106 106) u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3878,Z7367,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,Z7589,(R u65 Z23 65)⟩,⟨Z1248,(R Z5062 u84 84),Z1248,Z1248⟩,⟨Z2343,(R Z5771 u106 106),Z2343,Z2343⟩,⟨(R Z3097 u44 44),Z6586,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4238 u84 84) u112 112),Z7746,(R u86 Z290 86)⟩,⟨Z1470,(R Z5212 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6015 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z6763 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R (R Z5309 u84 84) u112 112),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6202,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z6970,Z3517,Z3517⟩⟩,⟨⟨(R Z966 u84 84),(R Z4694 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2066 104),(R Z5582 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6438,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3758,Z7255,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R (R Z7641 u92 92) u94 94),(R u1 Z45 1)⟩,⟨Z1287,Z5104,Z1287,Z1287⟩,⟨Z2360,(R Z5844 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6619,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,Z4328,Z7804,Z353⟩,⟨Z1510,(R Z5232 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2571 113),Z6043,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3274 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4516,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R Z2775 u22 22),Z6234,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,Z6993,Z3591,Z3591⟩⟩,⟨⟨Z1038,(R Z4751 u84 84),Z1038,Z1038⟩,⟨Z2104,(R Z5635 u106 106),Z2104,Z2104⟩,⟨Z2961,(R Z6480 u92 92),Z2961,Z2961⟩,⟨Z3800,(R Z7296 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z154,Z4160,(R Z7682 u92 92),Z154⟩,⟨Z1341,(R Z5134 u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5915,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3200,Z6691,Z3200,Z3200⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4370,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5255 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6072,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3335,(R Z6847 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z767 15),Z4547,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1879 38),(R Z5514 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2826 63),Z6278,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7036,Z3644,Z3644⟩⟩,⟨⟨(R u86 Z1112 86),(R Z4782 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2189,(R Z5698 u112 112),Z2189,Z2189⟩,⟨Z3006,(R Z6520 u94 94),Z3006,Z3006⟩,⟨Z3849,(R Z7340 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4198 u84 84),(R Z7711 u94 94),(R u65 Z232 65)⟩,⟨Z1398,(R Z5173 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2515 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),(R (R Z6720 u68 68) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4420,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6170,Z2670,Z2670⟩,⟨Z3456,Z6901,Z3456,Z3456⟩⟩,⟨⟨(R Z889 u22 22),(R Z4636 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1942 38),(R Z5544 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6343,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3703,(R Z7228 u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u88 Z1161 88),Z4838,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2300,(R Z5739 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6556,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3882,Z7395,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29634 ok29634)
