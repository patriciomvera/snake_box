import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s41332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105583) (lf 103363488743436) (lf 57349)) (node (lf 1319063) (lf 138551552344088) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 837765192095219736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1117024657037197384) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174032212100) (lf 3440927) (lf 107763280150566) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 927848737299611694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 1080949679992438812) (lf 16175079631) (lf 16175079631)) (node (lf 7584211051) (lf 909804096918732812) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 3195219) (lf 120960775323736) (lf 9731940489)) (node (lf 134702859460787) (lf 1116999922454822970) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 113254932742188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028083) (lf 1099000916973879352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 8560235109484052758588) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 819734300642869264) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 1135006070465953844) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360888) (lf 134149546344456) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 7969840193544191967244) (lf 1597575)) (node (lf 10805813393) (lf 927848736091652124) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745221) (lf 1135006070465789976) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 9298167937122211463254) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624270987) (lf 3506479) (lf 127554758180906) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 878304193998700596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 9150422815860589019164) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 891794096455729172) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3244381) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 65424633258007) (lf 138551552344136) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449987498056) (lf 1135024762163740716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 107212047745040) (lf 9002902928456405270596) (lf 14698373275)) (node (lf 68723570745373) (lf 8264952072126085890064) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 9298167918430513791028) (lf 1843297) (lf 1843297)) (node (lf 16846250203) (lf 7969795155348894924808) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 111060607123476) (lf 13221568645)) (node (lf 6912663591) (lf 107214463729708) (lf 6912663591) (lf 6912663591)) (node (lf 15772278987) (lf 119852807815192) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 630578720997998600) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3440955) (lf 111063023042616) (lf 702640716170477700)) (node (lf 1466419) (lf 1116999922052169780) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 8855419025868775440412) (lf 14832836805) (lf 14832836805)) (node (lf 17248952553) (lf 13154115652) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626131) (lf 3211625) (lf 8707908131370195288106) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1117012562409111587) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 8855247898978539700270) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393817) (lf 5460866824533992112136) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103914386186389) (lf 1080953530431176720) (lf 9003074076237361938520) (lf 103914386186389)) (node (lf 1548473) (lf 8265123208911926280208) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 9298276005921082507318) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 8117414143935113560072) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 8707691946493453205524) (lf 11208417415)) (node (lf 162734700544008) (lf 123158389325868) (lf 162734700544008) (lf 162734700544008)) (node (lf 1941645) (lf 1135026961187029016) (lf 1941645) (lf 1941645)) (node (lf 68727060930667) (lf 1004418174752014344) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892968591) (lf 3293511) (lf 108864805060676) (lf 13892968591)) (node (lf 64325255864371) (lf 1116999922186387510) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 927840484519739436) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 16375513183) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 3309941) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 136351858475188) (lf 837748699420622864) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057693) (lf 819754093060210740) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554777) (lf 7305577260705321746440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414155484147122316) (lf 107214866432024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1080949679992307736) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1008919572671742024) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 9002902895471056437256) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155655) (lf 2056415) (lf 115458116829196) (lf 155655)) (node (lf 1269903) (lf 107212853051420) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1008901980485435416) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 8265105228598277226574) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3162407) (lf 127554489745446) (lf 1138699)) (node (lf 59927477723179) (lf 981891932828155950) (lf 59927477723179) (lf 59927477723179)) (node (lf 1974417) (lf 6862999529118679597084) (lf 1974417) (lf 1974417)) (node (lf 7449927727) (lf 1044912086343999500) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187977) (lf 3342675) (lf 127558113624156) (lf 1187977)) (node (lf 134702591025301) (lf 113262784528456) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 131948912115756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 1004421477313478724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 3441023) (lf 8560280145480326545468) (lf 1269787)) (node (lf 1126003273486385306) (lf 981863889644126224) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810589) (lf 8855364995867386429492) (lf 1810589) (lf 1810589)) (node (lf 9445854496202495295672) (lf 6936723444023752441864) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 7305793435686459179020) (lf 1335443)) (node (lf 1843361) (lf 1008913529384468508) (lf 1843361) (lf 1843361)) (node (lf 12101532535098123534344) (lf 1008906378532012056) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121098345) (lf 9150593986731289870426) (lf 8121098345) (lf 8121098345))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 103366038880306) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 963869287243235380) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 981870486714122268) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723052) (lf 1044916484390510612) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 3375457) (lf 6789203553321033809962) (lf 14161436819)) (node (lf 101717107957911) (lf 1080977171206242382) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 1135026961187029036) (lf 16711885015) (lf 16711885015)) (node (lf 113038991888536552793096246) (lf 1004421478253002834) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 33537051025421) (lf 878300893047848976) (lf 8707854102468317904964) (lf 33537051025421)) (node (lf 16980091067) (lf 819734301850910736) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537184) (lf 837769591081353270) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2072701) (lf 6936804508817045258248) (lf 2072701) (lf 2072701)))) (node (node (node (lf 882786900221427845) (lf 3178765) (lf 127553281785876) (lf 882786900221427845)) (node (lf 127005338427527) (lf 107214866432044) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 138546787188760) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 9127583752) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3350935) (lf 127555697705016) (lf 3154255887)) (node (lf 102816619602099) (lf 1135014320561684532) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564237461) (lf 9298167905236374257692) (lf 14564237461) (lf 14564237461)) (node (lf 7852679251) (lf 13556768842) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 3260781) (lf 8560181060790966075442) (lf 10537312389)) (node (lf 66524279136309) (lf 1117015863829921888) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 963865983540854830) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122649) (lf 6936606350433440595976) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88521223348365) (lf 1135014318145765392) (lf 88521223348365) (lf 88521223348365)) (node (lf 2105529) (lf 9150666003643397701648) (lf 2105529) (lf 2105529)) (node (lf 1876131) (lf 1080966172667084858) (lf 1876131) (lf 1876131)) (node (lf 139105067180221) (lf 7305793433487435923464) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3408153) (lf 7969840197942238478356) (lf 1122313)) (node (lf 32438747504683) (lf 136352529055788) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 1117024657037197336) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1062924286098661384) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 18143082815497) (lf 3162443) (lf 127556503011396) (lf 18143082815497)) (node (lf 33538930286613) (lf 107214866546746) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003847) (lf 1080962874132037676) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 909818390569893926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 3424633) (lf 9003074058645175894072) (lf 14429905047)) (node (lf 67623924949035) (lf 981863889643962384) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 837768491569725492) (lf 15101305051) (lf 15101305051)) (node (lf 136905775325369) (lf 91268592222216) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270351) (lf 113262784528408) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 98959536521240) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 981902372551442504) (lf 7315693637) (lf 7315693637)) (node (lf 1056887) (lf 8117540244724680163336) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1106053) (lf 1153058960071049438) (lf 129751768203276) (lf 1106053)) (node (lf 999887088542466190) (lf 878300893853155356) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575395639430) (lf 837768490630152216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3522857) (lf 101166478721066) (lf 2885804043)) (node (lf 1351139265865949226) (lf 1080971124630487086) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 63228026216531) (lf 8043591149838238384156) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 14966489108) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3490135) (lf 134155988795496) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 123158389325896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1008919572671741996) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114357) (lf 1004413780866187334) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537361555) (lf 13086588963) (lf 9003056046445689634876) (lf 10537361555)) (node (lf 33539064504349) (lf 1134986279256424464) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 9150548929844295155764) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 8707610875103090622472) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 2105585) (lf 8117540246923703418892) (lf 872488965)) (node (lf 1368227) (lf 1116999920441557020) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 102259413696536) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 9298276025712291807322) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3359031) (lf 118759201898546) (lf 24740957921293)) (node (lf 131403384971407) (lf 1008905279020367907) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449555) (lf 1134992876326420508) (lf 16443449555) (lf 16443449555)) (node (lf 16175194349) (lf 11140849702) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944596496389) (lf 3490145) (lf 7305757423382114566186) (lf 15944596496389)) (node (lf 100617327796375) (lf 1135020368882270286) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1117024657037197356) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1004423677678944344) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569869) (lf 878304191582781456) (lf 8560235114981610897478) (lf 51131384569869)) (node (lf 12685058205) (lf 963849490866438160) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 1116992771199664182) (lf 17248821465) (lf 17248821465)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3408145) (lf 6789167512429386874900) (lf 2617368583)) (node (lf 1035923583015338118) (lf 13086818348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663117) (lf 1117005965339246616) (lf 1663117) (lf 1663117)) (node (lf 15906726059) (lf 801715506838388744) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3227973) (lf 108864268189756) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 107214598111286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482261) (lf 810743593928343596) (lf 16443482261) (lf 16443482261)) (node (lf 8255332435) (lf 14496292952) (lf 8255332435) (lf 8255332435))) (node (node (lf 1237015) (lf 3408241) (lf 9002857885863061717048) (lf 1237015)) (node (lf 3825639449) (lf 1117024662070427760) (lf 3825639449) (lf 3825639449)) (node (lf 8191345281055680184474) (lf 1135002771931070510) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66527500640313) (lf 7748263089678137262088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386137229) (lf 13086588952) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 810733698323546136) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8265105217603160948794) (lf 1892515) (lf 1892515)) (node (lf 141304224653533) (lf 8707745983091911983112) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1677795333) (lf 3375389) (lf 8560181044298291658772) (lf 1677795333)) (node (lf 90068884478223274941366282) (lf 878300895061114926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 810733698323677212) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091627) (lf 9396019212) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784716) (lf 3293515) (lf 120959567364166) (lf 1224996691971784716)) (node (lf 11363716799950966136882) (lf 963877535123947578) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215052822) (lf 963870381587218476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 1062940778773078054) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48929945346069) (lf 3539321) (lf 8117450201319434911804) (lf 48929945346069)) (node (lf 103916399648923) (lf 1134986279256260624) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 9150422829054728552500) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238745) (lf 103363220307976) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 778267) (lf 123156241842200) (lf 778267) (lf 778267)) (node (lf 15369543813) (lf 117653515894808) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 1135024762163740744) (lf 15638241477) (lf 15638241477)) (node (lf 1007727) (lf 9003056017858387312648) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 8658067553) (lf 8560036924712169029644) (lf 1597573)) (node (lf 6509830173) (lf 878304192388087836) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 981883680853491736) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 9150566962934502342742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3359023) (lf 111062083518506) (lf 10403029131)) (node (lf 61026049810471) (lf 1135014320159031342) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 9297969746852769595420) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040911055) (lf 1004403881905946644) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3359067) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 1499191) (lf 136350381572168) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 981902372551442476) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618513076) (lf 1099000917913403462) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550627475) (lf 107212047581200) (lf 7969885260326791331908) (lf 12550627475)) (node (lf 68723570860061) (lf 810727102596153360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 9150566944242804670516) (lf 1843423) (lf 1843423)) (node (lf 16980599003) (lf 8560054936911655288840) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 97866467393556) (lf 4630618117)) (node (lf 3691372583) (lf 107214061027372) (lf 3691372583) (lf 3691372583)) (node (lf 12175328513094792527882) (lf 1080966172666970136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582820) (lf 9298276037806919712880) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 3506487) (lf 134152364916786) (lf 86321394720907)) (node (lf 1974447) (lf 1080971125033140276) (lf 1974447) (lf 1974447)) (node (lf 14832787605) (lf 8043744272225569259548) (lf 14832787605) (lf 14832787605)) (node (lf 16175177961) (lf 14966734898) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931263069331474) (lf 3228003) (lf 8560172049193664806954) (lf 10182836931263069331474)) (node (lf 828762948696850582) (lf 1117010368419266646) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033349713947) (lf 810743595270570030) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781943) (lf 1062972122102333528) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 963877532305375248) (lf 8707908146763358076998) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 1116971880478736400) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876645) (lf 8855446061760190873654) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 7231970428395444469768) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 8117369114535909539860) (lf 11208302727)) (node (lf 7046897703) (lf 117660831105068) (lf 7046897703) (lf 7046897703)) (node (lf 1941701) (lf 1117010363385823256) (lf 1941701) (lf 1941701)) (node (lf 16846250155) (lf 1004410478170505224) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3162439) (lf 120958896275516) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1008913531129298998) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269854691476) (lf 1135002771930857516) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16846332147) (lf 15570108511) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3506545) (lf 7969885253729721565240) (lf 5838675991)) (node (lf 12416639157) (lf 702640708586242064) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 8265105211006091182126) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 81372987424776) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6936696433977169445004) (lf 107214463729688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 927827290380009496) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 9150666026733141884986) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 7969885227341442498568) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4899151881) (lf 3490077) (lf 93469628776486) (lf 4899151881)) (node (lf 129205167055019) (lf 878304193596047406) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 927827290380140572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1004400582834143244) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956873) (lf 3440975) (lf 127556905664586) (lf 9731956873)) (node (lf 103916265447603) (lf 1008913531397734458) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 1135007169977434156) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250681396) (lf 1062947375842844722) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 48932092846101) (lf 3391869) (lf 8560181066288524214332) (lf 48932092846101)) (node (lf 138001394393243) (lf 8043483056850111528976) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 981883680853655604) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185273) (lf 118756383326216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 516111) (lf 131948912074776) (lf 516111) (lf 516111)) (node (lf 47834057990151) (lf 136347495268376) (lf 47834057990151) (lf 47834057990151)) (node (lf 1099008067021611204) (lf 1135026961187029064) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 909375) (lf 91268860657676) (lf 909375) (lf 909375)))))) (node (node (node (node (node (lf 90117) (lf 2105567) (lf 107761535320076) (lf 90117)) (node (lf 1319055) (lf 85764860043292) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 95662343831576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1135039055815114824) (lf 7047274535) (lf 7047274535))) (node (node (lf 9195012228) (lf 3473695) (lf 111061815083046) (lf 9195012228)) (node (lf 1053944578863022218) (lf 963865988708352046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 1116978477548273692) (lf 15101190289) (lf 15101190289)) (node (lf 7584211047) (lf 945832893937762316) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 3227987) (lf 127557845188696) (lf 10805715085)) (node (lf 134702322573461) (lf 1135009371618508858) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 117653516124204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114419) (lf 1004411581708681284) (lf 16712114419) (lf 16712114419))) (node (node (lf 84628054252196339615170568) (lf 3539325) (lf 9002956967253887303740) (lf 84628054252196339615170568)) (node (lf 846779546229620890) (lf 79169669398544) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 7896134304032744914996) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812229816) (lf 6272640657369000624136) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 8117414146134136815628) (lf 1204363)) (node (lf 1319069) (lf 963877533110681628) (lf 1319069) (lf 1319069)) (node (lf 48933166948361) (lf 837769590141796376) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 9150666042126304673878) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3162419) (lf 129753781469226) (lf 11476885643)) (node (lf 11745452199) (lf 98966985834548) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 9297996768450533867548) (lf 16309248211) (lf 16309248211)) (node (lf 13577380161132323242088) (lf 1004411578487455764) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3277149) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 963883583041880142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 1008926169741606956) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986896983) (lf 1044946171204460618) (lf 7986896983) (lf 7986896983))) (node (node (lf 8043618171440365453450) (lf 783715955024183312) (lf 8560262135479863541828) (lf 8043618171440365453450)) (node (lf 11658900734476825231388) (lf 8855247882485865283600) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 53332555800609) (lf 9150666023434607001652) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846250171) (lf 8560090965708674318344) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 115458653700116) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 100066497314860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893197963) (lf 123151745351704) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1004379691844468744) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3506491) (lf 115461069619256) (lf 1171471)) (node (lf 32439284441139) (lf 1135006070465789987) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482329) (lf 9150566931048665137180) (lf 16443482329) (lf 16443482329)) (node (lf 1974505) (lf 14966882372) (lf 1974505) (lf 1974505))) (node (node (lf 10537312403) (lf 3309929) (lf 8117414167024857743410) (lf 10537312403)) (node (lf 1515577) (lf 1117012567442522202) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 9150395804158429397038) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393785) (lf 76974940848136) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572230805) (lf 1080971122617221136) (lf 8707908158857985982556) (lf 121506572230805)) (node (lf 1548449) (lf 9298140877041540218896) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 927843783054786618) (lf 1925349) (lf 1925349)) (node (lf 139105067245789) (lf 8560136001704948105224) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 7305757411287486660628) (lf 13355901063)) (node (lf 1333122668064718856) (lf 131952334995500) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1062970471896088716) (lf 1080987063388209176) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722712109) (lf 972852292678778888) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7600842263877932630150) (lf 3375433) (lf 115461874925636) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 1135007172595253302) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 963869282075574316) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 16376389748) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 3252619) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 1531963) (lf 79169669234704) (lf 1531963) (lf 1531963)) (node (lf 1567320846489067610) (lf 7896026217641687826484) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905775554745) (lf 7969660047360073564168) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414157133615890572) (lf 4832124952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259681833026) (lf 1116978477548142616) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852597349) (lf 1080977167783411784) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 8560199052099731406856) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 2023663) (lf 118756651761676) (lf 155659)) (node (lf 1826971) (lf 783715955829489692) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 1080959575597105176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 9150548944137946316878) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3375401) (lf 129753513033766) (lf 1006739467)) (node (lf 59926403964941) (lf 1008901984982138926) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079569) (lf 810733699665920028) (lf 16175079569) (lf 16175079569)) (node (lf 7449731119) (lf 1062926485121916940) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319057) (lf 3359063) (lf 129757136912476) (lf 1319057)) (node (lf 134702859460757) (lf 117660831105096) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 136347495497772) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 990899676537126980) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 3506559) (lf 8707854098070271393852) (lf 3959660571)) (node (lf 1126002723126591642) (lf 1008885487811002384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353181) (lf 9150512901047276126260) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 7231871349203642138632) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 7969876222341210996748) (lf 1597587)) (node (lf 319523) (lf 1080953531236483100) (lf 319523) (lf 319523)) (node (lf 12101532535098123517960) (lf 1080963973643681816) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161865) (lf 9298167939321234718810) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 3375413) (lf 107764085456946) (lf 1155085)) (node (lf 16040452263) (lf 963877534721294388) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1008892084880998428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723048) (lf 1062930883168428052) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1220629) (lf 3408225) (lf 7453313361573549899818) (lf 1220629)) (node (lf 135802102669491) (lf 1080977173353726030) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930391) (lf 1080987063388209196) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 819744752043212816) (lf 8707908145663846449220) (lf 33537050976269)) (node (lf 103916399665309) (lf 9150404794865009737744) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450695200) (lf 963870381587365942) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084829) (lf 7231952413996934955016) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1105927) (lf 3260685) (lf 129752305074196) (lf 1105927)) (node (lf 127005875298439) (lf 4832198691) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663173) (lf 963883575726948376) (lf 1663173) (lf 1663173)) (node (lf 16040960235) (lf 14966390792) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3547567) (lf 129754720993336) (lf 5301739535)) (node (lf 100617462112403) (lf 837769597188259894) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443449493) (lf 9150666010240467468316) (lf 16443449493) (lf 16443449493)) (node (lf 7852679219) (lf 14966931530) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147990677) (lf 3342701) (lf 7231970454783723536440) (lf 12147990677)) (node (lf 3825655833) (lf 1117015865977405536) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 1008901980485648430) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077785) (lf 7231754255613330292744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914654638229) (lf 89620666875928) (lf 103914654638229) (lf 103914654638229)) (node (lf 2105505) (lf 9298275985030361579536) (lf 2105505) (lf 2105505)) (node (lf 1925351) (lf 1116994970222919738) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 7969876220142187741192) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13745036271623) (lf 3424537) (lf 8117414150532183326740) (lf 13745036271623)) (node (lf 25841543503883) (lf 138549404860460) (lf 25841543503883) (lf 25841543503883)) (node (lf 12322920488879339945998) (lf 1135039055815114776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408036) (lf 1062972116733624328) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3195211) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 927843788759089210) (lf 64325524332597) (lf 64325524332597)) (node (lf 47834326425623) (lf 1116991671687872556) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 972868785353195558) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 3449251) (lf 7305793462074738245692) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1008885487810838544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 8043618184630142189620) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 93467615510536) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 117658683621400) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 100059182366744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 1008923970718318664) (lf 7852564549) (lf 7852564549)) (node (lf 1056879) (lf 8560262102494514708488) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 134149814779916) (lf 1138821)) (node (lf 1318945) (lf 819744752848519196) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 98960878764056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 9298167932724164952142) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 3162411) (lf 103365502009386) (lf 5033287691)) (node (lf 1351139265865949196) (lf 1116988376039227438) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 50033618214931) (lf 8264952078723155656732) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 747678908379611156) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570224147) (lf 3178841) (lf 134156257230956) (lf 5570224147)) (node (lf 1098979476296319124) (lf 131948912115747) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 1080977167783411756) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549861) (lf 1004418178912763974) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361547) (lf 95668450910254) (lf 9003074060844199149628) (lf 10537361547)) (node (lf 68723570860085) (lf 6641611572038928285712) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 9298122882434240004148) (lf 778331) (lf 778331)) (node (lf 8255135803) (lf 6936741458422261956616) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409359877) (lf 2105569) (lf 8560262104693537964044) (lf 1409359877)) (node (lf 1400995) (lf 1134996726765027356) (lf 1400995) (lf 1400995)) (node (lf 58829174300683) (lf 927843783054671896) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803301) (lf 9150666047623862812768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 120958225186866) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 1008905279020490804) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 8043708243428550230044) (lf 14564352149) (lf 14564352149)) (node (lf 16175194349) (lf 14966636582) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 3514795) (lf 8560136020396645777450) (lf 29139004497941)) (node (lf 135801968418983) (lf 981902379597906006) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1135039055815114796) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 1044953867785797695) (lf 16577880279) (lf 16577880279))) (node (node (lf 85835946946058649289785356) (lf 89619861930000) (lf 8560262136579375169606) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 981863889644355600) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 1135007169977581622) (lf 15101272225) (lf 15101272225)) (node (lf 68727329235005) (lf 8560117987306438590472) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4765048839) (lf 3440913) (lf 6936741465019331723284) (lf 4765048839)) (node (lf 1035927981061849222) (lf 113260637044780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 981902372551442456) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 1004400582565707784) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3260741) (lf 111063291478076) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 927848737836482614) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443285653) (lf 95662343831596) (lf 16443285653) (lf 16443285653)) (node (lf 8255332403) (lf 14967046232) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910035) (lf 3441009) (lf 7305793459875714990136) (lf 1677910035)) (node (lf 8120639541) (lf 1135039058432458864) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 8265069182209072152622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 7969624018563054534664) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506572181645) (lf 95668450738200) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 819740897712504856) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9150548933142830039098) (lf 1990891) (lf 1990891)) (node (lf 141304224653501) (lf 9002893888271801679880) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1677860873) (lf 3391773) (lf 8117513229723985657876) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 819750800632234030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 819740897712635932) (lf 16040714439) (lf 16040714439)) (node (lf 16175177963) (lf 14966423564) (lf 16175177963) (lf 16175177963))) (node (node (lf 1224996691971784712) (lf 3342667) (lf 127556637229126) (lf 1224996691971784712)) (node (lf 93091568025198314593337364) (lf 981886984287633466) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1008906378532012076) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 1099000916034355242) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143619751945) (lf 3187075) (lf 8560172059089269456956) (lf 18143619751945)) (node (lf 138001394393267) (lf 702640709660016656) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 9297996781644673400884) (lf 14832853149) (lf 14832853149)) (node (lf 136905641238713) (lf 107761266884616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 188431) (lf 123158389325848) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 119852807585816) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1008926169741606984) (lf 16443613413) (lf 16443613413)) (node (lf 1007711) (lf 81373255860236) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1138823) (lf 8658034801) (lf 6936804511016068513804) (lf 1138823)) (node (lf 2214797329) (lf 85766739091484) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745223) (lf 1008905279020367896) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 9298140915524447191126) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3408175) (lf 115460130095146) (lf 11476770955)) (node (lf 61026049810447) (lf 819754099167117364) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470512453668770955282) (lf 837755297430192156) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16040911023) (lf 846758098034458644) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3391835) (lf 8707691956389057855526) (lf 10403094675)) (node (lf 31339772796967) (lf 136352529055816) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287234073) (lf 1008923970718318636) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 734172510832263184) (lf 8117459212916736180292) (lf 14698111123)) (node (lf 33538661785629) (lf 7600869285471334072336) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 9298140896832749518900) (lf 1827035) (lf 1827035)) (node (lf 16980598971) (lf 6936777487219280986120) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 101165002326036) (lf 4630683653)) (node (lf 3154436103) (lf 98959536521251) (lf 3154436103) (lf 3154436103)) (node (lf 12175328519691862294538) (lf 1116994970222805016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136355080093924) (lf 1826879) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10537246859) (lf 3522871) (lf 103366441533496) (lf 10537246859)) (node (lf 16174669969) (lf 1116991671687872547) (lf 16174669969) (lf 16174669969)) (node (lf 16443400389) (lf 9150548916650155622428) (lf 16443400389) (lf 16443400389)) (node (lf 16175177961) (lf 12348809272) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836929063844724740) (lf 3260771) (lf 8707746001783609655338) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 1135024766928781398) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104575551798932480008470554) (lf 7600869301964008489006) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577650871) (lf 1099000919121363032) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 981891930814890000) (lf 9003056051943247773766) (lf 85837127663780156267462668)) (node (lf 516155) (lf 1134986279256653840) (lf 516155) (lf 516155)) (node (lf 942181) (lf 9150593966940080570422) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 7305757404690416893960) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 6936804515414115024916) (lf 13355786375)) (node (lf 7046750217) (lf 119857706909740) (lf 7046750217) (lf 7046750217)) (node (lf 1613965) (lf 1135024762163740696) (lf 1613965) (lf 1613965)) (node (lf 15772246187) (lf 1004411577682149384) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3211591) (lf 127555966140476) (lf 13892706443)) (node (lf 1482805) (lf 1080963977066709046) (lf 1482805) (lf 1482805)) (node (lf 1098997070428668052) (lf 819754091852234796) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443662547) (lf 15571083368) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659603) (lf 3539313) (lf 8560181064089500958776) (lf 5838659603)) (node (lf 136901614297269) (lf 79167790186512) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 8855401021365870575662) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445145505848) (lf 6124985639985762959368) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117288054694580748428) (lf 100066497314840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 963856087935844376) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9298276008120105762874) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 8117459179931387346952) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 97867675353126) (lf 79791760533807327459983364)) (node (lf 129204361715851) (lf 95668450951214) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843407) (lf 963856087935975452) (lf 1843407) (lf 1843407)) (node (lf 16980484325) (lf 1004403881369075724) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187983) (lf 3457359) (lf 129755928952906) (lf 1187983)) (node (lf 101716973740181) (lf 1080966176089964602) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 102259413696556) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724918087124272316468) (lf 1099000916571226162) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 48932092846089) (lf 3416479) (lf 8117477222917199183932) (lf 48932092846089)) (node (lf 102816351084699) (lf 8264843985735028801552) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 1008905279020531764) (lf 1843421) (lf 1843421)) (node (lf 141303956054201) (lf 120955406614536) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 778255) (lf 131954482479128) (lf 778255) (lf 778255)) (node (lf 56630687883271) (lf 138546786959384) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 1080987063388209224) (lf 1892455) (lf 1892455)) (node (lf 115457138689183988937637950) (lf 93467883945996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 155653) (lf 2056439) (lf 108861046964236) (lf 155653)) (node (lf 1826977) (lf 89620667007004) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 927837185984806936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1135043453861691464) (lf 6912794663) (lf 6912794663))) (node (node (lf 9664798854) (lf 3490079) (lf 118758396592166) (lf 9664798854)) (node (lf 8633913991695749628042) (lf 963877534318641198) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974497) (lf 1134992876326191132) (lf 1974497) (lf 1974497)) (node (lf 7584211023) (lf 1004421473555382284) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187981) (lf 3277139) (lf 129756868477016) (lf 1187981)) (node (lf 103916265447573) (lf 1135014320964337722) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 119852807815212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549875) (lf 909834883244310596) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 8117540273311982485564) (lf 84628054252200188107210760)) (node (lf 1126003273486450858) (lf 927820693310373904) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218653) (lf 8043708256622689763380) (lf 139103322218653) (lf 139103322218653)) (node (lf 9187586568371679461560) (lf 6567788562548890320904) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 8560136003903971360780) (lf 1335435)) (node (lf 15100813469) (lf 981891931620196380) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 100060390408216) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 9298276023513268551766) (lf 8121032805) (lf 8121032805))) (node (node (lf 13624369291) (lf 3277107) (lf 134151828045866) (lf 13624369291)) (node (lf 11745452175) (lf 107214463893556) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 927827290380369948) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161132323242088) (lf 909808494965243924) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3342685) (lf 8560181054193896308774) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 981897981551394894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495359512) (lf 1080983764853276716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798647) (lf 1062960569982378058) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 878297594512916496) (lf 8707836088069808390212) (lf 1286173)) (node (lf 12685107381) (lf 9150395787665754980368) (lf 12685107381) (lf 12685107381)) (node (lf 12987084341976450695256) (lf 9298239976024551850036) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846119099) (lf 8707664918298619166728) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 118757188632596) (lf 13221601413)) (node (lf 100617059360903) (lf 107214597963820) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772377291) (lf 131948912115736) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 666607518017028104) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3522875) (lf 118759604551736) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 1135006073083625524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832836757) (lf 8855446047466539712540) (lf 14832836757) (lf 14832836757)) (node (lf 2105585) (lf 13288333382) (lf 2105585) (lf 2105585))) (node (node (lf 12147925139) (lf 3178861) (lf 7305793456577180106802) (lf 12147925139)) (node (lf 3825655861) (lf 1135026965952036954) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139035) (lf 837765193034842158) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295513) (lf 6124949611188743929864) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914386186381) (lf 1116999919636250640) (lf 9003074085033454960744) (lf 103914386186381)) (node (lf 2105533) (lf 8855446040869469945872) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 963872580610621498) (lf 1990885) (lf 1990885)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 7453331363877431509012) (lf 13356032135)) (node (lf 162734700691464) (lf 131954482479148) (lf 162734700691464) (lf 162734700691464)) (node (lf 1695823) (lf 1117015860944044056) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 1004421473286946824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 3424585) (lf 118760409858116) (lf 1187857)) (node (lf 64325524299827) (lf 1135014320695902262) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254343) (lf 981883680853491756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 1004400584578973734) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 3277175) (lf 8707908139066776682552) (lf 12282159239)) (node (lf 33539064487979) (lf 927820693310210064) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567305453124927516) (lf 8264961099116549947444) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905775456473) (lf 8117233999950018412552) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270363) (lf 10939334680) (lf 270363) (lf 270363)) (node (lf 1459205866317692932) (lf 1134992876326060056) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047258181) (lf 1117005965339246664) (lf 7047258181) (lf 7047258181)) (node (lf 9445872510601273245884) (lf 8117513223126915891208) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 286739) (lf 2023647) (lf 120955675049996) (lf 286739)) (node (lf 1237135) (lf 878297595318222876) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 1116988373152940056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 8265123242996786741326) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3424553) (lf 134151559610406) (lf 2885787659)) (node (lf 59927477723149) (lf 1008913530592428078) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429406352) (lf 7600869292068403839004) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194347) (lf 1099000914021089292) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3424599) (lf 134155183489116) (lf 1204243)) (node (lf 846777897163571348) (lf 119859854393416) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287348809) (lf 138546787188780) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028021) (lf 1062957271447494724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107144219) (lf 3539327) (lf 9003002003250161090620) (lf 6107144219)) (node (lf 1548349) (lf 1080943082922672144) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 9298086853637220974644) (lf 16980353181) (lf 16980353181)) (node (lf 8389615731) (lf 7305658325498614562824) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 2105593) (lf 8560172032700990390284) (lf 7158066364012550996100)) (node (lf 352291) (lf 1080971123422527516) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1116992771199516696) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 9150666044325327929434) (lf 8121032777) (lf 8121032777))) (node (node (lf 15944059559947) (lf 3391797) (lf 108863597101106) (lf 15944059559947)) (node (lf 16040452239) (lf 981883685752750132) (lf 16040452239) (lf 16040452239)) (node (lf 14832836819) (lf 1080949679992668188) (lf 14832836819) (lf 14832836819)) (node (lf 1657395039200706664) (lf 1062972117538930708) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944596496403) (lf 3440993) (lf 7748461266753439596586) (lf 15944596496403)) (node (lf 101717107859607) (lf 1117005970372755534) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 1117015860944044076) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1062964968028889170) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 878301992559493136) (lf 9003056050843736145988) (lf 51129237020685)) (node (lf 139100906021045) (lf 837748700360425488) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450662432) (lf 1008906378532159542) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889558109) (lf 7305739390291907379208) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 134150351650836) (lf 1006706695)) (node (lf 819750800901554310) (lf 10939334700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810635) (lf 1008919572671741976) (lf 1810635) (lf 1810635)) (node (lf 16846266603) (lf 747672311309844488) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3178821) (lf 134152767569976) (lf 5301723147)) (node (lf 133602945179827) (lf 878304194132918326) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482309) (lf 9298239962830412316700) (lf 16443482309) (lf 16443482309)) (node (lf 7986896979) (lf 14093639762) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147925125) (lf 3285391) (lf 8117414170323392626744) (lf 12147925125)) (node (lf 8120639543) (lf 1135030262339436640) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 1080959575597318190) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 7305541231908302716936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682645) (lf 107212852920344) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750106329248) (lf 85764859985944) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990887) (lf 1135009369000837178) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 8117450172732132589576) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1140924423) (lf 3473689) (lf 7305793440084505690132) (lf 1140924423)) (node (lf 58827026571307) (lf 138551552344108) (lf 58827026571307) (lf 58827026571307)) (node (lf 12322920488879339913230) (lf 1135043453861691416) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429734148749317144620) (lf 1099000913752653832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035172900632860393480) (lf 3244363) (lf 134153572876356) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 927848738104918074) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 1135006070465789996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867123) (lf 1004421475300212774) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 3473785) (lf 7748515319844572790844) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 1080943082922508304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 8264979113515059462196) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283609) (lf 97865662087176) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 221207) (lf 117660831105048) (lf 221207) (lf 221207)) (node (lf 1876165) (lf 4832198680) (lf 1876165) (lf 1876165)) (node (lf 15906709733) (lf 1080981565829988424) (lf 15906709733) (lf 15906709733)) (node (lf 1056863) (lf 8560280116893024223240) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 6789149493632830849036) (lf 1204357)) (node (lf 2214830105) (lf 878301993364799516) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964805) (lf 927840484519739416) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9150666037728258162766) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3309867) (lf 107763548586026) (lf 5033517067)) (node (lf 1433647) (lf 1116999921649516590) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 8855247889082935050268) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040943823) (lf 801722103908155412) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 3211609) (lf 6936741474914936373286) (lf 5570256915)) (node (lf 1098981675319574676) (lf 131948912115779) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106505241) (lf 1117005965339246636) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549813) (lf 1004421477447696454) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550643867) (lf 138551552344099) (lf 7453376426261984362564) (lf 12550643867)) (node (lf 33539064438813) (lf 6715425569931664982032) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 8265123228703135580212) (lf 778327) (lf 778327)) (node (lf 16980599027) (lf 7231889363602151653384) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 91269397528596) (lf 4630585349)) (node (lf 1466531) (lf 1135014318951071772) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 963872580610506776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 9298240000213807661152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 127555295051826) (lf 9887652990688889487364)) (node (lf 1071952929991475342) (lf 1008913530995081268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 8265069172313467502620) (lf 14832787653) (lf 14832787653)) (node (lf 16175194345) (lf 14966669354) (lf 16175194345) (lf 16175194345))) (node (node (lf 29138736029701) (lf 3539297) (lf 9002857878166480322602) (lf 29138736029701)) (node (lf 135801968418967) (lf 1008923977362178134) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 1135043453861691436) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 1044953867785855064) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 107212047974416) (lf 8707836089169320017990) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 1008885487811231760) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005191840) (lf 8265069186607118663734) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68726792364093) (lf 8707691939896383438856) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 8117333085738890510356) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 113262784528428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 1008923970718318616) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 1004403881100640264) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3293509) (lf 115461338054716) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 963877534855512118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854691524) (lf 1008901980485435436) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7718199347) (lf 14764728412) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910023) (lf 3457393) (lf 7969876246530466807864) (lf 1677910023)) (node (lf 66524279119897) (lf 1135039060579942512) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 8855364992568851546158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 8117197971152999383048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730837) (lf 107214061027352) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 837755296490422296) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9150593969139103825978) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 7453376393276635529224) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 8117540251321749930004) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 878301994572759086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 837755296490553372) (lf 13893165199) (lf 13893165199)) (node (lf 16980484331) (lf 765688908842614796) (lf 16980484331) (lf 16980484331))) (node (node (lf 1224996691971768328) (lf 3359055) (lf 129755660517446) (lf 1224996691971768328)) (node (lf 11363716797751741530132) (lf 981891933633462330) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415315) (lf 1080963973643681836) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306044981) (lf 1004403883919212594) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31337759285257) (lf 3219847) (lf 8707746011679214305340) (lf 31337759285257)) (node (lf 103916399583387) (lf 6641530507245635469328) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 927840484519903284) (lf 16980353243) (lf 16980353243)) (node (lf 136905641107641) (lf 108860778528776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 516119) (lf 131948911812632) (lf 516119) (lf 516119)) (node (lf 47834058006599) (lf 123151745122328) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 1080983764853276744) (lf 15906676933) (lf 15906676933)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1204359) (lf 8658034785) (lf 8117396131735627300876) (lf 1204359)) (node (lf 6509830169) (lf 89620667236380) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964745) (lf 1080962874132037656) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161895) (lf 8855446079352376918102) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624254603) (lf 3440943) (lf 118758665027626) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 878301994975412276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698602707) (lf 8264979100320919928860) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 882786897200971796) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3490139) (lf 7969840207837843128358) (lf 12013707411)) (node (lf 30239992635415) (lf 138546787188771) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 1080981565829988396) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 972888576562495562) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 878287698908119056) (lf 8560181070686570725444) (lf 12550627467)) (node (lf 68723570810925) (lf 7896017190651223769104) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 8855446060660679245876) (lf 1827031) (lf 1827031)) (node (lf 16846315739) (lf 7231925392399170682888) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 103364025614356) (lf 9463472261)) (node (lf 6912598055) (lf 98966985670700) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 113254932742168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 122609640030271) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10537279629) (lf 3359035) (lf 107764488110136) (lf 10537279629)) (node (lf 1974417) (lf 1116991674574110772) (lf 1974417) (lf 1974417)) (node (lf 14161584277) (lf 9298122869240100470812) (lf 14161584277) (lf 14161584277)) (node (lf 17248952557) (lf 14966784056) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836931262867980292) (lf 3309923) (lf 8560181056392919564330) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 1008926176385433690) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357961242) (lf 8043591159733843034158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 1062970465587028060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 1008895936393117712) (lf 8707854105766852788298) (lf 85837127663781805736230924)) (node (lf 516151) (lf 8265069165716397735952) (lf 516151) (lf 516151)) (node (lf 942187) (lf 9298167919530025418806) (lf 942187) (lf 942187)) (node (lf 114852675792889672121417788) (lf 7748479262460251439112) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 7231952420594004721684) (lf 11208351879)) (node (lf 7046897673) (lf 119859854393388) (lf 7046897673) (lf 7046897673)) (node (lf 1941725) (lf 1008926169741606936) (lf 1941725) (lf 1941725)) (node (lf 9224444023324234301610) (lf 909801897895477256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3227975) (lf 129754989428796) (lf 11745222791)) (node (lf 33538930286643) (lf 1080971125167358006) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269451923604) (lf 837768490630152236) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662515) (lf 15838576735) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659591) (lf 3178869) (lf 8560262128882793775160) (lf 5838659591)) (node (lf 16711622839) (lf 810727101253746704) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 8855446057362144362542) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955257345633878072) (lf 6936642379230459625480) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939732) (lf 107214597963800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 981870486713761816) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 963883575726948424) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131196) (lf 8560181037701221892104) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79174032212100) (lf 3359007) (lf 101166210285606) (lf 79174032212100)) (node (lf 837765199679471754) (lf 107214061240366) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974479) (lf 981870486713892892) (lf 1974479) (lf 1974479)) (node (lf 1135039063399416036) (lf 846753702135431180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520417976457) (lf 3490127) (lf 118761349382226) (lf 88520417976457)) (node (lf 134702591025331) (lf 1080971125435793466) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 1008908577555300396) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798452) (lf 1004411580903374904) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84626873552489231146975240) (lf 3441021) (lf 9002920938456868274236) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 9297861653864642740240) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 1080962874132201524) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 127552476479496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86441664369572614215221262) (lf 136350381572120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 810743593928343576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 1117015860944044104) (lf 7449944167) (lf 7449944167)) (node (lf 2105595) (lf 97865930522636) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90119) (lf 2056431) (lf 111060070252556) (lf 90119)) (node (lf 1269911) (lf 85766403620892) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 963865983540641816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 8043744299713359953998) (lf 16040927463) (lf 16040927463))) (node (node (lf 9664798852) (lf 3522847) (lf 120957419880486) (lf 9664798852)) (node (lf 33538124898317) (lf 981880387217866798) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843345) (lf 6641611578635998052380) (lf 1843345) (lf 1843345)) (node (lf 7584210991) (lf 990868890211549196) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3293523) (lf 134154915053656) (lf 10805715081)) (node (lf 134702859493557) (lf 113260637044808) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 123151745351724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662517) (lf 972885278027612228) (lf 16443662517) (lf 16443662517))) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 8560262131081817030716) (lf 84628054252200188107194376)) (node (lf 1126003273486450842) (lf 963849490866208784) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2072797) (lf 8265069185507607035956) (lf 2072797) (lf 2072797)) (node (lf 9445854497302006923448) (lf 6789149491433807593480) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597579) (lf 2105597) (lf 9002857861673805905932) (lf 1597579)) (node (lf 1319057) (lf 1008895937198424092) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 963870381587218456) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 8855446081551400173658) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3309875) (lf 101167015591986) (lf 13624500363)) (node (lf 16040452267) (lf 927848737702264884) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 963856087936204828) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657386792662171752) (lf 990873288258060308) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 3318163) (lf 8707908129171172032550) (lf 14161240211)) (node (lf 101717107957927) (lf 1008919579315667022) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1117012562409111596) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 810737552788455440) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 12685107357) (lf 9297969740255699828752) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517664) (lf 9298276004821570879540) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 120956211920916) (lf 13221666949)) (node (lf 127005875364007) (lf 102265520603180) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 136347495497752) (lf 14698504331) (lf 14698504331)) (node (lf 7449960523) (lf 1004384089891045384) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3277117) (lf 120958627840056) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 1135006070465912884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443449541) (lf 9150593952646429409308) (lf 16443449541) (lf 16443449541)) (node (lf 1990771) (lf 14966898758) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 3244397) (lf 8560172053591711318066) (lf 99516339626117)) (node (lf 31339772813337) (lf 1080987068958376032) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 927837185985019950) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 6789032397843495747592) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121508719730843) (lf 1134996725959720976) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 9298167898639304491024) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 1008908577555415098) (lf 1876163) (lf 1876163)) (node (lf 139105067180253) (lf 9002857859474782650376) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 7748479269057321205780) (lf 7305658333200028598407)) (node (lf 1400875) (lf 136350381572140) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 1135030259721961496) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722662957) (lf 1044909887320743944) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9346855575561) (lf 3457353) (lf 120959433146436) (lf 9346855575561)) (node (lf 64324987412501) (lf 102265520717882) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 1008905279020367916) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 882796792805621798) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 3375481) (lf 9003056044246666379320) (lf 14429642887)) (node (lf 67624059232299) (lf 963849490866044944) (lf 67624059232299) (lf 67624059232299)) (node (lf 1567320846287716380) (lf 8855256909476329340980) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905775456441) (lf 8559955857719852957704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270359) (lf 13086818328) (lf 270359) (lf 270359)) (node (lf 11953940559313576148996) (lf 95660598984728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 1135020364117164104) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 8560235080896750436360) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958111) (lf 127552744914956) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 810737553593761820) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 819754091852234776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 9298140911126400680014) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3457321) (lf 97867943788586) (lf 5033271307)) (node (lf 1351112876580225036) (lf 1080959579020197934) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1728595) (lf 7896017197248293535772) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 9932890132) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3473751) (lf 129757942218856) (lf 3422724115)) (node (lf 1098981675520925874) (lf 123156241842248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769431) (lf 981897974504865836) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 909835982755938374) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 13086515224) (lf 8707908141265799938108) (lf 6107389979)) (node (lf 33539064504365) (lf 1116971880478507024) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 8855401024664405458996) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 8560181039900245147660) (lf 1089541)) (node (lf 417827) (lf 1116982328255512604) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 1135007169977434136) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 9298239996915272777818) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 15944059559941) (lf 3424565) (lf 115460666966066) (lf 15944059559941)) (node (lf 96218744414351) (lf 981891933230809140) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 1116978477548503068) (lf 14564352197) (lf 14564352197)) (node (lf 132507192107241) (lf 1099000914557960212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29138736029715) (lf 3473761) (lf 7231970447087142141994) (lf 29138736029715)) (node (lf 135802102669479) (lf 1135020366734786638) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007638) (lf 1135030259721961516) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 837759150552727568) (lf 8560199086184591867974) (lf 51131384569877)) (node (lf 139100906021021) (lf 927820693310603280) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305049) (lf 1080963973643829302) (lf 15101305049) (lf 15101305049)) (node (lf 68727329366109) (lf 7969822176946659196936) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 6936723450620822208532) (lf 4764803079)) (node (lf 1035927981531652258) (lf 4832387116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941707) (lf 1080977167783411736) (lf 1941707) (lf 1941707)) (node (lf 15906726091) (lf 765686709819359240) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3195205) (lf 107764756545596) (lf 5301723143)) (node (lf 133603213598867) (lf 100066497462326) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832672917) (lf 9298275991627431346204) (lf 14832672917) (lf 14832672917)) (node (lf 7986896947) (lf 14966997074) (lf 7986896947) (lf 7986896947))) (node (node (lf 810733704834072708) (lf 3375473) (lf 8707709980683172020280) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1135030264486920288) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1116988373153153070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528305946681) (lf 7453115184498247565320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914654638221) (lf 10939105304) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 783712100156669976) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 8265069188806141919290) (lf 1892547) (lf 1892547)) (node (lf 141304224719037) (lf 8560172030501967134728) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1140924421) (lf 3490073) (lf 8560172037099036901396) (lf 1140924421)) (node (lf 32438613270539) (lf 810743601377476654) (lf 32438613270539) (lf 32438613270539)) (node (lf 13893198023) (lf 783712100156801052) (lf 13893198023) (lf 13893198023)) (node (lf 13429788191944845590572) (lf 666609717040283660) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1224988445433233416) (lf 3260747) (lf 118760544075846) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 963872585778118714) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 100060390408236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306159669) (lf 1044926379995160614) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 31337759301653) (lf 3506553) (lf 7969876248729490063420) (lf 31337759301653)) (node (lf 103916399648939) (lf 1116971880478343184) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810651) (lf 8855274923874838855732) (lf 1810651) (lf 1810651)) (node (lf 141303956283577) (lf 101164197019656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221199) (lf 119859854393368) (lf 221199) (lf 221199)) (node (lf 1613957) (lf 113254932512792) (lf 1613957) (lf 1613957)) (node (lf 16443580645) (lf 1117010363385823304) (lf 16443580645) (lf 16443580645)) (node (lf 1007735) (lf 8707908112678497615880) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 8658067569) (lf 6936723446222775697420) (lf 1335429)) (node (lf 2214830097) (lf 837759151358033948) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 963869282075574296) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8265123247394833252438) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3391789) (lf 108863060230186) (lf 9597722763)) (node (lf 25841409253391) (lf 1135002774548742190) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470404365078690807826) (lf 9150395794262824747036) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16040943791) (lf 1004400583371014164) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3277145) (lf 6936777503711955402790) (lf 5570453523)) (node (lf 1098981675520925844) (lf 131954482479176) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 66526426882073) (lf 1135020364117164076) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 1062958370959122502) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698127515) (lf 89619861536784) (lf 7748524331441874059332) (lf 14698127515)) (node (lf 68723570860077) (lf 6862999522521609830416) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 8855419039062914973748) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 7305676339897124077576) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 93468420816916) (lf 1409392645)) (node (lf 1368103) (lf 95668450738220) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1008908577555300376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 9298276029010826690656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997285959254020) (lf 3473719) (lf 129754318340146) (lf 9887652997285959254020)) (node (lf 1433745) (lf 1080962877555081268) (lf 1433745) (lf 1433745)) (node (lf 16443482323) (lf 9298086840443081441308) (lf 16443482323) (lf 16443482323)) (node (lf 1974511) (lf 11946156082) (lf 1974511) (lf 1974511))) (node (node (lf 10182728842672787832836) (lf 3162467) (lf 7305793452179133595690) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 1080981571400237142) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 6862999539014284247086) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 1062968266563772504) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 927848735286345744) (lf 8560280150977884684358) (lf 85837127663781805736280084)) (node (lf 139100905971869) (lf 1080943082922901520) (lf 139100905971869) (lf 139100905971869)) (node (lf 843877) (lf 8265123229802647207990) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 9002839845076273135624) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 6789203541226405904404) (lf 10134560903)) (node (lf 3825524745) (lf 117658683621420) (lf 3825524745) (lf 3825524745)) (node (lf 1810629) (lf 1080981565829988376) (lf 1810629) (lf 1810629)) (node (lf 16846250187) (lf 882780300131205128) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3342661) (lf 118759872987196) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 981891933365026870) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 990910679371776148) (lf 1080959575597105196) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577896691) (lf 14967079004) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3482023) (lf 8560172056890246201400) (lf 3691192343)) (node (lf 8120639513) (lf 1135043458626453624) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 9150512897748741242926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 8559919828922833928200) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730829) (lf 98966985670680) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 85766739034136) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 9298167921729048674362) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 7748524298456525225992) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4899086345) (lf 3473693) (lf 9003056024455457079316) (lf 4899086345)) (node (lf 102816082649227) (lf 837765199141748782) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 85766739165212) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091621) (lf 801717705861644300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956877) (lf 3408207) (lf 118760812511306) (lf 9731956877)) (node (lf 11363716799950966136852) (lf 1008908582051905594) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804250415303) (lf 1116992771199516716) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48929945329673) (lf 3375485) (lf 9002893916859104002108) (lf 48929945329673)) (node (lf 138001394393259) (lf 702640711539064848) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 963869282075738164) (lf 14832853149) (lf 14832853149)) (node (lf 141303956185305) (lf 111059801817096) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 778263) (lf 131952334995480) (lf 778263) (lf 778263)) (node (lf 56630687899719) (lf 131948911886360) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 1117012562409111624) (lf 16443547845) (lf 16443547845)) (node (lf 909407) (lf 7969660049559096819724) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1335431) (lf 8657969249) (lf 8560117989505461846028) (lf 1335431)) (node (lf 6509830161) (lf 107212853280796) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 1116991671687872536) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 9150593984532266614870) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476787339) (lf 3457327) (lf 120957688315946) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 837768497676632116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 8855274910680699322396) (lf 16309215443) (lf 16309215443)) (node (lf 8855513644349823500462) (lf 1004410478975811604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3178845) (lf 8707709970787567370278) (lf 14161191059)) (node (lf 65424633258023) (lf 138549404860488) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 1117010363385823276) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121147479) (lf 1004421477716131914) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 89619861700624) (lf 8707755023276515573828) (lf 14698111115)) (node (lf 68723570810909) (lf 8043591143241168617488) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 9150593965840568942644) (lf 1827023) (lf 1827023)) (node (lf 16846315707) (lf 7305712368694143107080) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 107762072190996) (lf 10000343173)) (node (lf 3691307015) (lf 98960543219756) (lf 3691307015) (lf 3691307015)) (node (lf 14698537163) (lf 117653516124184) (lf 14698537163) (lf 14698537163)) (node (lf 136355549880548) (lf 122610042732607) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10537246853) (lf 3391803) (lf 108863999754296) (lf 10537246853)) (node (lf 16107552912) (lf 1116991671687995444) (lf 16107552912) (lf 16107552912)) (node (lf 16443400341) (lf 8265123215508996046876) (lf 16443400341) (lf 16443400341)) (node (lf 1974509) (lf 14966816828) (lf 1974509) (lf 1974509))) (node (node (lf 10182836931263069331460) (lf 3342691) (lf 8707755008982864412714) (lf 10182836931263069331460)) (node (lf 1107986675685179542) (lf 1080983770423492698) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357895706) (lf 8264952088618760306734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 1062977062656868447) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1008913528579162128) (lf 8707908156658962727000) (lf 86322065875085)) (node (lf 516143) (lf 8265105194513416765456) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 9150666024534118629430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792886373586534460) (lf 7969840191345168711688) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 8117396136133673811988) (lf 13355835527)) (node (lf 162734700691494) (lf 123156241842220) (lf 162734700691494) (lf 162734700691494)) (node (lf 1810573) (lf 1080983764853276696) (lf 1810573) (lf 1810573)) (node (lf 1941613) (lf 1004413776705437704) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3260743) (lf 134153036005436) (lf 13892706439)) (node (lf 31339638579221) (lf 1116992774085738550) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854576788) (lf 98960878764076) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880275) (lf 15839518828) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 3277173) (lf 8560280143281303289912) (lf 5838921751)) (node (lf 16711622837) (lf 819734300642705424) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 9150666020136072118318) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 7231790284410349322248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939724) (lf 102265520603160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1008892084880637976) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 981897974504865864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345000124) (lf 8707754990291166740488) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79174032212100) (lf 3408159) (lf 103365233573926) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 927837191689322542) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695889) (lf 1008892084880769052) (lf 1695889) (lf 1695889)) (node (lf 1957999) (lf 882782499154460684) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3162451) (lf 129756465823826) (lf 9731940489)) (node (lf 103915996995733) (lf 1116994973108994106) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 1080966172666970156) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250566708) (lf 1062972119954849848) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 84628054144109948558278664) (lf 3473789) (lf 8117513251714218213436) (lf 84628054144109948558278664)) (node (lf 138001260109979) (lf 810727101253910544) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304989) (lf 1116991671688036404) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360920) (lf 129751499767816) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319067) (lf 136352529055768) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 819750793317302296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 1135030259721961544) (lf 7986815079) (lf 7986815079)) (node (lf 2105591) (lf 101164465455116) (lf 2105591) (lf 2105591)))))))
set_option maxRecDepth 524288 in
private def p41332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d48ec42538462094a127c231049d09561188254850708cc14142af813e0aba168c23505a10b5611a82d489570f7c255424d84620932208c3db082114262ce85088a0f167428345058b3a141216cc23505b10b4e11a82d285af08d416b428584660a12207c3db081d102e1ed840a881b0f6c20645018b3a1402281c59d0a0516d62cc85b48aaf166c2ab45538b36154a2a8c59b0aa115562cd855488270f6c2094f8984664aaa2eec5dd1f1148762ce921c83c708d40f1520584624812989c5ef0e314c460c0930f925a21ae4b5886aa3af085c05891d703de06ca128c61704a14c3601d83e8a6174a4c1f4530982224b4a983c5cd0e3122364b5888c922324cc48848b592d622d2982c19503b14c0e37d83e9260323544b052ff821e4b4a97ec2a5013e0a0297dc86312c14be602e92f124b54bde30a860d0f014bd633886770bbd0ace40882b30421104e032861708254bce11a879b0f2a0b62978c0dd01b200b21f4c3d107d14bbe2e7802124b54bb60c581b6a5d717b431d52e9843224d40db887b919621ea973c79b070916b62c885aca5cb183431d4f639f7e3d4c0d58f62a5c71a3c34685de9ebb24b44b4c96b12d13d067ae92e3035e06c47a052e39eca06ac7aa52e18c1a18da7aecf5d1e9206b47e052df80b24b7601f807ca5b70a8c13f52d997c630ec1ca8bf8a5af228c46652d58ffe20143ed52d387a200ec09d929307d14b461ef83d909b54b3e4ff807313894b36623807317714b2e1ee865b0bbd4b26021920a9f13173c01082529eb73e247ad81ab1e894b1e00c802100f94b1600e807ca5870b640168277033a0e22960c05904a54afe30a861110210b1611782c4a57b1e6c1c352bb8c8a08b41449230a48f208c92352b9904e0f3295bc03f01054ad61ed860b081d47ce118860d049d22668f98898a567032415052b184420ebc2c692aca55f1e6c1c452ad832a077a955c65b014e0a0a954c8150de61eea8d9c69b0d2e177a8d1c4e30a4946668d991a3083e4662139c28b04e546ce212841923654a9e28f8deaa54b145c28885151bf94a8e21285e507d14a862388448a53f20143fe8786a53b205c3dd529b80720fae2f483ea84e717a432283d1045a023401c827291ab249c46a4863924e218a94cc6c10d6a204294bc5f30fae1c6294ac3d1035a488491f929391ae21964648864a523172c2e687a6a3bb185c8ee528f8bda183492e528d841a0ad2945c80704920ad2944c83304520f32943c59511ea23ec4c38957109e243c07881e709e14a1641387e0a5071a1c1df80c9053d4a064bc897b12a149fe34386690d5149f62c8881f0b5549ee451885aa4f31d9c3bc8810a4ef05dc09d5275812a09c2451c973114549ce85e8257210149c687585e721d949be09484aa86470ef419143e7806a0f9a128c23100ca0aac128526d8b3a478c0168191042149ae4c38898836b16442d581b524d324ac933c97b10e54996390924ca4c7207c2c8868508da4986355925fa3e623d292ec7970f2a177a92dc23104a1477611891dca4b317bc3b98636a4af07bc07852558f3215e43f05253831a14fa928c6870d55493e3438239054124c64998930a49b0ef411c8687054207cc192524b8f26063c1b552498f46491e3468810a48b16642bf85b4a487166c3d28810a4831c2c3ef41e38dce04a416a41e183c207fc0f152318b7e48c4337523f85ce043c09e523d8c0a014c201484592ea211291dc10101011e263cd88108f0b1e243ff8784a4731e643ed52379216261c43352358f5e19ba919c8d911990f8e1e883e2a46325144b98936a45f1ebc37e522d8c8619b2915c3d107d548a6322828b0cd9489e06081bf039208424a3c3e70cde224e468883d92c6251a07ec1cf01fa030241bc83d12be1bf2139c273112620dc46683eaa44b1cec0b4833ca447042404048e991d225cc46652218bd600ec1f5521f8dca1e9416b521d8e7605a4282521b843207f42d4887d130e24a290cc3d70d92044424d4861929a218243fc1fd123625ec43f52178ebe1dac408521582b21c7c0c292138eb64846437893312dd483e1de81570e420c943ad88b1130e259a906c7990aa5482e04d80c0810f08cc7b54085810e004404252098c6a481e3b2877710214816306832d00c2094a901c119029d480604d82a3050147fe0a780230232040c06041198236046410851fd914625cc4ae51fb8b3e1a7423c47e58512427a3f1c7e30ffa1f928fcc0630059475611a830323a9238649388e0a3ef0a8c15f51f58ff61aac4c291f3930e253a8f8c97311d1236641b88d8a3df25cc4494905907a24124a0c601080120e641c8940914b20f445248db9072236a8f6c8ed12c6240a8f5c841112947a62f785f121d923c6361863890832104478488992e622228f3c0f523cb24bc42ac95710a9478e0b18167005947860b281610059477e06480f2a3bb019412941f983f207bc3c8836d0f7a476e45e898712ed476617d811d05a9475e05880ea855f08c4157827ca3ab047436e82d4a3a7080410381dea3a3200c40083db07ba11e28e7c5e30e9a1bda8e6c2310042173c12a51cb840608240ef4fd9882e10942108fd8a39347248e591cd21bd47268e482eb05ba42e28e6c2e12151472e85d91c9a19a0b9485343e587a20f928e3d1c7239200c47f951c99eb2471e01980371e85) (q (ReplayFast.packedGroup 6 0xa7a0fcc7910f7a07e44bb926b053d4d3e2438ba5042e01dc9a75369842e11ec9a78d8b10ae1a144ac86aaa6cf10fc356c1a10f4a1552353c6ad0fd61a9a9b2c2190b554c56495892f129a25543de87f10d510a3e98a83b5051d4be66bf807725f14d3623f934d1afd4be607980cb25f14d8e33d87130fb54d7e945935ba4d206e2147cc97051e367c10c9315183e4d6c5d2807326be15642ae8d990f3235fc28d808519d63de498d852f109e215424e88f5125e153c2d6842d087e1fac6c59361819611aa9afd31526b62e9460f80730b0e02147bd535d90aa03ca9adcc1f192e0a3c6cf82191afe146c244847f1b46362c315881f0d0a4d5435553578bde18ea99fc18b0371350e93485aa957f11ec2428d8b1b46032c55dc68507ea11b2147cc97262a307c99f8559090e2e946bf822900e608541c68abf157616d4285934f10a62144472888d24ce225c1d48ceb1ae202c41478293031609bc13481b31a8604c409682b91b4618ac3338429085609849158053106a233299fcc1f262a35fc03c8487010a15f47bd533983e605fa98acda71afe4ce499f8559262a367c2ad8d99032e307c40c8079043a146c9ab8ba50b5a24b4497886b10aa03d407980ab03e605fc11193598256076a9abc51b043a206415e82b719d6368c6a1898b26ab4d142d653159afe369c60f8079090e2e9410d8ceb090a4c54242847b1b46362c315866901964d0c356535387ea10a29a8c1ef06d94d2698c8080a67f369c99f8d9f1032307c10e8d7f0a3616a449788551256253403c9339071a0e9c6758d710f221ef43348da326920ae45d291df1a854d3e07980cb08f6362a9a6cd8b0c564d2e34286aaa693206415e82b71b4633ac6a1898b268f16ac9a2c93112b14d0e42c80f2a673325c6bf8da7183e085403c93390ab215846cf82290b6a11ec2438527090a362c5d28d911b46032c34283f501e611b49a0c8f5109d4ce66bf8c1f192e369c99f8d9f1032085428d85a9125e255442a8ceb042a4c6c5d282bd056e4ce299fcd7f04524cf499d8c1f00f216bc7bd533d8af616d299dc10901094ce66d18d43266f18ac92853358d160a82999c60d2581256e448895aa66303cc997c8590d554cb60dc932b81ea4ca642a8876a64f241446953258f1e14f2991c7bd26432534495531fa3ca03ca98ec84312514c6e03980b101e94c6602a805704214c5e41f8884a62b205c6d153038bda18da92bd25703714be623e8d8aa3cf479c94552db83fa24fa961c2b91a854ace07886a910b321644ad52a3807a0304950c01b00f94a562f59302a51f08e483e527f8bda4b8293bc78f12ad49d606580f2a4cb307c1b092451b3e14446c881690e76487424f834102520b5a929c819248f15842d448c5918a24d2920c1290dce0b5a91fc7bb0bce1ef291ac235258547fe02191fea44f010c913522f87ba4a8290dc5912435251e1e88946836b08640da5215869a4992907c5172429480611892f8931b00cc93b498b902e49fa4c4c34f241d261e2f3922e930b179c91a497b806a4a8a4bcc797248d25d611892da92e70efc959496b84624a3a1f5c3d107d50f9e1e883e692cb00ec94a49638c9249d24abc59324a525061e9894081fb00f407e4933807648fa493c03d247524764109240919708cc900429f877e0a7a13ac22d04e909c61168270887b0f5421e45ab8b2216aa1fec3d307f9100e1e98402864b0ef419242438456090a150c3bf054110e61ea8438853b0efc14e42c7845e0b1a24cc03b07c90f5e1eb849887ff0f4c1ff440187a61002202c3d3080912561eb8494892f0f5c24b453b8b2614ea29fc5930a7d11ae2cb846a9103232c44048c59196231245dc8cb11752246465889090b3232c42c41fd926607f243cc93310f123f649988fc919324cc48e48579266215a437c93310dd003e464800e909b232442648479192211a454c8c9115120fe493883e920f249c483495592ae255247dc95711f5239e4ab88e6913f255c44f488f92ae223a457c96b115d24364b5890c91cb25ac472494d92f625e248dc97b123522fe4bd88be915b25ec456489792f6225a49dc9871275210e4c388429233261c48c490b930e242a47ac98711e922f64c388bc9163261c4584729929a1ca24afc94d12bd248e4a68922922f253448b48c7929a231a490c963124123b64b188ec922b25d448a493792e624da41ac973106923fe4b988fe8ff726343fd493f93161fea49ec9890ff524ee4c287fa8e53259439445bf927616fa49cc9390b7d24de49b85be910f24fc2df4885927a16fa0fec88503f9220e44181fc9103221c0fe487d910207f2421c87d03f9003e421800e907f20fc007483b9076003a41ac835001d21ce10c85910b5624ac4bd8873031606dc4bc87910f7624a44c388bd05ce0daa97ec46f08910dae1dd836a86db0eec1b6453d8b2614f2277c59509dd13b62ca84ec89e31654278446d8b2e11b221bc3d5086d10ee1ea843a886b0f5421a449b87ae126a2d4c5910b5116962c885a48b4f16442d352cb84664bf2906c59b24194b0611892c0a56308cc96552ab817a4ac2945c21f24f9037606e928aa4df1b9c937522187a24882922c2252489487e11a921ea4970eec925523d87a648f223cc59f08f109f6119827c850308cc140427f846609fa2a7c59b0a9d11261ee8448a3b3) (ReplayFast.packedGroup 6 0x72c08c543f813650f63288280957b0ebc55e543b917a0db29d5c575275550e60ca92bca86f161411292aca7c74fbc0d0937d07112e960c587930aba0db49f181b88c7f24ec5d2463d8c7a170431f5257842e215c43c9256a86b032c10b9433a77a50c68f280f09077207c10f883aa85f057c39381fd11720c8a441c88301e105c610f859101e6213c42a8843125e05c42d6542d807a0302a15c49d0a094cae99581b2a63b16442888159263a16b2a14c87d10d605f2a0bd41703360b42a13c5f30e31509603a8184a82f078ca0b82d2a84719641415421826608540db541f84324ef2a0ec78f0f79506e9f181b6a8330b5c90f86e70aa5505e3728552a82b201490f833c91f711ac47d892ea82706440a181daa8230b0c925540f85860daaa06c11d05a1502e0b48506a813253444d54078b524c8699087baa80b22ec3fd540387de0122a00c4ab09b94c8e40c9322a7ff4c842d5514385a20b0c8a153f3a7e612744028552a7fb0f7c1ee8550a7f7065c2c48143094a076c2288550a7c309a494193e106d94fe60ca81dca7ef07cc07953f58e4e0c8a9f9c49d0aa2141422391e2a7e324a42d553ef888e4fb60cf85549aff1a14427885711ea25646bf53eb803a053a9f4d3df03094f9e40b82170cd24ace05892b2a75f4ebc47c539fa73e05f29f2c98303714f8e43c88c2a7c322fc44d538b83161e449c581b8a7bf21ac43e53158cd24c529eec043018121ce2b08872a7b701cc98f53d9893a48729ebc88d04c54f2642688d6907f20fc44a53c1807e4c6401653b7a64216a29c6c57f25594df6140827d0cb64e329a6c0c3108513b628881590b5a13b497cc90d12594b0e3cb82829237246c49552af84362afe03980f2914b032c078483b8d0a032c959428f921624a42d64155851e12241478487157d054e0aa8153058a229441d4da78316369a932c687249e367e44c86a8983f06440c9802c957f367c55f821d183d2afe55f8d9e9b4f0e649db4da382ae061255fcabf1b4535fe236841b0d552afe1478d7f103e4d344ac893124c90a3e1478485157d36660cb81de9b1718ac03b86a710b203d26b8c21106620ad2441c8551105325e11b833e91ef246c47b4ba5929e1aa255fcba51b320a3c6b88c9708f6160c11288130b6a2e946c580cb1afe01dc079884f11ea2afc9be4d71974a35c46ccc21b183d35c65d2828f08f6362c0658da30d0a35fc675c62b00ee4cc2560d39f01e52af60ca92ae851f2af49618ba5157a11f46c580cb1afe33ac36186bf0d8a367c10f8c97051e2b049e088191b4e16343f0879b1ae2366497c53c1843e49969e485ac9b33213c134926b27952b0634580cb125224bc93588f510aa4f2c23680f101e60a2c20f8287231d2af66cf8da3103e0afc9e08ceb1b32369c2ac8c97174a0a3c5608abd04464ae44139265017e02ec23087e3250a1e5c3cd82830e26497406e802d27ab06440a181dca4cb0d0c2ac821f051e2b0455e81e1255a077c09581910326052460f8361005a01cc122926527a316b49878186a4cb142c9324d998ab22e9410f8c970cd2156c6cc8197192e2e94147822303be02ac9e88c1f12b201cc42b80f4a78333ac6d18ba5251624bc4aa89291232087c64b828f27a2197c3348da7104e163492a87e10fc636643c5879b1ae2063c29f842d27aa02ac9e053d583c24f4e2698462a7a31a9c3158d7ea77f1a1c0648929125e49ac42a895525064efc078494b909a252a9e7c73310214f36345846a8dc31b8440853cb8d160a7a9e1c22325594efe14586a8a5fb4bf423153bb926216b29b4c039016d4d3e064868725651a261cc86889b2303240784c97974a325c9dd84851b4635fc3158077106608a49a79369109e205c47a8da7157e16046c885270b694eee64b8ba5042e367c9df8da727861b1435f92f91afe4eec42a892f0b4e4f2628d8c1ea78f201494253c3a786367a9e2c80b05694f0e6d18ba5277e369c5608abd104e4f0c2ac855d2776366433a867b089e166c3cc82bf0aaa153c10481a1033e128c14185df257e1a6c15a53c3842e33ac05893c1a3ce01dc6bf53bf842e15849de892f10aa4be46d18ceb07421c929dec561103216aa9ddc28f0ab215743f087991b314ee60c593b78f220db29dac65104fd239e473892ea76709a41b653b1927a4ebe48684f0a75b01d407953ab8f324ea60cb936ca74f4d5435453a5843e01d428d93a38b5a4c3c0c253a1817e05240ed539981624e629cfc86b10a54e7603a851b01ea4e6e8f285aca733032413480f125064e5e935884ea72b478419f539381a211b29c8c66925654d7e2b08724928b1e942ab4725843202c4945935f125e07bc42a80f08d131e440c583bb0ac2206410c8591125224ac45e9267129a0db41b581b703721ef43dd923f011a1914365810f0cda25148f788a3126e09c416287250d1224ea9b0c68526c14e3e00a82d4859f1e7c0cc82cf07154e360d08554a7171ef44c1c87b13054e260c7879306d94e1e0dc932901e14e1621f8550a707116c26b5323a64616aa9c0c60d24b54dfe0ac8184a6fb149c6c8537b832e15529bcc49d0a9d4dde342846a851f0f1414753758c2e10429b9c18d0abe4dc63c7853ea6df23244c0536d887e15529afc21926bd4dae22180a8a62b205c98a928aa6a31e444c5868704d2253c93588bd26a2))) (q (ReplayFast.packedGroup 6 0x3424d45fd8a661b242f183d529de23bc420895f120a221437b8495093617f42ff86010f561eb40ad93b0819f3b0c406957b10061dfc76b8edb1dc6033c3a58ed2819f00e42f2922b119e20e493780ce882716742cf8eed08263c52a9fc059010549be30186011c1716742cf842f9d66104c76340cf807217941e8859d0b3654fc7938f3b084248ac46691f12b1213541ef926f1df608bc49b8df70b3216742cf842f1c22382c28880ceab1716742cd9540ab1316742cd85bd0d8e53bcaa08f2eaa7f00e42f2922b11a6257ca9f84d4ab0f047416b553f8bca16742cd811f09561b1c2e985c50dee1ea43d785e51dbe3b4c210953eab0b016c95b55838ca219f2ac0d3450d5155eeabd8e90aaff14cca7f557b9dae3b6c26984bf2af63ad47658ec30c921794abec039245623348f894ef1d9d0c0e36e811d06060b5aabdc4bf09a602ac76d82050416166c7618ed71d9e3b2c2f28039245614cc04788cd11ae234c47f884d124653fc75c86dd023a0c0c16b836f03be3afc0d880b70ace0e746485579a9824f241f555778ea625a449e4cb986160c241e64cb38a6632cc65c83f5195155d67ae875aaae7056410e851110324c442d4520f86ae483aab8c73f0a5d55be3218903120a23b4469843b00060faaab6c59d0b3e54e241bc83711a555ae2898df2930b0a2c4c255698ba612aaa84d50911ad13a62cd859f014e196c22444698dba0b5a233c4eb09d211a423392daaacf006c06055658a1a306a067c5990b3e5592066c0cd019e20d2ab2cc4d0a1e3142ab1c3c103b9558635f867ca96716642cd94b2aabf16742cd953caabb16742cd859f081610342e5801b0891556e1a08360aab31c543ef52fba5f61bf2630c3b103b92f765ee955918ba158463055598aba157c63353cb81a24f2aaabc4592aab54f426e55538cf21232aa8c2192a9f55142d5554da52604daaa5c915119d4c5e08886c9262d55260c681b4aa8f207c9459545a68a1aaaaa1c1e70b59250e4a188d507c5550608f84aaaa7f18bc350867caa7b0f7c937553b82124b7aa9cc05b081954de40c87beaa6b20942c29484aa671e940d083888da71b4c3c882c6a6eb01949ba5465875a4af25eecbdd28ca2f7aa98c8290f0d1e264118788a4f7043c36582e7027649ec163552f89061032a96c6fb0e7e18eaa95c2a324b553be04794eeaa533db41738f58aa4f16f424d46d18da21b541b555258ba60a0aa91d4ff114f241c45355218f32153aa8fc2a3287954762e68252aa371d2c31755198502545e2e5925aaa2b065c2ab5513811e5442200c601083e013c20055118c8610e2a87c79b0fb95436241840eaa170c9c16a550990ca04eaa83c73b28cd50de1d79436aa0b4c9c915550380b6249aa80c51f198d08fe115823f04824c5aa7fc1170daa126aa7ed4d7127d25264af894890c3218409e405184560244028800ea9f714cc24d486190c2234c91554f98c8a19b2a7bd32707ad53d62ca83d6a9e71d3437d54f1802a007491149858c8a2612a77c533087553b6088813aa9d71dc431a54e991b223341f454d584fe535413e54e7916a21f2a72c15928b2538e9088180a9c31c443c054df89961e1aa6ec5d30e3102d604680b4a9b7192421c53bba77622e2a6cc4e318b1535e2cb80d103f953562e5801b04a9534e3d486fca9a318041fe54cf89e6533602d8410a9970254324843aa99306ac09e54c782521b9c16c54c582764bec37d54c38dba0b4aa60c08d016d52fe21183e8a97b026c13e54bb883e18040278402a973182c20854b78daa045c1eb54b582f204eaa59cc1b296330642ad8c20a95f257c37d54ad8d961beaa3cc51728f152ae1dd8791127552a66458d81073235a2254c5cd081e12a428446e18dca1b82a53c7910f79529638287132365528e38f85130ea54f3606893cca94307bc07953bda7fe1eda990c55b0f1e206410c93bd073e4c8247dc21f019623ec2d6549f817a08840ef51f98422048c8fc549d843a526e0c0886b293324b42d6549783421e942a9549590421c2c3c154079032501aa49c21d00ea4f4206ac0d301aa00b2a48c57f291f20aca42548d8316522e3c8836aa9131ce41a054879032156c2d55485844a16d2a41c82b2679520610f88a4a8ff087c2d6547d8e4e057c19253b9874209a49dc547b8ac206e2a3cc1590e3e13baa3bc8b5118151d616086eb0629462e1cb855b23154e2e1cc938aa8e724b4497896912aa1d6c3fa86a2a8e3478401682cb067951be34286a8a6b708640c6855d26b616a25d2c2191749515e1a79456a8db0d3c0ab872106494716a3691650e9e4712a36c74b0ea245a2953c6291311387e70f8c651886144c62a4e1fa54a4a9c70f545f9a5a341c28f8bf4a8b7516ca2f546b8a3614645f14ff7835e06c47fb5469a8d234a42ae8c84a8d3156c2b08c7ca69718a49a5545b8a36516aa33c1690a114e8e10e93a2a8cb156c5f254638f1e4c8aa30c21d0309517ea2e8def0a3a30faa2ec50f0a22311aa2dc5190a1a3162a2cc71f0ead33c60ab815919e1515e0ab944e8247049c0918210a8ab18ac2145453a61e05f2a28c1df255a064c141544f903a087428e93a2a89b0654108544b832a0e22a24c197088a15526d1c0751b45511e2c493a1282600b2a22c81f0cd21e3c2ad87bca887064c9b5c0db26d54fd60af93f4a883) (q (ReplayFast.packedGroup 6 0xbec17c81dcab3b082caccc6e105ad551e11883db0c2e4972a33d46702d212c428349ed8aba16a24f5c9eb13da177a71ec50f1c79542e299957f0ace53ee490890285e70b0c17946958d2a177aa7bc669102e1aa2a64c0cb0d0a11b2a2ec229106616d2986c09b05054b4e40088070fb53cc6410877e9e5f088c1e64f298e221e1278fc6852a8d3bde0c68e3e9d0b08640db4e65843e521a71fc219037138f640e945899673c9c2748ef2994f1b2c16249e38b32166c6f98ca90ac237e2147c81d043a0a3ca3c497b85ce3ae2423c4172619033670582050416186ca6480cd0976211c4bd8e851e52033c09584cd03b6186c0678f31035a16742cd859f089632cc78f497b819a133476b8e0b0836211c066897b09c615642ce82050416278c65384d303b5278e27185990b3a166c6f4855d1bd525ee06684bb1d9d211e22d80cc8a770444a7d40cda9923b4c29d80cd1d2212fc7618e911c163acc1e9953b1d723b3c42384e30daa045ca7b487f91fe0f5a423c97b1c9514ee30d80cd019e39cc0668e911d6647541938ebd1c16186ca6480cd1d2212fc75991d5064e1144769880d10061e1c7678ecb1e5e14cc275c4d11dad139e17e82d4819b4cec06644318b3a166c36d84aa819b53240668ed302ee392a066d4c91c16186c7618def0bca00ec1f488d7108e21944668eb3100616642ce880d0b36167c61f8c41187a310c4f1959925a603340868111021e3ca477b945d0dba1e1c388950a819b0fe41e9858f026e033441a8219031a10c42738e3f1cca3ca403d84eb015a220a273c58f09ce138c71e887f0a754b4e2cc8c430b3631042ce8c3f00760fa446b88650dd612dc36d84ab1e6204349695599825616742cd85590aba135c09b86db021a12aaacbc6dd0e315326a6484c71d855326a64959d2b2e382c20b85e50c3639cc067803702220fa446b88652b3204dc1a8813cab33130cac454c99d7a0f04a6455899ce606b476b54c99d7a132c748803b1c16105c2f283e911ae2194ace95971d665624088803b1ce63afcacc94c8ab3f17cc328956aab2f565cacec4b11d9d4a5e2f992970fae174c33e559b903a4d6aacbd59709963a4401d8e0b082e17941f488d710ca044475984c30782566cac4c2fd2b11566eacc813d1dae06bc75f55999d720b8c75f55899012082c36e832705aa0b4c1e0801d2b11565e7598ebd04ba392c91dc03d00b248eaacac09b054609f2ac9c36f0771549e299952729dd0036321800ca7e3210c9f855918046563e00a80c0ab1b00041f45589849a55f61518388a5a74b4c09b945d0e164c84624557b875e1f7aab8c105259155ae3eb867ca96b07449ee53c9822252d29d8c4ab09b54e6e020953ea56f096c72551e78d7e0afa79dc09b05013cbe2ce859b0ea238662718e189bdf106c20b8f08999b087c8f34985820a482a4a3cdef1999033e067844f128d02de14381b1016d251e7488edf019e13a476d8eb5089a3b5c4a38ec3097a3b3c7978ed3130a134c77149858bc21d2c364898512923ce2797cedb09d23ad42268ed7128e132476149478c8a0a2c04685e107a200e47978ee3128e3b4c2598ecf253609cc46688d711a20d8c47f884d107a0c0c05b866f1d72157ca7f49479e5e3b8c01c8645051602342f08421128e0fa413988cd11ae0d8c47f884d060602dc75c855f29fe12fc7674f398f5e1bda797c3d1130a224c94d4f158d921bea776c023029d38be46b884d016937be717855d1c692d0608e814e8c0748ac217d3c9016d033e0678e9109723b6c3018def1dbe17847768ecb0c863c5426784c51dc63b0c2178ed30842251c3d88b411d7d3c560678f1389a23a42788c42507cd012e02592b69bdf180c76f8e91019e133c146828b1db617840678e911dda3b6c75f8eb51683075425c8ecf1d8613442c3922b1dc60f044698b410d923af44af8def0df53bb626780391d8537be16d82e107720dbc75c4b418e9621062628ed28c07117406746018ca20a0a217c59d0b3e3b0c7718ecf1d963ad41e885e500721b24915822d0c92233449b86030c0210ba3d6d3c907d117f62cc859d0a5d104e0588d10819f033c748415b995e15746fe40cfaaf63b5c06787ad0826132425e8edb100620343bf85fd097a2104299815b084e106c730956d1e2521062cc859d0b3638a470c850d02b517f62c7859b1c7e3cec7948533168237bc2fe44139dae55ec06787ad097a3b6c26488410bc61d2c79486c91db63c4420986031dd93c463008eed801a37be32184591e7121062cc859d0b363cec7978533108255ac70b48418b3a166c28785191bd11eb676d8f271bde1eb43a588409bdf200c40684c90efd1eb676d87ad1083132478f47ad82b6109c20d8e5f2ada3c420adc5990b3a37f4a2e8dee819f3b5c0678ec302b63b2c76d85e5096655f20adc0cf02b612cc767415b9d9655ec0ad8ee28f57032c10f85bda73603ca0adc5bd1dae033c76180391db6179491588cd11fe14cc24d8115092a056c08691f1011e10dc469892312be235c426850b0b1e1eac01f88410dee1bec3d682db029e069405985650196087c2d689291c76210a420c5990b3a55c23d5ced7019e3b0c01c8edb0bca48ac299808f11a6257c46b884d0b3216742cd8e4b084a37ccab885bd0dee158462080730165003629983d529de23bc4208905110a) (ReplayFast.packedGroup 6 0x496aadfc3852b7e0e1ab63c19d05015b0e40388012d8558c640c81330ac258c2b62ccf124355b0e33c85870fb55b0624f8504ad632054b58520d840e4832b58c2192d615afe24794788947128c21f854ead7b010c0a756bb8c9619f2b5cc19507560b241c356b78b120782b5ac231046a0cea7aecf5d0eb15ace40388010b0e1f7ab58c39f2d6158c610a85a9125a24ac43592672c620602b58c5610de65a56b4a85a8ad5f52341cc818b28351a5634c8694a46f145c10d9236ad5b4c3c0bf46e782d21b9ca835195a32a5972373c6e706815aae1ef83db14b2541c52256a98a0a14040b3840ead4f0f7c1ed8500ad4b08d41ef86e70bbd5a8e4e789d10bbd5a865338a690bbd298652f8a610bbd5a7e1779106ad3b1e4c0c7853ca35f43cc20c90e8a32b1c7c48589670eb51d760bb90348eb31d743f487589fab3f548d7842523295a6e0718210ad3315d42aa56978e42574c16195d712ce079c45895b2ad2b24b44958969129a1d5c3f792a89c7f38fc2d35693813e0a02b48c2070a1156ae0ab95aaa62308740ab93108e4f03440af8726ad1f1e3c0c687bb2ce3260c0db53b7a76e529a9d7c6f32ce11c9e1fa8727275d5a1eb43852ea2474494891568d82ae5a2e28d881927455a262578508ad0f1274a8356858b1a1f82b41c1970aee1552b40c57926f548de03a9236a9c7538c3ab567f86de09fab3ec81d0b5959ee011801d01c54c4698885a6acf305a41a05677895a118aa9bc215102a158428e93b72a6d59d6696834f19e54ba697485aaace70d743c05269a4d216a2b37d0492cde444271fd2691c7d572e31495caace31ee43f78756acdf0b9c85a566d87520ecc16b566b877a1c9ca02947ca75f4ebc236560dac1a37ec28f8e32a46f0564b2e92370309572e10e95caacd3055c1a792112ba5599e09584dc8d47206c351566582ae4e8ab2ec51f02b25972a32c2c928c9598e1038340acc3055cad9565f84324cfe1ca933ea33320748cc565d87ea596e38f84f0a33308748cc5659903e16b2b2bc1570301595640f85a4aca722d419253bb83e611b28ccd46d0a3a4eea7e5d1991f955946212841f21c1593e08c816aac9b1c841a7875aab97207cae585acac971c5c2fc53dfa7be0602b24c71707da17e28a0c8b902ae4502b23c1250421347e28a8d1ea42348440c25645903e57d28b1c7b50f62458ab21c49d0a5d59063028404ac7f147440e963d830a48443ab514190de061289fc169067d44ee8a0913b082e44fa8dcc51b28fd46ae7f791ab083246e2b1dc3af0fc158e610f85190b5a479407649898a3e2622afdd5fb2bf1583e4588324a36b0494b0751a5831a4f94a0e519fa36a467c20e91a4a36b106421191b4ac6f1df431e4d43843215746a18ef6ac6b584c2aa41bd86de0c4a0ddc1bb03ca06f2b19c5272489061e25b921c8307061c0f38182ac6307b40db562f8af65172b16c52728b958ae2b0941f24d206f2439c81910e558a67198c690a22388ab13c58908c5589629784ad0a11588e0308252ac43443c7bf842521d5587e62b83f5189d58761739036abef0264afb561ba4820d02b0cc81d2bad585e2ba87daac2b14446f655f383420e2aa94c06524b5484e03095f29fe31c849098da29fc354a47c04fd98de651627e5cfeb1fb23f2a7e9cfe11fe2105c7e956138342065c1dc561180c613e4208560f86e20b5ab06c51b0a3a3802b05c56f093a1352b04c51d2b35581e40a86f30ead581628e8d2aac07004c00d8082ac031c840ab92daabff207410e851d0b59559e0089566abdb42f4af68f6eabfb2fd42878bf0abf7147428b8d1aabf32fe469685111a3d57de0e280c0abb7010caed55f58a364e8aaf9c32d04a557beaf795f31ee610547ba55f3883a108c87055f18a2e4dfa950c013254157be7bc90e5083243ba471c3f526a613c448588e2abdb106485f48e791ce16b2af5c375050557a628c8becabcf0fd427855e5830207b40d955e3823a0b52af0c41f084a467aaefc52d091947063a691c0abbb1bcc8b455db83a2053c01180c0abb3048c25555d78a325756aba85acaba71c843ad55d180b64ad2ae7cf5d0b594e3e9c783868d471a8c3ad95cd92d2254aae5c92f2b93255435155c78d964a52ae2c15927450b1e365810f058d570e0878ca6ab83006c14055bf81460a02a41c52d2905539628b94e4a85f1654a1753d1843a4f4298ec21d26394e7610d939ca637085c98d522f8ca648baa79c5e329e556ae28d95aa816f023405b4f398bce3ce2adec03b2455518e2ad9462a927146ca49547b843251ea6d1c21b1b454f8e3d293e2a6a30e5c9a84873872621caaddc5e907c55676092959c93db08644f64ef78aba3bdaa16c0ff28590a3e287828eaad717ccab548478bca211aadcc0392455535e1df94d6a74316249d053638b0e4d8a9afc3a126bd493e1df924eab6f0a2cadb54678e76519aa46c399291951262bb9448a75315dc9d4529b87a24a6a4b1c22d12c5524629694909e23179478855b7811a09c63228270a97f17aca5f540b8e76502a972c5ef0ee24b92adac6070c122042a95c60d2a5556c62b995b0ab671c8419155b1893a56be0cb8552ab5b0bb47c055ab80f20d2ca3055a98b9e171c31a55a780c61032254c01d02c612a2ad2c60f081d568e02f8210ab43411417190b0a24b109420c912485f3)))) (q (q (ReplayFast.packedGroup 6 0x1b5c40857db842e0e8405881b889471e7425152b3842e4acabecc14302924bc299ac0d126695f5e31391810a3e1fd43ad57d58e5a1cac2ef57d3905a0d7cbe652f590524bd439587010f015f4638f85170eb55f3e39785290efd596e0ac85172cb55f361d88f2eaf974d54928542584365092be4c0792c895f1e413835f2e5d5f16296857d28b951fe40f947eaf8720843ed57c1903651fc496892f12d225543a987f50d555efe7f982e71ff95876b0e908eaf7b13fc0318410af771cbc28352fb8bd624cc36592faaf73102caa197b78c262042bdad5b50c695ece289916caf6308c415a57af9f120ad2b9cc6272dae46029e2d3c50681573602f840ca777189c34395cd2945226634382a11132460640d9738827f1a2c9e6813f054145b6342881b0c4e1aac4a98959121a4eea7ded16d230210947de53bb91fa4eeabd6c68712755b3e2e896ceaf571c7c28995e6af532934528802caf4f17042e5867caf4b18a41a990c9221e42841e097a38512436aae6d5cd0d555e8602d8080af3f085c1d080b1234926263168988af3b193433e579b8e161e02bccc58b0fc55cee40d973aac3705a4a05921d2a52586ab16c57d2c595e5e38a87e29e631c2c79857958c6618c492e413f91fa2282066c0cd1db504e609f800502715e4e3058638aaa317b42e5864d24f218daa75c81f2aa1181e30394ea998b389c71a855f19895e4631586a6ae83197cba056c18e665b02b30c34f2cc11b9e39d86e6a7271a2c9c944a98e6612a2a5fc035297d5a063cc9680a27f1cec89f55298c2e54a2a24c7a1289150e61d7943888cf165c23351f987b647e29f9d3fd27e549961df926482a7055c0a9573fae7e5962bc7c4732b495d2e357974aaf1b18a431695fd9bf637d42ae8cacabf7142429755f9abf257ecafe578b903a16a2b56c21d2d595e26bc290dcaf0f400c1459094af0b5e1414682891ff55e16bb99000af07028c1bd812503455e061ca8cc692432484468577f9ff20a1c83c577d8bd60f8a121c05304855dc6bb89104a24f449c86546a38c521a8abbdcf4103625d72ac0c81f2b025952843d0871ef53d6e03c8f5aaef318441275347903e4d1c35457778d9600e494a512b8c8619148955127a1220a2c7ff4f459eae09647a24f91a24e3fbc12c8f90a24f097412b9126aeeb432c7bf825721155dce145828d21255dbebb78f42aee34274145900aaedf0a2c7b5575baeb63dfa8b7d6ef22dd5db603c8184ad670ecc38a96b29e9b3d3420b8f56a377109420c91baaed718b43158c68aed3189c40d9194a9b70254a6d5767a12a0a1c8015765844e0ecc95c576384ae4232bb0cf432ebf0a1c7b5575da01e096c7fc5087a212096c84350f98bd64442841d0f904b6420abadd08b04b6443abacc0352b8d5d5e8448f7d1ed209647b75089aeae097412b9088aeaf41f412d90c8aeab17a42f2910eaea71844155925aaab30eccaac5751806a4a52ba7c8cd23e210ea840d0e92102096c7b9574d9ee2436c12d907e91d323a421c4e3f843238faba5c6072e9317b431c554f903e553a953c239254d5d1e850825b20f15d16822817521895d0e01d9294ae8317a4938573f903e5512b44d6890a5d5b361a796ccae7b207c10e93a6ae7759643139544ae73189c3555737831a157474257358a0e387ab99d655205f4d14353489f883240ba14ec325113e0a72b98c81f274d5cbe3868780ae5b1c343c156c797f2146c68552bda5ce5b1c95e572b995614745eb55e9a8be1474af45729894214bab93c12909b55c963c7818d0abe14f2b38d6710f792316a0f88c51b4d4ffe9ff87baab9f207428795cf1c795c8ead981ed06d55c8628f8da2ae3f4904a83545982da210a908c15924225162b8ec14b03c15c6e0a596b6a48f205428e9246ae3301d4313871f02b2238ab8bc5950e3e4b6ab8ac5172e2704ac0c0571186aa1474b18570f8ad258b2b86c999132e478244fc89f116d375e1cf8dd6ae17149ca05570988be5172a3ed47d187d5c1e4a687b6abab207438f850f2ba95b6e16496db070d59060299640ae0b087cb0c57038812019aaf2c21502665792b80c64324614ec62b793b0adff047c26a56fda4820c0c26b56fb8726326a8acc1df098a07628aad15922ba105c8aa53b78ac24eda473c8e708512d2628e851f161d2c6658c8b490a3627f2b14d6292dfa5bec63156fd8a3a145c70e56fb8a1e315ab7cd04b05ce42dab7bc6dd05a95bd62508504ade70d54b5856f19b0235ec2ad8d78addf5bbc21084271f715bbe8b984231f8545be8c3916f084a3efab76c6f31af55baea058e1e9c5b157471655438c1e102aa2dc5c12a85387ea2d8e1eadd305640ab8daaac570864b1555438b861a7a8dbc6271fda469e8db8419234d23e61fa846d11f223d448689292a86579ab73c099012e0842022c04501815b96008801301c54eee38f83f5277613c2b71c65505015b8616193f4adbf028c10856dd8582492ab6dc20706793d4e2128f52adb315bc2a751dba772476ca53569587e614224c1c78f0abe06344c1547b8de62074b4a52698ac249a4a3d56d7ab9a1d62b6ac65504fd5a9634b869b10160f7cb5291b304620d02b69ca51149a177ab68c6070c715b3e00f840ea55317342e9869e930706dc4c192a8ad9b055c39094e2ad970f7c1ed950714b15b2619e833b02ca) (q (ReplayFast.packedGroup 6 0x2154a4058dd82961372c6dc14b0e31636626a84d70e2a053ac6bc56d317d5cee28c973ab1ab0e64a5358d38a663f9ac68c3dd07be1e642ba854eb19f15dcc5f58cd8d3a0f6c1ee80e108f1632e103820103b9632610182b4b18f01cc4d458c587b60f743488478b18743643f2c7e5221563061ec83dd08c562fe0cb93fca337107c8cd5397a9024e5c9e551fb81c247ea17cc38907061ff417c97ccaea70d74398833d0676083c0b2975310214bde398833b25ee5b220c8c527312105060c8814103b931861118c60837b06f418b41c7802a004c0e381a2b17b62f482682e5207162f617182ef217162ee5f4851b19bd1f463e887c7102162e6c5c851f0a32306ac5ccd7b0a3a304ab09d61306f24a42c5bc4f309b9079e39081e691cf207c313851911cd4ba610c855d25d162d628c862d11cd62ce2b0821926455e6e410979ab163029422454cd8c261cbca6645418a821e9a2a3c54709b940fe81f90eca7e715bc9f958af8c96193440858ad8a3a055c1a79460ad375b9cb4d58ab873e5c42c54c731292953762e194dc825304a490e58a782c6626ab7ac72f2de95d5640588010f0d1786baa90eb0bc243a2c52c7010e12177a8e0d1030e9a441a8dfd1c1237d628e4169872ac0b58145fb58a18e5e1cec1b0550f904e543ac4fc28104fa19641c3589d83a25af2c4dc72f0a09626682482e3216947ae864874b2199258ea6d91eb12c5625e9209224b12b08642ae85aaa8ab596449688e528a95f2e315881f0a365f2ac49c21f2cf94c2e9858138ad2f5a5c03b807916b55a5e5c1807317d959e639d9678a8ef189cb4b53f585865044a3b93f4b12315f441285b4b01311bc89c465b814e196c14048dfb012237ac47c6c30c79623630688f0b11711bc207588990c604e2a73c15729ce5982b8fc18b073206e28d2c55f23495a16b8f9224a4fb209c1da9684923708642ae927d123614f2c43c5cd0b8a18ea9e7c59d279d531637082d8894b1b2408894c48337066c2528550b10b0aa492d551786e20b6207ac2a32a2e232a077c0ef03d203d2b4bc519103e5a5ac41c3bd02ae2202a1bc79b104a50dc1d784610fc114fe2d5891b0a7d62063f7836ab0ff19a4bcf587d84ae096c3ad587b8f364a12c3cd7a72605619e13e827f0046619aae0c24f049a172cae05835873a4c52b40d02f25155026334879104d21ee4a04928285e30e4c1784579905a60d222ac1972d0215e492a845503bd5b7e13e809f2dbd61de11c80c90d0e25cc9cb80f2b0eb0d6489f480f900e203c40095b524b161ce1ae87310f0d4e7e1a88073043604cc9cf931ab0e3146c2d6586f8d0e61b640f954528fd61ae40f93bf28fd4e6610b9398b0d320544c4c2391311619e2e585d305ae5b22c32c62904c5618e5528155154e597455542c5822e0b12b27d64f042161861468ffea1f3179487c585f8b96170c31b585d8ba2172431b57b184665ec2c2dd40b2a5244fab23c1612c8e5e1e398833cac1f17c4305863aabaf5e1c87555d388de57429abc77126ad1c9e345872683cf146440e862d069a08e4ae995d712ce079cb07466f8c8a19bac2cc94b2981615e2ce859f30756156ac584d4a977138ca5d58538d864962c28c5cd0c71613e08293dcb09b17b435d867cb0971b2424d5849807640e2b91c54b0a8a135a455c3c121510bc61a482c30f221bccb9188ab05e15c8e45888bd2e45611ea9480e1227161162b08219280d610e3dc87f10d4961063978500b07f1c3c38185de8d371a6c408583d86024892c1dc60b081560ae0cf982ab07312742a8441388262ef29f2d3e50f7560de6558c43026635eac1ac35d1e5d60ce1ac9288b06306843d28386b05f182ca66582d86860f32327c3dd0be6193ac15c19b0059129e3ce84a70bbe11142a744a7894e1cccb5456d9888a5b62bf9c34f2fe525160d08944a83709a4a0d479d8f3a1e842ef58298bd656e2c09c5eb3025609e15195288007165c2c98002b04b06b4477982392461592327c64f0bbd60862568f3c8d671acc408581f920e258221ec5970b260254324843c9c4316542c88dd11a360e5c71054f385da53cabfdd80b2ff6603ac0ec8290e5e1dfac0dc82b2f9d6066c0c83e88007237446c88ed119a10dc00183e8b033552c29058078b2e164cc03581789723a0ac0ac295057d604e1f4932730231b242c98595092953ee2c985950d92603ca7d8494b01f164c2c8980eb01b164c2ca86c9301a0faac07c7af0ac560369938494b017165c2c98643086953462cb859529a1602648b8522b00f023c21b5805a64e5ffac01c1ad2ffe53ec2b25801835a1592bffc5930b2a044424b57fd886e5fee8f8891ea5f308042814971809e0ffa162c6d5058910ee321843a89e3596497c84f0827f034409f48918472574c12f889112e15fe63988810afeb19a486557f38a3e3fc2907c21b00e6483ab28c51f2c9944e603297f48c6718cc31885dea26f1cbc3c04f95a26e44e420f8f94a35f5fccb2891aeafef304c0398b98afeb185c20757f39efa3dcc20b8f74afe32eec0398c48afdf01e403b8b5cafdb343466f86f31a155fae39b8506a8470ddca11503fa07e0b9c85557e98b96170c31d57e78dc20b4abf2c07317ad5f8e0398c30a837062ca0d8da6996f0fd465b46df8dc61b7c40857e18e6620443718508afbf183412957dd8db2) (ReplayFast.packedGroup 6 0x32c078885124ce5f6cb8f818d15fa251459f46cd9fca02c410b8559319a1b3448d8b31160a032c0c58395270d246e0588217102e19a49c593e715d91b361ef83dd128a3f9405882170ab2633436683a512360e8459880cb01e22154497928b169e4a241af83593181246e7f288a581624002366c0b1042e1b347a88ac9155e205c33483a123491b361c6857b016215643668725167e2d544528ef68d9b2d1c5a78b3d102e61fa30eca451fca15642be82b90c3a069401380190182085cc6685d90b8e17542e7891b0d9a298248dc217319a0f741ef80b112362cac5a3948110a22154933892f2cbe16ac57e98ff128a0d7c59f8ab907363bda48dc0b1319a4b1c47b807313d227cca4091e5251523de0588f428c3b069415c8027003203042be88271fca1564c6685d90b8e17542e7861d079a07fc96388f714c227cc05880731e8523de10b86cd016223dc1cd839512364a2c666892f10aa520403989e8923727ec55c8afd00e651947a3834b15b923de05887251e9201cc4fd46cd8bb2171c2ea85cf14aa2994b5180cb27b64a2a30ec7a90ab20e341d497a50aea18745328b3f165602c4a4093291ded18762c88217079e207c392928b1322295452e8a491252032c3428f1f031a1e4c1dd893b268e188430e88f712361b34b8057a5842e17642e385d50b9e29845938af90162032c0c59386ae1b0f6c1ef815702b2560656c9515aa0e2cd27f2cfe50af626fa7f2cfe50572270a7f2cfe5133a0864c6689b70ab21a1440f85ab125624bc4a689552a2a271441689a12e1a26c4ac0838d07420e6c4e489a90f361c343ee865f0d5156061ef83dd128a26eca229580ae1b207c2ac8395294e56062c389c8a94f19a4a535575935a541c4dc55158ab23f944ce98cd136e1a1431494eaa2db07fc1e64fe5b19a26dc2cb855907ba0f7c7f289ad077a45b44e2881d0e420ae44e186852aea24a449d878b2a2a26ec3c7858d139155d640e85a50a3226d28b6c2b90ab23f944d697d313520d142c689c91386171c2ea89a10cfa19a41ce97f5078243727f2c5d90056171c01385d500323f944e297d306ba1cc42bc89a9057263a41d389c3134219f44e482d72fea0cf41a8970c9fcb0f6c1ef95071372088cc6689b70a1e3f944d483b106b24ae415c89c913861a14ac0866913413f961ed83df2a0e26e438f850f103a0d4c15c89c30c5255d42d24a45948a0ae4c6689b7138626d47f289c5091a5174293850b22da26e2907c99d317e26ea7f2d8cd091a577ca2e4a45b19a0f641ef8a451fca0ae4907870b2bbe1352907cfe5057256a4c748343076a633401385d5258e483c246945d286e118428582830fc61bac38a98fd31ee5ea452a97a5154d63f61ec83db235e2c5abd4c02b0042009c00c86852e725ea4bd28aa4a41f3f9496382b931d20d0c1da98cd07b60f7cb8e83612a0e63f490758ffb1fe2d2c40f8b50b1ff206c40e8b46b1fb56a4c7b881b165627ec58b9237166d483e96395a931ee63ec58b8b0b241e279ac7dc3d907b646bac7bc3d907b646bc58d4fe585723f92ae5c6852b953f962e385d50cfa3f9411198cd0bb200841ec85cf00320f741ef83c1079212342cc94852922149c28580810c72118cc7b83590e3213740df98f931e20aa49098210b1f32d545988b5714022cecb8c8b20b1ef171c2e786390baa19f42ee98f1318163d629498e2b1e35d6c84387b52e99636e2ec85c707b20f7c26b98db09a93f96c6682b91fca4a242464fe5857217642e383d907be0ec4c78871909ba07447f258f38cfa118ac78d8cd29220ae424658e984460ed495c58c196aa2d5c5008ae516425fce40d86292fe52916013801901822912584cb09169d5b2e01583d900320f7c26b84d50e22053a452c21710ee499c42a892b283e22945935007942a541c5114a45857229147f2d8c10b8e175433e4b098aba2d12522d8c10cbe63340158021004e006433c8b091fca085c522900714aa299406597a92f2201dc9a1542990ae03ca803c2170162401c7a8c39b20013d3e1af9288948b4b1cc7583dd07be291459f8a6513f602c40398f551ea214cc7a74a45a58e085c5228359251250a40588f4300e627a441d89f2a85317642e385d50b9e2744b658a610a2263a2522d2c7042e63acc7880b114aa29744e88a450b2e032c0c68073077a055c1a58f41025650a2c78c2171b1663c403989e6b1e34b1c7a14fe5b19a630458498eb0cf2209c32f83df144228b4512859701961a14c788a15077a4b1c4e6821b02ae01cc079884f11ea210c9bb85390a6e3f92c78c3db07be541c51198f125120f3451482132e6214444e658f187b60f7ca838a2306ba273451898ef9036483e314920e961363ac33c865f0bb200ac1ee83df071a1f5c1d9966d07822c245128a1131da63bc8618533218163be1a889ccb1db443485982e1218d2c26c7680b116124032803cab91b162a92584c0b107ba0f7c5848b3f201214cc8034b098162085cc778d8b161163be06580f10527214444b8292b1db00842e383d90b9e00641ed80810c7246bc52858e98bb2171c2ea85cf14aa2994c748a60b1d70f741ef9520b1d31a14b984689a83e21cc34453e781961a149f358e7967a2be41cc968eb1cb63942af856116796396514855b144923de9bb88f712ad638e39796a6b1c3074426e58df925e))) (q (ReplayFast.packedGroup 6 0x523cc8b591393e6145c5a54ae9964e2ba44f4487388be21cac85c0d708f1552eaa583e4a3eb18a48fa47b78f6e42be3c8878f15e921ce2bd8873215e645ac24c3bf215942be8578872a8370fd49c953e78d0a1a1c8edcb27319a2a3256ac61d15012aae40f868523b521ce439850b31c615ec5558ad513cd476ec89893ea15b18745464ad59622147458d4aab8a16638c555851b0a3e2d2a555c50b31c627cc28c89fe94b315fc51848738bb2171c2ea85cf10e6646c59c487390e62cd42bf93e690e7142c56a858716760e342ac85d90b8e17542e789eb043a2964c858aab25a21bacc24821d103215641ee83df02665a3c599894510e62bc252cc61d150a0e341ec83df074a5f4c3888af11446136c52c812b28352b5656a991d16712b56c8c8a230bb200ac2e385d50b9e0064416861d13d62a142c38b3b23b642b40ff83cd06be0d74555814f25de2b541cf81330472413a8edc81927ce2cd2856d9191446161c59d861d150a42b41608559004e175452c828107420e0cbc291db15e1646685682c10a16009c2ea857f3232647c555861d0af22b541618af1032a0a041c15919966a17642e385d50b9e646459c59218b12161c51a587780e661dac8fc14b0e224b42c8ec5d90b8e17542e7991b8af62cd4c8cc51d13d5644e4989894a15b15ec8569913166a645e4f985151621644e8569299a15e17642e385d50b9e27ac28d8b0aa15f143428889e6a15b42b428583db07ba0f7cb53850331c61c6c3ff8805101605441038201041a155c23c982d215e0c8c45c929913fe2d0c5969913146208540c694d7a9ae645630e8a94b227142cc7183db07be140c1ee96a7040e20142ab8b4313fe1c6c0a890af064622e449899130b062d2ac89c21d0b16521c5ab5299a15a0f6c1ef850b2d4e1ffc2818201305a4a6428e99130b122732c89c50b0a3a0f6c1ef8503041a0f74b53880b08f227a410388050aae27bc38d8151215e0c8c45c8219031a535cc39c61d13a94a66856857b0a165a9c38d83db07be1ffc2818201305a05448578323117208341ee880b08f2081c402855713e62cf45938589145208540c6861d29ae2a32857c50b07b60f7cc71950713ba2b8428e857b15b142b628583d907be42bc16d90ad31c6642c94c87d909b54a662ec85c707b20f7c38c84daa5271cc43c150e38de60d4c86650ad878242bc2ec85c70baa173c9498589215a27ac2ec82db00560b5c1b9836f06c60b542e399130fb21c64871850b07b20f6c8709097200a09cc87a83db1d8e1cc42e385d50cfa0f1494c9872b2270b6c015850b07b200641ef814f09b5438e1ec83df09c6438c804909b04e6117487f50ada15a17542e792930b8e17644f55293a15e0b6c28585d90b8e642c96886eb0fb21c6494985150a2215ec588590b80560064c855293a15e0b6c1c685590a16176401583dd07be4a4c16a82d70e6262a44a2837316762ccc4169873074e288c09982152d1e205c40c8b37166a166494c5293a15e4a4cc24c58914454a4e16d802b00320694099814f06a2415a857d29330920754c8a82ff217261240ea9913322a645c2ea85cf0b8e17644f5991b05fe0f6485590af0a366462857c5eb215e1b2437d929512ba001443f591b8a3a64662bd8b34b22f612494981d50a161564c8a830505fe04acc7199171462273428e857b1451645e28598e3214e0e941d999170e9e42e2c8bc9ff16ae2c0410a96aeb22b00ac00c814eb227006485682ff168164461df861d14e142b61ed90af09c642b2c24d2930a164b42949c5d90b8e1f6426892930e322a9428598e3155614544ec5293860e0c041ec90ab215e6444c249039082a429c9e4929307c964461ed90aca15f0f7c857590f84162042c86c5d90b8e161c38c590b83aa053ac84c7310675641e8f888cd2b7164160ca8382b207042496358dfb1be51fac80c31b02124b1c18d55618b8e1754ab051cda43e153a87ec58909a90fe608b83e5119a47c447f883508720fe4a5b50f7903249a22eec61d14f90c6e2e383d90b9e0f6c18d88f11f950c6e2e385cf063617747bc88f11237440c12d908486373de418d8359218a171c2e7825d11e2440a18dcaa50bb200ac1ee83df21ee43f4c818ad105aa42c4161891b0a66440418d90c5320242c417295a109a2441a18dc31b0c3a473484259039ef22a94c81835113cd640e86285c70b9e1874977835d210a18ec12d9102b2030f0486b58f789a2118ac60d8cd152961fe40287fd0f055cb6410972caf5314cca65574f812a1924ba757a5900a1f72b88cae52a0e2cea907c5590ac2156c9074a5594aa034451c5701877a0efc53a5465843e03c2a18c21f286216aa9f3c52d0af65b2a584d8e5161228d27f2cb55157229945a38b5113f628b41d097108c3b0adc30e4a4587b20f7405e858d08c51876522861d0b123f929edc62902a93f9615c8fe5319a288451680cb0d0a15ec514821f103e33ac50f53319036032c342862926614e2e1978252a65327348d2c3b50af22772366c39d1ede0f047b8461d948a18743664ae98a3a144459698f516451b367f298cd0d9a29540658a6d042e2ba278fc1590a224e8a574c2b914ca1a1440b8ceb14a11b3615c86cc932327bc4a289e092370f741ef8ae9128a2c32366cfe50162069401380190182085c2ac98cd07ba0f7c3668b2b16aa) (q (ReplayFast.packedGroup 6 0x13742ac85a9125a25a431198ad0b1228523c6c2f30256052c0c081571429188e40c82f3116a1e34311964c8f1b0f641ef8a150da7052c2c484dc8c47096ca3641a78da664841ee83df034e06340c58b45128a2c120d3c2f3140208745ab881d0da615642d4892d12d222d4435816f05b60f641ed83df0f1a04ac09692d10f6e1384a838ae516420d3cb3098ad2ca2188c0d386cb083e109437e919710fe25723dbc5a10a5d1e36179821d103a15642d4892b24ce24b44358467030205fc7428343069e01a41c68ae50636131418882c914da0e5458246d39402119c5ab821d02de0bcc1ec83df09ba04acaff892d10d6126e1ab818088cf0f6c1ef815902ae5c420b7c16f16ae2804375846712de0d5c0d34467926257fa0d3c81d05e60f6c1ef87571c7a1c84b88416f8c3a119c3db86d30f1a16841ee83df1432153c58483df07ba153c3c688190dd61644179849b071a414c3ff883102de27fc4f789cd13aa27ec3c789ed07320efc343892912761c7c3908a5513b905be418838d07be0f742a788190b220bcc2ec85c70baa173c10e85a9125228341cc81a72d420bcc10e85a9125a25a441887ff02de38f43ac87570e42295456e862715a129561ed83df2a0e0d64b6d8af0945b0f6c1ef8a752a0e2a120b7c7ff06860d3c0b78a2d14f25b6c53a4a2d8ffe0bcc1df921b018603448e88aed2db62b4a506ca31141a28945168a55077e1e3cbd650538f1a28243c686eb093627441c688190732069c8329052a0b307fc1c45053a58e414c179821d0b5224b44359059152a26941ab80730309419601385d5044e0f341408a4905fa0e1282cc3bf05e608742d4892d12d21bac96390532436030c06480d1138a26dc1ab8759318a415631489c2a0a705b47bd4a198b4228649fe8b0913a217642e385d50b9e5a8440c86eb05e608742d4892d12d22ba41ab875695d31c7c39096aa94ab0f6c1ef871f0e42401a50cc8070f16201440c859107b60f741ef8189040e08242848479143215844e68a31141a288c510821d077e056438f8ae894330f6c40383dd041211e440283df040e14240ff81890ffa1e2c3758cb9071a20641e683592e020bcc2ec85c70baa173c50496a314aa5b123c6c6eb14321e32580c383070a07fc3fe83cc943320642d0859107b60f741ef856131ca2734518894527fa153c10e8a190312081c10488050f16201c1dd84790a12288451181590e3e2ba430e8a0c95d31a2ca7e478d90320bcc01385d507ba0f7c30e828109360e843f28ae9139a197c4a2821d144a16a43c7905889370f641ee83df19721e2c3c8878f0f1a153c57a8b43144a27bc1d29537025a45c48bd917f2ade126a3dbc4670dd6162409587b720aa62fc2ad88190c3a2a241d88c6103c208240ca80ab017a2bd4907839704d250249cb8b3f318a2c923dbc12b10320bcc58085a5317e206401385d51256253430e828118c206543db865f215e1f943dd4e9b832a3182580d8bf0256206417985d90b8e17542e796a314ba08743c785a9280e24a4497838d10aa0784055821d0b2202f44d0812b0c3a28e463083bf01920624a2c80ec88cf1b4c23398bf02963a6c8298b00a0ab62fc2ad8a5ca0a762fc01385d520aa156c30e8a89076231840ca8af504d20a0482950639666541c56b5055876241aa74dd8bf10321bac17980270baa3a6c1cb861d050231840ca8af513c21e3c2ad821d20aa16a41449059ae0e24aa74dd8bf160329742ad90468da70bcc261990088cf1bac2d082db07be21cc2658467071a0c041838b01161241cc82c811719721e3ca9186d299730bccc229407043a2732580c81905e60f6c1ee83df27fa153c10388050f16142419e9845144628544e68a3102b21c7c1a7821d29c5119e40c85a107b60f741ef8b0120ca418c74d906720d61584c7289cd27fa153c10e8189040e0824402878b100e142423c8a2308ce2882580c6eb0b422c0458490469603206417983db07ba0f7c4a293fd0a9e07fc10388050ffa14245808399139a28c465c8a22960320641798b0113c22bc465cc71f02b20874c1694e295d30e841cb8a1890e76404179c02b07b200641ed83df0a1621cc94c96a70a061ffc10084d509ae0bcc65c814e85e70f7c285887307b24a6426b98e30296636c94c83db07be541c2ec802b05aa50e417988b3868663a2179c2f30a160f6c1ef92990a06080443996a70ffe16d440583dd041a11e457488050a9e054438d98e32a0e22cc4ff8ae116860554580821d031e0b0c19194d7117122ce179850b07b60f7c94c8503040221ccb5387ff0b6a202c1ee820d08f22ba42cb88050a9e054438d95070a3a20744ee89ef13b227841de8793058656cc45a893d0d1661ca179c50b07b60f7c94c8503040221ccb5387ff0b6a0544c7195070bb200ac2e385d507b2173c00c89f316962b641a784d509ae1bac09591d531ce2d3c38a814f156a50e457c82c32b6622cc45682f3071e2982c73c87307be0f64285929907b6140c10096a70ffe16d44f998e316961354a8384d723aa04ac37583dd100a153c10385d90b8e1ea440a98db16121c64514830b042a0e1cc73482b905616d2b65c55d04322064b47529990e6142c94c96cb28ba2cd2b65c8730a16644cb6599170a2e145458d591793fe144c4f3591390e6142cc8b99132a6a636ac8bc8730a16) (ReplayFast.packedGroup 6 0x633c5a180bd0b1229645a584850a4e11ec2ee8b2c94b3156c86c4a55b19e057451185d90b8e1c642ea85cf07ba0f7c52096a114ba1bcc8c1917d0a6616248c64a498b8e057451180270baa187414081a50bb21c641ec85cf2ac25e2452096a120021bcc8bb9135232600e4abc4a2385e6176401580270baa0e3430e8281144629041cb83a1154228440ca944b04460e0c3fe880905aa3cbc194944d142a4564c804a1580422852511c0270baa1874140838d05e617640158021073e0e741c99901141229241118195289645641c187fd10120b547978329289a285607b969b131f11f415f4311843e4c7a0d3c3c12e9905760ae81a716960c44514898f168e052c5a7881507b20f7c2c498db09ba1bac50a4a2190625f3250acb4b138627ccb8682f307b60f7c24489bf162214bc10d80752a0e58f41a78ad8931f1a844c749c387b60f7c38f87212b01263e0ae81a7062228a40a5898e936f08dc99a498f968e4f9c5a78b4b102a612417983d907b60f7c58886270b12636cc5f84dd0a5e2cf437595070b261e3cabb872115b1069e243831105e6008400c807f0636149c4c781a7139a287c4ce8a230e3a1b4e23d8a20834f0bcc010801900fe0c6c29386d3090a24441ec83df31ae052c2bf85dd09ba069c4dd821b08f626da4ddc47b13d1263e1798021003201fc18d85270da60c44242891107b20f7c52c89ff146227140a5821b034e1372488c817102a2d420d3d8d70bba0f6c1ee8c610412069c33f847916561a1c56a41a7b1ae069c4e189bb0bba1bac1798911142a263cabb905501921874548862714f928564e28b2d01926302488d8d7034e31840c489c31376244450a81e10156263c4ff8b1b167227140ac80751086286642780ec931f008400c807f2b5217642e385d50b9e0f7438f89eb13722cdc5858991131d28562e385d507b20f740e298f293930eac9fc49c387760efc30e8e9b14f126ee2ca85931665069e179878b0f221e3c85796b9034e2c344dd8b3f16862b5c313834f1fe12446c6b85dd18c2062496d847b13d2056459145dd8042006403f95a90b2e243c4f38b1b162e2c2c4da8b0d02b2205438f86850196086c3c785dd127e4b6c48888fd28f214e423545dd877e1772487c3d907b60f7c487899107ea272450a8a5500ea270c50c89c494ab0f641ed83df13fe27ec50cc627236e14cc8d84a1587b60f7c7ed85331fad272617989bb167e27bcb8c8b42932317642e385d507b2173c1ed83df13d62ce44dc8b37166601d431398d3236d243e2ec85c70baa173c1ee890f07ea27ac59c89b9166e263e03a86271fc5243e1ec83db07ba3f5238ec0750196086c0ac97ab26ba243a369c31107b20f7c5008b57146a052c2bf84dd31b61bac2938b2116761b4c2428b548da71c7c179881b0c4e1d4c4b7896d12222554b2e8b31319a494454c431182ba0c445a782f3090e2724242847b10e6149cc7c431182ba0c444f98b4b0e3a26fc30e8a8d08fe2c9c068868b0da51c7631186d327ce2d1c23e8b270d1642b2369c815042a5c34c2483db07ba0f7c3698b3d0ade4ff42a78189040e20143c585092e2e2cd2369c815042a5c34c2483db07be164c3c7818d03fa580449f8ad90e3e5452311c0cb0192476a188c1a5004e0064188848701810c462e385d50622121433e431187b20f742bd8462834f0f741ef899082df187453c8359159a08e4a36415d82ba069c311816f0da618741798561103208642d48929117a1c745a18a89131e04ac1888af527722972188c2f30ac2206410c85a9125a25a445a886b06222b5c4d8d46d315a096cb264311874a0d641648310931f0bcc2b08819043216a4496886b07b60f7c1ab81812ae6055c831485f87324bb238ec2f30ac2206410c85a91256499c1ec83db07ba0f7c4a2856f09ba4ff42a7812b031207fc10388050ffa06dc284838d07322bc41e683432ae51b4e0c682f30ac2206410c85a91256499c30e871d071a0e9436997db10bd1b4e2b0881905e608642d4878f0c3a24c42c889b10da6263a4d8c56110320bcc10c85a9125625343c787bd031a49a449488bd288a0a2c6d389b109122bf238ec61d031a1e3c1798561103208642d4892b129a009c2ea871d07420a0493497730f791c7630e85610f1e20640c6898f10be0bcc2b08819043216a449885910e3928361ed83df15a6541c59149a187b60f7caba471d8c3a1b4e4d086d30e39263e2ec85c70baa173cb50485f85e608642d489350b2228e41df80c92436620c0ac96aa8e3b0af453246d394720efc3438ae9127d057617981a70c46158440c82190b5224ac9338929123205bc16d871d13de1e3c0c692770da614f44cc815d10be5cda0aec9ff02ba217e1d089d082bb0bcc2b08819043216a4495894d24d21ef401b808f02ba122433489fa8e3b0f641ee83df128a15bc4f084dd0732062c09581b682bb263c1798561103208642d4892b129a06941e78111035604ec65c87bd247e216c42f86ed0c8623fc49b8835107a0f5c38e815d07f613c491646d38ac20bcc40c82190b5224ac933818d2fb62742311c16f07b20f7c31186d31399188e0b783d907be188c3698a308c47188c43587b7925a57fa311c1a702de0f641ed83df0c46541c1ab86d30b420bcc511815928c201a43c6c52f0635188e1ab821d10320bcc1ec83df0f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x187441383b3115a05be2cc857d04524a2426e87df06b21e6cb8081a302de593c0c7934c910f01a438e8135047a1c540ac848b05e60f641ef888703ae0ecc456857d251213741a19712915b01cc4df488789c21efa409c12b09251efe179831b0e8f121c297471d826a08f438a815909c2168437ac52f043a0bcc1ec83df06364b4426a8069025615640bf930f2f151bbe297807f0635124e2c384dc847b08ec24580190056053c11e84e10a5e0f641ef92d1321a135a11ec13507b20f7c2be84dd0dd62a9411e8487135108f638e8aa7319a1204538823d1571122e11d813504da27644598159026a09b42c584e105e6124c55a8aa50dde50944d4848b09062ae4bb48aa68ddf2a94433886d10de242c4aa896f30c6120455c881b2fad124e0ac82f307b20f7c40e821d2b9e526c375966684db162c1ec83df0e2a637211dc13504760bd4c7589ef09261bbc4f9861d13aa0efc37a8999057a11fc9558a4513f6278432f879304d91bd61da88b305e6087cae786eb0fc6274433c86a513f51bbe17a823b09c214e409a46d38d0e1a144ea98cd13d1124e11d813505ea0b6c270802b07b200641ef814f139a1374375849313e614e64f398eb00420064243848500fe56a448789ba892763ac4f782db05e620744f6892d12d2204c71e42f58b0e04d211dc2f304766402135c35510d625a40c082ef0ead08ee16d81350bb200ac11d82230b160ed417a81dd319607840ca82d7076a63a430e826b09264f1a17ac13504760ed42c5861d09961f8c17a84938cf202f415f42f5826a0b6c11d858b0996187441383b50fbe1e6c2ec802b05ae2014c7491d304d509b638f8595103618fc3438685150109ae977955a847b206c9dd423b82b20d5416d871f026a00ac00c814f047a09ac1368215047628a2136c71f06aa056416d80190056053c13585d50b8e1ea417985d907b2173c1ef818110ce21a448588ad28f2161c26e86eb29ca206c823826d14c21214532426d87ba0bd417b90410736542a135c2f307b20f7c40e821d29c60604375886b09ba24b42ac978a847b0d5427081330a5e08ee2438a1f133a48dc36941d7842a086c4ce413583ae04d4536415d874e641209ac135004e175430e828103ae171c0ae8ac916ae28041aa85d90e320bcc1ee83df06c208ec84e90a5213642641e09093071e0bbc5829037128a13145a28533213d08ee56480270baa18741408a9900322804179802b04d22c1411d814f074e088c0ca944b070620241948211142a5e148ac9561220908ee1ef83dd0c3a2a641348b05128a2d141ed950716761654977846707b2137411d823d0266162451a423d877e0bcc1ee83df208240d48218539052e4f7a11dc21d042a2d3c2bf8a34826b009c2ea861d0502075c54c85c702ba2b245ab8a0106aa26542ec871905e60f3c1ed83dd07be4bbc86290cd21824244861907d0dea1bbc134826d04d608ec11e8239160a221c57289452a0e2d1459d85330926431c00784c5026a40ea352c21f30d517762ec85c70baa173c1ed83df0e3e1c844f5950713b9075e0ae8a230bb2171c38c82f3005617541ec85cf00320f7c0eb814f09ba177452089d12d422824b798215026629844c1856914b917761ec85d90b8e057438c83df003200ac0eb814f09ba288c17985dd06861a942bd874716960554b188a308e8f0f642ec85c702ba1c641ef80190056075c0a784dd144617742bd856f004e175430e828105e61d1c5088aaf156a566c055845d12211d1e40a85dd06860f642ec85c702ba1c641ef80190056075c0a784dd0ab24b4451182f30de616bc3a3865f0f7e25f44b496070fde32e44e1474783ae009c00c815d1446175430e82810bba244406083c1057a1d1c86e491187825e22352c3d90bb2171c0ae871907be006401581d7029e137417989ff13b22734b58857b13e517761ec85d90b8e057438c83df003200ac0eb814f09ba15642ea861d14460f742ee83b9128a295433e87470d4a27fc4ec86f322251a9648885d90b8e1c643528a588e8f0f642ec85c702ba1c641ef80190056053c26e86690af63f92352ca75322229c455c8aaf0d0e164c3c7941d12ee25fc49d895521961d1c3524a7586aa577252cc91102aa28c45a18b51042a04cc3c7818d0cd259c252ac1d7004e175430e82810b8e00640ae85d90e320af40608a55258e296440990cb14ea4b3cbb74a75a19a432c37998c72edd29664ff90e313b129560eb801907be05741ec85d90b8e1c64015814f08ba1372409c6b113fe0d4c4ec46b186a20d5c0aa45dd83ae009c2ea861d0502057451180190bba0af406086bf2f11177694485c702ba075c2ea8a231fca19f40fcc66921b9075e01385d50c3a0a040ae8a230b8e176438c802b319e088c2ee81d7079a4a2440987fd1062512c16b91c9148229c45578aa1156a2ae4134855b0d0e19a40fc41d78b8e057443985d90e32075c1e286b114930f641ee96268bbb0f042ee46b18bb2171c0ae87190baa633c1d387a704461874010802707b20f7c33e8589090a11f426e81c10d62122429780e30b3a084427d881083af0f641ef81d731c11776c67861d02ba288c52480ab14aa17740aa89d914e22abc40a80bd0b1226a410d8a59090a2ad4963855b00e63f0252cc0c915721a1c9c845dd9492171c0ae8a2310e6176438c90df0de6) (q (ReplayFast.packedGroup 6 0x2754494892f24d62554927898b265228020ebc1350482204c4f982f3063618744ea86a51332207c3699659274e24a4495865f0cd249ac9338a0108fe2914c6889e9139a27bc9e5839b05163bda09ac31b04821774179861d07b60874b2c892d125224ac497893510d649ac9338955103e0f640f981ed03ea055c0ac8135145a1a944c5829f274e268423382890516197caf28a4503ad0f6610e82f30bba526c09993a3115a087408283d900f229f21ecc2f304825964497895506360f641ee868713164e9c32f992108c50f6e40985c700320904350802107b2173c1ed8b11010618e48d74813804e14b443947fb903e527218dc2f33202009c29685d90b8e17542e78a61063629421efc41f22a50c6e120881f05e6187451c862b0d0e1aac4ac89312cb208744e842bb84424562120c3df04820aec45d831b057a26d218dc61d0042173c129802705e60f6400c83db057a26b404089a506361fec11c877d1f1a3e3c20b8f8a87bf008400c80830b8e173c31c98fc8483039415d80211176009c179801901020c6c1208ad115ba1fec3be98fa84830aec45d82410032008407280810b9e094c30e8a7d079f08e47b4424185e6006401080e501020c6c15d802707b20f6c40987750efa3f4c1e782411ee90f3e1ec8f7284830aec179831b004222ec2e78253004e105c7c7822b048208e41e78fef0d7e2a44c6695de879f0f7c7f386c907ba3f8c2f582f30636009c39f83cf0c8624dc466895d24423ce47b384c51fd9204e15d80190042039404085cf0bba171c1ec83db1f563eb420b88f11f650aee40982bb0912221a15dc8130576122458b42bb85e601a418d80270efa008445d85cf04a60f641ed890f0576264403c89d5047227724c8d123224a107c890490f80f227ea409c8ad1026279a45dc02706ba16d2456c07900e626d2443c9fb0bba00842e383d90b9e00641ed8b17010618e403c87bf1f55204e03b89988ff717741ec83db1f563eb420b86c31f651efe7d684171f651e3620c842522b516d630e990325de14e497785c70b9e16d238ed42500ea2b0237ac479091917762ee861d068600842e385cf00324bbc377c6390c47020cbab45dd8c3a4bbc00c8343057a008404085388b6b18e4bab45a990425cba29cc6c32ead14debb78f7e8937201c3ef4493884a44f2245c587123911ae398833e85f320642d442f5874e3cba136c281071108f640287de83af16441ed83df263a620c80341358d0a1a1c50698cd145903b6111819505f100ae7e68fdb082e3fb2013c2f3026a63440138b430b2627fc0eb89c50436187454a83bf019203b45a5802b0a4e2c6c59c807502b203cc429884f10d6210c0c2818d068663a451840ed87b2009c09a858707ba168413698ff0cf2118c05581d7138a0bd459687eb0c3a2a5406483bf13fe086cc688b430b260bcc1ed83df047a2c6ca83807515c203b40ab884f10aa210c47a892f08d614dc2d342f58b4209b423e98fe84db009c4ff81d7138a086c17985ad125e2154013861d152a27fc0eb89c5043604d41798a690d4a36440588b51015628c433c8a4883af009c2438b4b322a009c58d802713fe087415e97cb16a101fe0999736804f009c245813500fe075c13682f5091257fc496896907b60f7ca83881d05e60f6424d8157069e527409587210eae1bac249449b95a201d44d642f5826a009c24583db07be01fca8381d704da515c244847d135a2b4440e83d907ba2b4c2c3867908c6032c055963884db009c24583db07be01fca8381d7091226642ee89dd13ce18b41a6970483af187415f80190042488c17a95a907b60f7c03f9507004e122c40e8591026a634417983d90b9e209c15b82552e025d5c1a1836107821c5413696b309ba1f7c0eb812b100a1e2c2848151293a27bc2ee89fb13d22aac4e6407fb206009c179878c804f12142ea85cf004e04d42e385d9104a15f424d89eb16162cdc313853900420064243807e8a7304d4412857d09362c2cad498d1090e0f744dc899100ea3f8a015c57d00560f6400c83df2a6a636224dc3db07be149c97c85b48917009c09a82f307b60f7c4e18b352a0e2b644f9834f09160af4c7f8b4727ce126c514853910de25bc314875a8a7327cc10a83db07be541c56c8157026a0bcc1ec8181025604cc55a87150925126e56c98d1167a164cc2489c30bb200ac1368ab505aa50e457c879305861fec45d9660891727cc1ed83df2a0e2b641a7815731a22cf44df821b0916219cb908b10891726fc3118593309222c442188ad2b66063c160943915f108ee1da810503c1075e1ed83dd3215009e27081350476009c4ec871503ae04d41ec83df0b0e14bc26a423d85e6008400c86ee83af138401381350afa14e20b7c81d13d9009e245813531a20bcc1ec83df02b208f438a8027144a08540b788671252075c26e812b0935075ec6882f30ab215f4bc58b3c82df242c09a98d1004e08f438a815909c205bc37a8b3c82df6344586965d08f62c92013c135047a122c38e88870f7e075c38a815905e60f641ef802710ce204c0bf40278766209c30e81d70e2a05642ca84e131a200ac010802707b20f7c458816f115b28a4c2489bf031a188c42147bf89c204243df48878e3a08f424584e1026a01a444388670f7e075c458871502b2165427098d10056008401383d907be) (ReplayFast.packedGroup 6 0x4cc039818281271e643ef408b93a606e4539808b14ee0d2c0498135064629bc0db8711219904d6049813506be22ac537409393a604d400f801701261bc415e88731345024e19c81b914e6024c18383c307590ce60dc8a73011629dc53783610645024e4e9813507660ec454b8093141506e619c835d026a0f040dc88868673274c11a82312cf22a0c014801732120cec19c8a930e361ffc10083cd121e2a5cc7483b31416053c537813306aa40ea487c9d31526145c0ac8135036e022c53b8791102a243c5478967121628da4b3c9d30a2e06dc4be89690ea6189c53d490f93a606dc15e89a3043601cc1ab963c9217205c33487b8875b2a4c1a683ad151e22eec2e88ad8c5243221d6c08b14ee009400b8831057a0f3451b89a3064629bc1d88a0b018202c47ff4135811629dc1d688ad06b229cc1af8a930e42274c1a181b7011629dc1198135057a2a3cc2e881b0c521d544b388b12cc20d948504135915a0d6453989d302ae0d7c5498721068606dc4d182bf043601ccb1f8134915b0e340458a77046a22b4537830f061a1c5454b8399117522b60458a7707220e4c50598e9152d0eb61d68a6e836f06dc1c686eb011629dc11a88ad14de0c5451b83951177052c505417d843601cc0be48ad836e022c53b83ad871e28da0dbc3ad14de06dc54b86f3152622ac1d68a6f036e2a5c3798a93011629dc11a8231321229cc191c2c3046a0c8a455c08b14ee08d41ae8a73058622aa0dbc3ad14de06dc505808b14ee08d41da88ad037215e453982c3215122b60db8a0b076a221e4d1801f002e274c439c07d0c4b01cc7b843ad836e282c37582350762052c18a41b9857a1bc20dbc1b9152e06dc1d68a6f07661bc415e8625146d1bc65498a8f0ddb6174323c62921b518960d28025002e268c06088a4875b274c0db8a93034a00a400b82db06aa04cc0a7903b078240f20dbc1b9152e1bac3128a6f115a1bac0dc8a970c4a022c53b81a50052005cbe28a8b036e15642ae8a870f3224744e9814f07820eb2191c345214d06de0dc8a972f8a2a2c10c86eb0c4a022c53b818b036e21c445e8875116a29bc0458a7703160694014801713a6053c1d6834306ba29cc0ab82c331020c8a312c23506be0ecc18741b9834a022c53b82350052007c0128231002e06e44e982150c4a04ac0a7835f321229cc51b864710be21e44c0823f151e0af44d180c100fa0d2c05880731e8d191e2ac8561151614b4a2e4625834a1bac0458a77075a0d7c1e08886875b08d41189909062629cc5378347058604cc82b423f902e529a0dcc6eb15261bcc53789d301272a4c04985590ac2157c5458a87090e121423d945d2e1e268c53d8a8f14fe142cb8c8a82826b12145454093842a2a4c40a808b14ee08d41188357146e06e40498a732cf20d64541831302b25c52049c08b14ee2a4c40a8215026a28dc0dc8357047e024a0dcc7910316219c43488bd24ce25346d381b905161ef2049c1570126061211fc5c90462174403989a30782422415e8636826b0d5c10a8815011629dc11a830f062a0d640958a7310be21d430e80938a3e29ea045c993046a08c4119813502ba2a1c5058593031a21cc1d683a5152e0e0c1c2855f0f1e07fc10388050ffa0d041e68a7306860d7c1de8a9313a62054390821502ae022c37586ed0de20c540958625036e21d4438886b116a2464421893b02fa5984a369277264a024c3238071022e08fa312c873046a08cc0ae8a0b075a189454b408b846a08cc0ae8a0b10e60e941c181ff070a1ff41e689d30462081c402834114e60eb454b835f15260d0c09a8a871326022c312c3a1146d022e0ab82150e4220541de878f0abe06342c987bb2d1e4f944be898112ee04c409688b512d223240fe893b2cc251b43aa9277264a022c32386d50c4a08fa456c13313a521ce11a823302ba21cc9738a97110f282c537839f0052005c4e9814f10f704cc81e487394de08d4119815d141604d4543818d0052005c1c683a9152e157c4e9814f042a5084099898310e221e443d8a9312322604992848f110e1bac4568873151522b62bd852d09b1221e09a8a870f1e08d4119815d1416157cb65929d151612145474873826a2a1c40c855d043224d42d54135834204d21d6c23504660eb497348138a3a51ea3abc3592f991bbe10a948d0ac2230cb57893102f20be2369c8050ffe0e948b683868c670fd447a890b08da1fd4af3461d8e42055c43588b512d20604b308757025651d22eec4f326e917661c383830bab196479d45cf8a525eea2e3cc1d0cd230822dac7610eda2042233cdff1956157c6f943db80760f6a1eec80b10021dfa1edd54d07d10f660208080863700643cf87a30c650bce4cd8077143909064e38077163d04d611a82330f4a0e2a013c1690e765894a05402180423ee420f91728043106420b8fc28033006418d8135004e16d41af80791549006612086a10042171c2e780190c3a4bbc377831b07b6090440f81350bba009c179835f06ba599454e431b826a090435085dd004e171c2e789d90c72279c315835f2191075e2f583e8826b0c6c120802705e617642e385d50b9e204c09a89f3103e18744ea86a51332075c10c89cd07b216942ac98bf13de156c50098f508fe46944f589e70e4e27a21ecc813026a27cc0eb821903d20c6c01382410c3a))) (q (ReplayFast.packedGroup 6 0x62c120808b077e08c483f90a905320a5c4398a63103e259c52189bf0dda299a439c01f002e0af44cf8873139d26d62ae8956914b6054045429d848208d4119808125ce022c1348af7053a022c1348025002e06dc11980812f1219e4448c235046602049738afb046241fc0458239159626fc3768afe853b08d4119808125ce022c1348a170432009400b8999050e0a2437889df15fe207428e829d018226bc808934f0cf22bea14ec2350466020497386f115fe022cbb282bd06860d6457d862911222b2a120c24101160a7415e8a5f133e032445289b911420a7c3f589b493730af44cf88a5011603245028219285122962ed85c90bae1744452429d848208d4119808125ce022c14a82bf14c6089c34392b9053a266447b429d8686022c3788359139e299c14e8a42848308d4119808125ce090457b8235046602049738025002e271406089b91ff5271611a823301024b9c04582bd044e2bec95c881f11ee2664378835913be2bfc565851d254d0906120839511ed0906120823504660204973808b057a28ac34388f713321bc4bb28359139628bc1a18a13053b08e40ab87210539267638a830e848308cc040808b004a005c060978503f2289c4cd8241145619e44cbc23321450e1633c978884831a1c40f8d9f250507e6040808b052a08cc1ca97890cf20afa040c08b046a00a41188233002e020415e824103f226745358239102e265c0ae8385140a1e2c4de88ab147a0e7c099814f209d265e1208081133a29ac40b808b03f208e415e82350462291c3c889bd132e28f41619116937b022c11c8687077e08c4378985d14ce273c314872128da3bbca02499d83f209042e485d701020af433e808b046226743348239211526764ce81f9011608c41198b03047226b61349078933b07e40458231047241fc04581f9010217242eb82bd0cfa09044ce8239046a08cc0ae8a3304620e6cbbf8ac501fe1bc44dd985d2eb60a24ba3499d846a08cc0ae8319046219a44ce89ad2115267604582310472447a0fcc2410b92175c04082bd0cfa08d4119899d02ba271c5098ae314860e840fc499d848217242eb8081057a19f44ce8ae3148626f40fc499d8116090434383bf046a08c4b3c899d14d6273c5238a57102e1e442ca89bf14ce1c7c49e89690c520d5cbe849bf846a08c44df499d811608cc4ce8b0304d2424c4ce8b03046a265c1ca8359061a052c519499d8b92175c04082bd0cfa090411a866921ba265c4ce839706b20c340a58a168483020415e808b04662d4c53189c504722b6c4e3824115f5271e11a823104660e141c188052cc5271611a82310466271457d815d14560e8483f49c5811608c41198269072e44524e1c201079927061118d988103022c14a8081057d26fe1ae9908937b2b8c1cb8aca937708c47b449ad81160e8411c8a1291ef08cc84948ab8bb617242eb85d12d45229603b96d284830e5c4d2408181020904452807313c922964558080848322ac4d94081935a22941208819002e007c0408025136a23dc06086bf121d26e650b80b1135d26d604585db0b92175c2e8899f2da6032410f80f310aa24bcc3896a291ef08d4119815d002e007c04088f715ce26bc045821f23be479440c987113bd23de0458233072e09a47c94241802e007c040808b135a229411a8233138e29ac120821f23be213c93588f702ba2c0c13493cb08fa2cba47bca6b138e009400b80c111ee28ca4d6c08b052a121415f49a9935e291c4ef8073121d22965a688a514be08d411983a1072e2bdc0ae8a26914b297c4de8025002e26a406088a5144d26a604582350466057457b89a584d2424a0dcc2b70919022e04582b70371268e12b9084934318a435541a78462069cbab4339846208cc19c499d87320e8452346f1846a0d7c378433986725d841439746933326644ce8a470736285a4cec38f072228124ccca3d153e0e545074997932e28f454f83971589265e4cb8393073a291a4cbca6b071e2c0a4c9c70b0f090bce40f8685265e52020dcc08b057206e4179848c9307412c16f90b692cf0da418e831f25b51bc6388830e85e7121c00f801705e6488c2c1808b090a06e42ed82350b92175c11885d10466259c0ae945d0c72142c3788b072da6279457380cb2eae01cc10d92af06860f04429974d10d60e3c0c28aa302ae60cc56746f18b06517428584850b92174431c82350466057400f80172446259c0dc96cf0462260c4cb83430782264c3788aea932f08c4bab4993846a08cc0ae8231132626561e09756932708d411882331326277c378c62b00ee1bc24c9c21b00ea49d4429886b030604ac0f0845b235d260e1188b2914c627dc57d975700ee086c1a183c124ea5d34429838f10d62adc6d1983315b5259e4d989c1046a172411885d10466057431c89af2eae18ac45583c10de33e8c7cc83652e990bce04584850b9208c42e883ad0c720bcc4cf899b2eae0f04378974d072a26ba179c3ad090a17242e886391306005c01280c105e6298c31580771ef90bce2e485d10c720eb44b38a2b05e626463158f7c9307005c01280c10bb617242eb85d113662874b69896781620ce2487c2330a6d22ae03b8079132d221e28f97188de308d41198383070a082440397b0875b007c00b8080867308c4191d75d1e8506e6070869d2f6106de08280c0826b) (q (ReplayFast.packedGroup 6 0x298cc2e8629078244620d3c5c90ba223c2043c087011608e405ec0250b921744311863b148608d4118835b3211021e0458239004a08d400f85c90462174400b8a4310e664244e786b1010e122403e863b2ead021e0458239148608c411a990914ce22ec5314025857a175c439862301160a54040801f004a005c03e82bf0d7619ac06081a7074e021c13480bd135e277c581807306a21b32043c2310466021c83c466b84625dd4119890f0cd6095c376cff9051641e215ec2bd0b92188c2e88638810f08cc8488257010d175e00f8017244602041d883c107660e9431185d7011608d42e482310ba25dd444882bd0c6e6424376823915b619a457146ed811608c4119907d20f209a43764891811600941188233002e03044d4890f0cd609a412b90788baf02042eb83b3309921ce1e080808de35d1c7b5462381020f0431146ed95960d2c4ef46238462007c00b86228cd708cc89346478e7e57a214ec219053918fe10c90f6847f0e5c11f4625905a5d4a303c21d30e114d610e97ca89471e64b0b43cf8bde181a1dec50d0e4d0eb629496f4870b0494a8b43698f325a621b3c583286d0d962b784a28673006414a808b25e10c7e9d884de863b20549d7429d90324eda14dc5152329054e117815285330e7cb1842978b2a59aa135c3bd285d090610a924683f30d3cb9041a7876a0202075c5e90cd502f60458a9f04d228f2040c233011602f4040826901d609ac36186bf22665e240558105090a11f422d96cf225e44c420b89b3161e4e5c583408184d602f407581a70102022c1df82350462163433c824103f24f1c2c9818f052e267c064821f053202ac14d8a530d165204441884f02a249ac45e834112e6492c18e8a42853711f413542998102069c13588230cf2495401285d7053211f4224429984d6020433c829a852f1224135c0bd01d6022c1188233052e09ac1348239222909ae14b826b017a03ac0458235046208cc11c9115222e0da41618a3d0de226f440d8a66852f09ac0d380bd01d6022c14b857930ba0a64134864714cd0a6607588f6852f02f4075808b04662694521426b817a03ac0458a6304d223da05ec2350466020497380bd135e03ac00f801700fa18944ef40bd817a03ac44840bd834e02f4075823504660204973829681d709ac14c8235046602049738a47034e03ac2c6949f032e296c3c9848714be207c2c880bd03c2474c0458687077e176c2e480250bae174423f8a532d9e1124b6980d10536197c354863f12b21c6c47e8abb14ae142425985068537069c040858d03c24f4c3f1429985320e3c045826901d6069c11980bd2f0a265c22c976708fe5b3c0d380bd0466425c0848f6b08325c6c5514299811609ac34380eb034e08d4119808125ce0efc11880bd090e1634a4f97852efe2bdc0cb847f0b22207c5798aeb15ce1aa40688959129e23f493593cd15764f2c57782872cf23ff48068acb0a6a0c7c31f426b81d6041407585c90ba204242448a630c720ce2120c0811046069c33c925514b507e62428a5e81d703ac04088a51046069c0458231046607e44cf8269071e269c3ab89ab047241e20fcc1a701022294411822308aa63a4075808b046208cc13581f9047226b45338a5b0b26063c04580c9077e007c00b807d0482273a0fcc08b01920d0c1df823504620a645338a5b1486164c0c7967914ae07e44e74299871e022c134801f0466005c03e82990eae276c0398f6a8533022c0648343077e08d41188361155a05544eb96790b26063c10d80731552145c0ac93e884d7069c075801f002e1bc42bc807d04d6290c1c78a9a84d7022c11a8231047209ac51e89cf058601cc7c2426b811609a41c7829913ad03ae0d3823504660204973808b003e08c400b89af01d62bfc2bc89df00fa2b2c03983ce81d708d4119808125ce277c45282350466020497380eb103a121457b40eb846a08cc04092e7135e229414d8acb046a08cc04092e7046259e4577871f02b2165441181a701d61d5c54f40eb853a086c04580c9034e02041df826b10a621f42c581890446077c055807301d50a760d3823504660204973850b0a3a54d457b429b846a08cc04092e7135e022c00f801700fa01cc11c89ba8483086ca738365053107e628b8159043601cc9f441a9869e187449641a78482121c0d382350466020497389990482121c0d4899b046a08cc04092e7142e0904045823130660eb4509829b139506a61208487035208d4119808125ce009400b899f135e03040fc41a981ca06a40d3c08b052a0afc1d686c3034d0a5e1c28a468353020411a823325ce266412092890686085c04580c901ca08d4119808125ce0efc00f8231002e60cc378807d052e2b2c57f89df0e4208e40398157064a393445c885703fa06a4075429781ca007c00b824100fa1bc4c198217011608d4118818b072a0a5c56f89fd053708e4039829906ca3e1214bc2413066290c072801f002e01f414b836511560a660458231046608e40398f82852f039400f801700fa176c2e485d70ba25a8c04580c9077e08d4a7380731ca10906120829d14be0a5c2c88a05043208d4119808125ce291c0c5808b077e26641b283670de2273c533881d0a3a0a641a1835914861c8430e94e7053624f214cc081046a267214bc29d14be16445028219046a08cc04092e7148e) (ReplayFast.packedGroup 6 0x10ee937951a81d70f8421d800d086208dc11888091006275406684bf0db617bc3b98e911c163b4c2ef871925c2105424c86410ce61ea435088d11dbe20f4075443b801a10c411b85591012200c26a843393aa614c06644018ee618ea117d5690891020e17d832706c1003621885590b321674102820b0b3610ec5118edb001a4e6c02c80852a7614bc04194f1124e3a4426e93a10956123c24485cd11aa094c1ad8e73035a325404ac62b19150036218823714463b6c705843b012a1324257800d083e116c2ac88091006081410581db14a213a2006d26f1cda39842f186c908b6390c22c844b1cd6003472f40958862288c76d82371c1629847618e4b14463b6c2f283e311a6257c218843b0b32167404a8e910a5e1cfc7718a5914ae1bda04ac55902561374aaf8eb91db610c411b8e0b0bca0f8c46688d9080200d402783d324de16742cd822f021e20d44998433126e1b1c255801d012a3c9c659808d08a23a3204ac095011e3bcc07a8e8c886702242cd859f0c8210cc2248f2692670f8c469895f11ae219417386cb12661bf40d287a909d1298620f84171cb1288e3619636887708dc404880313aa4d5c06644318b32167421d84310eea14ba218ceb314c255b4763843b0ab208141058ed314463b0c20a8a631db617941f188cd11b2241c76784bf08621c2cab184e8886355b476384150bca0f8c46688d9120e3b3c2188023021a12fc748923d0ab2166495283db034a50b4ac44a639da610ec2cc859d14c5288e530956d1d8e10ec25d8ecf09c628b420d8edb08961dcc5118eca945b16742cd8de9089628b2530ca611da63acc21d85990b3a4adc76d8a638ee6387a530ceb308761dd4c4792b71db5297e3b9988e944716642ce859b09c614cc51185191c2d297618c82d494b737bc2ce859f1e123c0c21395391cb1056e0ad8df694a700ec9854a27920e278ec2b8ec6920f138c91e44e98b32166c23389e30aba156c658443b89d2294c35d843b120e1564404820f10061674406859b144e0d04a9e84d50efa0f0498187df2f4d289e35d85591012296c26a877d144d296e35d85ed30a2562a52acce519ce156c676443b920e156452984df087613a2513c5ed06c2617c4ec867c920f116427448d58b361674513953d1d9d22162718dea88771aecb1b400b8876002cc2544e9920e200c40485590fb6294c2ce859b1dc63acc76f8e910bce296411587af14b613a47658a5d07aa221449b88d512ba3ce439f98571d8e295476184bd09923b3c5168ed309c6386a52ac5990b3a0f8c20a852f1da513a67718edf0f5e29642f384e91d6a2954aae8ec694ab0f4c30292bb14a9241e7718eb31dbe179c11587af14b6291c4838ecb09d23ad4aae8ec707a61814442923111aa0a2c9108e7308a63b0a483cee3148e08ac76f8a5d120d291e36486cb148e3b3a52ec59d0b3e17ec302840b1d8d241e1ea8a5b1dc6179c4428937120e257429d89871d9e557c4bd4a5b8c86191476584e91d69294e5298eb294b31b1c364958b1d9d295e3d98a5587823afa529cedb26764ada528c4590fb529262ac8ee31d8639cc067812b12ca1374523d55f1d71291617392fa94872df45bc855b16f529062f295bc947b144428d8df09473488401d9508946f56247484a358d0a207c9b0925f0d5128ce0658685272128c6497885528c928be38f881b23e928b676585331d9d28ae0a58c6094530564a4e4a279d2225ee4bd8ee2944b615426f4a238b3a166c2998e18943f27fc6d04a1d8b0e1c2c96a49b9843626e22a3c5430a8d2866bbf907e942f20649d249c3860e60f2369c3590da65b6c19e87fd1385285641689c32f0d1ace35e86b2942719d433d899894230d7cbb24a0f807a4d22506d5292815282e6ee85111879282608e989c906f17ac3d7883707d51cce39981630a0528062f787732b2d25160d087a52a660e1c32d81e3128927fe649855f1b2927f614f87f1276527ee058943293ef215c07849f38e5e1e0a4f7d08f051642da4f6c28b22250d261a4947693d7207c35549e9893a140a4f3d2672fb527862f6867c93bf018cad149dd8abe5e7a4edc81f26c92766413955893af267c0ed49d5846e4afc30680cc93a7437c17390a888ab088c41383b508a9274606f802c939f09149e249cd8b0e1f8a4e5c49d285615c4906453f831a086429f47338a02502c39982d4938f1744306860b00ce00b24e2c7990fb926f6b429139227d26ee40588010f0126e6065815900ea18cc50c49b3843601d49a19180935f183431c49ad8c1e5eda4d5c81d043a01e4c5a4019803262924d4c019307d129e00c84a68f3b00643ce49a7803260aa4d2c0192fb1267e00c8c1e933b0064bca499b80324bd24ccc0192fa9265e00c93948d2b006434a496b8032529206ac01901a9259e00c9470927b0064a23490f803246ca47bc019278122ee00c92009157006497148a5803248d2448c01912d521ce00c926c8d9b006492e466b80324782311c01923c500b600c802c8bbf00642ef42bd8c4e528a05ec3932821021ebdf901280fb006490b8659307d00960ab817c803f021c0128081003e08c400b80bd057a267c1e089cf00fa0d2c31145d78a521e0a05ec087004a08d400f8231002e290c05e8a3d10e664244e783510bae12244cf807d0c4701cc7c345d7804a299c04380810462)))) (q (q (ReplayFast.packedGroup 6 0x392c01f95d116823b1c0e984151ce600e41f4420b85de045446a84311d86167c08995d11d8e10544834115841e3a42089ce4b11aa10c476182ef1d2213ac75c80eb05b6003476b88090416131476994bf119a23640898eb3064e47ccabe940c8227392c2118a2680f738ec364800d0b1e382c24c804f23460f5c1ff852300f61d2408981150196087c9f8443185de10c474848d59d9e218e0068ed7091e12dc25c88d49083161c50046fd80460a0a075c0eb1d7913ae27582e505c63b8c2cdc00d1e263b5a29dd56d1d8d13ae1fa8ebe88a700449f54431801a133c76b43f581d60f0475e420f801a210476b4205801a130c76b40eb840a003476b84c31da6003476b8205096e03ac24c859f04b2095c76d8ecf1c96138cae88ec681d70d141a88343041e167440680eb046e0cfc61340eb840a1bac1a88343001a3b5c2cc859d0b36167c0758863071a1f6462a8c531896316c3c788190f7626044bb893124d6399499a8b67056e301a075c0eb040b0d0c16d83f50862114c01f82051681126676784e31c1508160068ed7100608140ea83cc88a70fd40068ed7098a392c12b8e0b001a3b5c1fa84b91d9e0d4c1a88343100616744068ed30f06536221dc00d098a3b5a218c43b1d710fd677182ed1d2103ae275800d801a114c2cc859d0a5e003422985990b3a10c2006c4990a760fd4aaf80eb101a003440187810dfa0c4c358453b81d61bf476d8259019913a617f8a08893312640758edb001a3af476184e91dc6116c5238e73019e06b4a7982ed31122582274c0eb001a200c2cc859d101a131c3c38430893312640758edb0bca13a401d8e4b0a7655b4763841707c64c04499453b81d63a4476d85e509963b4c210853b07c524ce0068ebd01d63b6c4018599101a166c3c08ee30e9a291c6fb8dfd0ab6473a493c2e725fd13a60758edb0bca48ac1f08927019a13a45244927801a3af407582591db514ee0068ebd01d63b6c0678e7304b213a60068ebd11a6257c0758edb019a3b8c3a68a471e72118476f449981d63b6c12e86fc88a703ac0068803101a537c3c0443384b603321fac0eb001a156440185990b3a20343c0852f09b103ae2198499095e3b3c493893301d610cc24c84c7100620242ac865f0fb61324c2b800d0b3a166c2cf85331c1e37e470d83f51dfa3c6475182ed0d9214ecc0f898681d710cc24c84c7100620242ac89330cbe1f6c493843309321324c2b8559040a082c7638ecb08a6076c51b80eb09d1249e49387af1267126422c8ede924f10cc24c84c71dc523c68f888ff2a4d126624c8ec2907327fc2b0855b1921126699d86fd0866126426589e30b321674297873f1dc6291c72585eb083200d41f3929511a60d444af88390f521bda467c0ff01091bf60068ebc8933278c0068559119e1374aaf8ec309323a4401d897b0dfa3c0477a86cb12ca20dc73d84611dfd1bf67488ee3041e0034406955f067a4ccc1e9859d0b3617ac91088d312be1bf4772805311e2043425585cd0d8e1714a9648f18dfa3b94115922111ae2194466803b106a04f404481a5035a50b473c46fda4422334451810f124d1266761800d0ab2233c26e955f13c616742cd88f109323a647578e471d2e17ac365841905c248ac41b9295119a234c75688a312be1bf43d4834d194e043425585d330991266aaf800d093239547808ef5083217ac4994499aabe126417682df1df51266aaf85990b3a166c24c810d021e12ac7298efb0d8e10640ba85eb24424c2c46981a512be534c5ee4499931a126442d88cd027648840ba8e6c931b394c77d8175147112664518499124f1b2c49395c2893339b420c81750931249e2f592211472234c1a794ae91e323c401d80351c8d23c674f80331cb1233e21987710bf9218e75e8e9105d23afa339cecf29da3a4231dc6b90c791266a84849888770b847714433801a3af4006880d10063b4c31d89e30866623c21d87828867615c2198ed30c7619cc006880d10725254c4748398b32166c6208c430ab63122339c00d101a083c19f88030b32167470f8783292a1c44339843b1d8d19ce2cc859d0b365bc41a38dad0a2236aa31dced30c7605e40bd933b1c8d18ee406800d100616742cc8ed3040a387c3c18711292a1564105859b17ba52cc0ed8e9105be3ae4a9e9382887710542698ec28867183447885ef0ab217142f88a248863387c76944019bfe28f462440eb8b3a167c65b8cbc801b03ac7618459080210cc0758ec308620034769863b1d22156426c955f1d72043c7718a4707de3b7c4c389612a7e218c4c68e4a81d710cc200800d086208dc2ac83e109be28943638ee31c163b4c2f5841507c6234c4af86fd0f663afc18280ea886710c411b8809100610ca200c431046e2024401843b0ce61bac4ea80cd23d21002339c43b001a1564761863b09b2123c46a463b801a3b4c21882371c1612f4a9d8ecf1c96138c20e8a2c88770b6c075c431046e0f842ac800d01d628942e28e0b1da6105477185eb07c6234c4af85d30d8e10ec31d8edb0e961bdc79c87a90cfa3b7a31dc431046e0f842ac800d144a17147058ed3082a3b8c2f583e311a6257c2e986c70c764b8221dc431046e0f842ac800d01d628947058ed3082a3b8c2f583e3119e20e4469895f0ba61b1c350843b1db6621c31dc73f0dee3ce43d4984d1dbd) (q (ReplayFast.packedGroup 6 0x62ac5dc4aa38b6616bc2938aa295ef1b7c26e438b803226ea167c2cf07161e8c2ef4af5a38a46fa579c58708c52bc64d6840e95df2bbc8378f67083241c2577caef084a105c7b04aef9ebe107c8364aed8e721cd42ef4aeba8da51f2574c5d305b12b9e32b849895cb5ab43034ae3903620746fd4ae18ec61dbc24c4adfa206439420b90ee95bb3de4881842521c92b6e81f8fe1084a59ba56cc02302d52a8e108897b02d6048c26e480d901a072c0e08aa295af1b848ec437586ea084256ac7c90fa61262569c7690ef61262568c47d22712b3eb5996ba959b1d348bb4acbb16e14ba564d1ab2bc23f4420b8fde89273e5456484931f2d2b2620b84191f312b16b9495fa958326643c04aa180422a848b54ab9a0663d4c8154ab78fbe201430c86cc955b2ab440285a88bb3026c2ec827c956b1cf44c04aaf8c2a4e2a54aca952049259e39d816911ee259a556c70d10421f72555c253133e19ac1084aa98a524dd2553c20904060772552c8050ffa1e02551c16b04212a868bc84251f752a7e3e588d4953b2ddc1d08bba9537424c86c90d321524354bd491ed2afd2a6627c840c952f0bb486f4a958e9a409a549c11d005923e640e85190e3e23e2081c10301ee0842548c18d0f1e4f92543c46905a605845434a8f97d62f9c5f68bef0e4e2fc2546d8b902a92a2e3ce854e95130bb48834a8788d60cfc3048634950b245c2904a838e5e5aa2540c6e105a915362a68a7c94ff1ad4b684a7d8cae112253dc54b321d29e61c0828294ef34846868d1719b234bc1de8cf894eb1e742aa4a7387020a12538c799034529be3ce849092730c6c24c400b8bce190c1ea85330d9224e42df88ed120a002a536c82d0f0503e607c821087b304241ec4a6b9ffe431c0d6903a94d3111c2a84a67a00a43d4145909693a7427c80689578516442a484c5610ab632a2069c0db01a61232454c21d00f25152369c81d043e01dcc5a46d193a640f2098c2c9074a1b4a028c79304321474bc589291232255c1ea818d0a7a24ac93388bd125a22d41dd881d1dee3a141b6836b0da250840478131025a054ca5b921b12120144454946d0589299624e96d894c712742b7949694c3063440b83a10abe50749b7932494b70dbc9204a5989320034bc74a578546196a528c06100ba0842524c0550ce5291e3cd83a90fbd28de0518210945b1cc4b394a278f220e64c224a2581961a146754a0f844606541d381d8941708444cf898c912317b4448979c941317cc3eb86bb309a5e74b5d859b30bd28061d48d6c93bf277c4ffc9ff02f605dc81d49ff9ede05e47ac49dfae8a3de2006c00d13bd278e0068a0e935b00344d646b3801a1aca2dac00d0b69275600697e6931b00349014987801a5a6a4c0c00d315d1f4600687d092f70034b274979801a481a4bbc00d2dbd258600694c48d37003434d4933801a591a493c00d2fc124560069598920f0034bda48f7801a5b9a36fc00d0dbd235600697dc90ff0034bdc4863801a4d2242ec00d2aa1211600697f890830034ada4789801a1e22370c00d0dc1204600691f8901b0034a204809801a5132091c00d0245200e00688f68e9300346b84723801a4c62159c00d056519ce00692268bfb00344bc459f801a4afa2cec00d24f1166e00692168b330034924458f801a482208cc00d023114ee00691fe893300344084211801a0842248c00d0dbe576221dc9990f0510c600681bf2405083e00689df081d01f6006865500f9081600682310f821f2c33a92bf0bbd04fe01b903a822b17941f4411389221c8c27740eb847204fa006d33b001903362e685c50c7101ee3028936801b003476b807b1d22134403d8e91022a392c76980eb022603340068ed71dc6291c3a784cf2ea23b0a03dc1151c963b4c075800d1dae04ac03d8205096e557c2188ee2840b392c08981151da605ec03d8ec3006604ac07580cd1d9e19cc088930904ae216c2dd849910fd01ee7258033022a3b4c075811302f603340068ed7040a3b3c9e4885b10ba236447f8845122a095c03d84cd1dc504567258113001a3b5c2fe820f02ea130439f80cd1d86045476d98570ee23b1c7718419148e5d0a107c43b1d21044e0068ed7041e044c725820f1d7a033429d873f0efa1dd476d8ee3084a291cba8453b8bfa083a08ac0cd001a3b5c76185e5084a4c2476784b72abe3b8c08a8eb889d70adc8f9420f9da6083c7254433831a4ba2218ceb91d223b0c0bb811487eb171431b420f81d60334401880d0862083c3bf871107ea304a218cebd0c3603ac066800d1dae083c21886c30b1210cc1af8d7d19161a14a754433819a16641af8d7a886316642ce859f141637821fac0cd0b3216746bb85111af5083e2cc859d1c3d082e287815481d7003476b841d08ae03aa102c00d096a3b5a08ac5eb124d044e2608ec281d703ac76d98571cb6108c78140cd87ea0332075c42114b5033ea6e956a819b033c08982051da603ac06688631d9e3b6c0068ed7099a3b0c21085e50b3600ec1f488cd11b2241c29d41139c9603ac76d8433019d03ae06780eb09d60b6c0068ed710823ae2067cee31d7e13ac16d800d1dae0bbc75c8e91023a044c0678e7303a65af2089c4311d860bbc74884eb1d7203ac08a820f119a23641058eb30c1a0c9c9608112841f17ac2758eb905b6003476b859f297e) (ReplayFast.packedGroup 6 0x402e97987de911f441481f900a8eb76194314888f12da1d6a81fc28d21ad250ebc28942a0670ca41b88210a06343b417290aa8da362f43684c1fa52226b2167c207183d06660cc82cea0571c4426f41cf839e07141084b4190162d02814c5c1260d303e60781549b830b5c954891499ef0d5c1a58cf695f70d2c6e04adf95f62b7a813c7310efd2c860cb8b20a02358748524fbb9f9a26a2607c357181d2c862b98b209f733ee48aa4d1f9f76404468f8bf8a023144c28f8bf0a01b342c3148d08a00f17cc4c087c10cf93fee6ce8c1d0a22363a7f8cd7b182614446bb4fed8f861e6453e84629fcf1ab49204fe588ba137a7f1d6f7024b049409082109fbf055431686291af93f6e1a28c2c9d8f20843c04ae7904e3b1a329c65315cd3f5e09981828caf194c32b8ad29fab21145844fd1823a5c9a7e6c6590caa2b82607c34d181d3f1641689f29f77340c5f685171a153ee67dc9157082a456a7dcc41b0842454a7d7c82115813eb64cc972c9f3320843ef4f97a06206ac83a4f958b96170c31c4285832a0a127c9c8050ffa1dfa1fac5cd07e93e3e343973c9f1b171433e4f8b8c5618b46654f87a522167a717c0391c5d3e163148ca09f0758146984c1f840207625a9c5a116a524e64148938840b19ec1024a298a2228a229fc55d0a7d22a628d88a8959f122456742bd90360af2534c81b183d299610c92528f431e8453244e78dba139a0cfc19f14d1291e4138a46942b0d7450a46bd8dca1af21d6c16307593da630a84989ecf206ca394f618212246a7afc81b26953d4e39d961a90bb192c42e4f4d81c60842793d5332a79329e00f8ca69e33062ca1048a785ca42ca162d4ff114e0b125a4c33d2d6a19aa58cc5cb0036496a4f8c52f2e52541a2abc557097229d24cbd6b5132d279658c8b4913e214644f24f138a165cd2784c0190f053c0e28d80791f5d3c0604080d49dff20a43c04e659cca387a254c2d109520b4a77ed5a121ad3bee38988aa967f2cfc18a4ef58c461412779c2210ae6077a653c8ab194d35c64ce8d709dcb353c11c8db0850b028c142410790324ef2028c55d00a103e608380f895ff2bfc24c429d87320a72771c8230fc13b7e34997789db7294492d4ed78a5e12cca834b39832e2ce2769cd2d17ea33cc6978d0730d23352761c23919b53af6c5d8ce69d673acc75e8ec317e93b3e1f993929d971e6c6b84ec78f321262761cebd0a2a346a75fc8070fc133c667881808b5316a4556491b92363de259cd90f032a2ce275eceb30a1a146c5f84eb99ee2095c83f4eb5a176436c12e8f709d672fb468385111a053abe36e88aa9d5b49cc7d5499b8a5e1cecb4446478c8e5b1ca2f45a993361cb42d44ea38b3e093a105cce70416338a74bd5a71d2d3a7eb3c95292a0d3a6e66a8cf31a361c9c6884e99935a2c9a74bd5292912102a506c8290d6a1d9c49c4909941a59e2233c467121232c42ae8df8934f269c2a84e91a01a0a1c84f4e8d840e02a43354e858a96137273dd74d1cf35d84ba382872eb91af61bf812505b119de33b86710d7a1aec4cc8ac10f821aca739c19f033a1e9a736d0d720160a1c84e4e6b981208e46144e65924e5fac2ef462f8bca18ba39bc7370c3112860b184a09cc31c2cbe14e5f804e14ba72dcf6b05123dc272cd7a3214139568418f769ca70c04acb4943af12404414390a28c5f250c3174e51a2520b148964e4ba5ae0b12723d091051242ea721c65904fd1bb6893853704ae1bb4bba4e3d8f321f8c2c581a29c77196424c4b3d86f62cf271ac25d1c37443c807828b2141386613e8ad912ed2a660068a990421382e414877f303a382a707d1751f8a10948c74e0b900a21fa6f7c1690e7636566ca82109b47387c58591392cf1367e881825d1ef13666ba6975b051a0c8a6cac381321d35c641187dc9a87235437083149a431cbc0b54d1791ee52d2660c64d0f4d32f605195ea95f32be45da4cb9860a576a65bcaed068132ce620881d1a852bde46a8af69953008c13e4ca78cba177a630c0a305051286250850298a717b45a24c4b8c1a2944555475b90361d6a60fc81d102a38d25becd411ace36243938d8e96f730ac6358c6905e230e25bcc5eb2e82444a5abc5ed26065e9c3e987c9120d29be537849894c319a45304b558cd2518a5a9c9470ac2156c6604b51901620043c14129825248925a7c60b2fd52c0e24c859916052d360a2802c968320145a0437586ea25da5a5c45325b9071e1bc8545038d2d1e3eb85f3168b260433e4b438a2a3872597c659165d2d0632e8aec967f531c26e4b3d84222cee0908a808f4b1e94af94b3993021e9a27ac4f50a5d2cde2f994dd0cf92cd646a942695b3006c56c4b3389ee14ba598d22526e92cbe1bb827e902708744094b2db12e4872595c82d10892ca60588c94945b20b45164b27801a1042592c0112bee2942591ca5104992c8611081da963f20141b98340851f0a3c5d04b1b95da126258bc80506e60cf2583d0cd214e0b9c81d489f960e3d34212889e96230034206435b8e620d6c2d44b0f90422112586c45d28b92c2e28596ea9613167c1294b07a05240b420f8f4a960b0cbc24c473383c61cca581c79f0bbd2bfe9e787370bbd2bf66c08c49068e36ca57ccaf9173113d627a84dc95f72bec870841b21d12bee210841521e52be65bb8bbb16c6))) (q (ReplayFast.packedGroup 6 0x12fc25d849d13be311c6218c4106a65d5c7b790c7219240ec85e85e51e22187c314855d119a31141ed88d9001211f42019139217d293690e91dd0a02140c30a96228c63623c03ec07d207e3fec31d8fe9207e341c526807d0bde420c24486312d2e3ec4381870b115634342cd855b0f3a3412841c63b0bde3fa481f8bed00fa18e48628eb3215e277a81fc07d218a420c31d97571fd201f481f84e3905a304c94f97550f0e23544228fd50b3e1cbc612824f23ba007461f82a3217e5bdc27190a721860b0c25587a5186140fe03e8f6f21063fa4039903f21ca2ed281fc63b13fe01f486390832eae3fa4288882d253e5d543c38fd50e5e114c25f95af0e1640fa841cfe900fa18ec442c6c3218a17bc31c90f5110a3114334870b1891221630590bf13fe42bc25f9083110a430a857c60b097e6102841c5111bda19a43858a3c9ff743147fd8eb295eb2bd48624fe980fa431403e812995ea43148418f6e80fb18ec09490f7169e3fa403e8bed06a2337a7f4c8292eae4a7cc5182b91d4501f631d8129169e43dc859801f0bde18c403e8c13173241bc0398eaf1fd21e744ce96f0969f42cc5a7909fad2e3de2820c6c31fd52d3e87b8829169e5d5cbaa929f0b3e21148ee824f1f960a8c35f845b2ee12d3e36190f6825342bc5a781291d7a0d445f64b4fb14641048374129a15e18ec00f85ef0ebe01f48378ff1025205a4912921d30b65b045a784692d4a24e431c407d8bde0d141a88c2518862a1c3188eaf0db20c6c3ce899d0bbe30c46208c4900fa0ae42ad8c0304d2427a543c5ef2da2033431c90f5188a166c3068669321231243cd8a86a15f18ec00f8d630bde1dac3af91151d663af4857906a9ac7410441698a30f0e1cbc6b15041905a628c8208786a22b18ec880d0b30d8617bcb688f950c7243d4306860b0cbe57bc246845b08961bb48fd969308f142ce24490f7105a43942f7875f2da2440424c90b31d79440615b9053105a12242f7875f2da218e450484990c1a2cbc08286eca1ef3de412e8257220642142f789aea1eb17bc3b5875f2da218e424c860d200e5dd2872d757253e20b4c5182b71d453abe2f7859b1d5e1892871c6690d4d43861ce866912164a0435350b38bde122431c860d019a41ac829990906e62a1a857c703075a616c912913f048e243c2348b030c713fee397882d0f0d18ee7fd863b218a387c85784890c7a5d5c15b985b049a54a412781672fd542be7fd863b1ede42b4966988f23d542b67b7908315eb3dbc21390c8957b583403c862b1f6518ee7fd8abd14b62bd43588f3502aa304c31690ad2fde18ec7f550ad891218f48814f35a0f23cd2855c6872e612bd67fd8c17157a296c57a86b11e6a05545ae8c130c5a01dcc478fea9e6b1ac41a98f79188e3cce03b8b6e982f1ac45fc835317d12bd67fd84890c7a2af452d86b120f205546078fdf183a2bd41e282b71e663cd42e3985b17fa1f6c60b86870f1628ba83cc6b1091218f41a98c4718d218ac8814a5b9c3e2a3482786b1068a0d4c6168b0b244a05a490e913f308e5b0452d8251236a0f0c3a44ffb9ff641e486250938c7220b442050798f0a2d4455e90791ff6424cc3f97c30f0a43347b790c721961ebcbf890838d86420a851cc1b0a1a3f1460b50939ff61224c3f97c30f0a43347b790c721961ebc8418c491bfe3f1451e50838846107485e90bf20eb17c4bc94ffb8f0a2d4455e907920ea3fecc3f97c3210644147bc97ef220e44043d78d80a10761fcbe190751ff644141a88f79220e44043d78b7100ee312283cc6bb208d41d65a8987f20ea20b43c188450e5e41bc6b1cd632aca305a6b1c5150696358a83acb5130fe20b43c19073908a41063978c2786a20d146128c270a1a30a27fdcffb208141ae1a8834517d5418e03c8f78a0831e145a8987f105a211415b91f31347268c7bc4ffb9ff63f147594ffbb0fe2af45a887850912411cbe19041105a1e0c42282b70e5e41bc8f98ffb2eea19a42e385151b25411e7ca85ed0cfa18e43048ad4a0831e142448b5130fe5f0c4168845056e47cc1a883452eea30ac3348c2e957b41ac8238abd151a431255ed06320d6410482391c9218a387c86690bb218e0bbc3d9839b071e40ec08e8abd20ca0ae40a7985b008e078c26a4abd9ede18f415f90c92eae47ac21382a31b96381455e8caea0d7411c831906b151a055483886c3238141c60aa8a8d0c7a4702835c6b106a62dbc62380771f020bac7b85047a0c641ac823882d0f061cbc7b790c52fde3fc2835d87f16a2411c416884520d641b65f4834b19b541aec3f8b5120c63e6441683cd040607fc3c1872b0f0a415483586c320d941be6b0834b182541b64228f95057e278444795671faa0ad4986938f241541ae3c286c3208e418cc3f8f99105a1e0c3978ff1079a080c3c2884120aa3e5431c89e10be241ac29d84dea0d7118c246846f2bdd411ec3f8b51239220b44229046a0c71224829863d20d6418c86286471d6a089c1ce8f6f23d64ae4702807918d941ae244863d056e413c83391c102a9419e86b82eb220d41964188f2ea0c718f45468fdf22b9415e09282d6a0ab20b47975053844e20b41e6504f9c3e2a34c2d8fdb8d620d4c7ed50479502078c08e84d8a0871b0c3c25041ad2e3dba7c6c5d31f19307e60f8410a07f37ac6f8855b1bd1) (q (ReplayFast.packedGroup 6 0x952185c07d07b65d5c17f830b114a01c416d90c9219a1d2c634862b0dfd22961ed8f2900f90f6e31e807d07b622b4388830f023a2d44c3f8c2700865f4c4524c27984e432a456cebd07b622b40388f6f219642f421189fe9d7b116c1ed88ad00fa01c489383372eea352685689ff988a19a462443db93fe01f41ed80810bda19d47d649ff80fa0c2c271cb51208d01c64ff84e32eae352486580711d6a37566138289212204148fb407189c601f411f851b1e525d5c28e82db06160bfc7b780711b7a42f486695c7214d0cde15183a5055f0f141e18b2f29aa5b541578499066e0dd26a4c07d09c63ca4bab8abd1a9136ee15195832eca0afa6a4c4611a9136ae70f8caf149a0e5425c8a471b953526271975700fa35241878c370ca2547c151897500360b241264d4980fa08fc28d84e31e525d5c28e82db05fe1bfe6de86fe986f3ad47ff8c29850e42425d8c82d078621145a1c12505b1138e31e807d0e222d44c3f8b43110a08fc288851b2196138c595cdf10cd237b2452cb2b105a414c37082bf2ace22925a7d87f0be2424a456c07d2e5a1c342c392d4910b2d3c31e46ffa19a2ec485e85eb11a6257ca5690a6847f01f411f86ff1d7a22144568c6318ca18a41a68c29026230dc6a48dab221d35261d98f02915b0d5c0bd834b1c6636ec0988dd5115a352471b4f338cd237fa75ec6ff047e01f44428ebd13be318c632834d0e9e18a46149111026230dc7998c67072e3ad479ac9c31c3d3cce3eb8f03b1d23ad41ca8bde9d7b3af46318c65069a1d3c3148c290262444461b830b1d6a0e540a58bde9d7b0d5c1a58dbb026237544568e37072e3ad417f8eafa44a387a456c3b331d25e0475a48858dfe2214631823f115a319271ac07304364cc255ec4bf1b7122164ef88850dfe5d5c11f807d0296387c55e8dfd2c1a293424e86290972119c8af4a8591a61d2c542488580fa08fc37f8abd1bfa58343148fb32eca22126dec4bd1b73293470f4dab98c619a46334d6387662732613d861217521e6b1185068dff18f411fc07d1e522d0c37f8c6718c619a430d807d0e222d3c43c8c27205615643538951129a08fc61b83a5062d309e2f889af2ee921e6621807d0e222d44c3f8c630cd2186c095814b17be0e84bba860d0c7217c4353895910f2215c416884523ba47cc8cf82b723ae2daa5a7c3db1687309c03e46ff80fa1c44c3f8b51184e2d0c1a586ff0e2261fc5a88b4306962d3c0bd8f9513c235263348f7e96871c446a48fc5168535267ca89e1219619a48568dfe984f1c44c3f972d10421cb49b1863896872d0c6fd46ff965636e237cc6ff0b761be25d8d0bd2efa43325a7cb2b1b792d3618f8fd106252776334881713b929b6397871114d92bd60a68b4c8a7703dc29d4a898752530a543c09b14b70a9cb7149e5a05e51fa318d09d0512435a30fc2b72acd0d165f4807316fd0c6e71a8536830f4774b1197ba8253157c5e0407d8252187c094807d1d7a2fa46738cdf1e062d3c1a5987f16a220b44228cda80fb01f40948187218a2d3c835882d2525061e03e812917da0d44862407d82523acc397807d0d8654c203ec1291d661cbc03e8a6d0e1e12dc52698412f265d5a094c18702520c6c5468155218a100c316907109125fbc820431b82520c6c79a90c48637061c094807d1c3e0c6c85686b106a60d1452d904f185a487425a84b905720d4c31e8c692dde18ac17582e920ed0c6e094818700fa100c18d8c470c621b0c8f54631988e100c31e8c450c52459c3798630863704a4201831b09123dbc442d2cd00e614745da431b8252387c03e863d13fe5d5c25c8a4c830f04a403e831b0806061c54690f70d863fa20c3c6b108060d4c1a28c2d030e41e47998f78830f061c70f431b825201f48628e1f13ca12dc52697570c7a5fa4c4393130bde1b0435a87c315fd04a6543878516a261fc18d812900fa2214544906318361b0c30d8559183a3de4b9982570b8e4214587845723ba57ba544cb5130fe428c28d834b16563592442ca8716a261fc18d812900fa2bd45448f79208a095c25c84cf210a2214af74af5905a41cc24c4a87863604a45438d63169d2a1e18d9101025122165269374863704a4416863b31461cc418d87828c7741bc1a2835118490c6e3758885025201f42ac90f70c76007c609906f1af63abc10e878b0f860c6c6c08d69072e501a442c129105a2214c3f8b510f0621143978c2720dd2216094807d110a18ee094807d216618ea442d06f030e3fc231dc01f0dd615641a28351184a310c5b18a87043e3abc3c587c318920e7440c93fe825304a486244e38e5e20b424c43db9f2a6132094c12907b61e1403e84e30d86007c3c28f95188a20b43c189990bda5fd4318c5871891138e1ed8f6f00e61e145a8987f09c62ed441682b7108a47cc6a5928f1b59138e3c28b5130fe14444168783108a1cbc6d58bb1056e47cc9478d4887b701f4442975709a2277c271407d80fa0f6c30fc647182e43121edc07d0c7618c41ed861f15ea3fa6bab90f710620ae4a948fcb0bee1adc35f845b11aa5dc444787190f8a0f0c1d4849929aa0cdc4bb4af59c3e2a3452d904f2eae1ac41a98eb50572293463482e9097e18ac824461f87b618c457a43db80fa0f6c201c6b1188e0d4c60943db8c7601f431890c51c3e2a342709757149a) (ReplayFast.packedGroup 6 0x58bc03848a58b3e3b6a309d1390c25221609282d48ed7419c862474f884e3f2239ec4d331ed193e1e28b2f093113ae3058b2689c7426c804828b21fd09ee13d82b487b71a748fd80e12f5d01c627180710c9d01f6064931e80e3138c03886c30c7a01f41ed860d09d501c6038909e89d70f6c41682b720a647cc39896c906021e0a271c07100fa3acc5368646894333dc5fc834d17d508fe42085de80e31cf403e8f2900e201f411f84a10bda08c450440718e9e01f425080ed00e25dc4038807d094203b439e86310e2261fc5a884eb09c5184e89f840b2b4e184c19f475fa87a39b239ec73d0e9f01c4327473d847e18f225bc69d096d08fe03e823f0d863ca2383c34b06ae36c2377c4892ace11f4207423f80e201f425080ed047e1afcbb8464f9b3e431211fc6c300fa12840768071057254a435f88312f9a02ac24490c50c620ecc22d847d1f9608fc1ab92cd1ef118c631891048c3f3de420f90ee896f038415a44a180e20f6e4d190c4866f0f6c7a2825d04ae406211fcb6317ae310c61e9435189106e62c4814b09bd03b615186ff026209fc58c827c80e303b470f80710d7e06e411f9757066e616c15182d8866f08fc03881b92eae1bfc35f82d98636449a165c2b9049908fe11f82cb00e22b44a0542cb847e01f403884890d8a5f3415c8255aace093211fd75703731b0c03840ed80fa1c44821807181da01f416587150e22187c12a801f00e208fcbab89df03723ad418682c905b20cdca058a4d00ca12dc0f08223017e259a19bc6ef00f90b6696c87510a1e0b6452693d9096e2f7488442d997b60e8462d41b981da01f416587111e6903b612a975723ba01f416587110e0e1c5430f8255003e277c37f8e1f149a128424e84b7066e3ad418682d901da2f743f297a70c9e093c8fd81b8866f0e941d883368ddf1c4470f461f84aa0b2cbab807d0e222af2165c07d05960c5c12a975700e2095431b861f00fa0b2c18782c905823ad43c2823f02964b64288817b0e7a1bbca0598271cb65d842308f7e8ddf32ec71286ef1ba51cf611f82550f0a0b2c75a861f00fa0c3c16480710c6e052c96c851b1b5518de3a787512221187e12a9757059601f418b91dd00e209543c282cb047e01f475a830f023a1bfc70f861f149a052c25c94c7093a18dc5ee87e52f4e588c78987ff100a41641e646ff8546570231bd2f313b10b2e12a82cb2ead187e28d851d069636c2304cc25069a311a292c499135a1cf219bc3c50786187c18fc01b03462942165c2550f0a01f419b83b3074a0f141e185250626182416582cd88b62292165c07d06260b2c166833300e20954118831b2f4e2d144c085f5063e0124a05985b117601941288749005a39cc24c4609a98e36e2292c07d00e2095417f8eaf07860f141d883a507660cdc292831b1b7a592c70f8a4d093a182415b8b250c3f094c9488b088c134774118824d2ef2093c03085cb1cc914968ee97a704a6588c00d801d14a2068c4f48e1e86172bb419d42558c7a01f4388807d0a4a09545a8860906165f4cab883168c1301f412a8b5130fe20b4be988450c11149612a8885047e01f438885248c135f7c30f91f28a4b61fc5a88525062620b4be983a5108a18244b080f7012e563a271c31316a261fcbe984e300ba0184ab3810306e218265d8882d0dc11496c3f8b5109d65dd441683b30f061cbc29289ff0a1a315c3348c5a8a4b146c2888b2a89d70bfc41683c30c4a3f542758b248797552c292430b905a414c1e698c9057d0956038888504aa250c18597751d720a347a182571ff10c2e1518dba84ab01f4388823f00e20c2c03e86090e7e61fc5a880cd1f2a32f4965825507960dbc5d842558a361434af7860b0c6e20b4be983b30f061cbc12a463788fe042c107460980fa1c445a7430b8c122214038807d0e22575c29b842302f61cfc16d84a5297e234c1859751122e0bfc36386fe8c1322142f889af0dd90f2e16d83370796095c939907b2eb24232185c4a52bae5d4436589ef0615129680989ed21490f2e7b98f431f025ddc7b6430ba026400cbac8ffc84ab2f6c5b38c5726be316a038c07d00e2129418582550796116c86586091f7243246a48aad12e91826bab8eb52196609c1449090879709542528c2684ab118418584a500fa5d5c12a8c3686171d7c5a685ef094a0c2c038807d061a309c3b5985f25c218dcbba8609020a0afc723809b05060df41bd869b104e0f2c22f8c27218e07745ee84510d5936ee82982be8ed72d34388807c8ebf2d3403e875f0e2a61e23afc5ef0ebe1dac3868b44969b1294185831700f9282631e8f951f5a27824bacc450c52311a252c4a500e201f44ba8a0908b611848658f6f217a108c62286690e2a3122504d757066e449c8648459217a108462286290e22311a4bac4a50f0a01c486490cd0e9631a43158c46894b129431e48ad8cd231b2452c45f09bd1296252830b00fa1c44189987f16a220b41d284db108a531a271c82d1fa9129622d84e300fa449c19b97750616471c038807d0c7a12943868d48894b1cfc81d82db062661fc5a881bd219a179c25290c3298e2c3c6a444e396ae282427146ff8a4a13845a643dba03e3d1c12d901486170f6cbab830b1d6a1bfc6ea90ca8dff0c2c1ed975700fa09542308c3684ab1944a8f8dbb12ea0a8c00d85c10262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187e30f913ca2a7132403850f38dfe5d5a574c36f15d259fa37bc5e30ded187e30f8f7d083a43ca89ec61f220544d64aa8f5ea267167431e51318c4e2df288ec62d0c5237ea7dfd1871f7e096c88e4d99851a403a3a5c9430dfe366230fc61f084e106c7ba46f78e961bda897d78d155943bea3490eea25b18a43158dfc9c5b38b46654b27842a2c9a667c4912cf612aa592d243065660c258ccb19164a333a894c8190b5944962e5824729120a0c9465025aeb61bc4144974ca02f405c8124733a8161cca822ceb523b24112891d031219d448645582bea23f07040a750179e92096c80b4ab586b22ad288dc09701c544660588cce8e735d9c867469b8e721a6a88bc8051691445688a81549c1316442ca85971c11006600c89990d3542768e5909c9ed3093cbbc92911ed144565d0850f1739444624c86190f393bfe4cc8efe9453207c514510daa660e0c104849085d7431c86c82eb2219441e87686e123913bce54b9587239128ce40b8a3290270d544094199832e3bca014c029033126e628a89b893a3207c99b47378176510a34cc3a72785193634c87368a8319342a0427b8b42274206cc0d904f544061d4950e85631954158454d814a1532549c23515250fe61e983f8989708c46254aab84622aaa30ec34f0c39155e3ce85569c7b1e6c71e4a2f8b2a28ba87cc217270d2b9628d8ae49523157c548443183fe10c287bc517242116a604085a8a1eb4f0c0ef81930c0143be6978d230abe31fa663ca5b20f5330e4af86f8955b2ab46638ccf0ab6330a876ca972bc6472255bc827156d43962af8d229d233a4486c4aed95da423285ac49b2d7542ce82d81b1035e3fd280dd75f1ee12a5654a901aa163126c5238827122942be4cf81dea15b02c464950a599da31c42b08ce69ddb004c77650a38326456284fca5b09314276839909b8292050c0164e31ab225af2556caad0ac2157471850978ca24b2a82dd05b229a06b480d4fc9823a578c7e482d0a127291c300508d969e0cf2614cc2921752b365669172a10b194495e93b4a10747ec15f507b8dfa1262816c69d01c240b22b5c651276a5a4c44292bc812720942b5809285630ac4b4947358b9a1cd4b644a97a0f6420c54b903ca1070bac174904ca0f742ec86682ef207510be01c842ea0f3496cbab4e5b9ef6396c8635077824a0b42822d0d72d3e411280ad0152e9909ae065826a9c4b080c7125073832602a2802d1dd23f64012838c1cb03821c8a837d0f921da178c8744f9f882e3e7a74bd6791d2d419e26a904909553f6e2938fda8273219409c50638a4e5002595c1c91655416602f80e2a09f143c6c749078f821f2c4835049adfe137a6ebc7f1268d0a3e5ce828f16b9327664e83911bad2ab65568e36a08f08642d64fdb967e1ab47ed42e5a16a436c1729110946328c42d2504390361aa2820c57b09bd40fe3d98cb09e9b29441968f4ca05f0ca4195902d9f8a643c108501f977631246f38e351c054066a5490192df632c280cc39f0722373280acedb05ca3af483d825b2169402686d90d70e96437a802d529049a5de402e84789ff747540f184d694d314bc25984090a1127465348819103e38e234fc69f0931036e06d89d09fe31a5439b449b9002126a05bc0b721a13c9e79392409fd304944b04a0b810207848e991cb029252241258a0a9fb7555418a423d8ffe08f239bc4070e6d1b8e10d9876839b17b4bc941c3839a070c108469f8b3e1a7a2a0c7c70dc615027e9d1dd04a22c6a7e8c6cd0fbd3f26372944a9f8b08441bf90569f8319ac1a04fb9ad2215427dacf8724b53eb6bbd90869f570b444ea82d3024a11dc9544f679f8245c42129188975330940398ba89d5f1ffc7574f4b8c521a9a7a2c1970aa11bd622786f49e6b18a47b34f29a3a60d040f092ad2b0d3c0e3d98eda914f229c86c46bd849e2c8c35e859e9db73e04888825b21193af67c082e51ed902de8789005016e425a664d3452f213276664839319393ae626d81e30da1229e453910c9d6b435c88382e521613abe402880b15fd3a362278e73896e47748fd4e65a1b240f40d6900087bb0f7454086d091273d0c12e900e8cdb224c3364a71849e167c3cd824f049a2c8c2cf801b003a29c272dc25d2211391e1ca83a11b9938ee7e991bb2342107c8d64a79814629e237ec65906fa1bf44b04e2584123a624fdc21f13f5376e26587e28ea720743a94dd5801a084410780db005928de04f8a36957323dc9ee47bf823a24523c6cab90f1a3d5c2108f4a8f1b108c213902c87bf0f7c3c687be9ba7065c9484dbd803a038c0924db98a5210326d5c38b0f111a3e3e285b48717007c346868f0715367e0ab8a169a9301d410f931f0c0d33de8b191690f66458245dc37d117532ee63b839919f5328672d8f7e927320a400f8939122930de0b38c3685f3087c17c4af78a522bdca004c5b97ea2fe45e6959b17e530de06f9702981f38ec98643dfa2ae0f7c7d54bb18cb6118a449c89307d12d3e1068e8c969b18645814b2b828606fc006802c964f085c5b54b25872a376a58cc3a1072e328255ecfdb181d2ab62af8e2894db130c3ee4a4d9c8e432a504c51d1bed27b638287130bbd27a67da911b04b645924b3d89112cd277e7c082e11ed921e6a058878863f007418f49a38c5634c24b3c569252122ee32c87a680e3) (q (ReplayFast.packedGroup 6 0x9b40b5989f30821cbc05b87390fa21dcc0a484b9093a51743f18ff5114f57bc23388a68fa312fc3bf4739802a00441ae816b3082081c1e0803f00860adc0098227041a0d7c13680470912121c22e8ff523a61dbc24e95ef22ae229a05bc4e11cf6250c50c8f95309a5d2c3e895ef016e0f9439c40b7919a235c46c884d247a02da3e3c0830ebe010c01f820707820adc00b80130022623c830940b065a0ca468f989f1cf51d7e021803f0106288c10383c1056e005400980110ebe47fc2d791d30f8e05ac1ac832d0652132c191974d210e627c80a8e7922b51f1e041875f0a4e47fa3afc043007e288c106820707920f0415b801500260044113835f06ba1da43ba824d04da05ac8df9015303639ec7fa408388fe020a284c75f111d020e1e08043056e011c0098489010618f4b1b8f95019a461c1af835d0ee61d9cbdd82810b3a142424387479d6641147fa4509891203347ca8943309a1f1c573906681070f0401f8043056e005c00980110a121d1c830940b1a3e020c557c3232e9a39ec146943d2eb5020e1e483c100860adc0098011044e12240418aaf2a32496c73689430b82368cc488b449a3f12244d18d1f22051d1e28483c9078200fc02182b7002600441af835d2f76093448d974d23423acca2e84d1240114261e0803f00860adc0238013002214243a3852f029213141ae824d06465d3484391a1036246bc63b47478a5a1d1a900c227091203ec117916920291d1e3a385098a4e0f0401f8043056e004c00891ff06be0d743b48775049a1424ba681e3234240547fa51ff829a427e76b8360a0c32bd41b04ff589123fd2761cec319a14176a11909e90bb21744f047ad80721eb49b45051878263a27facbe919be3344674853519cd09ce82890611fea09cc82e51f986a25182784c821142619d478451f7acea2fd28fac7150945478628a93529d7f200475f436986d2402e35683b89fcb47940774fdb810a01c2781c60b31153a3624c832b13a90b9e5dc80b1195d0b1e17382c680c713e403144ff89fe1ae41af863c959700549624ab5a0160c5227fc08509fe1c5455a84ff0be61afc15f848d2b060d647464ab589fe1c5427f8b0d0b621dd42f986bf1f1a19f4bd38ab4916f108c78144ff8d7e22dc27f8acb116e16bc27f83c106b2113c22c8fda95971164227845d091a0afc1af8acb23f52ad62938ab48a83137c2a084da9e0710547ee4aeb865e093a45bc4ff08b23f9227fc4610d7e3c0c227848d08ba116445b801f057e0f1c07091fb06b20d7c08c91dd1ce6478470f814d09aa30dc32684ff15d53d3eb4b89a30c8e3faa781c8b716192ea641285810cf63f4245bc6bf116e12342278ba906b239cc15f4ba98d7e22dc227848d08ba0c1400f8ba9047a19ec1ac97c7104e401429787df0c9a1b325d4c6bf116e113c246801f2f4e0d641af90050a5e05140a68c3715ea028c84184f9078e3752575caf50146375245bcf030d7e132418283430cbe11ec1ac8f4f23d222dc55091391cf522de8f18f4f0a4e39ec11b8ba9259a2bac45b89551e9647b65db80731889478e80d8f429e0716c42d784c9060a194478187df0f363184141801b013e0d645514f03860a16bc2d9865128a21afc26497a708f6478c07691af210e0c8cba681b11e0632c28f4c9a32d2e3df28f1c52708151d7612d875ca3c303b448d51db9bc203446a551d1a3ba2c8c10397baa39f5cac657519189f214ba8bbc62b1c713a5ea948e969f8f3f1c8bb8425232147166f093cb1a9546fe663989ea37720748dd5185898a13242314f29847a3ca2834c6872e71408632c82809fef474c95689769f2f40847fb8f96a04341a481081ad230946ee40f8d30a31f1fd4b0c479fa0ee22140ca879f231e0e228abcd0722ae31da031c06302d546de1938884859f0b3c4bb82cf10110dee194837aa36759e40b4837b86f60842117ccdf17d2338c28a822ea3632f74556851f08cd29d61b497a714e946b6293840c9e03415c1a04b3395a62cca45dc6e11176126253eca7d15e5057eb748c3f02be309253ec4a314fa1f6a0eac1d51e02070a8d5c801100e1f728d2c7ef0ea9468e0518fcd050509b683b95e30dca174c13651a18e9650f473c4411935a10428cfd081232f108c2108f7ca32b37dc3148df494e7028cc87865914e53e2e7c58caf0c5232b266bc6270eb10ef63158d2b1a2633d466b83bd1a39464e7f48312a31f3cec2ec85d311094636c878381181d2de65bc9270a31308c4032802ca30f516cb685183948e4ed28bfc28d1ee145f629b95d7084a386a8bcc0810d9a3e62550d179154145ee2338e90a2f3124c143889e960b0aac582437b81460deca929056a2d304948b44a6d8ffe201453693c6a2eb3af47b85173a16e412c93d9112a2e31e6c245516d8e162732827d04f02a9391e8429582997732ec7238cb1072e326a8b5c63d235d32ee65d8d0ca2d322149548a80a2cf33bc66980eb1a01458e5339771082a575a88ed11d1bf9403629b95d70832299a4d1d00d0c5a268a50eca1d292945862338e5aa2bf626486d515d847228628adc1b118e1455e2ae8d04a1d33dcc21390e88edf17cc385876f0ec62d128aad375056a12dcaa1513d806a3f0a393c5c514fd049e2618462814b049c0524549900a1ff4803422f99c2338c66d872719a102960528549045d) (ReplayFast.packedGroup 6 0x4f4463d87ef0cbe1bac0f68a45004e44043f18c75071a0daa06ac357038631fc40e82e5043a5754ae2862900e60352172c1c305ca31fa241d44f27a207d60f981ed03ea05c20e1c1c309062dca0e1c0e503860d0c1ab8c830a5a3f6a0e1cc770d2231bc064821b038631ec0ac85150e39120e63b869118de12246408687038631ec28a80790c56120c3178c788d27056428a976c8d231a4423d8c788d230ae46408691056e2dca348c1c318f6086c03980cb01e6213c47a8abb18ed070e63b81c3090e2dca0e1c1c31906121410d847b190214ac63c82293122321440b8a24838731dc0e1869104521a4c64082b918de1a2c2408c788d272dcc03a87f50a3e1cfc35086272fe61a1c3428c7318de31e407080850c7a0d5c3ad8fb3046e0d648d984b68d23122464086870caf0adc63741c383862dcc2448c812302254c4468489190207e63138656838701d410d81c318e65fcc0fc8c8110da0ae442a81d5a3be31ba0e1c8330452070c63c819903aa08dc89f967930ea1b8481780c31366120464041d580ea1cfc0ea80c918de0ae464089a323020d5c4ad826283ab086c03a89b301e6320442782b924d607520e1c21b00ea032c93a8853109e21ac47a81f908da1ce4639419998ee070c64186f119021224348869316e631e46378bcd033201d410d927510a6213c435890d11ea07e4b2e939318e631ec39cc3f32e151bc60e18c830cfe31dc8c089530c4e2f34446865780f20d5c132462f82b2478447188e50fd2254c35543bd819649d4319884e874708a4a4141c3838631fc29681c32c5e31fa0e1c5a1179a066663f81c303310b9628d8c76838731fc244869103850a5e40f93551ebd07564b98c6e83872dcc63c8c770a3601d43d5881f103a20646408c83190a1c2cb6141999902207c33f8c770c0e18acaa240d5990212245b940b5890e089c05a83a303be270405b80b90a5e195c23f98b0816b005c05a84870102005c09582270686122485780b70172006c8c2850b0996132406a96370a5e0adc1e4943d1fea1cfc1ae847f26763f2454792012246093c2fd82e5077a18bc6838a291a0503561e08227056e3fdc34c90a3023e02e41e48199090e03520ccc4c9099604ac1b0940d29221df44a1844f06c21cfc1a1848902122abc11b95291d46093c8d7878b0bf606646bb8d7d1af628a46094199a2460b9454d862f071e35146d48dc51b8e1a1c40f829681ab0d7429740b7802e0f040408227016e006c2c490ae816f0f040cc811f01720f2415b8017068612240e180d50a1202dc7fa81d50d32135439c835d0c7a1bc239cc3610ee61c2c7b48f6083ab050c04081d509a219ac59d8eb4816f050c0958489099e134c34c89151d6a338c6738be9016e33a206ac3c10102005c0a180b907920adc1138739099e134c8e98ff701aa1dbc1ae877f0e561d7c3a3476fabf21d7e22c894281ab03542448109138e17c431c473983860f0405c83c9056e089c244873909a23fdc3af8499200e250c759475f8ec6387a39cc11f21f9070e1e080b9056e5b8c0e18739023e122487e8eb312861dbc70f47398912133c269849b1d66250c2fa96ba83870f0440382b72dc6512c4058081002e050c06a8199017204ac11383430a12070c82b8739099e134c24d8eb519c633b452a875e8e73047c05c83c102560d0c39c84d51d6a15642c58ce319da1d7e673957317d11ce605c82b70912203c084891b2ef20d7468f41c3823e02e439c84d309a2070a39cc4890dd250341ae83f50de3268c88141c38b9a122426a92590e06347a08fc0b907920f040408017044e122408f84bf01aa12f425984b90332419c85784910b8a006c85a922f08c502e61e08227038602e40c9858903bd173e0a583608387005c1e08081028603541e482b7044e21cc31188090386052c24483612c663d4c39d84b314d2370474f41c3844e005c1e08081028603543118211032e06fc0e183c909121cbc2e785291dea12f425f97cf039a3e5497e43a3802e02d611380b484db25dc1c08a730caa56fa05bc1590ff502d607d898c81071e348b78add050e406c21390a0808f408424c4017807e010c00980110106005c15b95290782122402390211cf607344a14047856e54a41e483c109121044578847322661264ba6873b2341005e01f82b7010654a41e480130022122400b82812dc6196424c8047082244cc578872f1236120c323404789ee104200bc083002211fc20785cd0b961704ad283c915e2122400b9637016e13dc02182b72a520f04023822701f62a642a680b5028f131423140b5808600fc191802f0de2039405a884d11ae212c463974d008e005400982270912401c33e845d20de1ea4573879b210e068c91581b1028e3ca47e49031074502de041801108fe103200bc0830022005ca5c803f056e020ca948011123654bc7594017802e004c00880b70e5e1cec83040b7807e0adc0419529002e004c0088489016e18f4830891b243a191c25c945c816f020c1e4801104da626c05b87d084db0d741af82b7010654a41e483c1002600441138489040e08341368a59070602dc7b0877f200e1ce4a86896728b91ce601f974d1fea05242688f31193a63c480c851b17f502de23f92b481070f241e0803f00860adc023802f002a004c00882270912020c103820d0ebe1f1c1af835d049a))) (q (ReplayFast.packedGroup 6 0x59426293dd296a07240a593d5120e12142d88338920f007c9ee909b037e0724528814b00862cac2288165119e241c84f853886733cbc00f804306c219ac15f83390ce5241e467845102ca4f7400f909b037e0724528852f186e12320b2c52902ca1df436195df120e006cab394b520a9241ea5c90828253158409440df803e080c106809701be426c55c416588c2241caed8e3120aa241c4a384cb098a576c3f184b31c623d140e493d5037e007c02187690ef629cc04d802d02ca2bea5a7d1fb2bbd2bee8df91fb0572577a0b2ca5102ca3f0410882b1117529ce48384c5096638c47a295db03924f540df852d119e132c00f804315f6025c19c80db01c629442bc8a7295f7241c26584c5096638c47a295db03924f540df852d119e007c0218211017600b43358a5114e73f243f19087202a409452a49479c6207240df95db0a52007c0218b2b001a025c2bc897a920f14a426584c90086052c90593dd2ace118404b85f906be2a94483882d0821241e00f89bb154a11e432e8eff2bbd20de7078f671f7a3f1c3d78aad0d92251c53988370c4e44f21a6c34d15f631b21a6c357069a30ba417c82f2909218667b9151229a1ebc8a746038072180a3bbc03b10c108fe2f9823f120d18d62f697a70eee18d259dce051c0219a46854b0f891227fc5f64aeb8036285c95a850083b34c3463081d8959b027c15890210b391dde3bb876518a52ad670d8a67082e575a1bac20706e92abe1f18e2f1ffd046e08d911e953f0f040384a9b904e29a2162c533058929ce566914a94d3089c1e64a5981720b3a317c6e10c5d291625990c293af0b6cac98a968a8708c4c7483a713ae150c7da4a29905a26ec516919286ef1cc4c33837706de189250cc7d91d8d285e56c8a36940f20143ff859f15d528163ff832b150105061da858b104e088c0a587150eae050455a4a03905a0d7494945bd903a146403b85bc93c73abc28049c7a4420bb466188d293672d3c5a0833e931717ccbce96bb15c22cda4b3c6bb0399256e1e38b228a7714ec718494b8e623b1a07ec03d2bee4a8407e886292432bfc20844a9a482541c25448e399b6337c6768ce716fe367c5f448c78f220e64c5948a9a27e54a4b424885a67614e2439d5ff0a3a3d72433c7ff2f49212e1548c4a904b3d3459140dd890a0372407c79b2c751f468aa91fa8f8f17c44d7423ba61a1f4206ec3b5047603722c2c6852e710d9e6068c0718165ecc60240dd86ce54d42d9858503ba02040f080bf133e1f1c9e38ebf104a46343f087970fc603744f6423b86ce161411d48018a5a18f23e8ccbd03b51f1e1da858506ce11840f0476f8f2a1f6a3a3c92124550d9e1b3953509960ed42c2844f0fc51a4e55287da8cdf184ca83436786ce16140e884611bb654d21b3c66f0382121c00f85852a6a376c41284cb17521f7c0c983670c02121484e80dd81ba0afa337d5350b6616141da81de89fb53044a5866e81073e947cd87b11f4d01562e085c30b8a17b42f985f50d7e015408f84610e8e1a4c22e867b089e2c3424691fb09aa5ef427e83c1010513f68fd80e107920f1c1088c61096e4554739960b0f4e2c12041c4d52f7a137c070869d161a4d9c83384fd08124b741e483c709321dfc108838101063d3a3afc3c704211d6ea41848c8107020c8bd4747823e3f6a39cc21701624caa38ec3a503451bc634286871aad1a4e08f91e68c6f18dc8f5411f88fe17042f6810900e2047c1ac82b7049e0d7c02a85f50b861174230867b090e1a4c13f943d074a4f8c00d840f0d5f421c8d784668d2701c41e08f611cf6191a2b5c6930ad5047e22e811e8d270dec84246919cf6337a2e4c0171319047e08f85f30bea04141e080b509bd047e084807080ab0154082845d00aa17d42f9810900e20f040f0811f09a9015635f805508ba11842e485c30446479ca2e848d089e47ec348806507820784a28909c8d230f04111945d28a219c625b848c80ab1afc15f85f30bea118422e80710d32137c11192dd0036015402c87230c02070415a88011e5d195e343898b208638da317d02f110908fe41185ef0f8219c43578a9f047d16a60f19497282d10be3f194232f850fde4048f0085cb03fc4f141f5908a348206ac0d51799070e31497c081ab035463b41138d0e5cfa06ac1131902070c63f80d50a6a195a06acb7300ea070c63f80d5190a20640898c810c0e24bc4aa8855125a239428d862b255e1a9c9ce842b2536031421741d59032285c0fa94928227070c63f80d5190a206463b8607125e21542448b7300ea087415c81d481ab070c63f821d18ee01e406a848916e6044c641881d06ae57fcafa8199925e07cc9ae411381aa208c0cc8a050e16044c63d872f2f9e267424c4113940a066406a81c318fe0b9438583f718e6044c63b821d0d26219c43588b1125a169c2ac8a4718ea5b84638835f076627644ce85a887ef2c3c4ce8a2c822703540cc8a0506a20d2c6388c7306b6267458740d598ee01e40e18c7f05ca1ea410e8199140e280c64088a90c565964496892f10d6239448689552b5610ac63980d519060d7439898a915ce14a463e8c7b2f225cfc0ac83f70bd21a04089923081ab070c63f821d103e0b94b2c8c77125a21acad58c730c5601e4472842b125222f44b488a907e61ea439f835701aa586479a8cd72f92) (q (ReplayFast.packedGroup 6 0x228449888fd184a5962587c629161e351c61e8687043a1474b9f4b0f9ebe25644a7893124d657fc62d8c028caf623c23f810502120adc2448de1223a37f46218d4b1ebe0d5c5718953129e22d44b4926b242a5f448e293351b5a37ac144828b046e314c89f41138912044c32b8d071e6637ea32bc48902262cec587988f08fe041408482b72bfe1474494892f017249ac4aa86571bc6353462dd335279608dc19bc28905160cdc629c3c1202d195e3348f5f1bcd044e23f8105056e12240898e011a9e37f46238e051a161bc49a8821d1b964d1c2ac85610d3232ba089c47f056e122457181130c8e24246f08dfb1a96476c32b926512b236b4617c8fd184b3b3c585490989122b8c28e8c03187a31144ba80d124c649941f98b0b1849044e23f84890226379c7018dff2b963122089c2b7116211fc08284891212044c6178c451bc63534aff892924d64cd49e5823904d236bc0988dc8985f3d2c4ac893114ca57fc5eb831d87625c6a089c403063a3d2c4a9895912a225a4498894d022657fc609431d8912311418e95fe92130adc458848915c644746218dfb1a96476c32b835726a249944a98dc71b5a25a409896ed0eb10c76496892b1e6a25a44a68e031afa044e1ce831c817312246838bed1a12334c4d1821d0225005e1138119002e02e4184814e916312246838bed1a123e3c669488b86ba1d2a131c4891a5633545fa8cf30c5601e4131888b111a49ac4588953185d1e7e03889430f3e1d2c1bd89089897191c3978eb28f3f0d7c1ac988f0e9502de2bf80b681ef0b6c1e083c9056e089c1ae877d29221dcc07b8105016d03de16d84890da203dc9828faa81ef03dc3cf477f85b61b443bf84c5086202d24bbc6250f8a4bda0fac82d1c8625dc1bb96d51c32058c0b381f50c9d098e1a5823904c5268640d89a0985f49343f49250983f1f9c8d247fd8bbe1b344c087e086eb295c70d40df84120dd206bc0d701bd1f4607087d08dfb1ff437e4431841210c2603d02126f928164058a04979b0174c424b27875261ea34bc219164d036634b80d8823f122408f43dd85b60f72505d71d14152bde57b84de974b3eb4ba64b8985b63ae25c2d6b521192dce11190f49657010c595423184623f4a336c5e90cd92d4e3e08fec826b0d4409a4b198dca3f1237ec8070df913b60cb8573003e4eac9d4843f08f611f470188071e8a066c6fd881908fe123c24e8aff176e37b423c821f07e613b46224aff84064e8406d4afb871e4e22551c5df088a329a539c92924d624d41df88810542054464b482b8a5a20aa518c613281527fe0cc944e8c6701cc9fb944e8ad718cc66f42859036205c702411f856e0a142b5811f2b050a1615b82848beb25e493f428593fe1944140801b0ad65e9c32d95830bea117423f840f090e4ed435689e1050a04243af86ae93ff1944140801b0ad65e9c4f0810920f126e6859905b203a06ac82f456b8ad6161c8c142bb9d5e26642974285856e1944142943f05760e9c9da456b856e194496589b92b3e17ccac18e470dba0bf4085856a9373567c2f995830f9629a24a3c269072a2e92483d00f21420a1c86d48cf8cf61b3457f4861891220b48298b470f011c761d8871c90b35a24283475fa596547c37f80a3065a1d7a41bc0f310b227aa3f2c02f0182471a319cb990162322a2d8c589154d163e366858e89d30ecc31a43f992f2167403843e3889a47ea19ccad507710b169ba84b72b9a45520daca4d036a32820ddcb53198906d612e8e59221d059619c80bb037606d465c83390132010c22884c5003e12cc00d89a70136008c0b288cf09961324230814f139a0bec51183c7070623dc8c891af08ce32ec86c41bb836a0ce404c80970036132c2648aa306b202ec71841b5836a576c1d983390132025c0da81d109d20e340218451098a007c259801b134e059446784cb0992142c055812b058a03541f183f9244a14bc23d85b31a2e05443f285b117f62fbc5ad8bf317e2032c2af863310e206ea3f2cd0d1a0a2e0c680855f031a19be06590f88b6308542d88875036606346878d1913722e222d8c86b121a05fc03a8b85171e5eac5c343f98a1603542d88aa3128e0fe462d45b184f658ac9ad8d2887f334ac6968b8b2fe633ca1f1c48508fa14e44a391390d8646ba162c1b50672576c0218451098a007c259801b134e233c1628539074a20c415c8fb4858b06d419c8099012e576c16d846109d2010c22884c5003e12cc00d89a7013602240b288cf099613241d2866f0a4e16c45518c1f06320b1486383e321ce43c420c8f7a87c71f9488542c596f245ac1628f6f219644ac85e83e3006a23344518e51045a429c86190bf07f24302162c2c50fcb2cec1ab89fe858b42dc87d82c521fd19be0da845102ca12341e18d172322420a0dac33900861144262801f0966006c4d3809b0046059446784cb0992142c055812b120e11840a789cd061e4a24297866f091a06d43f2846731851f962308451057e2934944830f05b612dc802863d059220dc3f28b1906ae2f720dad289036a251a337c47d0a7219bc16541b5a51206d46998d351a5e2fec5c8881b273906d606a8861036a51a487241b594e609ec0da81ef031a28c45c44a73858247dc59382c92d5e33f20dac27b0369251e06a8d0d1a0e119c68288192a91241e05d833988a2) (ReplayFast.packedGroup 6 0x44e072863b224e3ab4557909081ef0ee4776833914f903ae11383a706f2114c4bd40d1905a28b439892f7230e12641b98dc081730adc0108109002e01c42968ff50a5204ac28584890172057c6be8c131af618ec3fd40b98212005c03884c90042414c285847f020a0adc2448b7d0c5602e47ca91870eca60ec4bc864f201a1f244f04017804220b407d81050782005c05bc113098a02da00bc0eb01a2005c15b8227004220b4244847f01f60d748b483c1020a042436881e703065adc1ae882d056e089c24480f7049e29c4bd341e7845e606c7fa40f786ba0f040828109056e079c0fc40eb81a2005c15b8227004220b4244847f01f60d748b483c1020a04247ca8a2323e603ac05b91c701ee0b3c08f827f03f20d8c880825f04c73d0c8bf8f7e84bf122403c85c722e503de08280fb004220b41e08a23016e0adc113848908fe0d748b4801701d647cc068810901ee07e44a1845912ce57ba0fcc0d51d863d6c5f440f7820a03ec010882d0782288cb5b80b7844e172405b811281d70f0411380f681a3005c15b8227004220b4244847f01f60d748b483c1020a03448f980eb03f203de36880f70b9107e666f8d3922ba3582075c02101a21d9c51184891f2a005c15b8227105a11fc07d835d22d20f04082811f04fe0a04880894515d6285c2478a590b921b4466f8d7d1b0235e45308c8a81a3005c15b8227004220b4244847f01f60d748b483c1020a0424068811f0dfe1d2c80a8cde81a3005c15b8227004220b4244847f01f60d748b483c1020a04240758a07049a2c8c008877f19be35f46ba8d391ac25e140689265090e207c6bd40eba02a1a4200bc48903f2262c010877306ba0f0423f810502120adc3a580171a0234246868cd319de034492780eb114210b4498873d090e5adc683941f01a9005e0108773020a0d741e08109091207e44c5874b0eea0adc113882d08fe03ec8b48017123654a48e88fcb045e134c77e4017890e00843b9810506ba0f04084848903f2262c3a582b7044e20b423f80fb22d20d0c7fa82631d66146c00b8bf70c56457a0fcc70b0041079e0c1811f1cf5044e05a8a688173008408281130172079c1af8e1b01da42220f3c113017200840828109056e089c70d818320a60ddc84480df1645060e1e0888a8173041408482b7023e11648d795292eae0f0473d4021890e0082013c8332c650086c47847f02120adc24480b9004e00846ae8d551816357c40e821d0c5a01e41ab89ab2bea0a6cb0c83f302a2356c38d8859235d008601380b908fe041424480211c2a31a4719851b043a060c9e5889d114221ac49888fd2b56181c2d39393283636fc13d83f31c46502ca839687096638b482896b68307623c05c8027004212247198c690a36060c03c8d31020a042413382691bb2478c1d383a507523e2c3588155053238e20c1c48918d201e4089c1091ef9008605c988f0212008431681128043009c05c988f08fe03ec084822709122fdc6318c4f03ce164428c881d0d16034461588f918ae1cec0b482110312060c5f08219208e29cc49483c106b249ac47a8c1d266a4e4c1cd823707e60084b448fbe830703ec113821108fe009c2448c4f17ee041440481971872317c13493cb113622fc57d831d1839009e05c847f311e03ec0828109056e089c01381830a3207e434297b31ebe0a5c4a98959129e07a410e8219111a24c447e926b26ee11b4b2a842d07e6156412f81e705420a7c11b833717d62fc406a873b02d261d437383f6866f1564134833717aa2f4c5ed81310d5a502ca8389f12cf21b9c5ee84b12cda42c219bc699063a30d461184a92cf1097e31382b709120d9c5e7869918020c745fe84a906a60d2412f8bff046e59e20fcc62703f2044c60241f98a3214d44e8868717de25644a7973b126249ac0f482192caa0a7c5ec855904d21a6461941838172009c313881b311e11fc08482b703f2354c626898924a2147c03c83571b6a254c8348fb310d60f041ac81831f860bbc6c341f98172009cc47810502120adc7af8953066e07e460443379ebe253c935895911fa254cbd980d111324e4c9e5823707e6099c0fc8bf51cd60cdc62a41f9911a07e219bd507227e502c25783c11541009e05c988f08fe041408482b70c56009c632811380f23df2013c62b0de2207c4f58959129e24c447e926b0c0e2fe46068c5101a24e4c9e5924f15760fcc1348c2d18b22c2c61d8027208e1a645f140b988fe0adc19b86570172353c6f28dfd188e1bc4068881f043a1aa493290ab12b230bc6d840b989122b8c32b8337056e02e4089847f1e96254c4ac894f116a25a449888fd24d62424aff879f180626dc61e49098c5237846218d4b238a0d5cbe89215272609a46f58dad07e6371ca0580272a0e12c4523479f866e195c7a58959126218a42448ae3056e02e4089988f08fe04140848227121257fcb9990470ab22f5c1da8ff71cf5195e15b80b90226623c23f8105021212246228de31bf6353470095ff125249ac99a93cb046e099c1348dc9075239ea19bc2b70172623c23f81050212122419b8c451bc637ec6a68e012bfe24a49358c5a8173191c05c43378cbe11fcc4780fb020a042415b82270cae2c3c6a78de5188e1bc4068821d066e0a8445089312cb2142c70f8a9f0f3d0cde623821d1a9e08dc77283372796)))) (q (q (ReplayFast.packedGroup 6 0x65494846e79f961b9c21088b68dcf1b9c20e841b1f9d1b9e3a7919c8983085c548418580ea086c496892f10d621540c281f309811b0632c85b48d6b01e41a88fd68d470e4478c469f8cd24d1a34dc5b315311a469e386190ff91a2e61389b901a918ee7f9828b206d172686090c30a66431a2c0c18b06d5150e51b942289d30e6c43d42ad855a3ffa12cd10f04b2422a156d00f04b23fe2118d5470461024e21f91fa810f08a4c488087099208a4c4880dd01260ecc2438087169613a41d1847b0b0212144198527099605942298eed081a29f45ab91af08063ffc0af90c8810f021c31d88330452121c24280dd0b02624423d83a3012613a42a182ad0b9259bc99d8fe115b647b431492cc8b93024c1d983a3045211ecc4880dd090a121c0aa85270d16151e0aa85471746362460e8d8f0d6248da2a3c5c90a8e323c646888717a117265cd97b31739151e10b85471b0663bc60a454790362892043c487090a0e8c04984e90a860ecc34885810c7620cc11484590fb61e5c96a845b0896024c1d98487090a0374c48847b074613a42a182ad0752142c00f852707de0fb42e480870a8d17262e482a328460cec50b4087965e021c70d8aed226205522a3cb2f0a8d18ee1149891098e024c4198229090e121406e989108f60e8c27485430a4e18ea348d33b0b8d18ee3e2887f076618ec99d91af02aa1a2e6ba8c13173238d46be4687882e299a32bd4bd176118ee3e2887f07664cec8d78403207643247c5813312e918de0aa8cdf19d23384bd98ce28b93386c0438fde8a8f021c29a42ad87660ea492082ad0fae116426e42ad87520ecc156966d08d21dba156c5472b2204940908acb054a0ab415489d5067e4b5426385c722fa100c89345c7ad2e268c60b8fb28a8f37040118dbc8a870e8c242863c8a6b2e646be8c8b1ad24e6469c44e98782024a0c8c4e91a11024e2438485057e16042a19797106616042a187e10f2e024c11483cd0746007c0c8853513d90646243822901ba624423d83a310660f3404985810a862c9c3f093c70322151c3cb8ebf090a58dc00f871313da0d8465b95a70c31151e23480232b22131c5a94543890a024c2a4822910660f3424384ff0cea0e8c00f89ed06c21a6c15f44e9816232b2049c229312220cc1e684852c6e0e8c23d8487003e160406e8a470fc61f7c22c849b012619ec5d484ff0f2a149c2748453081a2adc15f8535848e0d82274c527106608a41e684dd20c654f46678023224a0d82260c21b27590fd610a9656816f4cf42464047823a0bec50283f50ef202dc023907b0b3a1efc2608329163d02de1fa8655054e3cecb3f80b689831de417d859d0f7e1e6c17d811d140a2b5c3df8b2511750fd617d811d140a0f1c26083c907e91306194837b146e4b2c15282730d82617a254c6b5127102de3bc82fb04662b341ae83c7016e41dc50682be87eb476456b86b507e911b6776828288275cec313918e87a714a4397942a86f321bc6784377887e11e21b3c11d00860bec0a743538d861f1a01ec03d2f41011ea9582a30036281c0234349882632d206fc2a3165e0f0c1e280df11490ce600b82be866f404c86f828d22250b7616e82e92071057e4d18f8b0162057c17342cf983e1ee214fc3570d450a6e1aa8fd8851314a4c2042818c6e470486242738562011a12fd1cf28d654045ef422f889611e2113c2ff236907e63998f2683eb412c144903683cf0d7412640f781ee43aa048ceaf1de9013602680911069069ebf28b7683075f8c5d6415f8c522eda0a8cf85193d01ee1e9807a82270cb459140f7a12a0a2486740eb8b0e2c9a068c39f01a902e6b29889c804325a428e881d23321c84c3e9456802f012400b802106be042441682b7017228b407540b9802e1c440104049802e00841af9053074a0424038850b142220b423f80fb020a0adc11384891f2a461c274877112f209fc024812b05fe132497b91f30a5a14a42628463085a153410881510dda2a3c53b91671d3601e440c8ae48093005c010835f20a60e942448f95019a284423f82b7230e042403889790f4e09fc27480fb020a089c3b880cd034e01243e3831307da0fbc22589b3168501262b7854708c5005e010882d08fe041408482b7044e122400b807120a6142c05c852901ee01240668f95230e1dc43b289e112f2193c0af83b906c60dcc1bc92f71646034437684c10225021e80884a5010e0a2cb7c415f941e2c843d340498042057c4df8a2d105a1cc4084801700e2131c430847f0a5a041426184630ca626a405c905300920adc1bb80fb044e24cc07b848905b25d5c72d869f0496150c016844721dd057e07b8021002e414c4168109056e089cbab824f1d46584c5914113845e2a3c06a906b026609ca07bc0210212005c829882d056e089c828870b01ee28b4538975681ef0adc00b802120a6089c1d481f508fe0424038858720a214a405c882d01f6041424480cd230e1d9482b8ad512ee29c4068c6ed045e03548358a6a8173042400b807101f6089c08c802120a620b423f82b70912132c06880b901d72a9475197568173122415b847f0042005c82980fb044e046408480710996034405c852d0a521324262850b105a04147ca91870eca47ccc1d89790c9e03ac07b98e9101a27840338b7902a2044c8068a8f1d3629dc83580792d15) (q (ReplayFast.packedGroup 6 0x4562c985910692045465f85971c1a39c423f8bc10162348a1a4c56f07c2122408a8e710b2e164423e834887c310f41f08089088e12049b3843f08fe118c00f85f30a9229d49f7854f0412180436d869508f2129c24e87f303e216542c88dd11c422efc70e87d127c23562253c5f30f9619d44d685de8903111c08a8e710b2e164465a80b1002e2ef2223c4470b2e164423f8d10888f10f41f080890b2a1644246843f08c6346c2a49378822b0244044811508fa111c22e81e109025124ab544818112111c048845d03c21f5c1c6865f022a11f437587f70fe6164c3f685911c4e38ac3dc897f12aa53dc69144478b12045423f847d087a0f843fb859303d607ec3f6859108c610fc3fe8df2822b04542c985910b2e38340cb8091089a1f8208ac5930b22165c70681971c1215dcc1c4091888e0454048808909a212fc265854f0aa22014103942b1c1211f42a4873c888f04542cb85930b22383423f847d1c4e02242c98591178212fc2ca8e17099648746db8df30b2e383462e80752fe638a4144840925ba392208ac08909a2132ca2e40918ac604ac04486eb0b2607ac3f68591097e132c08a921d28ba024423782890a02140c40282070aa636dc7148c5d2d9a147c6f940918ac60224265809128ba0bc600b848c822b51742c985950b22382421f8e16812302442408485087e3822048c485003e022426584bf0ac6165c2c9859108fa38343d080910bde129c30589e2812316442cb847d011212fc2b185931c1a525c6e784470f42132c90e8db51bc212245de801f0d42113c437843d1ce204542f4929b11a220f491482f10122313401f80751f12393a178c0890b2e1644b24870f0e26361c70882f11c2512062cb85930b2a164470b84811c0d0456738843d00723cb477c8f371e7e133c9938114910f02242c9859509a212fc2659497243a37a2437c08909a2022418191d50b2e164c2ca8591097e132ca4b921d1c2e11ec703486180b64b7221ece711d82022426984cd089612ec21e85930b223c8475298031e3510f6c0388ef120a3a3c21e97ff1e55216676a843d1d91211e7ca956a901b11ec6ee47fb8ada065c11281da8fc3088c0ed45e79a0e11ec680404b8b2e16542f383ff0096395a2f1c5e31d811b5626580888bc7134c044456389a20222267c6d5022e53d208ac4210229075e20b879f108d02260eb87e101123a2c2b18ee1099e3a0c25a8e872ff6112c74044cf83ae1f842678e6f1dc2164c90c890311da075c04487e11d16158c225980b1d01133e0eb80890fc23a2c2b18ee10bc63a0c26794fb1d0d1f8622d85628e8f16542c88177083a237c2f3c5970b2a25c22f1c4bd0ac7158c2f18747006a022477085e71da91d1e77081d71cfe022478685e30e8d158e2f181d701123b842b18e7f1e1a1d1e78597fb08a23c122b1c5e31daa158c0448ee10076179e2f38edc8ac7158c0448ee11dba3a3c724980f25ba4b7c48f805b1d62236435c8ec48ac71d1c08281d70ac51d1e2f181d70e8e1f822f3c5eb0bcd1d1e01a87468fc3041473f4747820a3b842f581d701123a2c74385e78e8e603a2f1c1d701123b8422f844d1d1639fc740980b11de47c448288cd244239bcc08981683af3b840eb85e70bc600e4c06922b0fc2234c491980f0ff63c6c2268f2a8ff7178c77081d70bce1f8440687fb089a12e475247fb8072179c91587fb11a5203677081d70bc600e42f3922b11a6248cc078ed50bc604ac1f0856f101a16bc820480d8fee165c2c981eb03f61fb42c88df31c1a11f423f87fd9c4e33ac5e045e38bc63b042258ec88bc73b840eb85972a2623bc491980f0ffa3c2c21680ab0112164c2c88af30b1215bc2bd8e2b197e383423e847f0bc6348a3fec4570b2e544c47787fb9246603c76a46b98b2e1654b2045e38cd202c45e2443d811e165c2c997fd0879075e04481d71e1a112c792808f0112075c7868ee10b2e164c21b88ef120a248cc088f2d097a3aac21e84b51e79075e0448ee10bd600e435c8f370bc61f8479f8f2503ae3c5cae987fb1cd23cb4211981283af0224770841503ae233446c804f267639a23fdc5970b26574c305846f1cd2102c211877f893a377a052c4f308de103470480a50b66003235cc0391dc217ac04486b91e5a5414c0846b9811260840448ee10b261644c1488d3124615940d684b31d5519063d486f68ac704247204089811211642308ee11d8217ac3f08e708113022422c844f08c23b847408f051d4a60a446688d90ac63c3c027933b1cb9158ec1488cd11fe604478d80390966015478e85e31e461ae4bc9408988b2113c2308ee10b26164404485630ff9178e2ca85910efd158e7708461089e11642b185e301121f84406443d8b261644c0040898b2e164c2c88e7f1d0211749108e87119a234c45191f1124610f421b84350aca39d40448641035e0a0c73e836306de0b1c73b45638ff639fc7408e890bda1ae422e92211d0e233446991f1124610f42b18e750f52560a3fdc5930b221fec3fecf0508ba488479087fd11a51fee3fd880d8b26164422e9807304a3c2a3fec1ad30451fee2f587e1b20e601a3cfd23329a11dfe2108a8503ad158e2c985910ac51dbe20b94d0809f165c2ca804f08320ffa05cc0b912e51d3e046808f21311c86aa9860b23f51bc60ca83a703b91bb6588840b10fe) (ReplayFast.packedGroup 6 0xc048da83ff021603ec234821120660cd40f5816909120f3c243979b0a5d0d263eb834885ab1b7418087d706920b541ffc10b01f604921f2c4f70a490d2638987cf0f8a1b7411a83ff069221144879120869308d436e87c50f9e1f641f283d908c60ffc1a4840111561012200c6dd06021f641f283d908c608d43e287cf07fe0d240f5832b07521004202c0870919100616b8613090a27c21ffc30115110f6626386dd06020ea416b83d90f9e1f147468015236a0f0c431807087b31f642fb86dd07b208d434a945d09190f6636e830107520b5c00e85f70f9e1f1411a88ab1d1a131c1ec807087fb131c03843e587521b7418083032b220b5a1f0c59f24b50d2634a844116350c0e1da822084fb0a9413e423f86661854129801d12c108862c586dd0446209c1e68b2705fa4f5416b41dfa3ca51fa084c1df0f821f2c08487d70faa11840f082210be6126456780b50799077e3e081090d66077c15f420588e6102a0efc7c10f96042424c87d7010225aa084c44f0faa1f5c23091cb01021b5c3e084a7101611e406e95530faa1f5c23091cb03c20c0c36b880b010217cc3e0865f0e160374110811f03be064c33a84a7040a3abc15a823f09a614bc28481090dce22c2181c70b0fae02042f986751d5e037470f42e9803e22aa159c2a72da90a864078c0e80030004a5542918002220a144c00110f907f600081fc84eb000442141f9800222020fbc001127d07c6000893a83d71f3c3e2849883af1e6cabd405780ae4b7209ec2b3114904565528f98821b2a947ea41018a5e3f6a071c7a11d5d008640e8b5b0a3a08740109498814b11f46f0409788fa379a048c47d1949022638588070ec61dd4244801f0112024404b820904060834553956708fa0ae44c340978d7e116c26b8829090a025c07180a52e46628c15c895a81c707e44038829070607fcc5182b923a24432052c807003e4a4443c83c714dd025e40388290912007c8888b4d010a1b9c8128d0d1a0e341467d8cdf0ab60e4c86c40918ec63f347dd88cb0c31022638587750086134c25f853b0862072404882110d7e14ec0a181c90eea20a4a4284bf0512010c21884d30e16007c05d909b1006018404440918d7e14ec0a181c91052521414480430862007c04b909b10060174044c6e7123663c4200404f803e02fc05d8223005a038c499404b8db21aca004c11314a2261a002c62f0da1000e3058a833075000600080030c1602242f786390d86000e001804b1db2097475d4003811200240018ed11db20224265804b03e23b340278004801300242638ec0809f601478840098006024422d8f0680070024001803b0096108c2ca859102ee148c48b88d307d217a404884611db9012e72480012a060242000c0011d8900260f58ec080070244001813d0006178a003c1d101022caa001c089000612fc0488105000e3914211804b0b2616542c88deb001237ca025c0071c8a108c2cb8595101a001c72284230006165c2c9847b0efd002624e8002800f0004750803d0121000e0018e8e800b02242c985951e22233447f8497099e043474a84e7064e0022001c005000216542c88ed91d8a3b3430580071c9200d4211804b0a4614840bd873f00064bac4828edd11a60faa025c5930b2a244c48b88ff11a612542dd83e8800b0014003c001012204044308ec4800b392421085e50b2a164401a83e9119a234c47f89170a4605ec001c0890b2616547668ebb092e133c0868eb70606221c2734001800a07ac04880011e0e07dc47588db0d72012c7738e9d0e8e075a000c09108a20454002800111ba23b400184151e6e602c78e400391b2233400388dd11da165c2c980030b7210d2003d5bb1e4900060488451000a165c2c98595009e1ae4052841507fe0ff400380010b6e0fa446691f1086e397491d8ee8800b00140f88ecc83f71dc4c4741f7812211842288f0d30163c120f8c4b101110016048845b000a3b020f5c45b0121012e35c8ee70096024420e81d7a476395a09ec45b1d39002612d8e92800b165c2c98595027a10540eb8497092a001400441d78b2e1654480890511b6234c1fe83ff0b6e563209ec13d119a236447f804f0d725ffc0eb413d8b26165409e8497092a00142dd922a827b240446d804f0d7204f40ebc0a50ede1ae404481d703d64b942658e9283d7024491d8eee83af013c36a8e44827b240446d86b9009e02240eb80a5027a399c9728e4c827b00ec48088db0d72024491d811507d63bc208ac461012102960488e6324763baa004c0090b7653a41ff40918692113408a945d069239c421e85930b22111c09e8091035a159448f892311fe234cbff929b089e0d2478b80a51e59024608a834901223a84237980908fe3a4c722825b1d52149cc1d413d9ce210f42858349012202241f0813d1d52113c755929b082e233209ece71087a00e43fb87f30b2e164c0f881eb03ee07ec2ca8591035a159448f8925124647bc46c8865109a234c02786b9253656e41f285b90b6e1014003800926d202cc09e813701e6214c427885110d649ac45e8897284a0a8416f82e906d609d4148447f822a0d2423785272a71111e0488ea7069210f4738808909623cacbff890511a64a6c2278f3c882f236435c92e51d250f8621e85e51ce200e420b879f07d10d2673883490122216474743498af6))) (q (ReplayFast.packedGroup 6 0xb42ec82a50231155e5a08b848aab40f485d82df2151149686d8d99221d148e03e81548a4312342218478845f036c117451383364732284c60b2c21140e22790828a034ae410192892e96073437a43f9802e554a1ecc7c107b10c661518338856f4064a4b846682c326049658a370c020a9c6ca41158e160452030c6c300c2481427d406182c222440309381055617d20b0d33b0c1a584490282b702c201849ab82530f8e0cc4189952b2bda337c6098f6f224e01cc0828b98856f1b0c31e86c300c24e04155860d04a654ec902807109965844198831902c20fe444884b3056e0fa60828164856f13245bc83e92bda0ada1f4c03521790ade85e90c3214e392c1f44093812612320b0c061240a0804103860d04a6058419882b705ca14049ab80708a030b6c583989d23910ade361920500c24e04151860d26765d247b79127056d13ee99d8070856f01849c082b72d2d07060e081cb0421125e10e8513103a16b4496890d2cb621ac38f937f083e5862024c049092d133e6688ce716fe61bc67440498d8601242259075169d125e3618338892b4a4442044919042128a240c63b209511fe51b8cc6888f12641b98914800b0b6c0028a96887b54a4843427b84f616b221bc2ff2bc510d62a487cb11aa129a20bc1951455105659181971ed11016282850102ce4ad2200c21f106d0f8ec2c94f887b31f2c24c43cf84461bc21dec1eb20510c9611c89730fea0c9201ac039006a3d0a1b4cf6f2b5a3d62167c01f059e3b1c33b8866859f007c35d8d7085771f0c3e6849884d3062c13489fc84cb056410d807507790926434886d24ce21548eb4233933a25e20e7c50f28fd047e40b811f12d20b3c3aa897f0fea572208fc81712a625f4c2140138d7e047c15f82a300264a2412481cf089e1234328867d0be60c5c8fd958513c25d5a0e7c11f00264a240e786bf057e0a9c15186510466209c13282ba8493047c0099289039e1afc15f82a7054608cc124933b04ca5d5a15dd5530cf60aec24c85490f2a1b345608ff10201099635f85ed0b1e113c3904249823e004c94481cf0d7e0afc15184610ca2116433e97a713c217cc22e844f16e612348fd97571696533c26e4013839e1afc08f82bf0546194422c845d00262784121d33b2ead079e1dd818b0521004e3288cbd212e0f0c10883c52b3e047c15f82a731d20ea41d987c915aa18047c4855509f6004c248898d09b9073e08f8fda82bb181412140018e7e1a8431e862901ca02140e780e500023f6c042862908c20574b4b8077201e02c41e08bd708ba2dcc483415d8c523df2000c65f0c521a84072850b02ba079c353895311ca092415f800104ca11ec621426588520fcc125c44f23f500060728629049211743508461010a3d5c32f86a712a225344a9888d129e079c24680870002142c314865f0d4e254c472842907e6116404291ae800318a440d8bed187a3124058868517ae1a646188791072e0004485874304c9092632f80e508c2079c285815d10365a5c03b8c430b5e11ec61e80cb0d0a4acc5eb80dd18921a6461883bb0f2228bc2938c3e83cf03940428629039f01cc7be415d9e964d14a3f410d925224bc45e885529420db2044c3e30919013e66f8d810cd235f201ecfe531250026004804f0e2200f4361800908be1adc57083c10e1e0222027c04f00b31224042400989120214004804f809e14e2004c03d08b6117c36186b70d7e00241e08059235e1f8c20040598d7e0ae4414809b0cae175479d8c070b322b4c2e9872f20cd002622f847d0d861adc41486bf09120ae40f383c100b2281c1af8a2d078e559c03087e309321bfc1278009163205746e940c189aa1b7c833405980ba446a027c6c30d6e1b1401e845b08be11f422884850912013c3c28aa5021a004400d801d018205949bd8af6809f013c165805900e21c4400e8a8100ba0164030870b0b6a12c412585cb0492232c1e78b01039e0da21e7c4891ed23d14ab3424b8572093a027c70f0e221c2c00f87312476013c008801b003a092c5a48b0308d1013e42284890572496c027959106d2285490f83ce86d3584c1b483cfa35e45821a4c781154a1cc4751433f86b23d4a01ec47d067e0f6400d801f079e00f45958452807b0d24294803d06921da43ba845b08be11f419f83d9003a20a4aa184dd15ee29ec1e38b10879f0d7c01e43498692540c23e9139079e0cfc48d43d9aa0644e495a8db9123500f623e9139091200f429c433f88fa44e4285833f0a7257441ec433faa06142c19f834988fa0d2219fc33f08fa44e422f86bf079e1c2c35b8ae105720f042ea8401b1e2409468643ff8d6e12621ecd531299a14e21e7c7732ba214e219fc50b08fa0cfc1a4c6c31c150cfe22d847d2272122401e85390ee6467a195d19721d1015e950805714924b72010cb8f170200845c54129948604a45e1855d178d0b5e4cf898685ab155caa0407d96fe339c668821f0a3201f4c4942358bd648aa011c2b3122a008c13e812482e3087c40e80730a3a0d5cb9f944f27a21fe40f981ed02e104861ed82be82174144bcc40fb85fa0dec7f140f986022a2408581eb066a0cac07d86dd060246d409083d901f201c2090c0fb06021f641d496fc82171f3c36e83010f8a042c1d4880b05ae007409083e107820cfa085c23512d503ee1a482d50dba) (q (ReplayFast.packedGroup 6 0x2754b7098bd117204ac1bc4433872633fc1fac58905930f3c0038698839334245fb80251a3a121c23d8b8d047e344a013c931312500965fb8017171a009469880271a560874aff892f10aa0d5c31940258392009c6958d09004a20b4be98ce90b2234cc38597ce8393009c69580251a12146cbe98ce90b2234ccc7483b50e161df41ae80cd0d25009e0138025804a149cb174025804a34cc06a8d2b103207241a78d311f060904496886b116a25a4164835907e90b260128d331a5603540e4834f1a62090449488bd125a25a445a886b1f06206416483f5936233d2164c2c924490d3e3978711105a0d7c2eb41c99a5600946998ce902df16446844025804a33a40b788210e1a0d7c210416f82de58b4695416f9a62009467480d52376147410a84e1039233d40b7886b2bfe24bc42a83590262176cbb28cff1a4a2e340288d09273a01d407981ab267105be28e892d02de176c69241c98e2a1edc1a7851d10d622d41fa966102560b041d98314804b005c5c683512c5a34ac06a8025071a0e4467f879b09161b7a012cb8d1a5604cc0e48d25086601fc8dd88750a521cbca4a886b06ba009467a41c99a56072436fd1bb030a3422338d2ad000e2722164c2c10592523467f464987e61b4a302c6052045190658386490c8119ae63488ad17f1166e2018028863f26643c341eb863e0f82045c295011625ac0f5456383a64a2216bc3c103a7088c0cb89c1000e07720e4c5290b3506fe00f82d6820b45dc70240d798362f442b08c20816f20142a74007820a02ec0e880811656035c05d86df03a620bc00380b7039206fc17281d10102052c84d836114a22c2c48d40d7800e02ec0e481bf0dbe074404081d3008651740a58361091a19ac06b8210800f1b7c0e9948f0012001c2b1848c800f02ec003456388a247ec19c40b78d8602ec02181c9037e1b7c0e986710c7a12ac3bc804308a202ec36f81d1037e07242b18a5b2596003423c80b68ce30ce4425945d0ce11b7e0b281d103a606fca4f45d98bb20ad236dc80920ed1b5e21c84a505c227ba2f1c46f08c516f61548a511555163e10f85bc8a2b0c1418384dc8033208400c42738102178a132c3910b1d05c63148170847f1454132422b8ffe08fa04fc09f04e5044e103811280f708ac03d460f8ca21d7a157c2a3055d174607f92a28b270ebc2c9430b8ba20c2a248c70b09210816307820484fb027c13e430381f2394a084c109060510c602184308dab0d7c51443dda04e0f7235cc01f1545137e83184de847719d446741d98476076227ec28b09f91ace4058b328d2741143b5467d967a3fa212cc259219519e641086928cef0b6c876432b86562b72339c0ff01f9195e1dc949721dd192e5408333088d192617082ed20710cd619a82108c83413485c82df160d012e36b804a8c772d0c18a46199222449a302c3c1203917d61e084399ffe10e480941ef93f6507c0f789e7125517ae05893610bcb4d04a4045e3a3561c1477d45db8f3215c44ec45d9854e0a0c3cb84988bab19e408545cdaed625d22e4c07916d916eebf797f68b731c8c91145b7874208642b086690d3e1fc4c59459b8e5e272a2ccd6dd0629165e413910125861f722c9d43906063b2a0bac537224e05d424044c1813601121dbc71502960edc18a40b9847202e225fcb31321112ae32a86590b390c2e2e085cb048e0c2a21cc2e11ff900663848018884314a44f94035806a3dcc018900287f31b0c7ca42ff9042284c24c422f803e08bc2464269a4d622f41344281a5120fe211ac7610eda2d1209fc8170981019638186950b3500a67ff8c29224e1afc0148459217a0f442c98fff2122431c046844f2182192409f90c3097e43342f59829119a47c421c94cb08ca14c411a828100ca17342ed8f8d1e124baa032c4bf212208b4aa08065214e1b2c49b85fb25d60f144f9406585fe10dc399913f00ca4ad2140d0c521824244c1488cd23e2532c298808d0c9210e423288d312be235c42685eb0072432414084210956550427098190b4215742cb848c89571b1c3208f8c846b3ffc8489127089e43042c990c70d7e00a422c90bd148a04fe01c97a923e2233491582350bca16648664029a24e116489386bf0b2604fc2a485f32ad61f5c227864b095655ac325854914d642f481d90a7021e16dc16d9297005216d426b45b78eee17942ccc847219100a63eb85492c6a00a2255c3011ca6166c2da98a31ff504fe85e8fff0b26431c848808d14d604fc81d91270d7e433411a8965119a235c85391f1109a02cc072844f2182532ca6d85310b921194a9e84df0a4e1232014d56b0ba64a5c2e587d70be60f141e18b450e5e12ac01494130771165e072874f0165164e22e91268b2320641a8851b053203542c88017030a0b6c2c9835d171e1bcc31688728b275a5c40c81850b2644fc11b8595171a181c31593d71259165641882b905ea22a22c9d69710323c7c5c34591802e0d4440c818517020d44b4b968c830b146c0c291b886d71e44161839306d5163e0c5940e84db2dc403c8bba8207040ca94923b07820f241e3832d065e0c9c136801706721adc361849911ee0824339848506ba0d645858631158a397cb43852f1336630ca338e3d235e1b44b784103878e0cb447b8103131e2092136c2a304da17622b1c0812592026c0df81c91526) (ReplayFast.packedGroup 6 0x346c5c58cf304d63442060c69716fe336c5f48ce702ae01cca2989da816b5a5c8ba404786be3bb422986c300ce18042628a030672005c1e381af267600d402a8b790e7e250c131888f0956011c96582a70b2e16741c885bb12f6448c2708423079660640d38073176e16dc5dd40678d86061c033860100aa1f8c41680b5092e074c24a8638816b019c0d7835f0c021df482482d500aa118c1ae84d503c64cec2298f0305aa02d4a2e80550fc604ac24680c1061d061e033835f0c0206bc3be904905aa0d7426a81e328ba01543f1933b025602042e085c5002e12340609067030e30dc231846f0886426c187c8a70c650b5600396bc818301540e9843f2d7a118a033c601035e20b49449053079a10840ff86c3091a019cc3f8b5126da0302033c6c32512414c033848d0d461d94361928920a618042f6933b105a415409581af05aa059423142d5891a1f8c228843f05aa18cc18788bb12865a5c8778f7a85ab1f8c8e482eb1176250c8774067905a0f34101820103fe415482992890c0206bc0408067084261fc5a887830876135406088410e56111416a4067a6761b0c09580812f26577c4d78a7f0a42019c37a847908d6273457a843f0cb218ce2dd8f7b01ae287c23381290376207c0cc4389823a578c54086e514b60e220d7c1af0efa115ca2e801708961b0c246833920ea47ea119c2a720f506be2f890530c024cec0388a7f099218cc54b8317207616ec22b86011f6e3ea482a905301023ec43d981af193208cc28087e285df3dc47ac82ef1f0118ee3b2882d091a4b2422f845b2b22303c9b38af68c1f07843454601a67607ec52f80708bb32dc45e3851d179507d60fa903c8baf032c342926126ed1506099903a89ff0d6431d406180c20cf227cc07323f1137e2168a3488db2c9c1d48055257110d60f786888333087c303819915c90f663f387f10d550bee17d87be8757001c29d4231a25e241c87741cd875619c20afc4df0ff6402a02ac055010e057c02a852d1619057e0af86bf002e13fc59b415f802e13fc1e086bf2f4e015423d8b0d0a4e102c23084590af608c41b0863d002e02140e683d902be0c9c84383232e9a06c48d7903e82bf1afc00b863d010a40543078161235e241c0af8f511f150f6631e80851fbe151c2dd856b1ead08c61b086bf002e02140e683c108c208c435f863d0c1e3b6a118c63d02c2241c86f8f8b07363f7a0e6c3c100aa20cc11486bf002e007c922857f092e11848e5915903c2474c0c9909b0c023e3415f9587139d015602a86bf039a005c00f82bf0c1e0f241e383c105520aac27f8461091a18bc22c844f0dea1f4480286170e760cb41ae823b07b208440428f8d167205848f189070b763e2c891839b084a057c2eb4161810a47a202ac0170d7e0f1c1e482bf09fe1174227848d23f6038425b869d0ca20154118823d02c108c600b86bf07820f2415f801f2c22464427c97a706ba2b641184055802e1afc1e0846108ba0afc22c848d096e2dcc328869d089e47ec1e484ff003e0154ac18435148e1f7c23685408823334c6838bed17063434064821d263e44a21ecc3d9166908f63b498a10a5d016e02d8410839b1aec00b974b0c7a073442e859d0f362244090848c846319ec21a8231047a291c2ec46a38d3a0ce2349cc1b0696359233bcc1d0696359a32cd1070cee1c9c4dd463386860124038458d873e21ea00cc0192e925d2c3968ad50a01006633a801f057e208400c8a130f0100663e08018821763a408585d5078e0d7415f83b501ba16342468461089e19d4a288e7282171c2c08545d58e16175203ec155068a01f466f431f905a0c7a20cc4191f3e3e8a20cc419084a4522312c3c70c5d10060658685080117d622884788baf17d4800451b8a7640f224bc223079e001c956448b800e4b22120c55b05f107be2b081ee8353205410a82410a3a06a2243c72b0dd10926008801b048a265a09ac073073604d40998248812f025c219c0171775025e6ff809702e2380a04bcdff0a3a01cc40e87ab012d0e66342881f11f50e4632c8a78807f00fc911907108a50de64169136853b0b6c779429981023f42132c1c108a5075e2c38675278d07264e191dc8303132c3c6416f8a5e4312012c16f17ee0d5c0b78bf7039234ac0128d1d092e34220b7cd3103ae34cc0b78cff075245c20b7c1d71a6634c40b7829919d105be698816f01aa009468e8bf7039234ac288821d02b204cc132886b06a20602132cd3102de03541c88bf702660a743f381d71a660724695887511825cdc13285811a4a33d416087990c490a76698816f01aa2fdc0e48d2b053a33a4684837910d624b4303437997ee009468e85110d690a7669881d71a660a6650883b306be161c8b685010229075e698816f01aa009468e8bf7039234ac288821d103229942b08929125622f4933894d03ae1a8c1cc8791291a289c14e971f1b4e48fc36586fb129248a20ebc0251a3a2fdc2888a65125a21ac416815919fe075c674835f074a04c45348cf5171a0d2c039946083af009468e8bf70a220d4414c416fafa633a40e48d2b03ae34cc0b78bf683af0de4be98ce9105a009468e88b30b1a1c2cc74845503ae0d746928cff27ea33d21bcd7d319d220b40128d1d17ee07246958511043a0e3482a8579068633d42198d330b1a1c2c0eb849b19fe))))) (q (q (q (ReplayFast.packedGroup 6 0x166209bcc45016637ec0408df50ab6088c07282db073a204c700882d026e37241d38699079e0bd49ea82d4826f02cc6fd8c45010237d42ad839d102638045db80e5026e0f04042807306a23ec209bc36305b6088c07293d50af2450c6d740e7a8720ebc08487e281cb005c0598dfb176e087c0408df50b0e380c2ac94870b1224ac6569267031a5f6c01240b3874638040408df5106602cc2bf9633290a311400b8ded0a162edc0ac821b08f6378c06580e510a603c405586991b920eec0c7828881cb03747018815188a25a414d8d7d076260cc30e8dae816702046fa8cad088a021c7014081810203940598e0281cb021c07240b381ca02cc622408188de039423d8de301965c3c6f6856901ba08940cb94911c063114700821b102a145c2b18a2b074e35f46e486f305360d541dd94e521ee25bc04089f681cb11bc072848d0ade039c701846f1bf62c4c58a84ed26ce32b421a8dc881cf11542378c451a1237ec65682150322039c0f794651c06214442a85710bb61e64933892f1afa57fc1cd81331c0206cc48e818b07523722073c1f303de380c2ed939f1af902ce6568215045211146fa970f1bda005c0ac8bb70322110c0788853121a10ec0f38dc8810304ac0b680e680d70154bab40339bf632b431f8e0280631c1c304400b98860d5c6fe40038006116486e40038062435c99d8f7100d64354005841d084e116c86890db2002583c22584570e7e000c86990d908ca544c477860112be058486f400b8016133403590d50016134c81e81110062435c99d8f7102ee00cc86c845b2002399409b844b10b623c4869400b80d6435432f808121be115c86c87e30f5e2c7405985f10896434c00585330bf62a2c6fc40b3a1be115c86c87af00d600c486b84d90cbe1f8c86a86c926763dc486d90090dee38144ae878511b252ec12d90d120fe185c19d937480d701ac25e903c80d702cc01890d726763dc409584bb21be12d486c845b2002135403540b38976434401890d726763dc425e903d02ee12d486c841d0cbe437c3f187af189101ae32f85590f5e06b43f181e1196100c6018845b200100c6264845921ba112c8698643011e0f5422b90d926763dc401880ab207a078473284af0aaa4354424885b022253bc059813711e601d40358a1b001d155632191f129de12bc86a44d5884e436c023960e89731ab46038e4327d903fe24685af08c5015e07f80568957294407a44a98546281c163441b8836131c55a402386de008a20dce1b2ee2106c533416582ca0c5a184c30907550c0e2fb8302892b087410f8b6287a7065c1e993f304024e82222c44508df005c5db4445804a157c0c681a5042e5f6c0c8887710aa03c4221c0cb08f6378a21dd70f0ad237b44159497188a5afc70041fd850a07f440a84851c0107f62428e0281cf02ac07381db031207f2013c0271141108623e8612805700ac8d38425233510162938df087972e8c59480248723489429742dd8aaa0b7481d82e3214d0e2600f85de8683015400942fb88be1ab2083cdd7020d0afeb3c913928cd05be70f816e84ef1c2c33c423d84ee4172102c8c7283e24ac93385612cbe0a2c46241bd8ade1ab20dcc711037102a606980a882cb0c4c0de8ca915d105863648f38828718043c340a1802e050c02a816502c2081435b801f057e11bc11e89a50142416211ec1430296058411e816500aa08143628499057e11bc2a683c715310afe0b2814300aa4612102c48d038311bc8c2414382ca050c0a4801f02c2070415f89a5091a11cc237918500260ad48399188838305940a18149003e561429c98272a5246244d2980920e50586a488389106607442d78699079658440e0928900aa08941088197002e623c10283410722250c17d8ad102c108162938204868320cc11280dd093213dc23d86ec85f7070494481d10d3220cc402880705f60d042e743cb8b5e03744d684b325223d140cb846f0d350e260e8958500be11d495a9139071107460e8800725110e262d789952395066603a819886f713243c2433ba42612f4c4d42c781360b1a187c3c9078e41ec152835906f50b1e543902107921262135c327078e0f2435e41e38782011a046c08d107e56da030c061067506bea6398a705a1061e4c190ca8183224c7ff4083862e0c4c1d294c68097509c0258b36808f020c06090531fb60ae499d90552512011c3008317152e16ec0c381af0c6a328413182a70c7506be041928920a64154416933b01820ae43008047062e2a5c0c385bb1f2a14043ee879b19424c3413141878b76337c01280d516fe339c5f4881f03323dc40d5939c818320b404183cd0402011c30080c108d65e1c398860d24b600740c383170951061e0418dba8183020c829933b23e614e415f408386ba1df40238601035e2e2402a81af0c022de400b933b06be0d743be80470e7e16ec26d81e30182328413184ab261a0d8c7b68f811eb20b1c8fe808281830d741af877d008e18040d780170b760d0c66f8cdb17d2055c36180252c8a41046734083a95a020c37c40b5888211e2033d7632199011e0338047098a13ea023c06708be019c2bd80670c02131425c81af21fa1b0c0338601098a280c19c801726761d9c1af834309721564095882d0c363bb4023802501aa1a5c06080b505822b5ca0683890cfe1a740c4954f080a) (q (ReplayFast.packedGroup 6 0x3e404280e50e6a0ea43e283c331d2208c35f853901be07ac2cf87130d7103961e182b9010a63a44118a711109021605282b9010a0f041e387150d7e01fc4a180e5104603f40eb85fc81fb4b2c13f862f2579039634682b3056203ec95e40858d7e0f0413983c707821224b4b808501ca03f41b080a500fe040c06a81090576130c268857d18963d8a084c0a501ca03f41b083c1078e122403f86c305720214b4b800b020603547a084cb09a606048b786e7036210f2081c71300fe007c35f858b04423b8c50586cc81fb1c2c05240e58e2a0292013cb5b17ce2fe45f58bef17ea08e40139334814b1b0c35f8d630572122405283c1090a0394080882306922212072c2b9014a0f041da83c30d7e44044118489115229c40428538814b1afc4e6407f8b0e01fa048c5d100e101fe35f848900fe1f8c361847d08b619cc0488539227246bc00582b920a20952048c6bf00fe0f043f1407f89120244950807f28590246048871500fe0ae435f8489014a3b8c3cd8009090a14e4ab3959100e209342348390814b1f14244809100fe0ae441185392ace0f82048c0a508b60242052c07f09124a8a048c71307821b0c23e807f0572024489c84892ace025e12691af0015024638a86c30012208c35f8ebf11aa3b8c3cd847d00fe122400f86912ace56442068469057e0d8203fc2b90baa0424300847d31d2116c1db805906c2002c74b91ae80a310648a39145083e3e7200ac015003a56440b181be801b0b8c7b6400b890a005c00683431fb6142c04286bf00161b0c45980e50572029400482d92d2e1042005c00d0d42005c0058051170603546838bed149e292c1a8843519be04c467d40518016005c00683431fb6142c0288cab16ee069c40c87ab01210146005800d002e01445da8b63040a0d445d6813117310146005800d03de310c1a8931b1af6213c09882b9117a371c9dc8d4a8017005c0068343010a1afc0288b6317ae2fb462480b100fe04c41d9871518621f8c36183950016117c54a407f88060024361889280a300341a1835100a204c42018d810e621b0c6d54051801a0d441ab80511ad2373404b8dca80a300341a88357002e014403f8d0d1a16025e361835a80ff005c006835100a20d5c4188343001638143988096801720c41a186bf07661c544e282b9059e37dc6a7800b195e0b9c4a3405186863f6c042840319be360464585bb0ad60024361894b072a3d241c5868e801b01fc0288223002e039405980fd022a00340ca83a722b2117c24b400d8d7e039407e8115057220c43ab822302661adc08184f31d3e56743179159001a11d488d410382d21cec3ab82232c4a3b5c4938aa703c2040c1fb41338782039208ac3c105720cfc2c4849681fb039404288310eae1afc2978e1f1ef216ec1e080fd073a0e3c0408593030503f635f82b90d863efc081888e816702cc68340e590621d5c2ca810080ff01444188757002e17541ae80e50b2a0ae4b4b8eb308210146028801701ca2e0c03f80d481cb0d740048029014b1cc441880a480ff01441ae8731001220c400b807f2d2e00a4052c2b90d6e21143278e4306fa285203fc05106ba005c7ed850b010a1cc40048f4705721b0c058979b08210146028801718862ed40398cab042e0294429886b010a341c07e8017176a310c0398cab306e35ec0be839b03da1ce2028c051195e005c5bb821f034e2f5c4ff95fe80a3005c41886bf016603945b18bb92bfe24b449588af24ce014457c8b99073604cc03f82f717661bac2514051802e02140598b6317721474aff892d10d604541ac813102de2eb42708205072a09b402891f51765045600b8fd7173203f61ac8f6e81cb02cc00b80b101ca142c70f8fdb27b20d64546839b01fa03bc42892671dee282462040fd802e01cc65992cc81cb02cc058821910621afc0728073188e624c49788551b220ae460140e583de02c410c803d01de38146238855026a24bc0aa85a723ea056a059c0171706191c5f68d0b2d2e207424140a5a4ea029204bc6c329c102067028097189100ce04080b301ca04dc65695fd0066342407e817b1afa0e6c86c40fd9a1200cc09b8cad01ca02cc6fd80811bea058454d8c45176e06440d4979701fa14046e48115072a582470041a9826e00cc0b08a9b176e06446228d09010202ccafe8cad01ca35f41cd81330a36408a0b0cd090066020405981372bfa32b40728e03074206a400b8161176e35f462281910b1a38c481141a99a1204dc6568e03074202cc6fd8819010237d49ad819108dd05860b08c4482f700cc09b8cad01ca02cc6fd805506be0d64bcb8e01188a36bc0d48e0282c302cc6fd960d0a220d3c6f640fd8e2a291a019c38d010237d409b8cad031a02cc6fd8c4502c202acb048e0101fa0ecc1a79615006503f60b0801701fa02046fa8137195a0e340598dfb01563bdc933892b188a0864afe80e51afa576c0998f65078240ec0bd85a682c34cec6228017176e0e340408df5026e32b40c680b32bfa03946fd81911c7e18140bd8f54826f088c07280b31a12005c5db81371c06042cc7483b508da015493e97990f2e3114042960d02c2001c265888e82c301540ec8073194104de00b8d09016637ec622821d010237d42ad878f044603945db81371afa052cbe983b1139258346e48241072e24a4a0388bd0dd6) (ReplayFast.packedGroup 6 0x51421e83c3088a10640ce823481cb1afc178824b01c902de05b8fb88533165400d85290462035411d86bf004a165428582270cbe0a6413d892f12aa268c35342998d7e0094696800104b508ee10c821704b508d666083c50931012e0b3820726d6012c21e94028463118418e806a844f015403583b32572080c35f88270cf6161c00d82270532126c270840705e1089e38a806b80361afc0678013104e13b420384730475006e00d806b0025036e6358397187101ae22e933b05ee165411a801b044e05140a6852f105a08c406d937500d508c635f863481b71afc02a878105e21cb406d856a844f0bdc00d82312aae089a17bc5950e2214ba0efc1df28c908d62cc801b8b2a0bdc3e48235003614bc23b82fe803708d435f86a305ee1f243e987d70cf619d42c386bf09c2125c00d833921260b1217bc23505ee14bc2ca42f78b2619ec33a80550b0e1afc253848d22f2126c30584e085a706342ae8e3e850315743924235819e01541d9828084631afc19c823106820b12118c6bf01260ce2113c0550626004a054c119086e057c11383348097081c9b582f680574dd4b0884f7205a4892009c5950d7e012c02a80cf01ca00ac00984b68057033c2ca802b01ca2aa4125402b8056033c23d834101524cec22786bf08ba165431a97a700aa0394070869d04961f4415a961109ee401472d833d05a6119a015d33b08b21afc2ca8635235e0d0435f802b041f0b1419c402b8d7e00ac19c415f878a111a015c59509ee1afc01580cf08ea11ccbd3961108f60d04054844f08ba118431a8055056a057c802833d023a0b4c0c9823105d5064e1e280e882bf4cec35f85950c6a3f7c2808f7c8057033c1a08459089e11742ca802b01ca62dc3e8402b8152033c23d933b08b21afc22e84610b2a18d42858055049638ec1ef889f00562bbc17681ad192a06fc64390a50d4a324a054c0cf08f6116422786bf08c2165429784ed0d7e1174067859500aa13cc20484dd08aa064c00980a8809717cc11a804a819f1afc06782f081d30aac32540cf8b2a16cc07486bf019e14845ab40cf8b2a1afc2d985210d7e021cbd385950b6603a40678f8d236a083c02a801308b2118499d91af0b3612ea074c6bf05e2015494440cf8b2e03a42ca86bf00aa033c94440e988b2165c07494f1089e118422e86bf00aa4a24043803f1f1a057a074c59701d2165435f835508b218f435f859506aa0554201803300020aea201c5950d7e0d5429384032f4e102c8d744038d7e037426a40e98b2e021c02a85950b2e167432091c90d7e118422c852706aa00fc31a97a7081646bc01982850026100c32091c9007e04ac21c8f6f005207ac6858bed1a065fb407494e48b3b165435f80550b3a0b74067c7d706aa033a2cec4cb0b29166635f8f8c8b2f1afc178459580aa13ea2c9c05504064ae22bec6272e650c46188947e8ae7156c98a456b8d7e015427080b50be626ea253c6bf0e021f0425384ec85cf0b9c6854569833252c2289c003219d12e632d84b8877f613c26b42d39fce144a168c6d90f460e2200ec2d105a60074a8e40b587120e2c05a42b18512515c15841f9877e03240fc45579892155603984328a9f423c1458ffc89172c1458440218d8e297200bc0170041009e00b8026802b005c00a43d3802e122a07fc01701fd007e00f83d2892b005c24a43cb802e0f2a2a4c0170b91151e00b85d88a6b005c2dd407d802e01f2208c01708210c7e00f831e8033005c00c410b802e042a299c01f0aad148e00b8a9c85ff007c17f4065803e0192260c0170981148600b875a845f005c117451b802e148228bc0170a45140e00b967a8a03005cbf744cf802e133a276c0170a05022600b80888127005c0494129802e04a2090c0170241138600b86f48203005c08040e3803e038a253c01f094d135600b8546899b005c29a44bb802e171a11dc01f047512d600f8afe834f005c0d344af802e1f92022c0170089125e00f8920891b007c7d74345802e0d12244c01711c50b9e00b82e68907005c34b446f802e4452236c01f1699115600f909a888b007c4d3428f802e0a3a221c017203d036e00f80da887b007c57a443b802e564221ac0171571107e00f89ec8833007c6ea440d802e559a1fbc01f15810f8600f8a8a87ab005cb4b43b7803e1e721d7c01f133d0e4600b96e48717007c34a435b802e57da1aac0172bbd0cfe00f88108677007c49e42f7803e188a171c01716d90b3e00b8b96857f005c5d342bb802e2e62158c01717290a6e00b8b9c8513005c5d0427f802e2d72016c01f005909ce00b8b9084db005c5bf425b802e2e2a12bc01716b5095600b8b8e8483005c5d64239802e2d82110c0171725085600b8b64840b005c5b841ed802e2d8a0f5c0171705079e00b8bae83b3005c5cd41d7802e2e8a0e9c017177106fe00b8b748367005c5b541b1802e2d9a0d4c01716bd064600b8b6e8307005c5e54181802e2d620bec017175505ee00b8bc882c7005c5cf4161802e2da209bc57303a504d67ac8257206904ce1d287a6822b4c3432a8c0e8213050c3c14067aeae18040338f808207046416a40fd8d7e1524227854e81cb1afc19c40a5808e623a042c0a50e16029438a808500b201c407282b9014a01fc35f84cb04e629b426185fd0f12183c13f8943182d039699d82b9014a))) (q (ReplayFast.packedGroup 6 0x7699d809f001600d41b08abd1dbe3dbc29a801d00ba190415c824f0c2a0ef202ec485006a0d8455e816f013e002c165816700b9007601a836126762af47b7809f0016002435f801d06de449c1ea409f910a01f61e0800b88fa037c00586c5029e0ae400486bf0d8614944a1807d01be00d4242933b066a14e429783c70e76027c8d9414f8d6e1b1406f800b00fa1b0c01a848500120ae499d83d50c8e145cbab891b078e14bcb3c862f04120e442819159029e035417784c3174901f635b86c500fa235423e913901be002c3618035267646bc2fb80850e3101f603e845708fa44e4118407d88fa44e406f800b0d6e1b1436180090d7e09bc19383330662034c14e807d08c646bc329960329e25054224429d8dc21afc3f1848500120bac14e837d2486250c17a90ee84df11f489c80df00161b0c01a848504de4724368832d065e54ec30f9689235d09be23e913900fa08c606f800b0d864cec8d7407d806a121400486bf27360ae429a826300f90616379833681bf1b0c01a836126762af48798366806b121400486bf010a037c1a1835f06ba4cec163847d05720f043a583d5091209bc7b88185073e08c406a91390dfe0ba401a41859a5e06145fd42e981be1adc1e082c726760d741af8343010a20a424280090d7e115c001874b03c20f5424484d315ae3af2163c1e301bf1b0c41482b9110a0d2499d8071098e4cec00480c101be20a415c888506920ba404284850d7e0b1c8d782d900161bfa163c0710996142c06a83d508222bbc0d684c31cb5037e41482b9110a0d2499d80710a160ba4042848500121afc0d2906501be131c16c8035058d0ba602c8ad10a7108c635f975b2e9a5d5c3d898f11db6115c3ba832a806b002435f86a10bc200d4564889f0462124a16ac4d306f509963d88eda80bb017413242c787aa10420c2c59104e602e60a6818519b233e43f487eb02ae02e2137cd0703d633bc5f68cd3092a055c137424d801200d485e86bf0d4219b4865411387aa45d2079c0c701e5002699d8008816f350c27f40098d86002204bc4c10c61020603c8077032101fe24582b4802b0c1416a4009812e0f0415c8081090a002400a80970d7e0f5403f95290226281c78984a90c6101fe040845f090a002403f86bf016e63c42a3814580ee155a05bc0151235020622d8015016e0cac22f84850012025c1a1807f0d7e0204c7884a9194202ca05bc3c1012d005604b83c70572025c00484850a5e142c22d807f08be11f400a8361016e051489c84f30a2a0b1c35f902531e20f540138ed31a6a515c67c40b78d7e116c0048485012e00541b0845108be0ae441883e90a5e0d0c03f82e9060e12c405b824d297a3da48d790250165093615c845b012e01fc164840d049a1aba174c6bf06c2592c15c88310a5e137427a849f05d20f0459f831504d611b200ac009090a14bc15c847d002a117c04b845b001646bc1ac83e9001201fc2798e9709ba40a423482c90ddd025e004809686cf1afc7b78a4d07a9025e24285390d8a025c03f82b92f9a0bd41118ad1082a5a14080412988ce01dc09440978572103422d86c308fa14e489c809686ab308403982be866b098c213888e864b5c3c0d842fb88a20bea169c06904a34cec7b7413da44a05a439d813d06e61b944de902d115104f691281690e76126409e825106e25a12137c0c901e6214c42788b524d60c920fcc51102fe4c5c27741538bca5322046c561251624ac4a69267125222f449a881907766354a46818b2e3e1e4446280ad0f761b2c0a981f904ea031c0464039925e255442a892d11ca01dc315979101de10ac1ec85e9007213f4086405386aa0cd428580530032042c00d838d0e16208415d8c8b1af60b4c2518d7880a70cd4042801907520d54085850b00360e341b38c9305122acc5588d6d1b3a085c058818b00ee18ac6c5873901de214c427885711ca223445e8959085610a41ec803b07d60db42c088cd04de043c130805310690d9e085850b00320e34385882106ce075c0df82cf103e18ac10c818b0b5a5cfc494892f0fe2128c45e895506da058cbc8828b26b50d9e085850b00320e3410f83671912325403b96590c5624bcc36885512aa1fc40779791051604321b3c21f0a1600641c682d301620d9c49788550a6a03ba1b3c70b104259642d38d970ab248e21aac3350216142c00c8cdf19ce09b406a8345043202141d480252cb218aca2a8401125a133c1f98ce1111a0f6c11b8260867b0bc422591fa85a702c416943358766006218ec0770a9100668b680550d7e006217fd33b2e99007e294801e800f001c1b342f78ada158a115c80b0455044e100811281bb0374bcc40e781ba039a15bc6bf2f4d037606e801a85334cec25d42698ab2195a125c559056d08d64eb864084630a2c1f1422d85b6441a113c3e5093107561ca8268833b277c7b7404d845a01320a6c07503a9051640286b280cb17bc03240e5841212d2069c6c507fd01ae069851a809725644d0401b85321654118822700d6006c35f805508c20d0401482f1009614a407280fd97ba0d5c55640e588b2113c22e849d016e067c07e8409087a1372025c6bf05e24cec1a0846108b2113c22e82990b2a01ac00d8e910096039427b84f308e610240a284dd078a2d1a0a2c595003613cc27b82270d7e5e9c7c6806b029a) (q (ReplayFast.packedGroup 6 0x52041798a3303a2213c42b861b0a1623d44ac9361085a5a0c94f8f5f02a905ee13780cb00d60f04c7480ed103208c46a4803282a701ac10f83c1071a05ec12498e902a60b2c137807d01da1e440c780cb1032521c2ad9463125250c4145943a82a701ac0a98d8d0ae636120a9c68503ee25640a994f71b3507de035881f043e24c442b88fd0b5a16ac93a94c9083a5bc20a9c0cb0d0a01ac40f821f11862564a7b946f0d562b0c5638d730cce198c1dd818f0f264e2492581f705161b3c2ff81d102a60a442df874509ca0c84394424980d6087c0bd83c100360ee41748c8d1922322440f86850f260eec124895903ee1aac7af871b0c36055450c82768493032c42b92af17a105ee1c683a707520ba46488b551931050e1e582e91dee01f2035cce705a60d0c0bd828907d6368403583e520aa306c649814326360e8414940c3872e522a035c3e5071a339c0bd83eb1b420a240358d6d074e050c1a7840080d7339c0bd83eb1b4219a4035885712b25e446bd406b99ce0a240bd82d307d636841c693511a7e0d3c20080ab06c60ee41e1834318361a4c10d92af0e6249d406182491b0e24cc34e815f2f0e12fc103806b0675100607782938cd20a4a1f5cce705a60d0c144801b31d2209c6498143042e0fac1c68a0103160f94029870b00e261fc3ed80690ab24cb21f2c3e505a50fae169801907cb1ac460d42d385a60d3c6bd817b0c560c3c99d8f7c869f35ec03b828885a70a241698f6f00ee35ea1a5c2cf26a209b20d3c535073e069a193c4b700b90c3e0f1988e816702cc1a5824e82fb06441a5817c813f027c05880fc85870a5402e41d181da0afc6d098df1b1906be5f28669029d06b6102866905c5055e08186690065050e8568288820b040c3168104821301dc15f41039892040c1a184fb06ae3814032852d1bfd040e084850b00ca37fca2e810300ca37fc0a1847b064d050e68680651bfe10cc1af835d1b0236cc0ab939f0b0632c2084c55502123dbc0a18dcd00ca37fc419928905ea0e9401f8cb10a823602084c1431b9a01946ff83c1021206b40e8857f079d06b60328dff04524e32084c55502124cec1e08f711b0232c41cd8d0c8287155408181092676050a084c03306be0a14084414382061554219821b035a36cc8a08142835b01946ff843300660d74c478e050c5263bc2028fea828736041b1855500ca37fc6d982c32dc259846f88e050a5606bc7d041098866086c019835f06b238146d986292cd1040e2aa825080cb155c62480330866087c032850b2cb20c4449681f310d6040c27c8d80820710cc019821f00ca142cb2c892f10aa03bc18881f3189224b4435817f07d65f4c6588d0d035a0f92032cc490066207c219821f00ca5964188892d03e621ac9d1817f025610cc0648d510686087c0199659125a24340f983eb105a16840818df102121c6c39884f109de2bf41f9848f0e220cf426d41038e5e050a032c3eb105a312451e872f069e040c1a18afd13e61e1c5188169165a011c58b806482074cec7b78401189200cc21983eb06ba36cc3718d51267628f41a78d810e5e168400d83c70782078c15282a7061e3dc4686800d0e96040c7ac4401a676168400d83c1194234320a1c14313e50ffe21f82ea87d710cc0198e0502e231221f2c433016200cc2ab8ccc864f0c9c70240db8c52074a004c00901b5083e004820e863b002418e43e38012133219ec00906790f6600488008067002401940ff801203fa1e5c00907950e460048676820b0024082437d801219aa012c00900490dee00485cc86e70024290422f801208ba035c00900d509ee004827a86e300245bd408980120222049c009012504860048120809f00240274367801218da14cc009053105460048150869300248ca41bb801206ea19cc0091f150cde004904e866700244d143278012110a18cc0091fbd033600480cc860f002418c42f1801258a2177c0092c3d0bae00482f085c7002417142e980123252165c0091add0b1e0048c38857300246ec429d80123502138c009181509be0048d8884cb0024627424f801231a2126c00918c5075e00481d68463002460e41838012363a0bdc0091b3905de0048c5682df0024615414f80122f8207ec00902f503b60048da481bf002462f40d3801227d205cc00913f102ce0048dbe813f00246654085801231aa03ec0091b2d0176004833880b305dc2138bd6806b34d488c8182802f002470f852f1dfa14d47ef8fea80170324062827080131b0c35b86c508fa002402e801700160ae499d80710992131c18b8313074a0f0c4b085031fd1002602e801700121afc01a80590a721bfc16c403580ba00d42508017267614e402e86ff23ba1afc1ef909121961914126405d80ba005c03e913f002e4cec7b7800b00121afc1ea80ed224d01f602e8017090a00d40b7405d810a005c0058a2100ba005c01a84850201017602e81690e7601f428384ad2a0d017699d805c80fb005c210405d890a00d402e80fd002e11f43098035090a5a1c038405d802e396a013c2652eb500768779086802f11f499d8085003a0d0c01a848500121afc1e082b90d861d2c00b864701663b4c05c8026803b0d64005c07d0572007404f805d06620ccc0058035090a54a406f852f2d0a2c5c06940dfa6762a7c005405d803a00d424292250201) (ReplayFast.packedGroup 6 0x18c13f821d05620194034940b07e6239c15d406980c6019401c804f00320554035827f2bfe24b4435821d00360a6c14781592be2123c0bf88b3025606fc2c38f97012e135a032c039009e00640aa827f056201ac10e801b057614bc47381690e762734258969480c700e4027801902aa019403580690079013e032806300d600e402782bf103e30849ce807500d30a34045406580ca156401c806b003601a400c87e30dd6025418c82bb0dd605540358a8d2f81025600c81550c4e1464353895312b225a449887592cb20d0c10992b880d3018c03582bf020601a40aa86270a322792034c063020600e400d81090c56011c99d8fee80cb018c035803900ca5a0403480190c56040a034c06b00ca0c64b40406580c600e403582bf0032055415d85190af9018e03587a900c60aec13f8669103e3324303406380c61624032866900c601ac40f8039003601a40f0812b221601ac2b496f080d3019417584650cd201ac10f801b0156116c22880691b165bc2034c669103e087c34f9681237a50c466691a90d0203144748f1080cb0bac0318039003610fc03280bb04460392032c577032e09240f0406385d601ac0318c9900d201942ac803926ce32241cb8c8b00ee022e99d8f7080cb3264334806480d3018c64c866900d620e4032c0952d01018e03580b126be018c6cd855d06aa3332031c06300d64d7c21f8065037a35ca032c06b26be02c440f83950e4a01949ce80d680c701ac9af80b1103e36340e880cb107652046bf804e807301ac1c68039034a018c2db8069057e0ee439285590aba366c9b386ad1b1a10b42f5406980d6018c01c8219078a006c034808b019210fc13b84a30aea0434a9081550dd65964496896905760af424e829a821b006c21f82770aea548424e846e8193022c0358039071a018c392801b092205543cc83c50ab21f6c375810d0a160c64be0408b80d20ea40358063103e00e41e0838d0036022c392855d01922154497947f0a1628740aa851d1831032605880ef00ee35e2045c3c507860f041c682cf02c6062c3c998950a7e24a421688bd27664e24110826723f612dc739813d26e901a6031803907820e34035806901161a1406481630aba53ac30d862902aa014c4c940c98162032c17981df0c36142c4c993da811707641408d8480d3018c035803904320f1400d80690162076413b868502aa5cec15d406980d2076402e801b078a01ac01c806304ee05542518219052e022c23740698f3201ac031881f007208641e2838d00361c942ac87db09221bac0aa8069125e4efc42a94811a76022c6c1850f038501a60358039071a018c392801b092205543cc83c50ab21f6c1d48219034a51fc28c83e328fe142c0aa81cf078201c40348d830117022c38980e280d301a4998815480c701ac01c8219034a0f141c6801b03ae0f2c031826f03de0324a4080ed053a214442a83a924ce24bc1658143267e1e642ac815301161f6a064c1d7019206941e5821903de3644076884f075207541654063807206941e581d700d60f141e0805d0d3a018c0388069024607bc07780ed10aa2b9c49781538f3201ac10c801b09224d8c0718155066e59f2091c3c100c601c40348039034a0f2c0eb806b04320e3403e818d0aba4cb2031c039034a0f2c1c6806b0a16048c03e818d2b3618fc031412380ba075c035843f23f600cc1f981ef0da6018e076805302a900e61e183c102a600e417483a700ba03840f881970aee10fc9c2821123f65ef492081230616018c27d41f180ba00e40eb806b07820ba4c7480ed071a0e9c165815300fa156c0c7810d0a160be449488bd1232522c9c493710582099c21684b71ce62cc48fd410d878213ea072d3a9100e15dc0cb9385087e4e840cd80e480730f040868039037e63a415f417b8492076a01cc06b071a0f040bd810d03e263a41d38d730072040a0f8c3c102f60e340868c99075232240358c8b007300e428584fa807300e4b2c410d82f6054c1c6806b0f5219a4a3181f1262a15640868c9126ce0ee2086c3a700d60e340f893150ab205ec334946302a60f0c08681f726a234f49d4843f032e12e4403855103364e8439b80e581ca0cfc23c41f7903e304469b80c91a9235a2086c3a700d60e340f8817b0cd2518c0a983c3078203840868d6b18224ea49fd819702e2024c90f821109f6055425f8062821b05ec0f8879107820e34035801b0a6a4cec27d850b2cb224bc086885504ce03bc055853683e305ec035838d0cd2518c0a983c30782006c0df8163074e065c1a582cf04421e449918559270a4e842dc84fb01261774bba417b80d6087410f827e82a70f141e0838d00d6054c0eb81d9037e207c34298e9074e0afc16794f707761e444ac894f12a207c4498894d121605ecb2c821d04fd05ee375871b0a161d043c1815482a701ac10f815302f60ba4646868503ee15642ba869f193107de03582e9043e0f1400d81f704ee32641dc866909be1ab213bc70b094507de174868500d60554b9d8c8a82f701ac10f83c307820e3400d98e9074e05ec0fb8d8d262a19a42ac82770156362c6ba4277832e4e840ed8c150b7209240398f890a6d07de0bd81f70156032c035881f032e0f04c7483c3003615dc0ed8249085a28d4334806b1842352408142498aa212f423141f782f60f04c74806b043e)))) (q (q (ReplayFast.packedGroup 6 0x9400f8065092202140f7814f0176088c072837280cb116c22880ab003e018c126821f049e0194c49892f10aa364413880930c9200ca032c56f0a160bc424e819f1e8a0efa031c025003e021c2bd806308f65c3c132817701960e8c419822928ba093c019850b0e3e0bbc03280ab05f64a1c004941b04e20decc47806921b60b14ad3854310fd019601983a3003e01940a780b126760decc47831d1ead01962bd945d04520e8c043819705ae01949fd87fb14564e8425980372832067c2a9911706e1018e01280df00c6053c043949100660894419847b2c660bbc376806980664cec1bd988f063a3f72031c087010a007c05883a10abe063423d866f04c9013e1cd8395006e0b1c38a9100803f095c00f8181009e05840c682e300c6006c0d98483103e1574c4a85b7125224ac10288bd24ce161c59382390f260e5499f895706d9018e0438205035a0b8c40b801f03020e8402781610abe50744bf895507463d2c0c8404f85c6013c23d8215074606440f697b30649013e027820505c6007c0c084830366006c248819100c60854342973b03d9018e02782050ae2006c2488191003e060424181b305c610fc0f695210826590c1a184fa809f095c00f8181036616dc171401f809e00dc17181ed003e08141da810b311e064431390db0b16039c11c838f04ad007e036806303da06cc027803705c6254c4b4801f03221bcc28c86270ea61fbc034401f92b223f4498806b03d2088c03181ed05c606cc40f801b00ea16942ac855b02c2065c00f81b115760854072843f017605ea03ac06b03ca018c0f681b30a16168c28681b1075a1cbc4a788bd12b22324111804f006e162400f8161264a123c90e85050352081c0b3836b274208e401680bb0d3101ae03181ed036601d428c850d032206c403689591262521c035407580c606cc894892f12aa01b63d481ed05c6095c0d6979080d7007c0b04063809e00dc043820507460644379806305c607b43138069a1c2095a032c3a705ed018e04382050f161e3c0b093a9042a0b8cad8949103620644bd981ec809f050412b81ad040a0ec4111804f2512006c0d9814b0b1228ac4e481970472462c0b0404f82965f4c0c882e30c52050412b82050762088c02783f504720e5c86d98870b6213fa027d7d303220d0c17186290282095c0d682050dd6047c1cb83f5047100f603983a3007a01dc623403d806e15ec01e945d0a160e8c1a186f300e611ec1bd80770eb200cc61e913512d900f60438144806f013c01b803d08f615ec137803304625174293823f0305013e01b857b28ba149c23d80870026013c1d181550c52623c99d85351fde19a41b3404f806e021c07683a302aa20cc01e804f2c663084c778d92809f00f401b80871932085c1d1815501da206c23d8d8d144a040a01ec0370746055401b8087057e075c314988f007a09fc13686b10cd20f040099164807b00f40aa81d7006e021c15f86290ab25174944850b14460d0c86d87b50f665b5c7a5403d82aa075c01b803d0c52013c944830f21b5013e1e0815503ae18a401e8037010e0afc40b826d0cd2438c13f8951129a13ec3de850b0fde1fc414f403d806e0e34944815505760c3c0eb8627006e0e3494480550686021c15f857b08f609fc8e181d90a3e1ec42c24039a53e1804c3f4037807a00e4035826d17d2018c01c8be900d609b401e806d251624bc42a881f00ca035401b834501de06ac034403780ea00e4676804f00ca035439f8be900d609b401e806d251624ac9338929117a087c51d8a3f00fa33940448cdd291a217c087971f006e0232044c0390ade2fa4136803d00d6298c9b386ad19c633842168511073101f63308665251624ac4a692671252246447a97371dee1e3cb929373006e04b4056929d1e2a1b244ae91f111fe24dc41a951107ae0feca6440758072019406a806b04da00f4036928b1256499c494891900361244385801900a63394880838d2e6e3374095969d0b0e123c26c404f8072019406a882d17d201ac136803d00da4a2c497895510aa24b4486886b043e28ec51f881f068a1aa43538107009e4abc07787f50d061a0430d86210dd607cc06280af2f9e07e46714065905a00e45f4806b04da00f4036928b125e255442a821f103e06940328ced068a03bc03a86a7020e186c3758a2d2f9e41b478f8ce280eb00e41368be9007a01ac036928b125e215495780c519da24b447286650c06337cc5d862b085501b60368223034a1564035803904da087c01e8be900ea019452a8197003e338c288815928fe24b4497886b10aa0d14077817f01564d6203ac03917d201ac1368063007901b601c806b01aa42942ae8ce5007201d400d882704ee055425186eb04da00f4035806d2f8101d601c801b104e128c38982770a16082c07189ca80db18a401e40698332337a032c019076a0352027c06d01e500f6012803980ba013c03581d7007200f413780cb00ca075c065821f003203b411881ef157e0ba442a9055125e521c09b807c80cb05542c78032807b013c0eb803900d600f40aa801901da08c40f782e90af20e440a68032807b1cfc02781d7007201ac00d80330632623c28c80770da6436c01e83f301560f2c146828723f60cf4044913b04461104a28406382e20552027c5350072013c00c8a8d0072013c00c815500d6) (q (ReplayFast.packedGroup 6 0x235c38a80330206055c86e83a1072e04e46e582411c6a370a01dc06d009600ec802836107460baa01dc04500da0c241e3805d05520f2415588d500ea180401b915f08b612a402a923b00ce32841ae8245065a2c1419788f7042203dc30085e107ce23344698923007602fc1d7403b83121e2c01b80f703ea00ec1e880150876068c298854515ce152cc6184d70a160dec0b984e902da04bc2b281510ace09ec1dd8393125222f413a804d06d901d617e91b680db0054aca804524761804944801b036901ae18682dd006d019e65080f7084a3964b1040659ede42f48648f1121825d3c848404580ba0c1c015801505560aa403083c1078a0f0c031822b09320494074896106621d240e288f700ca0114742871c80cb071c1ad40638626190401b406180d20f241e380048097113c228804a800b001405b80368097012c52b804309020d0c99d853702ea113422589d32bae6024806825d06ea1804c4784a516f21cfc1d182ed138e294c1ff855f1881012ea9d844f14ae1144025831b0085012e52b844f08a2010c1a1894326761804306988d00e201745e685c30b8a623c1e183c5055604641d1897900960ffc6b1813280af00ac4a183c1078a010c01b804b023a1b5a025c0430686250c01b864b0dad010e4a1838d0c3100ae1f4802b075610c429d822305ca01c2015c14b07d200ac1ac8043036e0274b84898500ba39cc175402b87d2015c0384015800e0fa400a401d81c2017200ac05d002a117c1e74015802a02940318007081a174400e802b05f6117c230847b009643bc843937523ba14a4098806d2211012e02580f52eb6421c0ab81bb02522642025cca10252630a015c007003a10342079139002a018c15b92b50ba25d5c1e383c915e200ac812806105d500ae03783811531007600385d1002a018c22d80ab003a00ac0108157020600cc025852307423294519821b17ad012e175928900aa4372015c0ab00c6009406a802b1a1a07ac68082170d0a50d40658d0701e20e8c42b804b1a1500ae003845b002a1744010c021144646ba010d28905d5007634e80e10be900561d283a90026001c1d385d1002a07ec37583c1006e10ec1c6845b01565d5c183805d07860f140c982ab030e1e9446a801d235e185c8ee802b227100760ab8d0d1a0a07ac019813f01a9005622d83a5006e0f0402e83a7075208d421d83c50c8203a425b80cf16f20a542068369002a5dd4939908900ce488495a82ed212241f446690bf0c8a222403d802102b9005609a903a800f001c0ca8099285a01c41e08007032a0264a16807103fe081c21a81a1002a0e04bc1801d06be00dc52d8ae10da1007600381a1032a0054bc18099285a01c40ff8207086a5c24104801d05b63bf41b083c914b637bc70f401d800e06840ca80152f060e0404c942d00e207fc10384352e1210341048037062a01741e48a5b04f21c5c24b806a802b018c0038195013250b403881ff040e10d4b8481a10412165400a805d003a201c1bf82b500ca01d42fa91dd026200dc0028efd14be457c22f806d2362630a03ad70905d501b601b802501aa43bc86c839f0c5234d2032d70906ba4774035401d800e068404c81ff002a01741048195081a50b4038807f0556081c21a97090b2a117c00e8601059900560038195013250b41e48070800f001c038801504460b9200ac091000f0f0403680070ba25c24031859500ba01bc1549533002a297c22f801da04a007200ac00700da080c10684350599001e036843b00ca55c400a80070705019603697090ba201941668a5f07820f1c108807502620ca40b4801680eb297c206843b06c2139c0b58387070612ac38b82d10c9a0baa037c2a500b901b622f82c880cb01b41fa806d06be0eac01b835d105a0e8c2ca80ab08761744037805d078e0f0454381e3060e0a9400c867d07ba60c48af8efd0dd601d4032915f2e9a1d740068f5880cb0024032975a80eb0354877807517ea2fcc9908bfa80eb00942c682731a5e1d74666406f86be00dc1ae882d0782078c1c184e707b901b641682f5012101960d78bdd00c901ae2fa82ea80d32a5c18b803680cb007c1cd872518ce277462e4063810e006c075406187461744c47800f86660f547be4009804a018c03280df001e053c2c4801f049a087c034808510321e3c2ad9487125224ac45e894d00c200243dd806b06864154127874d311e436a004c085073a002420b803680d7009403280df00c6003c0a78069010a093440c855b003e087ca438929117a24ac4a680610446162400d914d00d64e2416383cf0d3207341d5406b84ce630a030c78f071a0e9c1e083b10f760b1c01b86eb0de6063c06180bd049e0b04170816f0e6201845164069804a018c03280df001e053c1da802500c6006c03280df001e053c2c480e7058e013c06e80190c020dec86d404f871a0e3cbcb8036801f093400d801f016206342ae800f04ca032ca1a90f9009e0212007c24d0036119400f80b10aba063410f80d3017207bc0428587009e2c9c77b90f924ae4cb41638871018a031c03788c30f26492c9c48919136a536c29e88f3022e003a032c063049a00940328069049e15bc00d801f00660bac1b2843f0336118c1f683ef0716192411740698ade093400d801f092202140f7814f032e088c0ed83ff04910196031824d0036) (ReplayFast.packedGroup 6 0xe01180070056000c1e08005105a00bc01480352bae00e401d804313e65dc48b18423305e14da021c0350046001c0158005074600bc014933b201a0704175403b805e001c0158023006a00e401495d700060f04002882d0f0245f470d94cd0d0d00e6014860122fa561420d40358046001c00183c1000a20b401780350c02132c01c878700e22b7c397805a806b001400183c1006a1e1441680290f021cac39680230bf24ac4003802b230900d601180070056000c002882d00524cec01a876520ba029c0a34035953e000a016c3a5006d008e003800307824cec8a94007800e000c1e183c1000a20b4016803500c6008c1b7827d05663fa436a8049140500d699d800700060f041fe402d806a0012006c5e305d5001e99d8007000a1c2c00183c1105a0e8c000805d00e21d84006905d047a0a9c05180a701b216d446a84b10f4e130c2a840078076000c1d283c3000e0f040008045005a44fc275800507460bac0008120805b000c1e0806300760e9400383c3005a0834021402d800a001c00183c10076020c26d876500c60f0c41683a3000211fc016404580060f04031800500760e941e180070002081c104846b008703345a1403b800a000c1e1882d078200dc3208023006b00041d1802d864e0baa003c00307860f04002882d074600a44dd8aa506f21e04516872b0e5a17e403183f7070a3a6417580b50882038432e81650045000e99d8005005e000c003845b0052011c015801500ce4c34159827d0d820182003c003000a00a44a18035000e011c000802c806b00bc0148263000a011c29284250a2500b6416802d079a0b54100805d00d601a423582a70dfa16d2016c82d06ba0d7c3ba876900ba08cc01b84c90da1001e0148263000a00bc003828d008e5882003c029000a00bc80184250059000e0178029000600d40038263111e108c801828d21d5001e01a8003000a006401d845f000e00dc015902a800f0e741c7839b000e328a01dc035000a5244175845f08a206e401b882d0af2001c01582231e5e01747398b892346077201ac45b000a00bc0148335005b011c292400380060014017804722dd0036000803a800b4cec01683c907820f1c187802f0052000402e80811ee2409413182a700de00ac00a8f591efa001407d862b001a0ae401b83970e2a0412016c02f008600d4c74988f005e20ccbe68081267600dc7b7802d06a20df201ad88f000201140438034808b00bc021c04300ee011201ad757311e00a4000960304b250b4156809f0cd200d2022d88f0052000499d81011ede00b489f8abd016619a4018834c8087623c017800101fa18ac040933b02023ecc89f817c80631c546b1402f805e021c022402f805e00c499d810b008500c6017804500320f041d9870b267601c41e1882d00ba00040188063004600ea018c019076600dc1e0870b0052440401584c51dda4b4c21787bf0061011699d804382ae010601480012eb60c3cbba40318dae449a017c031005e156499d804102b61e640148001311e26549424041a67600c40178559005200040738dcb009e623c1da974c807712dc1754031b11e4cec0ab802900025d6a017cdfd0052623c01781d300660004c7482e721123332017c00107824cecbad974d210e0a3422f8322805b00a40008f9113d100a600d83a30036021c15b92eb00aa00261218001805e11640048087005e00c401682b700764cec944847b019e0ec489c83a325d646bc014803301820b9c1ab8001003d00ee1a0802f860e00c499d802d00120e8cc4782d8805b00c41a1805500ba0a8c0214009808a0f04183801b0062012c004933b05b201c41a9967680130024154805c801300b401883070036013424080450782002416d84e30222580c16c860106a605d42528a392bad00b601883070036013402280090762138c016802f2a7e12ba016c031060e006c0268481008a0f0400482db022200b446b886502764cec0ba402d80ba0aac0188307003601342408009008a0e941e183c5078200ec12282470082018c252812504561d24910802d09321c74aeb83f1076d010601883070036013424080450782002402586010602386c16c8a412bae17dc02085328077012c80282ea8013002401b804d060e006c018804b00861204176803b0949002602283c3078200dc0268307003600c402580432ee212040bc82df05da129402b86011c361d4403286dd01f246d4004801f14a2094cc518c65060631b42318559306901962a7818680af17042e5860d0c22185418f83bc809b006c018804b0e7a0c1c026801b00ae0aac02e404d808a0c1400d803100964614a9d8070808b0c1c00d8031128500ee26381268063017401d845f008a0f141e18461002a0abc1e0804d00960aac258803100ca0714c7480bb017e3d147c385bc80cb00541dc87c50b3e197420f4031808a1c5c01d8015055e116c0228601078a118402683b10ba201d48d783b300da055c08183c1074607f402591fb055612c446a845f071a1bac03d82470b3e4a44018853100c901ee019838907c219743c5890b12fe255435486a70d0a0ce41a489dd03cd01b603a804b00d901d601d8015055e01140e4820e80db47ec175404d807648ec54f403b80da012c01d8359200a0d7c16d80450c02116c25480552476019c650830903ea03dc00a85e107ce))) (q (ReplayFast.packedGroup 5 0xcc86d8f71007a036a000c01109920034000850b09661314265852d0a522a9400d8e61002608242a982030e7e000c5528037025620b45168781079a3894395803f2bc600146868d0717da33bc68283470ab64c42009c00d0a5a006c26280010022132c5528e6109661cfc0018037002620b451687810e56007c21b826931d9007e00684cb002220b40008a2d137608b401b401389660004008800d09962a940a4852d003626ec29484c90bf2004c0e5811b105a007c3c08e99090e1cb405a82ea8027003482a8011801a000499d84cb0756131400880130782474c39f8003006e28b411186db0225004e000800d09960eac3bd84c5002214a499d80550e7e000c01b8453078e0f04516897b00ba0f547b88ebd23b22b5c2d491850ba61a74c584011840601740708372801b000401080110992131400d802b001a427c008c02b0002132c01180110b5e13241e0933b010e004c01b91af020600a40c2800280534cec04380132fda118c23d842d004a38ec0f582851a020ccc2eb4011810e004c4198229005600bc01484c9002211ec07f8a990a9a2bc2017c47500be46b2014c22901422632011c0010043001c14c400187b2288c052800100b9007e1e286e101510006262802b00361804264933b006e623c000876507aa067408e815f08c611c41754015800e0f540038015003e0094043825517f234d410d8817144a11ec68a401f8c5a007a00ac0150c5a005c00fd33b311e3df200bc07700f2007a00ac015000e191a00ac05d000e009400380210c56001c6968255103e5cfcb2c801700ee28943f8892d125224bc1f983111a2a239448c885512aa47ec04980c508560054bc8842d1a4e17a44da8602804334b410f8254802f01dca2a401580ee03ba004c3c90c49001e02e80018002000c39f8029311e18b400483c126760054003852508b6019a00ac00300024cec39f988f06560004001873f311e18b400483c108b60052004c0030e7e623c004400180061cfcc478001048600cc00186290042055c04382eb0d3a000425b88270e7e623c01483c121b6005c01b839b071e161c59393c70a4a0a8464d402180061cfcc4780330c5200a48874017805200c200ac0290a49001e001873f0052000400a8525002e021c0828007006e0e7417f40078052005499d8021000d005e152933b000e0f1c014801500061cfc297801700430d643a54017800246cc1b0401588b6026c152933b000e0f4c15380030e7e00041e483c7002a018408a828301f6201401083592cf25374043801680430f2446a80030e7e00041b0822707b60084020871502ad001e0009756800b0f7c71d82e100a1) (q (ReplayFast.packedGroup 4 0x22547bb88e1301225047ba4011804a4cec0068d06801f009430d801301aa08ecb9f400d802e2642000c2db00010026049805c800b1a7402e4003a676000c003801713220092001c3c1002200cc1e0801f0206008c00283a306ba000c1ea80351efd000e00f80030782040c011800507460b5c1ea8d071a0a156c7bd4005803e0f040818023001d000e00183c10021000e00f82db000600041e08103001a007c1e0810305b6000c000800500321dd4368800931e1006608183c10031008e0ab839d21b90066019802f0052119cb21824a801b130c36880090019000e1e0800300230064011400387920f0400f82db020600c4015835d0006114c26880111f262c22001c02b0e7e000c1ae80310206001401983c1003e009c01ac66508be0bac22b844d200a3954ba683232102023c1cf87ac8063040c00283c1003e0b6c015835d31e200bc23382eb07fe4012017d0d9034e3dea015c103000a0f0400f802b220a43741cf825e8057040c0198669001d00a686d90d9225a158419c4005800a007a013cf7f221e441486e904b073e0162002c08702060e8c1e082db000e0344002400984d60aa415580088047001c00740219f021ebc7bd401f806e0d7c00a8007004a07ac6858bed1c6a05c42f34013afa600da008d8f109a20036013974c800b) (ReplayFast.packedGroup 3 0x70006009400284fb07aa4cec000825106d20d44300800c800b0014001c055078202940014005800e00141d1801507464cec0084005800e13ec005988f00164cec28580cd0c360094023801300a60fe41ea83c3005a0354002881f001e411c33f892d12f222343d38261046e0bac00483270a12150a002c23b008e0f0c30080250036096c6978d07102e28946888005003a25e43d38f7f06ee008428485450421002e00584fa80230f546858bed06ae3dba005d33b00160094006c00d17d9002e00882c326765d5c1838025001a006c0f59757004a003440f850b00e63df47bf83110f563dac063800b12c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41332 : (runProg 6 (evenMask 217) (s41332,get4 s41332 0) p41332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h86 h88 h96 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s41332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3250 127),(R (R Z6906 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R Z4120 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z4954 u76 76),Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z5786 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3463,(R (R Z7178 u18 18) u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),Z4340,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),(R Z5085 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2808 63),Z6071,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3699,(R (R Z7283 u18 18) u82 82),(R u104 Z392 104)⟩,⟨Z1321,Z4508,Z1321,Z1321⟩,⟨Z2236,(R (R Z5374 u86 86) u100 100),Z2236,Z2236⟩,⟨Z2992,Z6492,Z2992,Z2992⟩⟩,⟨⟨Z588,Z3878,Z7720,Z588⟩,⟨Z1493,(R Z4786 u86 86),Z1493,Z1493⟩,⟨(R u102 Z2388 102),(R Z5550 u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3119,(R (R Z6763 u18 18) u82 82),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),Z6987,(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4160,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1832,(R Z4978 u76 76),Z1832,Z1832⟩,⟨(R u20 Z2660 20),Z5859,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,(R (R Z7199 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z4376,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),Z5136,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2859,Z6135,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3745,Z7353,(R u65 Z446 65)⟩,⟨Z1357,(R Z4588 u100 100),Z1357,Z1357⟩,⟨(R Z2263 u42 42),(R Z5407 u86 86),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3988 u86 86),Z7740,(R u79 Z660 79)⟩,⟨Z1520,Z4822,Z1520,Z1520⟩,⟨Z2454,Z5583,Z2454,Z2454⟩,⟨(R u127 Z3164 127),Z6813,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R (R Z7045 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),(R Z4260 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1900 102),(R (R Z5016 u76 76) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,Z5955,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3593,(R (R Z7230 u18 18) u82 82),(R Z294 u86 86)⟩,⟨Z1235,Z4416,Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z5184,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u88 Z2903 88),(R (R Z6195 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z491,Z3794,Z7486,Z491⟩,⟨(R Z1393 u95 95),Z4701,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,Z5428,Z2327,Z2327⟩,⟨Z3074,Z6713,Z3074,Z3074⟩⟩,⟨⟨Z703,Z4038,Z7848,Z703⟩,⟨(R u96 (R u88 Z1643 88) 96),Z4894,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2525 113),Z5652,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,Z6835,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,Z7116,(R u65 Z128 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z4300 u86 86),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5050 u76 76),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2755,Z6008,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z346 79),Z3649,(R (R Z7248 u18 18) u82 82),(R u79 Z346 79)⟩,⟨Z1292,Z4464,Z1292,Z1292⟩,⟨Z2189,(R Z5332 u86 86),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,Z7683,(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4739 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2364,(R Z5511 u100 100),Z2364,Z2364⟩,⟨Z3100,Z6739,Z3100,Z3100⟩⟩,⟨⟨Z722,(R Z4076 u76 76),Z722,Z722⟩,⟨Z1712,(R Z4918 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R Z5764 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3227,Z6855,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3255 127),(R (R Z6911 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4128 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z4962 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z5824,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3498,(R (R Z7185 u18 18) u82 82),Z194⟩,⟨Z1085,Z4352,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5103,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2824 63),Z6091,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3706,(R (R Z7287 u18 18) u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1330,(R Z4560 u100 100),Z1330,Z1330⟩,⟨Z2241,(R (R Z5379 u86 86) u100 100),Z2241,Z2241⟩,⟨Z3002,Z6552,Z3002,Z3002⟩⟩,⟨⟨Z618,Z3883,Z7727,Z618⟩,⟨(R Z1497 u95 95),(R Z4794 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5563,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3123,Z6768,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),Z6992,(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4176,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1843 u40 40),(R Z4987 u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u20 Z2665 20),Z5864,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z244,Z3561,(R (R Z7216 u18 18) u82 82),Z244⟩,⟨(R u88 Z1161 88),Z4398,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,(R Z5152 u100 100),Z2125,Z2125⟩,⟨(R (R Z2883 u24 24) u40 40),Z6159,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3758,Z7411,(R u65 Z452 65)⟩,⟨Z1370,Z4638,Z1370,Z1370⟩,⟨(R u106 Z2271 106),(R Z5411 u86 86),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3042,Z6656,Z3042,Z3042⟩⟩,⟨⟨Z679,Z3996,Z7764,Z679⟩,⟨(R u96 Z1530 96),(R Z4828 u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2477,(R Z5588 u100 100),Z2477,Z2477⟩,⟨Z3177,Z6818,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3372,(R (R Z7050 u18 18) u82 82),(R Z87 u82 82)⟩,⟨Z962,(R Z4268 u86 86),Z962,Z962⟩,⟨Z1923,(R (R Z5020 u76 76) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3613,(R (R Z7235 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1262,Z4420,Z1262,Z1262⟩,⟨(R u106 Z2177 106),Z5189,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2920 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3814,Z7602,(R u106 Z503 106)⟩,⟨Z1398,Z4714,Z1398,Z1398⟩,⟨Z2339,(R Z5467 u100 100),Z2339,Z2339⟩,⟨Z3083,Z6720,Z3083,Z3083⟩⟩,⟨⟨Z708,Z4048,Z708,Z708⟩,⟨(R u96 (R u88 Z1650 88) 96),Z4901,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2529 113),(R Z5669 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3212,Z6839,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z141,Z3433,Z7123,Z141⟩,⟨Z1025,(R Z4308 u86 86),Z1025,Z1025⟩,⟨Z1990,(R Z5054 u76 76),Z1990,Z1990⟩,⟨Z2768,Z6023,Z2768,Z2768⟩⟩,⟨⟨Z364,Z3661,(R (R Z7254 u18 18) u82 82),Z364⟩,⟨Z1300,(R Z4476 u100 100),Z1300,Z1300⟩,⟨Z2203,(R Z5337 u86 86),Z2203,Z2203⟩,⟨Z2961,Z6263,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z3860,Z7687,(R u79 Z557 79)⟩,⟨Z1465,(R Z4746 u76 76),Z1465,Z1465⟩,⟨(R u106 Z2375 106),(R Z5522 u100 100),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3107,(R (R Z6748 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z728 15),(R Z4092 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),(R (R Z4938 u76 76) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z5774 u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3233 63),Z6874,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u95 95) 127),(R (R Z6915 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4136,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1815 u100 100),(R Z4967 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3515,(R (R Z7190 u18 18) u82 82),(R u1 Z206 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4360,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2095,Z5110,Z2095,Z2095⟩,⟨(R u127 Z2840 127),(R (R Z6104 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R (R Z7291 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1337,(R Z4576 u100 100),Z1337,Z1337⟩,⟨Z2249,(R Z5393 u86 86),Z2249,Z2249⟩,⟨(R u106 Z3007 106),Z6572,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3910 u86 86),Z7731,(R u79 Z645 79)⟩,⟨Z1506,(R Z4798 u86 86),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5575,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3128 63),Z6777,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u96 Z3299 96) 127),Z7027,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4184,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z4992 u76 76) u100 100),Z1886,Z1886⟩,⟨Z2678,Z5868,Z2678,Z2678⟩⟩,⟨⟨Z261,Z3572,(R (R Z7222 u18 18) u82 82),Z261⟩,⟨Z1171,Z4405,Z1171,Z1171⟩,⟨(R u106 Z2165 106),(R Z5156 u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u104 Z2888 104),(R (R Z6171 u18 18) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z470,Z3762,Z7435,Z470⟩,⟨Z1381,Z4648,Z1381,Z1381⟩,⟨Z2295,(R Z5415 u86 86),Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z6676,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z691,Z4004,Z7784,Z691⟩,⟨(R u96 Z1538 96),(R Z4862 u100 100),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u104 Z2497 104),(R Z5615 u100 100),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3393,Z7070,(R u1 Z100 1)⟩,⟨(R Z966 u84 84),(R (R Z4276 u86 86) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5034 u76 76),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2733 113),Z5979,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3635,(R (R Z7239 u18 18) u82 82),(R u15 Z320 15)⟩,⟨Z1282,(R Z4432 u100 100),Z1282,Z1282⟩,⟨(R u106 Z2181 106),(R Z5313 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2929 49),(R (R Z6215 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z512,Z3827,Z7642,Z512⟩,⟨(R u20 Z1408 20),Z4724,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2343,(R Z5472 u100 100),Z2343,Z2343⟩,⟨Z3091,Z6725,Z3091,Z3091⟩⟩,⟨⟨Z714,(R (R Z4060 u76 76) u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4907 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z5694,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3217,Z6846,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3451,Z7142,(R u20 Z155 20)⟩,⟨Z1046,Z4316,Z1046,Z1046⟩,⟨(R u104 Z2006 104),(R Z5074 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2781,(R (R Z6035 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3668,(R (R Z7261 u18 18) u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1310 u18 18),Z4492,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2214,(R Z5346 u86 86),Z2214,Z2214⟩,⟨Z2976,Z6287,Z2976,Z2976⟩⟩,⟨⟨Z569,Z3864,Z7693,Z569⟩,⟨Z1479,(R Z4750 u76 76),Z1479,Z1479⟩,⟨(R u106 Z2380 106),Z5530,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3111,(R (R Z6753 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z734 15),(R Z4106 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1758 106),(R (R Z4946 u76 76) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2570 113),(R Z5778 u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3238 63),Z6882,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3267 63),Z6929,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z4144,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R Z4974 u76 76),Z1822,Z1822⟩,⟨Z2645,Z5855,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3536,(R (R Z7194 u18 18) u82 82),(R u65 Z225 65)⟩,⟨Z1142,Z4368,Z1142,Z1142⟩,⟨(R Z2107 u42 42),Z5114,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2849 127),Z6124,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7340,(R u65 Z434 65)⟩,⟨Z1341,(R Z4582 u100 100),Z1341,Z1341⟩,⟨Z2259,(R Z5403 u86 86),Z2259,Z2259⟩,⟨Z3013,Z6600,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z656 79),(R Z3976 u76 76),Z7736,(R u79 Z656 79)⟩,⟨Z1510,(R Z4816 u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5579,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3153 127),Z6790,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R (R Z7040 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4256 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1894 u38 38),(R Z4999 u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5872,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z275,Z3578,(R (R Z7226 u18 18) u82 82),Z275⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4412,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2169 106),Z5178,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2897 104),(R (R Z6184 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z482 u42 42),Z3769,Z7450,(R Z482 u42 42)⟩,⟨(R Z1388 u95 95),Z4688,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2313,(R Z5421 u100 100),Z2313,Z2313⟩,⟨(R u127 Z3062 127),Z6684,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4028,Z7794,Z695⟩,⟨(R Z1551 u86 86),(R Z4866 u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2510 49),Z5647,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,Z6829,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,Z7103,(R u65 Z117 65)⟩,⟨(R u20 Z979 20),(R Z4292 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5045 u76 76),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2744 113),Z5992,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3642,(R (R Z7244 u18 18) u82 82),(R u79 Z340 79)⟩,⟨Z1287,Z4456,Z1287,Z1287⟩,⟨(R u106 Z2185 106),(R Z5326 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2943 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3831,Z7655,(R u15 Z519 15)⟩,⟨(R u96 Z1421 96),(R Z4733 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2348,Z5495,Z2348,Z2348⟩,⟨Z3095,(R (R Z6731 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z718,(R Z4068 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z5705,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3222,Z6851,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3456,(R (R Z7173 u18 18) u82 82),(R u20 Z161 20)⟩,⟨Z1064,Z4324,Z1064,Z1064⟩,⟨Z2029,(R Z5080 u86 86),Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6052,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u88 Z385 88),Z3683,(R (R Z7269 u18 18) u82 82),(R u88 Z385 88)⟩,⟨Z1315,Z4500,Z1315,Z1315⟩,⟨Z2224,(R Z5351 u86 86),Z2224,Z2224⟩,⟨(R Z2988 u42 42),Z6443,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z581,Z3874,Z7702,Z581⟩,⟨Z1483,Z4763,Z1483,Z1483⟩,⟨Z2384,(R Z5546 u100 100),Z2384,Z2384⟩,⟨Z3115,(R (R Z6759 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z738 15),(R Z4111 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1783,(R (R Z4950 u76 76) u86 86),Z1783,Z1783⟩,⟨(R Z2593 u82 82),(R Z5782 u100 100),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3245 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3251 127),(R (R Z6907 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4125 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R (R Z4956 u76 76) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R Z5787 u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3464,(R (R Z7180 u18 18) u82 82),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1074 u86 86),Z4346,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5086 u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2811 63),Z6079,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3701,(R (R Z7284 u18 18) u82 82),(R u88 Z393 88)⟩,⟨Z1324,Z4510,Z1324,Z1324⟩,⟨Z2237,(R (R Z5376 u86 86) u100 100),Z2237,Z2237⟩,⟨(R u106 Z2994 106),Z6536,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z589,Z3879,Z7722,Z589⟩,⟨(R Z1494 u95 95),(R (R Z4789 u86 86) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u102 Z2389 102),Z5560,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3120,Z6764,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),Z6988,(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4168,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1833,(R Z4979 u76 76),Z1833,Z1833⟩,⟨Z2661,Z5860,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),Z3553,(R (R Z7200 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z4382 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),Z5137,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2880 u40 40),Z6136,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3746,Z7359,(R u65 Z447 65)⟩,⟨Z1364,Z4628,Z1364,Z1364⟩,⟨(R Z2264 u42 42),(R Z5408 u86 86),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3030 63),Z6619,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z669,Z3990,Z7760,Z669⟩,⟨(R Z1526 u32 32),Z4823,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2467,Z5584,Z2467,Z2467⟩,⟨(R u127 Z3165 127),Z6815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R (R Z7047 u18 18) u82 82),(R u65 Z66 65)⟩,⟨Z943,(R Z4262 u86 86),Z943,Z943⟩,⟨(R u102 Z1901 102),(R (R Z5017 u76 76) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),Z5956,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3595,(R (R Z7232 u18 18) u82 82),Z300⟩,⟨Z1236,Z4417,Z1236,Z1236⟩,⟨(R u106 Z2174 106),Z5185,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6196 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u106 Z492 106),Z3799,Z7584,(R u106 Z492 106)⟩,⟨Z1394,Z4704,Z1394,Z1394⟩,⟨Z2329,Z5429,Z2329,Z2329⟩,⟨Z3075,(R (R Z6714 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z704,Z4040,Z7849,Z704⟩,⟨(R u96 (R u88 Z1646 88) 96),Z4897,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2526 113),(R Z5664 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3209,Z6836,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,Z7119,(R u65 Z129 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4302 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1975 102),(R Z5051 u76 76),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2757,Z6011,Z2757,Z2757⟩⟩,⟨⟨Z349,Z3652,(R (R Z7251 u18 18) u82 82),Z349⟩,⟨Z1294,Z4466,Z1294,Z1294⟩,⟨Z2191,(R Z5334 u86 86),Z2191,Z2191⟩,⟨(R u113 Z2955 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3854,Z7684,(R u79 Z551 79)⟩,⟨Z1447,(R (R Z4741 u76 76) u100 100),Z1447,Z1447⟩,⟨(R (R Z2369 u38 38) u42 42),Z5515,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3101,Z6743,Z3101,Z3101⟩⟩,⟨⟨Z723,(R (R Z4081 u76 76) u100 100),Z723,Z723⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4919 u76 76),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2543 49),(R Z5765 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3228,Z6860,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),(R (R Z6912 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4130,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R Z4963 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),Z5826,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3508,(R (R Z7186 u18 18) u82 82),(R u1 Z195 1)⟩,⟨Z1086,Z4354,Z1086,Z1086⟩,⟨(R u104 Z2076 104),(R Z5105 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2826 63),Z6095,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3716,(R (R Z7288 u18 18) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1333,(R Z4568 u100 100),Z1333,Z1333⟩,⟨Z2242,(R (R Z5380 u86 86) u100 100),Z2242,Z2242⟩,⟨(R u106 Z3003 106),Z6555,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z621 15),Z3885,Z7728,(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),(R Z4795 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2393 106),Z5564,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3124,Z6769,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3296 127),Z6996,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4178,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u40 40),(R Z4988 u76 76),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u20 Z2666 20),Z5865,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z247,Z3563,(R (R Z7217 u18 18) u82 82),Z247⟩,⟨(R u88 Z1162 88),Z4400,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5153 u100 100),Z2135,Z2135⟩,⟨(R (R Z2884 u24 24) u40 40),Z6163,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3759,Z7426,Z459⟩,⟨Z1371,Z4640,Z1371,Z1371⟩,⟨Z2274,(R Z5412 u86 86),Z2274,Z2274⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z688,Z3998,Z7766,Z688⟩,⟨Z1532,Z4836,Z1532,Z1532⟩,⟨(R Z2478 u40 40),(R Z5611 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3183,Z6819,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3376,(R (R Z7051 u18 18) u82 82),Z88⟩,⟨Z963,(R (R Z4273 u86 86) u100 100),Z963,Z963⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5030 u76 76),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2727 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,(R (R Z7236 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1264,Z4422,Z1264,Z1264⟩,⟨(R u106 Z2178 106),Z5190,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2921 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3817,Z7633,(R u106 Z504 106)⟩,⟨(R u20 Z1402 20),Z4716,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2340,(R Z5469 u100 100),Z2340,Z2340⟩,⟨Z3085,Z6721,Z3085,Z3085⟩⟩,⟨⟨Z709,(R Z4050 u76 76),Z709,Z709⟩,⟨(R u96 (R u88 Z1652 88) 96),Z4903,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2530 113),(R Z5670 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,Z6843,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z146,Z3434,Z7124,Z146⟩,⟨Z1026,(R Z4310 u86 86),Z1026,Z1026⟩,⟨(R Z2001 u40 40),(R Z5055 u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2774 u38 38),Z6024,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3663,(R (R Z7255 u18 18) u82 82),(R Z374 u24 24)⟩,⟨Z1301,Z4482,Z1301,Z1301⟩,⟨Z2204,(R Z5338 u86 86),Z2204,Z2204⟩,⟨Z2965,Z6275,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z3861,Z7688,(R Z562 u76 76)⟩,⟨Z1470,(R Z4747 u76 76),Z1470,Z1470⟩,⟨Z2377,Z5527,Z2377,Z2377⟩,⟨Z3108,(R (R Z6749 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),(R Z4098 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z4939 u76 76) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2549 49),(R Z5775 u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3234 63),Z6875,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,(R (R Z6916 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z758,Z4138,Z758,Z758⟩,⟨Z1817,(R (R Z4969 u76 76) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z5834,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3517,(R (R Z7191 u18 18) u82 82),(R u1 Z207 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4362,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2096,Z5111,Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6107,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3725,(R (R Z7292 u18 18) u82 82),(R u1 Z421 1)⟩,⟨(R Z1338 u82 82),(R Z4577 u100 100),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2250,(R Z5394 u86 86),Z2250,Z2250⟩,⟨(R u106 Z3008 106),Z6580,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3915,Z7732,(R u79 Z646 79)⟩,⟨Z1507,Z4799,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5576,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3140 63),Z6782,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u96 Z3300 96) 127),Z7028,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1887,(R Z4994 u76 76),Z1887,Z1887⟩,⟨Z2684,Z5869,Z2684,Z2684⟩⟩,⟨⟨(R Z269 u38 38),Z3574,(R (R Z7223 u18 18) u82 82),(R Z269 u38 38)⟩,⟨Z1174,Z4407,Z1174,Z1174⟩,⟨(R u106 Z2166 106),Z5167,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2889 88),(R (R Z6172 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z471,Z3763,Z7441,Z471⟩,⟨Z1382,Z4676,Z1382,Z1382⟩,⟨Z2300,(R Z5416 u86 86),Z2300,Z2300⟩,⟨(R u127 Z3056 127),Z6677,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z692,(R Z4010 u100 100),Z7788,Z692⟩,⟨(R u96 Z1539 96),(R Z4863 u100 100),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u104 Z2498 104),(R Z5616 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3196,Z6826,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3394,Z7071,(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z4282 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5042 u76 76),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2738 113),Z5980,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3637,(R (R Z7240 u18 18) u82 82),(R u79 Z328 79)⟩,⟨Z1283,Z4440,Z1283,Z1283⟩,⟨(R u106 Z2182 106),(R (R Z5317 u86 86) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2930 49),(R (R Z6216 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3828,Z7643,(R u15 Z513 15)⟩,⟨(R u20 Z1409 20),Z4726,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2344,Z5484,Z2344,Z2344⟩,⟨Z3092,Z6726,Z3092,Z3092⟩⟩,⟨⟨Z715,(R Z4062 u76 76),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z5696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3218,Z6847,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3452,Z7159,(R u20 Z158 20)⟩,⟨Z1048,Z4318,Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z5075 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2782 102),(R (R Z6036 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3670,(R (R Z7262 u18 18) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1311,Z4494,Z1311,Z1311⟩,⟨Z2217,(R Z5348 u86 86),Z2217,Z2217⟩,⟨Z2978,Z6348,Z2978,Z2978⟩⟩,⟨⟨Z576,Z3866,Z7694,Z576⟩,⟨Z1480,(R Z4752 u86 86),Z1480,Z1480⟩,⟨(R u106 Z2381 106),Z5531,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3112,(R (R Z6754 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z735 15),(R Z4108 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z4947 u76 76) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z5779 u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3239 63),(R (R Z6884 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3269 63),Z6971,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4149 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1826,(R Z4975 u76 76),Z1826,Z1826⟩,⟨Z2647,Z5856,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3538,(R (R Z7196 u18 18) u82 82),(R u65 Z226 65)⟩,⟨Z1145,Z4370,Z1145,Z1145⟩,⟨(R Z2108 u42 42),(R Z5128 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2850 127),Z6125,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3735,Z7341,(R u65 Z437 65)⟩,⟨Z1343,(R Z4584 u100 100),Z1343,Z1343⟩,⟨Z2260,(R Z5404 u86 86),Z2260,Z2260⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z3978,Z7737,(R u79 Z657 79)⟩,⟨Z1517,Z4818,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3154 127),Z6807,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R (R Z7041 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R u20 Z923 20),(R Z4257 u86 86),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1896 u38 38),(R Z5000 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z5886 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3579,(R (R Z7227 u18 18) u82 82),(R u102 Z282 102)⟩,⟨(R u88 Z1218 88),Z4413,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2170 106),Z5181,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2898 88),(R (R Z6187 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z483 u42 42),Z3771,Z7451,(R Z483 u42 42)⟩,⟨(R Z1389 u95 95),Z4692,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2317,Z5423,Z2317,Z2317⟩,⟨(R u127 Z3063 127),Z6688,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z696,Z4032,Z7795,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4867 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z5648,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,Z6830,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z7107,(R u65 Z118 65)⟩,⟨(R u20 Z980 20),(R Z4294 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5046 u76 76),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2745 113),Z5996,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3644,(R (R Z7245 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1288,Z4458,Z1288,Z1288⟩,⟨(R u106 Z2186 106),(R Z5327 u86 86),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2946 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3832,Z7657,(R u15 Z525 15)⟩,⟨Z1424,(R (R Z4735 u76 76) u86 86),Z1424,Z1424⟩,⟨Z2351,Z5496,Z2351,Z2351⟩,⟨Z3096,Z6732,Z3096,Z3096⟩⟩,⟨⟨Z719,(R Z4070 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4915 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z5707,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3224,Z6852,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z163,Z3458,(R (R Z7175 u18 18) u82 82),Z163⟩,⟨Z1065,(R Z4330 u100 100),Z1065,Z1065⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5082 u86 86),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2796 102),Z6056,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3684,(R (R Z7270 u18 18) u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1317,Z4502,Z1317,Z1317⟩,⟨Z2225,(R (R Z5353 u86 86) u100 100),Z2225,Z2225⟩,⟨(R Z2989 u42 42),Z6448,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z585,Z3875,Z7708,Z585⟩,⟨Z1490,Z4764,Z1490,Z1490⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5547 u100 100),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3116,(R (R Z6760 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z739 15),(R Z4112 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1785,(R (R Z4951 u76 76) u86 86),Z1785,Z1785⟩,⟨Z2594,(R Z5783 u100 100),Z2594,Z2594⟩,⟨(R u63 Z3247 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3253 127),(R (R Z6908 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4126 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R Z4958 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z5788 u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3465,(R (R Z7183 u18 18) u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1075,Z4348,Z1075,Z1075⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5087 u86 86),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2814 63),Z6084,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3703,(R (R Z7285 u18 18) u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1326,Z4512,Z1326,Z1326⟩,⟨Z2238,(R (R Z5377 u86 86) u100 100),Z2238,Z2238⟩,⟨(R u106 Z2997 106),Z6539,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z590,Z3880,Z7723,Z590⟩,⟨(R Z1495 u95 95),(R Z4791 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2390,Z5561,Z2390,Z2390⟩,⟨Z3121,Z6766,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),Z6989,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4172,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1834,(R (R Z4981 u76 76) u100 100),Z1834,Z1834⟩,⟨(R u20 Z2662 20),Z5862,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3559,(R (R Z7201 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z4384 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),(R Z5149 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2881 u24 24),Z6139,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3749,Z7367,(R u65 Z449 65)⟩,⟨Z1366,Z4632,Z1366,Z1366⟩,⟨(R Z2266 u42 42),(R Z5409 u86 86),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3036 63),Z6623,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,Z3992,Z7761,Z671⟩,⟨(R u96 Z1527 96),Z4824,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2475 u40 40),Z5585,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3166 127),Z6816,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R (R Z7048 u18 18) u82 82),(R u65 Z68 65)⟩,⟨Z960,(R Z4264 u86 86),Z960,Z960⟩,⟨(R u102 Z1905 102),(R (R Z5018 u76 76) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),Z5959,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3596,(R (R Z7233 u18 18) u82 82),(R u15 Z302 15)⟩,⟨Z1259,Z4418,Z1259,Z1259⟩,⟨(R u106 Z2175 106),Z5187,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6199 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u106 Z495 106),Z3810,Z7588,(R u106 Z495 106)⟩,⟨(R u20 Z1396 20),Z4708,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2331,(R Z5444 u100 100),Z2331,Z2331⟩,⟨Z3079,Z6715,Z3079,Z3079⟩⟩,⟨⟨Z705,Z4044,Z7852,Z705⟩,⟨(R u96 (R u88 Z1647 88) 96),Z4898,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2527 113),(R Z5666 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,Z7120,(R u65 Z130 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4304 u86 86),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1977,(R Z5052 u76 76),Z1977,Z1977⟩,⟨Z2764,Z6012,Z2764,Z2764⟩⟩,⟨⟨Z353,Z3654,(R (R Z7252 u18 18) u82 82),Z353⟩,⟨Z1295,Z4468,Z1295,Z1295⟩,⟨Z2197,(R Z5335 u86 86),Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z6244,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3855,Z7685,(R u79 Z555 79)⟩,⟨Z1452,(R Z4743 u76 76),Z1452,Z1452⟩,⟨(R (R Z2370 u38 38) u42 42),Z5517,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3105,Z6744,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4082 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4920 u76 76),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2544 49),(R Z5766 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3229,Z6870,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3258 127),(R (R Z6913 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),Z4132,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z4964 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),Z5828,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3510,(R (R Z7187 u18 18) u82 82),(R u1 Z200 1)⟩,⟨Z1096,Z4356,Z1096,Z1096⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5107,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2834 127),Z6100,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3719,(R (R Z7289 u18 18) u82 82),Z406⟩,⟨(R Z1335 u82 82),(R Z4572 u100 100),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2247,(R (R Z5381 u86 86) u100 100),Z2247,Z2247⟩,⟨Z3004,Z6563,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z622 15),Z3886,Z7729,(R u15 Z622 15)⟩,⟨Z1500,(R Z4796 u86 86),Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z5565,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3125 63),Z6770,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u96 Z3297 96) 127),Z6998,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4180,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z4989 u76 76),Z1871,Z1871⟩,⟨(R u20 Z2667 20),Z5866,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z249,Z3564,(R (R Z7218 u18 18) u82 82),Z249⟩,⟨(R u88 Z1165 88),Z4402,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2163 106),(R Z5154 u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6164,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z460,Z3760,Z7428,Z460⟩,⟨Z1375,Z4644,Z1375,Z1375⟩,⟨(R u106 Z2280 106),(R Z5413 u86 86),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3049 127),Z6667,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z689,Z4000,Z7767,Z689⟩,⟨Z1533,(R Z4839 u100 100),Z1533,Z1533⟩,⟨(R Z2479 u40 40),(R Z5613 u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3189,Z6820,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R (R Z7052 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R Z964 u84 84),(R (R Z4274 u86 86) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5032 u76 76),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2731 113),Z5967,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3632,(R (R Z7237 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1265,Z4424,Z1265,Z1265⟩,⟨(R u106 Z2179 106),Z5191,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2926 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3823,Z7639,(R u106 Z505 106)⟩,⟨(R u20 Z1403 20),Z4718,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2341,(R Z5470 u100 100),Z2341,Z2341⟩,⟨Z3086,Z6722,Z3086,Z3086⟩⟩,⟨⟨Z710,(R Z4052 u76 76),Z710,Z710⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z4905 u76 76) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2531 113),(R Z5671 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,Z6844,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3436,Z7128,(R u20 Z147 20)⟩,⟨Z1027,(R Z4312 u86 86),Z1027,Z1027⟩,⟨(R Z2002 u40 40),(R Z5056 u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2776 u38 38),Z6028,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z375 u40 40),Z3665,(R (R Z7256 u18 18) u82 82),(R Z375 u40 40)⟩,⟨Z1304,Z4484,Z1304,Z1304⟩,⟨Z2211,(R Z5339 u86 86),Z2211,Z2211⟩,⟨Z2966,Z6276,Z2966,Z2966⟩⟩,⟨⟨Z567,Z3862,Z7691,Z567⟩,⟨Z1471,(R Z4748 u76 76),Z1471,Z1471⟩,⟨Z2378,Z5528,Z2378,Z2378⟩,⟨Z3109,(R (R Z6751 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z731 15),(R Z4100 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z4942 u76 76) u86 86) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2568 113),(R Z5776 u100 100),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3235 63),Z6878,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),Z6920,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4140,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1820,(R Z4971 u76 76),Z1820,Z1820⟩,⟨(R u113 Z2635 113),Z5835,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3524,(R (R Z7192 u18 18) u82 82),(R u1 Z213 1)⟩,⟨Z1129,Z4364,Z1129,Z1129⟩,⟨(R Z2104 u42 42),Z5112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2846 127),Z6119,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3726,Z7296,(R u1 Z424 1)⟩,⟨(R Z1339 u82 82),(R Z4579 u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2251,(R Z5395 u86 86),Z2251,Z2251⟩,⟨(R u106 Z3010 106),Z6584,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3970,Z7733,(R u79 Z647 79)⟩,⟨Z1508,Z4813,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5577,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3151 127),Z6783,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R (R Z7037 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4188,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z4996 u76 76),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2694 u100 100),Z5870,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3575,(R (R Z7224 u18 18) u82 82),(R Z270 u38 38)⟩,⟨(R Z1181 u95 95),Z4408,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),Z5168,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u88 Z2892 88),(R (R Z6176 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z473,Z3764,Z7443,Z473⟩,⟨Z1383,Z4680,Z1383,Z1383⟩,⟨Z2303,(R Z5417 u86 86),Z2303,Z2303⟩,⟨(R u127 Z3057 127),Z6679,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,(R Z4012 u100 100),Z7789,Z693⟩,⟨(R u96 Z1542 96),(R Z4864 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2503,Z5628,Z2503,Z2503⟩,⟨Z3197,Z6827,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z7078,(R u65 Z115 65)⟩,⟨Z969,(R Z4284 u86 86),Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z5043 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2739 113),Z5984,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3639,(R (R Z7242 u18 18) u82 82),(R u79 Z331 79)⟩,⟨Z1285,Z4448,Z1285,Z1285⟩,⟨(R u106 Z2183 106),(R Z5323 u86 86),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2932 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3829,Z7647,(R u15 Z517 15)⟩,⟨Z1410,Z4728,Z1410,Z1410⟩,⟨Z2345,Z5485,Z2345,Z2345⟩,⟨Z3093,Z6727,Z3093,Z3093⟩⟩,⟨⟨Z716,(R Z4064 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z5703,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3220,Z6848,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z159,Z3454,Z7163,Z159⟩,⟨Z1049,Z4320,Z1049,Z1049⟩,⟨(R u104 Z2010 104),(R Z5076 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2787 102),Z6043,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3680,(R (R Z7263 u18 18) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1312 u18 18),Z4496,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2218,(R Z5349 u86 86),Z2218,Z2218⟩,⟨Z2980,Z6404,Z2980,Z2980⟩⟩,⟨⟨Z579,Z3868,Z7695,Z579⟩,⟨Z1481,Z4754,Z1481,Z1481⟩,⟨(R u102 Z2382 102),(R Z5543 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3113,(R (R Z6755 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z736 15),(R Z4109 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1770,(R (R Z4948 u76 76) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2573 113),(R Z5780 u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3270 63),Z6978,(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4150 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1827,(R Z4976 u76 76),Z1827,Z1827⟩,⟨(R u20 Z2654 20),Z5857,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3539,(R (R Z7197 u18 18) u82 82),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z4372,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2110 106),Z5134,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z2852 127),Z6131,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,Z7348,(R u65 Z440 65)⟩,⟨Z1355,(R Z4585 u100 100),Z1355,Z1355⟩,⟨Z2261,(R Z5405 u86 86),Z2261,Z2261⟩,⟨(R u63 Z3023 63),Z6611,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3980,Z7738,(R u79 Z658 79)⟩,⟨Z1518,Z4820,Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5581,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3162 127),Z6808,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3324,(R (R Z7042 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u20 Z924 20),(R Z4258 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1897,(R (R Z5013 u76 76) u100 100),Z1897,Z1897⟩,⟨(R (R Z2698 u84 84) u100 100),Z5930,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z288 102),Z3589,(R (R Z7228 u18 18) u82 82),(R u102 Z288 102)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4414,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2171 106),Z5182,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2900 88),(R (R Z6188 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z484 u42 42),Z3773,Z7458,(R Z484 u42 42)⟩,⟨(R Z1390 u95 95),Z4696,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2318,Z5426,Z2318,Z2318⟩,⟨Z3068,Z6695,Z3068,Z3068⟩⟩,⟨⟨Z697,Z4034,Z7813,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4879,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z5649,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3201,Z6833,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z7108,(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R Z4296 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5047 u76 76),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2750,Z5999,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z343 79),Z3645,(R (R Z7246 u18 18) u82 82),(R u79 Z343 79)⟩,⟨Z1289,Z4460,Z1289,Z1289⟩,⟨(R u106 Z2187 106),(R Z5328 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2947 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3842,Z7679,(R u15 Z530 15)⟩,⟨(R u96 Z1427 96),(R Z4737 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2352,Z5503,Z2352,Z2352⟩,⟨Z3097,Z6737,Z3097,Z3097⟩⟩,⟨⟨Z720,(R Z4072 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),(R Z5762 u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3225,Z6853,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3460,(R (R Z7176 u18 18) u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1070 u86 86),(R Z4332 u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5083 u86 86),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2801 u86 86),Z6059,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z390,Z3686,(R (R Z7278 u18 18) u82 82),Z390⟩,⟨Z1318,Z4504,Z1318,Z1318⟩,⟨Z2229,(R Z5359 u86 86),Z2229,Z2229⟩,⟨(R Z2990 u42 42),Z6460,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z586,Z3876,Z7711,Z586⟩,⟨Z1491,Z4767,Z1491,Z1491⟩,⟨(R u106 Z2386 106),(R Z5548 u100 100),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3117,(R (R Z6761 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z741 15),(R Z4114 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1786,(R Z4952 u76 76),Z1786,Z1786⟩,⟨(R u49 Z2595 49),(R Z5784 u100 100),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3248 127),(R (R Z6904 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3254 127),(R (R Z6909 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4127 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z4960 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z5823,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3467,(R (R Z7184 u18 18) u82 82),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1084,Z4350,Z1084,Z1084⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5088,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z2815 63),Z6087,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z397 104),Z3704,(R (R Z7286 u18 18) u82 82),(R u104 Z397 104)⟩,⟨Z1327,(R Z4558 u100 100),Z1327,Z1327⟩,⟨Z2240,(R (R Z5378 u86 86) u100 100),Z2240,Z2240⟩,⟨(R u106 Z3001 106),Z6551,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z591,Z3881,Z7724,Z591⟩,⟨(R Z1496 u95 95),(R Z4793 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5562,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3122,Z6767,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R u96 Z3294 96) 127),Z6991,(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4174,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1838,(R Z4985 u76 76),Z1838,Z1838⟩,⟨Z2664,Z5863,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R (R Z7215 u18 18) u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z4392,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,(R Z5151 u100 100),Z2121,Z2121⟩,⟨(R (R Z2882 u24 24) u40 40),Z6155,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,Z7395,(R u65 Z450 65)⟩,⟨Z1369,Z4636,Z1369,Z1369⟩,⟨(R u106 Z2269 106),(R Z5410 u86 86),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,Z3994,Z7763,Z677⟩,⟨(R u96 Z1529 96),Z4825,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2476 u40 40),Z5586,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R (R Z7049 u18 18) u82 82),(R u65 Z70 65)⟩,⟨Z961,(R Z4266 u86 86),Z961,Z961⟩,⟨(R u102 Z1906 102),(R (R Z5019 u76 76) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2712 49),Z5960,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3602,(R (R Z7234 u18 18) u82 82),(R u15 Z305 15)⟩,⟨Z1260,Z4419,Z1260,Z1260⟩,⟨(R u106 Z2176 106),Z5188,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2912,(R (R Z6200 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z502,Z3813,Z7594,Z502⟩,⟨Z1397,Z4712,Z1397,Z1397⟩,⟨Z2338,(R Z5465 u100 100),Z2338,Z2338⟩,⟨Z3080,Z6719,Z3080,Z3080⟩⟩,⟨⟨Z707,Z4046,Z707,Z707⟩,⟨(R u96 (R u88 Z1649 88) 96),Z4900,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2528 113),(R Z5668 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3211,Z6838,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3432,Z7122,Z139⟩,⟨Z1023,(R Z4306 u86 86),Z1023,Z1023⟩,⟨Z1989,(R Z5053 u76 76),Z1989,Z1989⟩,⟨Z2766,Z6019,Z2766,Z2766⟩⟩,⟨⟨Z354,Z3656,(R (R Z7253 u18 18) u82 82),Z354⟩,⟨Z1298,(R Z4474 u100 100),Z1298,Z1298⟩,⟨Z2198,(R Z5336 u86 86),Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3858,Z7686,(R u79 Z556 79)⟩,⟨Z1456,(R Z4745 u76 76),Z1456,Z1456⟩,⟨(R (R Z2373 u38 38) u42 42),Z5518,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3106,Z6745,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4084 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),(R (R Z4937 u76 76) u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),(R Z5767 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),Z6871,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3260 127),(R (R Z6914 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4134,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z4966 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),Z5831,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3512,(R (R Z7189 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4358,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2083,Z5109,Z2083,Z2083⟩,⟨(R u127 Z2837 127),(R (R Z6103 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,(R (R Z7290 u18 18) u82 82),(R u1 Z414 1)⟩,⟨(R Z1336 u82 82),(R Z4574 u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2248,(R Z5392 u86 86),Z2248,Z2248⟩,⟨(R u106 Z3005 106),Z6571,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3898 u76 76),Z7730,(R u15 Z634 15)⟩,⟨Z1505,(R Z4797 u86 86),Z1505,Z1505⟩,⟨Z2401,Z5574,Z2401,Z2401⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3298 127),Z7006,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4182,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z4990 u76 76),Z1885,Z1885⟩,⟨Z2668,Z5867,Z2668,Z2668⟩⟩,⟨⟨Z258,Z3566,(R (R Z7221 u18 18) u82 82),Z258⟩,⟨Z1167,Z4404,Z1167,Z1167⟩,⟨(R u106 Z2164 106),(R Z5155 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2886,Z6168,Z2886,Z2886⟩⟩,⟨⟨Z462,Z3761,Z7434,Z462⟩,⟨Z1376,Z4646,Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5414 u86 86),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,Z4002,Z7773,Z690⟩,⟨Z1536,(R Z4860 u100 100),Z1536,Z1536⟩,⟨(R u104 Z2491 104),(R Z5614 u100 100),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3194,Z6824,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,Z7057,(R u1 Z92 1)⟩,⟨(R Z965 u84 84),(R (R Z4275 u86 86) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5033 u76 76),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2732 113),Z5971,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3633,(R (R Z7238 u18 18) u82 82),(R u15 Z318 15)⟩,⟨Z1280,(R Z4430 u100 100),Z1280,Z1280⟩,⟨(R u106 Z2180 106),Z5192,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2927 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3826,Z7641,(R Z506 u76 76)⟩,⟨Z1404,Z4720,Z1404,Z1404⟩,⟨Z2342,(R Z5471 u100 100),Z2342,Z2342⟩,⟨Z3087,Z6723,Z3087,Z3087⟩⟩,⟨⟨Z711,(R (R Z4058 u76 76) u86 86),Z711,Z711⟩,⟨Z1659,(R Z4906 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2532 113),Z5683,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3216,Z6845,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3437,Z7134,(R u20 Z153 20)⟩,⟨Z1031,Z4314,Z1031,Z1031⟩,⟨(R u104 Z2004 104),(R Z5073 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2778 u38 38),Z6031,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3666,(R (R Z7260 u18 18) u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,Z4490,Z1307,Z1307⟩,⟨Z2212,(R (R Z5342 u86 86) u100 100),Z2212,Z2212⟩,⟨Z2969,Z6283,Z2969,Z2969⟩⟩,⟨⟨Z568,Z3863,Z7692,Z568⟩,⟨Z1478,(R Z4749 u76 76),Z1478,Z1478⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5529,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3110,(R (R Z6752 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z732 15),(R Z4104 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z4944 u76 76) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2569 113),(R Z5777 u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3237 63),Z6881,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3266 63),Z6921,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4142,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,(R Z4973 u76 76),Z1821,Z1821⟩,⟨(R u113 Z2636 113),Z5853,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,(R (R Z7193 u18 18) u82 82),(R u65 Z221 65)⟩,⟨Z1141,Z4366,Z1141,Z1141⟩,⟨(R Z2105 u42 42),Z5113,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2847 127),Z6120,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3729,Z7321,(R u1 Z426 1)⟩,⟨(R Z1340 u82 82),(R Z4580 u100 100),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2252,(R Z5396 u86 86),Z2252,Z2252⟩,⟨(R u106 Z3011 106),Z6595,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3974 u76 76),Z7735,(R u79 Z648 79)⟩,⟨Z1509,Z4814,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5578,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3152 127),Z6784,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R (R Z7038 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z917,(R Z4254 u86 86),Z917,Z917⟩,⟨(R Z1893 u38 38),(R Z4998 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2695 u84 84),Z5871,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z272 u38 38),Z3577,(R (R Z7225 u18 18) u82 82),(R Z272 u38 38)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4410,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2168 106),Z5171,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6183 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z481 u42 42),Z3765,Z7444,(R Z481 u42 42)⟩,⟨Z1387,Z4684,Z1387,Z1387⟩,⟨Z2304,Z5419,Z2304,Z2304⟩,⟨(R u127 Z3061 127),Z6683,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4020,Z7791,Z694⟩,⟨Z1545,(R Z4865 u100 100),Z1545,Z1545⟩,⟨(R u49 Z2509 49),Z5643,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6828,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,Z7095,(R u65 Z116 65)⟩,⟨(R u20 Z978 20),(R Z4290 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5044 u76 76),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2743 113),Z5991,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3641,(R (R Z7243 u18 18) u82 82),(R u79 Z335 79)⟩,⟨Z1286,Z4452,Z1286,Z1286⟩,⟨(R u106 Z2184 106),(R Z5324 u86 86),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2940 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3830,Z7649,(R u15 Z518 15)⟩,⟨(R u20 Z1414 20),Z4732,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2347,Z5486,Z2347,Z2347⟩,⟨Z3094,Z6728,Z3094,Z3094⟩⟩,⟨⟨Z717,(R Z4066 u76 76),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4911 u76 76) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z5704,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3221,Z6850,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3455,Z7171,(R u20 Z160 20)⟩,⟨Z1063,Z4322,Z1063,Z1063⟩,⟨(R u104 Z2013 104),(R (R Z5078 u86 86) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2790,Z6051,Z2790,Z2790⟩⟩,⟨⟨(R u88 Z382 88),Z3682,(R (R Z7267 u18 18) u82 82),(R u88 Z382 88)⟩,⟨(R Z1314 u18 18),Z4498,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2223,(R Z5350 u86 86),Z2223,Z2223⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z580,Z3873,Z7696,Z580⟩,⟨Z1482,(R Z4758 u100 100),Z1482,Z1482⟩,⟨(R u102 Z2383 102),(R Z5545 u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3114,(R (R Z6756 u18 18) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z737 15),(R Z4110 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1773,(R (R Z4949 u76 76) u86 86),Z1773,Z1773⟩,⟨(R u113 Z2575 113),(R Z5781 u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3244 63),Z6896,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3272 63),Z6979,(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R Z4152 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,(R Z4977 u76 76),Z1828,Z1828⟩,⟨(R u20 Z2656 20),Z5858,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R (R Z7198 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z4374,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),Z5135,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2855,Z6132,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3742,Z7351,(R u65 Z441 65)⟩,⟨Z1356,(R Z4586 u100 100),Z1356,Z1356⟩,⟨Z2262,(R Z5406 u86 86),Z2262,Z2262⟩,⟨(R u63 Z3024 63),Z6612,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3986 u86 86),Z7739,(R u79 Z659 79)⟩,⟨Z1519,Z4821,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5582,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3163 127),Z6809,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R (R Z7043 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u20 Z925 20),(R Z4259 u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u102 Z1899 102),(R (R Z5015 u76 76) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2699 u84 84) u100 100),Z5934,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3591,(R (R Z7229 u18 18) u82 82),(R u102 Z291 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4415,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2172 106),Z5183,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6192 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z485 u42 42),Z3774,Z7459,(R Z485 u42 42)⟩,⟨(R Z1392 u95 95),Z4700,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2319,Z5427,Z2319,Z2319⟩,⟨Z3071,Z6703,Z3071,Z3071⟩⟩,⟨⟨Z702,Z4036,Z7846,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4890,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z5650,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3203,Z6834,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,Z7114,(R u65 Z127 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4298 u86 86),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5048 u76 76),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2753,Z6000,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z344 79),Z3647,(R (R Z7247 u18 18) u82 82),(R u79 Z344 79)⟩,⟨Z1291,Z4462,Z1291,Z1291⟩,⟨(R u106 Z2188 106),(R (R Z5330 u86 86) u100 100),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2952 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,Z7682,(R u15 Z531 15)⟩,⟨(R u96 Z1433 96),(R Z4738 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2358,Z5506,Z2358,Z2358⟩,⟨Z3099,Z6738,Z3099,Z3099⟩⟩,⟨⟨Z721,(R Z4074 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5763 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3226,Z6854,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3462,(R (R Z7177 u18 18) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),Z4338,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5084 u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2806,Z6063,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z3697,(R (R Z7281 u18 18) u82 82),(R u88 Z391 88)⟩,⟨Z1320,Z4506,Z1320,Z1320⟩,⟨Z2230,(R Z5360 u86 86),Z2230,Z2230⟩,⟨(R Z2991 u42 42),Z6488,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z587,Z3877,Z7719,Z587⟩,⟨Z1492,(R Z4785 u86 86),Z1492,Z1492⟩,⟨(R u106 Z2387 106),(R Z5549 u100 100),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3118,(R (R Z6762 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z742 79),(R Z4116 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1787,(R Z4953 u76 76),Z1787,Z1787⟩,⟨(R u49 Z2596 49),(R Z5785 u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3249 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41332 ok41332)
