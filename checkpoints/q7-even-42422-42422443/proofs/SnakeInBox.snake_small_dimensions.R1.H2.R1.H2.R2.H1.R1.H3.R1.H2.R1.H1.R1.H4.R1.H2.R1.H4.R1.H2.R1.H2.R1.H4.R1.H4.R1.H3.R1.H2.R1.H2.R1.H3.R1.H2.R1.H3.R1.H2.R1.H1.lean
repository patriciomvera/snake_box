import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 765703201487142950) (lf 57349)) (node (lf 10805813393) (lf 102264245534736) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1062957277017636932) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3359031) (lf 1062942977796210730) (lf 1812045835)) (node (lf 33538124898317) (lf 8855274908481676066840) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611397) (lf 8855419057754612645974) (lf 15906611397) (lf 15906611397)) (node (lf 7584210991) (lf 666607512983797768) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677893651) (lf 3408225) (lf 8707908141265799938108) (lf 1677893651)) (node (lf 4094058517) (lf 131951865233436) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061472918) (lf 134148203995148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 9002893888271801679880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 684626310882066448) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 1135039055815114792) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1062954526829281322) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 1062968266563715084) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 873778601320824964) (lf 3293443) (lf 8560118003799113007142) (lf 873778601320824964)) (node (lf 1867908) (lf 9150512881256066826256) (lf 1867908) (lf 1867908)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1099000917913403462) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887652997286160605188) (lf 3178821) (lf 9002893911361545863218) (lf 9887652997286160605188)) (node (lf 91277957943849737030778894) (lf 136349643374616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532717255) (lf 122604673400840) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 7305577260705321746440) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838921751) (lf 3178861) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 864785690750451752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930329) (lf 81370236452884) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926621122665) (lf 765703198936973324) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 6715317483540607893520) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 117659287601196) (lf 4094124061) (lf 4094124061)) (node (lf 827459) (lf 1044957721042681906) (lf 827459) (lf 827459)) (node (lf 141304224719069) (lf 6936741465019331723284) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1543577607) (lf 3326229) (lf 8707745999584586399782) (lf 1543577607)) (node (lf 1035927981531652230) (lf 9150666003643397701648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15637995717) (lf 9298167925027583557696) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 120952655151184) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3440975) (lf 7969876246530466807864) (lf 1187857)) (node (lf 4362461201) (lf 1008892084880736284) (lf 4362461201) (lf 4362461201)) (node (lf 50033618214931) (lf 1004413776705437704) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 6567806576947399835656) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945329673) (lf 3424633) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 12214255656) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 846767993639108646) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 1044928579017981964) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778273) (lf 9664004112) (lf 778273) (lf 778273)) (node (lf 139101174472891) (lf 105564793733166) (lf 139101174472891) (lf 139101174472891)) (node (lf 1089999768121016514) (lf 1044957721445335096) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 974959) (lf 8560117993903508357140) (lf 974959) (lf 974959)))) (node (node (node (lf 22541666164743) (lf 3211559) (lf 8707664936990316838954) (lf 22541666164743)) (node (lf 90068884532266470469812234) (lf 1008889885857480728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979639883) (lf 119861129461846) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1044957723592818776) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 3424599) (lf 9002983986652628320312) (lf 3422724115)) (node (lf 11216124835161132302352) (lf 8264979100320919928860) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1761367) (lf 122608163454988) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 7969822176946659196936) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 119307280490633) (lf 3506559) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279021593) (lf 1135012667535654952) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 860288695306485802) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 1062952873400696844) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 9297933711458680799248) (lf 1826967) (lf 1826967)) (node (lf 516143) (lf 102266795671606) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 1099000917242314812) (lf 1876165) (lf 1876165)) (node (lf 1958079) (lf 9002902902068126203924) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 548869) (lf 17249018049) (lf 9002776811174164250662) (lf 548869)) (node (lf 12953329817) (lf 9297996761853464100880) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 1098986069003329604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033517067) (lf 3359035) (lf 8707908131370195288106) (lf 5033517067)) (node (lf 7315365933) (lf 8265006119719660945432) (lf 7315365933) (lf 7315365933)) (node (lf 15839494346) (lf 9298239994716249522262) (lf 15839494346) (lf 15839494346)) (node (lf 16175194347) (lf 846751500762972168) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182728842672787832836) (lf 3514795) (lf 909834882237677636) (lf 10182728842672787832836)) (node (lf 7852236857) (lf 8855401011470265925660) (lf 7852236857) (lf 7852236857)) (node (lf 53332287348761) (lf 1004396185324437524) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 8707836055084459556872) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 7084234350616960499728) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 95669054717996) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280529) (lf 860288695843356722) (lf 70925010280529) (lf 70925010280529)) (node (lf 114852675792889672658419804) (lf 1099008059235991564) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 7305757421183091310630) (lf 4630585349)) (node (lf 30239724199943) (lf 123154966773776) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504854511682) (lf 8855365002464456196160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 1004421477716131914) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723143) (lf 3293509) (lf 8707836078174203740210) (lf 5301723143)) (node (lf 855780147877691534) (lf 8855446045267516456984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770998050958) (lf 860280996443275272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969257) (lf 8707529810309797806088) (lf 8657969257) (lf 8657969257))) (node (node (lf 14429659287) (lf 3309933) (lf 1062968266563715152) (lf 14429659287)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1004423673115541524) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024345) (lf 891803990382395404) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85837127663781805736230924) (lf 85771570872336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 136350985551916) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 860290895269298232) (lf 843811) (lf 843811)) (node (lf 139104664395965) (lf 6789203541226405904404) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764917767) (lf 3522841) (lf 9002920926362240368678) (lf 4764917767)) (node (lf 31338833174537) (lf 7084252369413516525592) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995657) (lf 119860592590926) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 127558314950736) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3178833) (lf 7969885253729721565240) (lf 18143082815497)) (node (lf 3020234769) (lf 7084324429206577840156) (lf 3020234769) (lf 3020234769)) (node (lf 12470512451469747699730) (lf 1004421473286946824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 8707628889501600137224) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054144109948558278664) (lf 3187075) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004411579695415334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 1044932977064558604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 1116971880478474256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557073053) (lf 9298023799943902789678) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258181) (lf 1004410481660166204) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 7305757411287486660628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740061023700435124228) (lf 3162411) (lf 8707691958588081111082) (lf 9740061023700435124228)) (node (lf 102815948431499) (lf 94568200896536) (lf 102815948431499) (lf 102815948431499)) (node (lf 12175328513094792527882) (lf 138552827412566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 1099000919121363032) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570453523) (lf 3211609) (lf 882808886426894396) (lf 5570453523)) (node (lf 92487031319406406267060242) (lf 7600923335263932383260) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 47834326425623) (lf 122608834625548) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 7231970428395444469768) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6789122479188201341064) (lf 10201096216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184537) (lf 14362001448) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103322218653) (lf 882798990016897066) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1044942872669356044) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 95667175669776) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 8855301946572114755638) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 909834889686761540) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 1062930883168305172) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482761497348356702400) (lf 8560090982201348735014) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 8043645186436697161744) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 122608834707526) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624369291) (lf 3522875) (lf 9002839868166017318962) (lf 13624369291)) (node (lf 15906218155) (lf 8265069170114444247064) (lf 15906218155) (lf 15906218155)) (node (lf 44535523139655) (lf 9298276037806919712880) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1062924286097981448) (lf 16040943823) (lf 16040943823))) (node (node (lf 702645114753925252) (lf 3309923) (lf 1044942872669454404) (lf 702645114753925252)) (node (lf 1387172460931514418) (lf 9150593952646429409308) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1549291054346977304) (lf 860288693830090772) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577880279) (lf 9003074032256896827400) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 8043465042451602014224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 9150404810258172526636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 882810542271004722) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852565098911132447113276) (lf 7305658332095684329492) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 8265105194513416765456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430101703) (lf 119859653066816) (lf 14430101703) (lf 14430101703)) (node (lf 7449960523) (lf 1062960569982378058) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3227975) (lf 9003074055346641010738) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 9298239960631389061144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 1004403881100640264) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 3457393) (lf 8707854113463434182744) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1098983322371915796) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 1044926379994693644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 9298239971626505338924) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8707664924895688933396) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1098969576328790054) (lf 11208302727)) (node (lf 7046897705) (lf 8855139800492854706200) (lf 7046897705) (lf 7046897705)) (node (lf 15638143113) (lf 138552290541646) (lf 15638143113) (lf 15638143113)) (node (lf 68727060930605) (lf 134155384815696) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957257) (lf 3293521) (lf 1044936275599687736) (lf 5435957257)) (node (lf 7583670289) (lf 6862972507520915324956) (lf 7583670289) (lf 7583670289)) (node (lf 120410953375891) (lf 1062972116733624328) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 7231925392399170682888) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543145) (lf 1008908577555300392) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 1004421475300212774) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 101160438923276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564833) (lf 6862963493724590800912) (lf 1564833) (lf 1564833)) (node (lf 864795044787617948) (lf 123156980039726) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906709733) (lf 122608163618876) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 8560136008302017871892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9731907719) (lf 3457327) (lf 8707709972986590625834) (lf 9731907719)) (node (lf 1053944579064430763) (lf 8855220865286147522584) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13893197963) (lf 138553095848026) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 1099000919389798492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 3490139) (lf 972880879511273532) (lf 14161191059)) (node (lf 102266796662930) (lf 9298023790048298139676) (lf 102266796662930) (lf 102266796662930)) (node (lf 103367511432038939215151126) (lf 122609640030220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110105330) (lf 7748479262460251439112) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7969822190145161576584) (lf 14362001443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136351858475160) (lf 16643981352) (lf 136351858475160) (lf 136351858475160)) (node (lf 794719) (lf 1004413778987139114) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 1062958370958917644) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 9150368766067990708240) (lf 6509830173) (lf 6509830173)) (node (lf 106115557171361) (lf 123157516910646) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 945863686705791044) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 9002983966861419020308) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7231952430489609371686) (lf 1597573)) (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 1459221259480481796) (lf 9150566947541339553850) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 1044957722384859206) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887580933094851559428) (lf 3440961) (lf 9002857882564526833714) (lf 9887580933094851559428)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 122609103093823) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040714415) (lf 6567707497755597504520) (lf 16040714415) (lf 16040714415))) (node (node (lf 85772108734596) (lf 3228009) (lf 8560262135479863541828) (lf 85772108734596)) (node (lf 31339772796967) (lf 9298275991627431346204) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 882810540257738772) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 81369229328396) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521677) (lf 9297843639466133225488) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 97862910869554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245757) (lf 8560036929110215540756) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 882796791798988838) (lf 13221666949)) (node (lf 100067236438150) (lf 8855419019271705673744) (lf 100067236438150) (lf 100067236438150)) (node (lf 14430036103) (lf 8043744292016778559552) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 115455096930384) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3162443) (lf 8560136028093227171896) (lf 11745222791)) (node (lf 7583686701) (lf 819740897712603164) (lf 7583686701) (lf 7583686701)) (node (lf 1513271052884099088) (lf 882810539452432392) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 7969741112153366380552) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48929945346069) (lf 3309941) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 1080959575597105192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 860285396503117862) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 846770192460890124) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224602) (lf 819734300642836496) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 8855256906177794457646) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 7305739396888977145876) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 1400875) (lf 819738698689347608) (lf 1400875) (lf 1400875)) (node (lf 1044953874094915720) (lf 9150593980134220103758) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13429788193594314407980) (lf 1062964968028889170) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10738606222) (lf 3227987) (lf 8560235107285029503032) (lf 10738606222)) (node (lf 7583834129) (lf 7084369465202851627036) (lf 7583834129) (lf 7583834129)) (node (lf 981902380672499858) (lf 122606686879756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 6936804508817045258248) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462601) (lf 3383707) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639529) (lf 12885426216) (lf 8120639529) (lf 8120639529)) (node (lf 1567305453124927516) (lf 1098983323579875366) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854496202495295672) (lf 1098979471933243404) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1564827) (lf 7895981161854204739600) (lf 1564827) (lf 1564827)) (node (lf 1135012671898615964) (lf 8855401021365870575662) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15906676933) (lf 1044957721713770556) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 8560172037099036901396) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10268844169) (lf 3375413) (lf 8560172049193664806954) (lf 10268844169)) (node (lf 1417261) (lf 8264961083723387158552) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 136355548954736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484269) (lf 1099005860212703327) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 3277149) (lf 8560235109484052758588) (lf 14161240211)) (node (lf 1089973376620322962) (lf 8855364982673246896156) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164807) (lf 127558314950668) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9002857859474782650376) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 16107044899) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 1080987063388209192) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 1004421475568648234) (lf 1843423) (lf 1843423)) (node (lf 68727732019293) (lf 120952453726220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4362346513) (lf 8264961079325340647440) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151800) (lf 8265105215404137693238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 8657969217) (lf 9003074038853966594068) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 90117) (lf 17249050817) (lf 7969759143044550311974) (lf 90117)) (node (lf 12953329821) (lf 8043618164838932889616) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 1062957271447494724) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3408183) (lf 1098971775352045610) (lf 2885787659)) (node (lf 59927477723179) (lf 9150422813661565763608) (lf 59927477723179) (lf 59927477723179)) (node (lf 129757137682628) (lf 9150566962934502342742) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449960527) (lf 747672307484426248) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946329107) (lf 3440993) (lf 9003056046445689634876) (lf 1946329107)) (node (lf 7852236851) (lf 136349911810076) (lf 7852236851) (lf 7852236851)) (node (lf 9076798001593970114710) (lf 134155384815628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 972852292208951304) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550643867) (lf 6346364587667236257808) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 1135043453861691432) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 1062972119015325738) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329366077) (lf 1062970465587003404) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3326211) (lf 8707691956389057855526) (lf 1089541)) (node (lf 15302230148) (lf 9298086833846011674640) (lf 15302230148) (lf 15302230148)) (node (lf 56630687948871) (lf 9298276008120105762874) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 111057050402890) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154255887) (lf 3195205) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 96218744414351) (lf 138548666662936) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 666607518017028104) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 666607517010395144) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 3195245) (lf 8707854103567829532742) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 11543085096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 122605479264276) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077785) (lf 828753594659684364) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 6862891436130552741904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 119858310889516) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 1062954527366152242) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 765693305882492948) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 3825541159) (lf 9298239956233342550032) (lf 3825541159) (lf 3825541159)) (node (lf 13356277897) (lf 9150666030031676768320) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 122610311200848) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3457359) (lf 8560172056890246201400) (lf 9346855575561)) (node (lf 7583834159) (lf 1080949679992406044) (lf 7583834159) (lf 7583834159)) (node (lf 63228026183699) (lf 74773166686216) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846101) (lf 3449251) (lf 48932092846101) (lf 48932092846101)) (node (lf 8120639543) (lf 963870381587218472) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 846767995786592294) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238745) (lf 1062942977795899404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221207) (lf 963849490866176016) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 7896071250339426730030) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1062972119954849848) (lf 1876069) (lf 1876069)) (node (lf 974943) (lf 8707691946493453205524) (lf 974943) (lf 974943)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 9002812842170206535722) (lf 22541666230281)) (node (lf 102816082665643) (lf 1080947480969150488) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081278475) (lf 123159664394326) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057873069) (lf 1062968266563772504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570207763) (lf 3490135) (lf 8707908139066776682552) (lf 5570207763)) (node (lf 11216124835160998084624) (lf 8855274910680699322396) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 48934106587207) (lf 107764957872140) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566579) (lf 8560117987306438590472) (lf 8389566579) (lf 8389566579))) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 13825065000) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 1004403883382341674) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 1098981670956531724) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564815) (lf 6715398548333900709904) (lf 1564815) (lf 1564815)) (node (lf 1581247) (lf 7600923349557583544374) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455)) (node (lf 1827007) (lf 9002920916466635718676) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 90119) (lf 17248952545) (lf 6789203551122010554406) (lf 90119)) (node (lf 15100813465) (lf 7600923328666862616592) (lf 15100813465) (lf 15100813465)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 1099000917779185732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3440955) (lf 9003074050948594499626) (lf 11476787339)) (node (lf 7315234829) (lf 8855301930079440338968) (lf 7315234829) (lf 7315234829)) (node (lf 129757137682628) (lf 9150593986731289870426) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194343) (lf 74772159496200) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 3539297) (lf 7969903274725300846660) (lf 86321931657363)) (node (lf 7852204053) (lf 8265123215508996046876) (lf 7852204053) (lf 7852204053)) (node (lf 66526426882073) (lf 860285395295158292) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 8707854069482969071624) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 7600743184681767469072) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 8855220876281263800364) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 1004403883919212594) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658419772) (lf 6789149498030877360148) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 846767994779959334) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 131951059927056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 9150512907644345892928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 1004423676739420234) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3342661) (lf 8707854092572713254962) (lf 5301985295)) (node (lf 1071961176664260774) (lf 9150593950447406153752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770998018190) (lf 1004396184519131144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584161873) (lf 9002677715489687502856) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159251) (lf 3342701) (lf 1062977062656868432) (lf 12282159251)) (node (lf 135802102669479) (lf 1135001672419213352) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 1044940126843371540) (lf 67626206978131) (lf 67626206978131)) (node (lf 66527500640313) (lf 909818389160312844) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186389) (lf 7895909104260166680592) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575917) (lf 138550008840236) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 1004406083345154104) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 6936777493816350752788) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 972868784883367974) (lf 4765048839)) (node (lf 57728185999399) (lf 85772107743256) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638143173) (lf 123159127523406) (lf 15638143173) (lf 15638143173)) (node (lf 9224444023324234301610) (lf 129749620613200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3211601) (lf 7969903268128231079992) (lf 1140957193)) (node (lf 7583670313) (lf 94568469331996) (lf 7583670313) (lf 7583670313)) (node (lf 12470512453668770955282) (lf 1004423672310235144) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 9002776794681489833992) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 1135007169977434152) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 1004413778718703654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 1062947375842476044) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319067) (lf 1134986279256391696) (lf 1319067) (lf 1319067)) (node (lf 139101174472877) (lf 113261375242286) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 1004411581171810364) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 7453331363877431509012) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 9002839863767970807850) (lf 9740061028098481635332)) (node (lf 129205167038635) (lf 9150359763266782461976) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328519691862294538) (lf 123159932829786) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 1044957723861254236) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 3277145) (lf 8560172059089269456956) (lf 10134659219)) (node (lf 102816619585683) (lf 105563585773596) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003799) (lf 122609103093772) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028069) (lf 7305757404690416893960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7969714099905612644488) (lf 13087473688) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565532897432) (lf 14630469672) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980353181) (lf 882810541734133802) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 1062957271447273484) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830105) (lf 7895990169053459496976) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1004413780731969604) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 1098959680724140052) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 8707664934791293583398) (lf 1106053)) (node (lf 8265006124671490523280) (lf 8265006115321614434320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 178127595151426) (lf 131953878499386) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196226605860044840) (lf 1004418178912763974) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624500363) (lf 3350935) (lf 846774591849726002) (lf 13624500363)) (node (lf 130304812884139) (lf 8855364980474223640600) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806795) (lf 122605479125012) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 1098953083653816328) (lf 16040943791) (lf 16040943791))) (node (node (lf 85772108734610) (lf 3342691) (lf 1062957271447371844) (lf 85772108734610)) (node (lf 1387172460663029780) (lf 9298167905236374257692) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 12691900407449987498008) (lf 1004403881905946644) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577880247) (lf 747678904554258444) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 8264825971336519286800) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 1004410480989077554) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 114852675792886373586534460) (lf 7453232284685629177876) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122437) (lf 3178765) (lf 9002857875967457067046) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 8855401004873196158992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 1062972121162809418) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892722831) (lf 3260743) (lf 7231970454783723536440) (lf 13892722831)) (node (lf 3154485289) (lf 9298275989428408090648) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192721) (lf 846751500964691976) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 6936723444023752441864) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 3482023) (lf 8707908156658962727000) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 11677319208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694811) (lf 1098959680724262932) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955258445145505848) (lf 1062940778772611084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 846764701413228692) (lf 9297861653864642740240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311901) (lf 6863008546213539004462) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1004413779926663224) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 9002812830075578630164) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 8707836071577133973542) (lf 13355786375)) (node (lf 7046766601) (lf 9150287705672744402968) (lf 7046766601) (lf 7046766601)) (node (lf 127557845958852) (lf 8043744299713359953998) (lf 127557845958852) (lf 127557845958852)) (node (lf 13429788193594314408036) (lf 1004421478253002834) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87970662170760) (lf 3342673) (lf 1062950674377605176) (lf 87970662170760)) (node (lf 4362412049) (lf 7084333436405832597532) (lf 4362412049) (lf 4362412049)) (node (lf 133605092909203) (lf 1098953083654496264) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 8560090965708674318344) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 3441021) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 1080966172666970152) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 1004423674323501094) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812229816) (lf 972878680487821324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1826977) (lf 7084324422609508073488) (lf 1826977) (lf 1826977)) (node (lf 1135012671898730668) (lf 131953073193006) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16443580645) (lf 1004418178241675324) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 8707709960891962720276) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10268778631) (lf 3211569) (lf 9002857878166480322602) (lf 10268778631)) (node (lf 1053937981860438154) (lf 7084369463003828371480) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772377291) (lf 131956428636256) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 1062977068226936936) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 3539291) (lf 1044938474622943292) (lf 12013723795)) (node (lf 133053390700723) (lf 113260167282716) (lf 133053390700723) (lf 133053390700723)) (node (lf 103367511432038939215052822) (lf 122610042732556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498596) (lf 8117414143935113560072) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7969822190145161560200) (lf 14630469667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1116998273120780440) (lf 16912449576) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 93464864358442) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 111056043720716) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214797329) (lf 9297942718657935556624) (lf 2214797329) (lf 2214797329)) (node (lf 141300197728441) (lf 131953610063926) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 9003001981259928535060) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 7453313359374526644262) (lf 1138823)) (node (lf 1409156) (lf 113259361976336) (lf 1409156) (lf 1409156)) (node (lf 1459221259480481796) (lf 9298140900131284402234) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 1062958370959122502) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652990688889487364) (lf 3506497) (lf 882803388868755506) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 14965932095) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 6789068426640514777096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3260777) (lf 8707836088069808390212) (lf 3691192343)) (node (lf 65424767508519) (lf 783720896249823272) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903762043033) (lf 1004410478975811604) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 1044916484389896204) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 702640709391581200) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 9150449846254446313516) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909216) (lf 1004418177570586674) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139105067180221) (lf 8707610881700160389140) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1613957) (lf 3293453) (lf 7748515307749944885286) (lf 1613957)) (node (lf 126456052433063) (lf 8855446040869469945872) (lf 126456052433063) (lf 126456052433063)) (node (lf 127008023109831) (lf 8855401031261475225664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 122609640030288) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3195211) (lf 8707709980683172020280) (lf 13892706439)) (node (lf 4362461225) (lf 837755296490520604) (lf 4362461225) (lf 4362461225)) (node (lf 1513271053890756624) (lf 882780300131205128) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140753663541480) (lf 8560036922513145774088) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1116988373152940072) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 882798990016725004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282651873428) (lf 837748699420753936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570745373) (lf 7084387489496965791790) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 972878680487878712) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 828743700665794580) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 9003056034351061729318) (lf 13355901063)) (node (lf 32438747504683) (lf 864774695634141208) (lf 32438747504683) (lf 32438747504683)) (node (lf 127557845958792) (lf 9298167932724164952142) (lf 127557845958792) (lf 127557845958792)) (node (lf 13429788191944845590572) (lf 1062972121699680338) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87970662170760) (lf 3277139) (lf 8117540271112959230008) (lf 87970662170760)) (node (lf 11215908652483279650832) (lf 8264961085922410414108) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1089988771729391762) (lf 122606955347980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 1008911876090232872) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489067548) (lf 1099000915765919782) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615707) (lf 882808885621522444) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 8264916043329066860560) (lf 1826971) (lf 1826971)) (node (lf 532543) (lf 8855446057362144362542) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 1062952873400721468) (lf 1941733) (lf 1941733)) (node (lf 2023647) (lf 8707745989688981749780) (lf 2023647) (lf 2023647)))) (node (node (node (lf 684626317392527492) (lf 3391797) (lf 8707746001783609655338) (lf 684626317392527492)) (node (lf 4094009387) (lf 8855256894083166552088) (lf 4094009387) (lf 4094009387)) (node (lf 14832722117) (lf 138554572243056) (lf 14832722117) (lf 14832722117)) (node (lf 9298240007368016167084) (lf 1099005867393450088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 3342685) (lf 8560262131081817030716) (lf 14161436819)) (node (lf 4094107699) (lf 117658213859356) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061571270) (lf 129755190755340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 882780299124572168) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107127819) (lf 16643981347) (lf 6107127819) (lf 6107127819)) (node (lf 94902964506261946789871642) (lf 1117015860944044072) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 127550328799244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830161) (lf 8855256889685120040976) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 8265123229802647207990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 8657838145) (lf 6789167522324991524902) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 8560054953404329705510) (lf 155653)) (node (lf 15100813469) (lf 8264979093723850162192) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 9298239977124063477814) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 1062972120760156228) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033271307) (lf 3424567) (lf 8560235099588448108586) (lf 5033271307)) (node (lf 59926403964941) (lf 7600923333064909127704) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765605060) (lf 8855446079352376918102) (lf 14765605060) (lf 14765605060)) (node (lf 7449960495) (lf 801715503818178568) (lf 7449960495) (lf 7449960495))) (node (node (lf 1946361877) (lf 3473761) (lf 9003074060844199149628) (lf 1946361877)) (node (lf 7852154901) (lf 138548935098396) (lf 7852154901) (lf 7852154901)) (node (lf 1777753) (lf 860278798225293332) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1062924286098538504) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 6715299469142098378768) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 6862972516317008347180) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010313305) (lf 1098971775352168490) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329235005) (lf 1062977062656868364) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3350935) (lf 9002839861568947552294) (lf 872488965)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 113262583201856) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 122609103142986) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301739535) (lf 3227973) (lf 1062947375842721842) (lf 5301739535)) (node (lf 131403384971431) (lf 8043744270026546003992) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998051014) (lf 1004384089891045384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 7969660047360073564168) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893319) (lf 3244397) (lf 9003074066341757288518) (lf 10268893319)) (node (lf 101717107957927) (lf 1008900880973791272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570648) (lf 1004418175557320724) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528306077753) (lf 846767993437601804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 123156845821996) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 1062972119552196658) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 8707628896098669903892) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 8707755006783841157158) (lf 4764803079)) (node (lf 2751782921) (lf 9298275985030361579536) (lf 2751782921) (lf 2751782921)) (node (lf 15638143175) (lf 9298239982621621616704) (lf 15638143175) (lf 15638143175)) (node (lf 16846250187) (lf 127556167467088) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973581) (lf 3490127) (lf 9002893914660080746552) (lf 1140973581)) (node (lf 7583686673) (lf 1116978477548240924) (lf 7583686673) (lf 7583686673)) (node (lf 12470512453668972421186) (lf 122604673957896) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896979) (lf 765686708812726280) (lf 7986896979) (lf 7986896979))) (node (node (lf 48932092846089) (lf 3506553) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558569) (lf 1008906378532012072) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 1004406082137194534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 882803388063301644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 188431) (lf 1008885487810969616) (lf 188431) (lf 188431)) (node (lf 139100906021037) (lf 8265006131814288850990) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 1099000916973879352) (lf 7315726437) (lf 7315726437)) (node (lf 115457138689183988937637950) (lf 9002839851673342902292) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 7969822195638356869162) (lf 79790579942186610048679940)) (node (lf 96218878664843) (lf 1116976278524985368) (lf 96218878664843) (lf 96218878664843)) (node (lf 58829979607051) (lf 131955757547606) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980484331) (lf 1062972122102333528) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570224147) (lf 3539287) (lf 9003056044246666379320) (lf 5570224147)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 107758515421196) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389599349) (lf 8707691939896383438856) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349897) (lf 878287699444989976) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184567) (lf 1008919572671741992) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 860290894329774122) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 107757508788236) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826959) (lf 6862972500923845558288) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 105565330604086) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 891820484734795844) (lf 7449944167) (lf 7449944167)) (node (lf 9445859000902036996286) (lf 972858889278717972) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 17248952513) (lf 7231925408891845099558) (lf 155655)) (node (lf 12953329809) (lf 105562780467216) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 1004413780866187334) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3473723) (lf 6936804531906789441586) (lf 13624270987)) (node (lf 59927477723149) (lf 9150449835259330035736) (lf 59927477723149) (lf 59927477723149)) (node (lf 15839494340) (lf 9150666047623862812768) (lf 15839494340) (lf 15839494340)) (node (lf 16175194319) (lf 972852292208394248) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657349) (lf 3162467) (lf 8707773037675025088580) (lf 86321931657349)) (node (lf 7852236821) (lf 9298140883638609985564) (lf 7852236821) (lf 7852236821)) (node (lf 66526963769369) (lf 1004400583371014164) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 8707908112678497615880) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 83572547584016) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 7084369473998944649260) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 860290894866645042) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658288700) (lf 6936723450620822208532) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 7969840207837843128358) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 136349106503696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736546106338197510) (lf 9298086860234290741312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 1044946177043005514) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3162439) (lf 8707908135768241799218) (lf 9731956875)) (node (lf 1071961176664260750) (lf 9298167903037351002136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 860285394489851912) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 6272640657369000624136) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642899) (lf 3285391) (lf 1099005860212703312) (lf 14429642899)) (node (lf 100617327796375) (lf 819750793317302312) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278171) (lf 1044957719029415956) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943288) (lf 91264834125836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575901) (lf 8855446056262632734764) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 882810542673657912) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 801722102901522452) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 1044926379995037734) (lf 9597689991)) (node (lf 57727112241161) (lf 8043483061248158040088) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564237449) (lf 131955220676686) (lf 14564237449) (lf 14564237449)) (node (lf 1941613) (lf 129757338239056) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3244369) (lf 945857082321141816) (lf 44531361882121)) (node (lf 4362444817) (lf 8264916049926136627228) (lf 4362444817) (lf 4362444817)) (node (lf 102158438020456222074355730) (lf 1044957718224109576) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 6789203534629336137736) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 3375485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 864793387331960872) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 122606687223846) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 1098976173398310924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319063) (lf 6420241635954756255760) (lf 1319063) (lf 1319063)) (node (lf 139101174472861) (lf 117659421818926) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 1004413780195098684) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 846758099175309332) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9740061028098951421958) (lf 3309867) (lf 846770193803214890) (lf 9740061028098951421958)) (node (lf 129204227498123) (lf 7084333434206809341976) (lf 129204227498123) (lf 129204227498123)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 132507057823917) (lf 1062972122370768988) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403094675) (lf 3359067) (lf 8707746011679214305340) (lf 10403094675)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151174) (lf 6375997452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863588) (lf 7453331357280361742344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7969822190145161576596) (lf 85764591607836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136352328261814) (lf 15033172008) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135030266232520860) (lf 1004410480452206634) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315707) (lf 1098986069003108364) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 8264925050528321617936) (lf 2214830097) (lf 2214830097)) (node (lf 4362575929) (lf 113261912113206) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 107758515519556) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 8707809040083765051412) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 9002812839971183280166) (lf 1138821)) (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 178125514752004) (lf 138550948364346) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860028456) (lf 1004421477447696454) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 24740957921293) (lf 3375425) (lf 8560136024794692288562) (lf 24740957921293)) (node (lf 15906349229) (lf 9150512885654113337368) (lf 15906349229) (lf 15906349229)) (node (lf 61028331806791) (lf 122606687084582) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 6124985639985762959368) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572884127876) (lf 3178857) (lf 1098986069003206724) (lf 83572884127876)) (node (lf 1387172460931514388) (lf 9150666010240467468316) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 15101272279) (lf 860290892853379092) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 828743699054886924) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069837) (lf 8855121781696298680336) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 102266124582956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 1004411580500721714) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245805) (lf 747678907372978196) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 7305793449980110340134) (lf 13221568645)) (node (lf 100617059360903) (lf 9150548910053085855760) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 8255266891) (lf 1098989367538212938) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3293511) (lf 846777890384609336) (lf 11745222795)) (node (lf 4362461229) (lf 774704900767809564) (lf 4362461229) (lf 4362461229)) (node (lf 1513271053890756686) (lf 860290892048072712) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 7231871349203642138632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 3178869) (lf 9003074076237361938520) (lf 1253401)) (node (lf 9076653869361651925142) (lf 963865983540641832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 1099000914557960212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955257345633878072) (lf 1098969576328445964) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990879889489084564) (lf 774698303698042896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094009373) (lf 7084369475098456277038) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 101161445752888) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 6936804515414115024916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 9002983976757023670310) (lf 11208351879)) (node (lf 57728185999369) (lf 774702701744554008) (lf 57728185999369) (lf 57728185999369)) (node (lf 118760544960648) (lf 8265105228598277226574) (lf 118760544960648) (lf 118760544960648)) (node (lf 110016824881924623630630956) (lf 1004423677276291154) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 87970662170760) (lf 3162451) (lf 1098979471933440056) (lf 87970662170760)) (node (lf 7583834153) (lf 95667980976156) (lf 7583834153) (lf 7583834153)) (node (lf 133605361344659) (lf 1099000913752653832) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 8707664918298619166728) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 3539325) (lf 101715094462613) (lf 101715094462613)) (node (lf 8120705081) (lf 1116994970222805032) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1044957720237375526) (lf 68725987057693) (lf 68725987057693)) (node (lf 9187586568371679461560) (lf 1044936275599491084) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269911) (lf 7600833256674315042832) (lf 1269911) (lf 1269911)) (node (lf 1135012671898730652) (lf 136351119769646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1908965) (lf 1004421476776607804) (lf 1908965) (lf 1908965)) (node (lf 2056415) (lf 9002857866071852417044) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9731907717) (lf 3326257) (lf 882798990822244394) (lf 9731907717)) (node (lf 1053944578930204810) (lf 7600878297068635340824) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14698504331) (lf 136354475212896) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1062977062656868447) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 3178845) (lf 1062952873400860732) (lf 14161207443)) (node (lf 133053122240658) (lf 7896134290838605381660) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311441748167) (lf 122610311200780) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754148) (lf 8560136001704948105224) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1269787) (lf 15033172003) (lf 1269787) (lf 1269787)) (node (lf 136352328261784) (lf 981902372551442472) (lf 136352328261784) (lf 136352328261784)) (node (lf 778327) (lf 122606955659306) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 115454224498700) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346521) (lf 7084369458605781860368) (lf 4362346521) (lf 4362346521)) (node (lf 141300197695649) (lf 136351656640566) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257831) (lf 972885278027612228) (lf 15638257831) (lf 15638257831)) (node (lf 8658034753) (lf 8707908119275567382548) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 828753596270444582) (lf 1204359)) (node (lf 1867948) (lf 8043708236831480463376) (lf 1867948) (lf 1867948)) (node (lf 1876165) (lf 8855446063959214129210) (lf 1876165) (lf 1876165)) (node (lf 136905372803301) (lf 1062972120894373958) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997286160605194) (lf 3522881) (lf 8560172053591711318066) (lf 9887652997286160605194)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929432590) (lf 127558314950719) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 6936642379230459625480) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3309929) (lf 8707908145663846449220) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 819749693805658152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711950553) (lf 1004411578487455764) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393833) (lf 1062930883167813644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237020685) (lf 6346382602065745772560) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 9298023798844391161900) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1004421476105519154) (lf 843877) (lf 843877)) (node (lf 139105067049149) (lf 9002758786880050085908) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1105927) (lf 3326221) (lf 7969876236634862157862) (lf 1105927)) (node (lf 126455515504774) (lf 9150593946049359642640) (lf 126455515504774) (lf 126455515504774)) (node (lf 8486466157489704943750) (lf 8855446067257749012544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 118753631862864) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3244363) (lf 9002857885863061717048) (lf 13892968591)) (node (lf 3154452497) (lf 864776894657396764) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 1004410478170505224) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 8707610875103090622472) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 48930482233365) (lf 3375481) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543159) (lf 837769590141796392) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439131) (lf 860288695038050342) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775325369) (lf 93463857414156) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990895282853224596) (lf 864770297587630096) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557187757) (lf 102266258800686) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990891) (lf 972882535221231672) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 7748461254658811691028) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 9003074048749571244070) (lf 13356032135)) (node (lf 58827026571307) (lf 927825091356852248) (lf 58827026571307) (lf 58827026571307)) (node (lf 127557845942408) (lf 9150666037728258162766) (lf 127557845942408) (lf 127557845942408)) (node (lf 13429788193594314358828) (lf 1099000918718709842) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10738606216) (lf 3293523) (lf 8560262128882793775160) (lf 10738606216)) (node (lf 11216124835161132335144) (lf 8855256896282189807644) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1089990970752647314) (lf 122607492284428) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 7453313342881852227592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394325) (lf 3441023) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524816023593) (lf 1080969471201902632) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 860285396771553322) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 103359462211596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 8855211853688846254096) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 9150666020136072118318) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1062952873400983612) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 9002893894868871446548) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1138699) (lf 3424565) (lf 8560199070791429079082) (lf 1138699)) (node (lf 3020251149) (lf 9150404799263056248856) (lf 3020251149) (lf 3020251149)) (node (lf 15906463941) (lf 138555109113976) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 1099008059235991647) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 8707836083671761879100) (lf 7748434236364146507923)) (node (lf 3825623061) (lf 119857237147676) (lf 3825623061) (lf 3825623061)) (node (lf 8191327264458147414166) (lf 129749620613132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 8560172030501967134728) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 16912449571) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1135030259721961512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1044940128319766570) (lf 1827031) (lf 1827031)) (node (lf 70926889558109) (lf 129749620490252) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6510092321) (lf 9150404794865009737744) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 8855446061760190873654) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 1044942872669577284) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 7231889380094826070054) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 286725) (lf 17249018081) (lf 8707628905994274553894) (lf 286725)) (node (lf 10805780625) (lf 8855274904083629555728) (lf 10805780625) (lf 10805780625)) (node (lf 680003) (lf 7600923351756606799930) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 1098986074036666436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033287691) (lf 3522871) (lf 8707854088174666743850) (lf 5033287691)) (node (lf 4094009357) (lf 105563317338136) (lf 4094009357) (lf 4094009357)) (node (lf 15839346884) (lf 9298167937122211463254) (lf 15839346884) (lf 15839346884)) (node (lf 7449731119) (lf 828737101985054728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946329093) (lf 3490145) (lf 8707755023276515573828) (lf 1946329093)) (node (lf 4094107669) (lf 8265105201110486532124) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 1004393986301149204) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 1098953083654373384) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 6862873421732043227152) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 7084333445201925619756) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 1099000916034355242) (lf 70925010313297) (lf 70925010313297)) (node (lf 68726792364093) (lf 1099005860212703244) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 7231970444888118886438) (lf 1409359877)) (node (lf 30239724216359) (lf 119856431841296) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 8265069192104676802624) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3260741) (lf 1098976173398556722) (lf 5301723147)) (node (lf 131403384938639) (lf 8265123213309972791320) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 1004393985495842824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194641) (lf 8559955857719852957704) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282175639) (lf 3260781) (lf 1044953867785797712) (lf 12282175639)) (node (lf 135802102669491) (lf 1080958476085461032) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1004421474092253204) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 882796790993436684) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 7600761199080276983824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 131952938975276) (lf 68723570860077) (lf 68723570860077)) (node (lf 843843) (lf 1099000916571226162) (lf 843843) (lf 843843)) (node (lf 139104664527037) (lf 9002776801278559600660) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 8560199068592405823526) (lf 4764852231)) (node (lf 7046766631) (lf 702645107438092312) (lf 7046766631) (lf 7046766631)) (node (lf 14564253833) (lf 117661569302606) (lf 14564253833) (lf 14564253833)) (node (lf 16846250155) (lf 127550328922192) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973577) (lf 3539279) (lf 891813886658396216) (lf 1140973577)) (node (lf 4362444841) (lf 1134992876326158364) (lf 4362444841) (lf 4362444841)) (node (lf 12470404365078690807826) (lf 1004418174752014344) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332435) (lf 8560054936911655288840) (lf 8255332435) (lf 8255332435))) (node (node (lf 84626873552489231146975240) (lf 3539321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 1080963973643681832) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 1004410480183771174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 97861903990796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 778263) (lf 1080943082922639376) (lf 778263) (lf 778263)) (node (lf 139100906021021) (lf 8855301942174068244526) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 882810542942093372) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 7231970434992514236436) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9739988966106397196292) (lf 3424553) (lf 8560118005998136262698) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 7084324427007554584600) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500754599946) (lf 136353804124246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 1098997064119607384) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570256915) (lf 3178841) (lf 9003074058645175894072) (lf 5570256915)) (node (lf 3959873587) (lf 9297996768450533867548) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003847) (lf 122608700391436) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681444) (lf 9002839845076273135624) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 119309428007049) (lf 10200834072) (lf 119309428007049) (lf 119309428007049)) (node (lf 136901614297241) (lf 1080977167783411752) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304989) (lf 1004406082405629994) (lf 15101304989) (lf 15101304989)) (node (lf 16980599003) (lf 945863679390810124) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627507527822) (lf 7084333429808762830864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1004411581708681284) (lf 7986815079) (lf 7986815079)) (node (lf 2105473) (lf 1044916484390387732) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 17248821441) (lf 7453286337776762372134) (lf 155659)) (node (lf 15100813457) (lf 7896071233846752313360) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 8855364999165921312826) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 108858027147334) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476885643) (lf 3506491) (lf 828760193340211250) (lf 11476885643)) (node (lf 12684992683) (lf 113259898847256) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1044909887320064008) (lf 16175194287) (lf 16175194287))) (node (node (lf 702645114753925252) (lf 3195235) (lf 972885277557784644) (lf 702645114753925252)) (node (lf 1387141674337452052) (lf 8855446047466539712540) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1549304248956297302) (lf 828743699524943892) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 9003056017858387312648) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 7895891089861657165840) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 100067101294636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 1004406082942500914) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672121417788) (lf 7231871355800711905300) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 8560136018197622521894) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 138548129792016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 1044957722653294666) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3211591) (lf 9003056040948131495986) (lf 9731956871)) (node (lf 1071961176664227982) (lf 9150666008041444212760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 1004400582565707784) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 6567788562548890320904) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 3441009) (lf 1099008059235991632) (lf 12282159239)) (node (lf 135801968320663) (lf 837765192095219752) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 1062972117538930708) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950812216) (lf 972868784883023884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506840682645) (lf 8855139796094808195088) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140541) (lf 9150666019036560490540) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1004410481391730744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 8560090972305744085012) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 1062940778772955174) (lf 10134560903)) (node (lf 3825541129) (lf 8264843990133075312664) (lf 3825541129) (lf 3825541129)) (node (lf 15637979273) (lf 136353267253326) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930667) (lf 134148203995216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435957261) (lf 3260753) (lf 972878680488017976) (lf 5435957261)) (node (lf 7583834157) (lf 8855211860285916020764) (lf 7583834157) (lf 7583834157)) (node (lf 133605361377491) (lf 1062954524547579912) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 6936777487219280986120) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 12482723880) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 1004418176765280294) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 846777889042399244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319055) (lf 6715389541134645952528) (lf 1319055) (lf 1319055)) (node (lf 139100905906333) (lf 119858445107246) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564549) (lf 103360469008444) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 7748479269057321205780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061028098951421956) (lf 3326251) (lf 8560136020396645777450) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 95667712540696) (lf 102816082649227) (lf 102816082649227)) (node (lf 15772278987) (lf 136354072559706) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1098999263142862940) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 3391835) (lf 8560199080687033729084) (lf 12013707411)) (node (lf 133603213598867) (lf 8855301932278463594524) (lf 133603213598867) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 14965932044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461982863588) (lf 846751502105542664) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7969822186296669536392) (lf 13825064995) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1116998273120780440) (lf 16107044904) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 1004411579963850794) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 108857020432396) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 8855220860888101011472) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 9150512902146787754038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 122608700489796) (lf 16040927463) (lf 16040927463)) (node (lf 8658067521) (lf 9002956945263654748180) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 6936804525309719674918) (lf 1204357)) (node (lf 352291) (lf 9150449830861283524624) (lf 352291) (lf 352291)) (node (lf 1459221259480481796) (lf 8855401027962940342330) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 3408193) (lf 8707709977384637136946) (lf 80999653353768227677749252)) (node (lf 129754989961386) (lf 9298086838244058185752) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535523106831) (lf 122608834625599) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 6272559592575707807752) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 3211625) (lf 8707809066472044118084) (lf 85771907383428)) (node (lf 1499191) (lf 9298239962830412316700) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1004406080929234964) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 846758097832804364) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 9150269686876188377104) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 8855274919476792344620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 1004413779524010034) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245789) (lf 7969741118750436147220) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1220741) (lf 3244301) (lf 7453367402570055188518) (lf 1220741)) (node (lf 127005875364007) (lf 8265123208911926280208) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 138551351017536) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3342663) (lf 7969840217733447778360) (lf 13892706443)) (node (lf 3154485265) (lf 783712100156768284) (lf 3154485265) (lf 3154485265)) (node (lf 1513262256791076880) (lf 1004406080123928584) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124990184) (lf 747672310303211528) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13745439023113) (lf 3277173) (lf 9003074085033454960744) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1008901980485435432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1004396186532397094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 828755793682972684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939732) (lf 783705503087001616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 100067235512366) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 122607895183416) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 7231952420594004721684) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 8707854085975643488294) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 783709901133512728) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127556637982856) (lf 8265123242996786741326) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429734148749317144620) (lf 1044957723190165586) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731948680) (lf 3195219) (lf 7969939296925250109496) (lf 9731948680)) (node (lf 7583637521) (lf 8855220867485170778140) (lf 7583637521) (lf 7583637521)) (node (lf 1089990970954113218) (lf 122605478772748) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 9002812823478508863496) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280507029) (lf 3359103) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 1135009369000722472) (lf 3825541145) (lf 3825541145)) (node (lf 1567320846489067610) (lf 1062972118746890278) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302006923448) (lf 1062950674377408524) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269903) (lf 94567664025616) (lf 1269903) (lf 1269903)) (node (lf 1135011022429847708) (lf 138550143057966) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443613413) (lf 1044940129527726140) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 882786896194338836) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10268778629) (lf 3162419) (lf 7969876238833885413418) (lf 10268778629)) (node (lf 1053944579064422538) (lf 100065759117336) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314800843) (lf 138553498501216) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 1062977070374420584) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 3244381) (lf 1098981670956695612) (lf 12013756563)) (node (lf 133053390676114) (lf 8265069172313467502620) (lf 133053390676114) (lf 133053390676114)) (node (lf 119311441748119) (lf 127556167467020) (lf 119311441748119) (lf 119311441748119)) (node (lf 138555110105316) (lf 8707709954294892953608) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1080981565829988392) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1004418177033715754) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 118753162035212) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 100065222246416) (lf 6509830169) (lf 6509830169)) (node (lf 869299194305118368) (lf 138550679928886) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 1004421477313478724) (lf 16040911047) (lf 16040911047)) (node (lf 8657969249) (lf 9003056024455457079316) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 7969822193439333613606) (lf 1204363)) (node (lf 15302230148) (lf 8855364976076177129488) (lf 15302230148) (lf 15302230148)) (node (lf 1613957) (lf 9298167921729048674362) (lf 1613957) (lf 1613957)) (node (lf 16175145189) (lf 1098987168514957382) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 8707746006181656166450) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 131951596797976) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 105012487356424) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 7231790284410349322248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 3342697) (lf 9003056050843736145988) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 837764092583575592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1004413777510744084) (lf 15101272217) (lf 15101272217)) (node (lf 66528440295513) (lf 1098959680723648524) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51131384569877) (lf 6420169578360718196752) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 113261241024556) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1044940128856637490) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 6789167512429386874900) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 8560172046994641551398) (lf 1006706695)) (node (lf 126456052375686) (lf 9298167898639304491024) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564253893) (lf 9150593972437638709312) (lf 14564253893) (lf 14564253893)) (node (lf 15906726059) (lf 122610042732624) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3260747) (lf 882806687403638840) (lf 7600842263877932630150)) (node (lf 7583686697) (lf 10469310492) (lf 7583686697) (lf 7583686697)) (node (lf 63228026216531) (lf 1004411577682149384) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 9002758780282980319240) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 3408249) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 864791188308672552) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139083) (lf 1004403883113906214) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 972870983906312204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270359) (lf 927820693310341136) (lf 270359) (lf 270359)) (node (lf 106115557187741) (lf 8855274920576303972398) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 1004421476508172344) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 7969822183543728963604) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3162407) (lf 801734197529428010) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 10200875032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1004423677678944344) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3359063) (lf 8707836081472738623544) (lf 1204243)) (node (lf 11216124825265393434640) (lf 7084387479601361141788) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8929206034056095482002) (lf 122607894986764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 828737103596027912) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 3473791) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023577) (lf 1116998268757737512) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1004400584847409194) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 1044938474622779404) (lf 8255266907) (lf 8255266907))) (node (node (lf 1564823) (lf 9150359758868735950864) (lf 1564823) (lf 1564823)) (node (lf 516151) (lf 9298239972726016966702) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 1062972120223285308) (lf 2007269) (lf 2007269)) (node (lf 1958111) (lf 891794095449096212) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006739467) (lf 3506485) (lf 1044928579018293290) (lf 1006739467)) (node (lf 7315234859) (lf 102264782405656) (lf 7315234859) (lf 7315234859)) (node (lf 15906611403) (lf 8265123247394833252438) (lf 15906611403) (lf 15906611403)) (node (lf 7584211023) (lf 1099008066416705644) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3375457) (lf 8707854098070271393852) (lf 1220629)) (node (lf 7852204083) (lf 123155772080156) (lf 7852204083) (lf 7852204083)) (node (lf 9076798002144061571222) (lf 129757338238988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8707745983091911983112) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 5756068777307456864272) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 1117024657037197352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1044957720505810986) (lf 1827023) (lf 1827023)) (node (lf 70926889492573) (lf 134148203872268) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805813401) (lf 7084387473004291375120) (lf 10805813401) (lf 10805813401)) (node (lf 1153027620231119008) (lf 9150593966940080570422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 1044957722250641476) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 7305676356389798494246) (lf 17249050865) (lf 17249050865)))))))
set_option maxRecDepth 524288 in
private def p33747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ce2fa8624a4e300c403d526f8bc2484a26dc6db09b549b60c081b2a4d740cc7ce819b1e6949a63ff86710f5d499e2be8715086e140226dc0fb09b5499620686490b810e4e1f28392a4c7072c0ea8168922700cc028807a90df18bc04185af04be244c449886ea4c3074c0f08168a4bf03c426e525d803a01ea92dc57d0af2149292cc051047d495e2bd857d09ad49562fe85f90fc9494e0ff8168a4a31da41c942838c5e085c1419192a3771ffc8dd524f90060fea926c40f09b5492e48e882f91fa20ba924c5f504750e561f28394a48f0f943b48394a48b060c0dc52438c92024c13a52418fd21b943c6523f84020362157c3e9055d48f61f1820307ed48ee2ef82229e7348ec79c827f1ec148ee144827b1e8541c61439070a4731724308510d8c5e18dc886523785561a5e34b86930b8148d60658980a467085c04182608b37202c2cd441b850a106a1ffc80f07fd10662e48418a46345b4419522f819e0344743522d806e043a915c7d10f8e1d5a914c253048a3cc2913cebd048e3c32912c7eb0f19488e09484fea4430f9436686d1072d105e0168416a43f072c0ea816aa43b0f9436686d10721106e2e6862f0802085c041802d04c221a420d48a991fa22a290dc5e10076088290cc5df0ddd485e3d486f0a42b22ac420c8931081484e01d821ea42316e42dd8774a41f16cc2da8774a2a717fc8a9520d87c6203c10883faa417200c3d95209901e08441fe520781620362902c3cd2407200c1fe52018fde0fba8ffc20d07f947f620084178b9a105a8e6c0832399459e2e59166a3f71d8c3fe87e4a3f3102c2bf857d087905ce4078172a3ef1cec3a487e490ef022412f40dd929221da06bc0dd039e035a8fac037044105ce2bc82110b3505be0b781cd02e547ce07d84de86430f7c19051f18052105c03391ef9052228a8f6c5d5043d47ae0148416a3d3102c02b80bd0879479e1929152a3cb134462451e3920247864a8884ca3bf04a40b847638eca1d8c2e051dd8c821a6a8edc3e310120d941ff51d987c60ffa8ebc5d30e8a18928eac20d01b9474e0bc8536895315fc05e84a8a3a3226c483c909120d4716093820906c605c23b0c76102fa0df28ddc6890fc9468e36d80fb05e9468605881bd841a034a0ddc1bb039606f28c9c5af238a196a870c5ed009610ba414c94b1051249634786b8902b20542ea90dc903b017422c4815a3763b842f090c121c2205486584050b86176c86f8417114a2074492862d0d4a195c1458f528eb31da43f247558eb21f243aa50e18052468240ac8150802468240ad1a1082220542ed848ca1af09e410d481991be256442148158bbe43848e888a31032232c450881511aa468c29385392326435c7df86c10996037c2b18037022d468e8d191bb1dc216dc2d9847908fe123c86f90cf1ea6033435184b8a3a3170c20b51a38b8617848608413114a207441b91bb1dc23d4c0499065234601f48e690cea39f1e0432d51cd804a033404d51cb915a22828e4c37705ed471e2d791c59242252448651c38d4a195a8e0c47b219546fe35191bd8c5a195a8ddc5df21c2176c86f91af0d4a178486085db21be170c7a98279005a46e4452881d124a196432b87830c5e42dc1479064a373100420d51b78c5e0a1432b51b58f0619628d9c1ff02d946c6352860ea35f00cc10d51ad882e196c8d5c8a5235324ec49251a18bc24302434d1a110d1469e38c8133066946962da838105ed468e14285db21bd22e645c91a1929222828cfc0cb1dc146760ce809e88271004209519b82b6054c0f351998b9e00bc20d51978e3204cc27f519583e207242c6885512b223fa8c9c5270a72435c8c8c4070d82038c265483f925a20fa42bc537039223bc4a88856a31f22e44a48832a31b1cdc39f87e4a31706740505189823a1bfc0a78733230f211c4848944a30b1a3435c5183839e073415787d9066d460634782aea2ff1ccc4408959127945f63b385468233175410e41138232005c089517b8af2166a8bcc5f50d7b0ca432ec059047d196632e859f0cb11ade35b87cb0d7945de316865aa2df03b407581e690bf45bc42f44a98d3212a28bac3e90d320aba3dbc3e905591ed63da87c70f6d4596004800322c945ce2bf84a890cb17542ef911e904b209443248b591fa22d28b8c949117122b640a88aca2df252448a516d929221a28b5c8af1175459e3c1865a91b7245449a9166903f207c46d5169801200042f4842c922f206448b51678c22169437348af903222ba8b2c62d08d121864a5886085530fa4154516390c2252c43551619292217a8afc5eb0c2145760788116a2b704b40988020a2b304bc0958020a2af0494091802087fb0f8c1fe51558d72174435d515380ba08fa8a8c57b08da12a28a7c3bf04060ff28a6c88912b2253237bc0ef05e91bc637b85b50de12fae5f58355067a0d445a44beba29a2fac19f8b5ea29b0d0c1ac8b3e94e745348a7835b068629ca8a7d14d17d60d04546514d86aa0cf41a98a7ca0e30a2c13e9070a29728b451485071449452635586a721c5451e07791458da20bd28a1c1ff024e05c2847d143228a423c18190d4a28b0c2417d90a6a287424c85a82ff21ed45060e781d7037144fe3e787c703060e4a4f2c2d913c944f635386ab220144ee3e787cd00aa01640f344158802105289cc1fd07dd) (ReplayFast.packedGroup 6 0x1d9c2af87b2a67b1b2c379533b84c64c140eb9246a67315543f6842ea66f200c947533584c61f1c3e5839503ae4c12999d3050fa60e52998c75d06fd4cbe4058598a65b18fc138532b90164b02994c80d0d754c9e49b8896a64b04340858020a6472314488532191c213ca2b4c8010ad14c7e2b38205263b203c2cc531b8b224ab40a7469385520abc3498274a5db159440092eca63307740b4531787de4b4c0a75315a2b20cda989c7730a954c4633685c0a61f1c1c986c12109e54c2e33986b6a613049c19a530781624c1613187b6a60711e4243495590a62552980c0b1247d4bfe0e781dd02d54bf60938336a5f7014411e52f9847a0ce2962d2c5085d4bde2fa823ca5eb04740a74569840a15a42cc52f38aca1662978c5db04394bbe326848ca5db08442cc52c1840a4b02975c18f0ee61522974c43109564b9e3ec8500a5cb02c43db52e380660882970c0b125a14b7e0b7812706d94b768e8842ea5b705dc0d352d99026228296bc20f0b314b5601992baa5a7211c44d52d18d1e1eda967c6990f6d4b362fa9258a597207c45352c991c213c2963c1dd02e14b163c792c3926e24021ffc3e307fd4b062b38598a57f22a442d52bd806e4aee2ea8220a53f080c8ec528b809a013c0f352819042216a91bc5d10c49480610491d8a3e3006c03d51eb8ba249ca8e9c68d0d65473e2188500a39b19cc49251bb8d1e0aaa8d6c0fb0db60bda8cac013003a045a8c5c78d0b961e3a8c4c3e9251521be10b886ea30715c48ca5139880246b24b1c3e9246d258620091f092bf142c8c448db8b8e236a4aec02b231525662e591ce92a3080c903494f87ca4a7a4a5c2c725011066014841892931d948dd494387b6480249dc40123d521de31b887692670a148e64909901a1ae247ec57323a5163e0e8918284c3085c130425f842e097a217c5710b1d10a6201842887bf100c217432387be0c8a118c215046108b610a822c845f0854117422b842a08aa119c215046511a62028468863f0f7c18f431d87be0c72150c3e105410ba610c82e891e30f6c89c43ef87b60fba44fc02f0829132620384c88857100c215442d880610b2262c4070989133620384cc898f101c26345358ae614d229bc5730a6d126e2bb849a90b3227c42c489d913e2272448c89f1121221e44f88869093227c42441c992120722428c90910a1231648488c49127242447848479212211a008c893002121d64498874907b224c41e4831912620c2410c8fd1041234647e88d0907723f441d48dd91fa2372498c9331261230e49988c290e324cc438487d928621f2470c94311c124de4a8894e91df2544477487b92a221ea486c9591219208e4ac882291db256447648df92b2237a444c959111122064ac8880925b24b449b48f9925a23e2475c92d11d523de49d88f6919b24ec46648bd927622f241bc93b106d23a64a588e89197252c4654873929621ca42ec94910b9204e4a4881291ab252446a47c592be1f124adc9630f89255e4ad87c4922325843e2490f92ba1f12486c9570f8916be48785ae90bb24342d7485b922216ba0e4c85b0391216642e81c890ab21640e4482390aa0722008c8230021208641080109037206c0084817902e0042409c813002121360f885710b1e24044a8884d02ee06944a7875d0f1a23fc4ac8889060a0df21bdc3dd06f50df61ee837c86ff0f741bf44ed8aea13b2278c57509e113be2ba84ee89e715d427944998aee126224fc577093d12762bb849c88cf1014233446b880a11aa265c407099516362b8858c8b1715c42c5528383fa4a0a93dc3e524f545f62bd917c8b3715e42cd524f87c6493a1ffc21107fd488e2be9222a4a30f94928525f881e497a8f3c5ff23cd4ae61069206a3e71b6c8f95199880246623b0c3dd0ec1438620190e0a3030fa48c048658bc2219295bc03704350aae1f482aa85630fa415845458af6151223cc40d08f1129e2bf84a6894b15fc25244ab8afe12aa199c3e706650cde1f3833686730f9c19c44d7881e135a1cbc3e5072d0e461f28390871f0f941c744df881e137a26cc40f09b1140e2be85028a0315f428044ff8afa13fa19ac3e70669453e1f2914e887b102c21e44dd881e137227dc57d09f513f62be84fc87f30f8c1fc43fb87c60fea1fbc3e307ed165e2bc8596a56b1a348a8454b8af6152a2a3c57b0a8d15262bd85488b2b15e42ca45938af2164a2ccc5790b314a262059288a50b0d9c942527f8a3249fa92bc40f24ad4ace2ef91f4a40b080c90251978afa465a8d3c3e7234d4ac62e986ee81b7036c02a823ca55f052c956c903108b250c42242ad847208fc2fc82aca557454c11f85f508b14aa615480b9016201ea953c02f23714a962e98625254716ec37748679286219a471c90911c522164a18884a5431a3c35a529f84c60e3a94ec18303654a6e0cd8e90a53308e411d8013252f16c41105295915224e2949c19b1e654a4610183fca51f08241fe528d80aa4a1c11e481d80a22072945c7e5054e079a944c05d0bfe10f2943c0b9016a0082942c3e70e1e049c19a52838ae21fec2c6528185920b2c50a44db881e136a93fc12924cd49f60f8890b034a214e44f8852a4f71da41c845918ae216427cbcf97205a066c79752798d161a242e0433187ce049c1985277920625064a18940a4eb3bd4747819b1d4d)) (q (ReplayFast.packedGroup 6 0x1962a4ec0cb2937021404d5499880e039c040881288d3021423454978bd2011421644698c5a11a2919c62f050a48caa4ac325047d524e3b487aea92317ac9e6548f90c2205aa46c32505e94f9e38c93e6a91710f4029845ca913208c44a54878e8e485aa42c7a50bae1bd2a41c07d04ed52060a0806aa8ff0b14117547d8c5e196aa3dc7470de5251e44e89469837306c60f855115cd51d648e88a9082551262d99448904b2094455546f848651ba49cd475127151e63178656a8ef46e48d58656a8eb22a48cc54738086518aa13c3e507ce509aa38c3e507ce4f02a37c29b07da0b6a16ec29b05b951b63178958a87f0214294846aa2d71a8c30751698c5e18b46be943f1c594596248916522d645a264fcc9f005200946714c9f997200b464f546b8bb647d2a34c835105201a2a33c5e90c1d5166494883b2881287e35d80d90d56033c50f541fa83e21b441d94229a0b51646825465810602146b5943f1bd1518e01491b923de01a2a30c255005222ac4518831122e01ac1a7923890d321a48dc545f87ca0f9c50382e713f52e4e1bc8b92a83b507448e545d8026087aa2dc291265951661f383e92531515e58d82c1164151560748812a8a704749f19451a30e052a5fac2d9058a2f021a2c34517e9513e2eb87a50dd9513629c84d6a897011403554498b7a1bba1b7c13506dd511e009801d022951163d386f49a730f9c1f18d38a887011409f806aa883020c04d543f87ca0fa4a1ec649012609daa1dc62f10b950e62868c7e9167207c45954378a12322a518c50b0a1a28c251aca35132e142451e543587ce0f8c1b55433930a0d244c454318bfe0174120542f8bd210a2a16c6a30cad50ae36786eca65b0f941f4932ca85317148e154278da20bcaa12c9210ca9508e041809ea8431ddc37a541f86f218bc919541d915246e2a0dc7a50de10dbe38d836ea83301141ef54178bd248e2a0ac6c901d2132292fc0f1022935663bb819307a934e669c836c9a7b1b3c92f4d398f9e0f9c3ee83e30ea21d3c0b1836a9a0b503c69c87cf07ce1f741f194151ab20c1417f8d051a7a47d41b5836d0c42058c3a75415a81e34e40ef81d107ce0f8c95985df1a0a088417e80331a7a0dac1b6874702d5504e01994118bbe0882a07c3e507ce0bcc17885b5281b005c110540b875e250aa04c1cf03ae06caa03c4d30a054d3636c934c8f1f1d743c753a380424a1c9d154058f921f6435a53b98a9e1d6c3f681f126720ee49dc5403811a121a9e4c1fb014a4f242c8540184120fda9ffd1ef08294ff637f811d0fe607dc0a58843108e237c4a284f30e664fee210860108ad4eee3f693ba815f02b40578020a5e7082c40092f2a7f305dc3ae837ca7ef0f14923531d84224c729fac7ed0a9e10ba9f9c20f22f544ee1e483fc86471f2c89d82ae82431c1c0908322a7e30eec1d48b96a7df221444553ed8aaa2dca498d2c30f2524164818905128224c439987c10d594fae9f590e30e4e44da9f5c7230e56439a9f4c50b18c50dfe0bb83a90eba0dfa328c6510f254f9e0998502a63707dc98d52c58eb64b129f2c1f7029d4f8e37f872e82ff05fc0d953e181f203d40f353df8fe607dc286931aa7bb07d41d787ef06a60fba9edc3e50306079a9b6c0bb0d1a4db29ecc18307294f5e0c284730a9145563e3876d0ee245542e047618eb61fec0be853711e623b444e8891129a23c43b082ff0f19316662784af145928865108c8d148212bc62e4a21944212cc2588c58944328f42568a20a7ab1a6405e84aaa52b173c8dc92950dcd4ece09093b2a7a70054111538fa71e46e29e8c63f04e54d6e1e3935a86ff22241bf53cf830649420d1c6d10de5031e05c8235055d03160bb83dd03da031c0d180c50196213e42a8845028d031e427884b108a208c0638146a79b010c11853b58d324ed29e5c64704e9214642881a4a793126c9e3c8c3120949161e19244a78b0b9c3b053c39ec6032c77c53c181de0bc29dfc1330a014ef60948500a77716349dcd2c30f19221e190888712b54b163f692c4a76f4a1c15753b5817a0aba9d9c70706414ec62549243259d4ebe17f8760a75b147c0b9447588ea06342a44c1988da30629d5c18903cd30663e387cb0a92075c8b949558eba1d6c60c488f92aa069a428c851111d4ea64228854a74f058c08953a58b9246e2940c0430bd64a02426c55510994e8e13287b6a74304a48e7539f83ae15229cec2d117514cce1de9332a59f02f4967539b805a4e668dc939781364e5641e88aaa72722ac8dc5391904221b29c7c611271b245c451538b851e1eda9c4c67312114cbe102932ea70f09ac1ca534f87ca4d3a9c2c031251600829c1d28b00f54e06961858ca6ff174c379537d8ce21ae29bdc435094d4de6093816ca6ef16cc2de86f2a6eb177c10e53738436087400a85b304e54dc6019936f8bb6088a9b6c43509554dae8ab915906e14da62188452a6cf23bc48051cd901647329b2c7ff0ce22492999d33504c60ff40e581cf26654d8e0288020a6c320348ff533182ee4cc29afc17f03020082998c3a926614d761069202a6b7060c92353598bba1bca9abc7c90fa21eca9aac83d12554d4e38887e4a6a31a1c24d534f8eda0e4c9a6c6d50fc94d2e40683fca693080c9225347806e48ea9a2c03704454d0e3e582aea683226c4838590a67f) (ReplayFast.packedGroup 6 0x1e9427294e70902533472b86f1290a16ec29194ee852739dc2728e7b052639ac54b8481174637048cec16302be11725d1c30929f92c362bc857b18d61f343ed8e610e9e141c6374a979cf634b454b8e57174620fc4538b0c9747038c01585790af6042418681931bb21eac2b64a978afa2a5a586d1990bb312046ff42939cf62ab471780851cee2c346bf92130bb20a4c696819d013e20f445595128527484c2ec8aad1c5e39ec042857b233a37fc2e791b9115620f404f81a11bb20a4ca668e570a522e8a909c02b005a34b48ce8dfe8bb339ec2ec919d155a1534242519d955a533460dce571c5e14a42bc857b0afe31ac6248e490b061244730843f1c31176613c8d2d183637fc2ec92129837067418291991b4222ac91d88411cae038c0844b0d955a38bc73d8b0d04fa39dc5568e2f233a2294a8994c11a592c3612c854d1cf61f543e6857903a6076c2bd8dd9072a06e43d881a10f0a306c58683790a52368491d8e56aa2739dc8cc8dff061a17846ec803b2a030a54111519d8c6e021441b88bd287e395ca668d2d00564672a36c28528d92ab62be857b155a395c2bf950108f2007c26c5501955a395c2de9256955b2ab467c54ef8afa15fc730948b29dd507e2bc857b160a31c42a88c76955b54246bf87df03ca1f340e981db155a34b4a808e77050a507c73595132a2a06e4a8b83c90f6e1ad4a8c8781256639eaa8ccc3718f60b0c5eb5517a68e39ec3c08baaaa2b2ab469680370af615fc08b801f08f216cc1105513955a34b4a80941f0faa1f34a88d2b30f5954362e69138a83f13945568d2d2a0239dca848d7f050a18bc203941f036254343bb87a91cf6172c23d865b1bfe543e49488a9082d54362bc857b0ad9507e73b95090faa076c6ec83952a1a54246bf8285010618bc2bc857b0ada11ec0c9810b1bfe00b404f941f107a368449582f722ce1b4473d550daa121f543e687af2a170a5c9a355098af615fca83c0930c9211e2a82c0ef2a071b4417b55018af615fc31e847d1c9211e46ff807d012600b46bf8415115620f4a7f80cf013553fe14094fda9823762556c0e300562ab473b847d08fe37fc735819d021220fca53c8a708292ab655694a729be37fc07f81e503a6076c2268ccd08f606d472480d529f703344d454df8056038c2039215082d529e556802b01c603fc20384e529ce07840e98e6102d6138c70c8109107e110c45384171bfd2ab62bc857b032606740cd8e6b1bb22ab473d92978f5215b2556c0ff09ca539c0f081d3155a39840b584e31c32014c03b929723f12ab60cd8dd9033a39ac272847b1bfe39248cc830b060a22ac6e08da1107a059c66689331afe0a3ca5349658eee15b2272c4e51cc207940e98cf912ca38bc5568e19088e392406a8ccd019a26324b2c9650fbe1f3423f94fc955b2ab4a6ac4911c912ab62bf8a8e952f136c1828da089cb53eca6f8a9729ce53fc3ad94fb0dbe15e42bd89650eee15b42a68c9d0fbe07942be81d303b615bc2bf84e309ca38649448a9d151e1fb455681b307321e344a6890d0d0e0abc5374aad8fb614143e68aad0eae53fca7d85790af6259454b87770ada06c4a6a8dd8a9ff15ec54d54d586761b7c3ea857903b62a74a6a83a3150e29fc1b29147072553ee28294fa952f2a5c3ef87cd29fb392435980a8a9f3110c06a40a98af215fc54e8a8f095a2a7a053c0a70152204a556d4e70af215f429294f91cc12a5e4b28aad152e15ac0894aad955a34b2a7dd4e70f9a15e43ed8e610e9e53e6550850715392ab64b28cf9152e15ac3d58dd90336292a54bce4903ca15e40e9857f152e2ab425780d9133125964b28e6b0af653e42a78a9aa9f315e454e54f783a6076ca6081b492cb2a8c4b28e6b03a6076c0da94f2a9eb496c73054f38af215eca79523b8afa15eca644965822625943ea87cd079e53049a387ac92cb074c0ed81b912c92936077811492cb044c3ea87cd0f621ecc6ec8e6b0afa074c0ed857b0afe34b40db819f060229344b28da123e6395c33c86650a5248ec717801508f153ce54d8a9d0aa2292aa78c30705f634b4a688da0a9df138c70c54ed83a6076c0da54eb866e0bcaa74c5230de1539e2be8a990afa15e463181e503a63924a6d94e2a42b485408454e591d2228aa71c57d0afe311c2578a24a9c31f7c3e686b4a9bf533c72b54dd906e20aaa6dc07901a953660218960a9af1f7c3e686baa9ab07f43fd875b0a9e0ebca0593270f19534e14d822ea97b51aca5e54cb8afa15ec35f86c119e203c426f54bd99ae52f4681830d29a952f666b8cf929a61c6c01785c92372228c48b94cb2979534ea6994d5a98a3382a69ccd70bae1bcc368830119b953362be857b29995346077922ca99f1b3c92b54cd81e21362a65c253298e3282a64c40f23e5531e2ed92e2a98b0a54978547f8c1e51fc03454c399d24a2466c54c1852a52fe2ed9344a97b17242be857f282e33a4944915f19b152ee2a78afca9731dcc0c78394a96f18b4a5ac5cd28ed52ce104836923b152c693b872ea95f20143ab47598ffe1d62a56c41323634e343074a3584a646c2518ca31146952ae025822e910f17d4a4a4685845e08c43428701110d52a62d584ca907320fc41c54a78702490aa52c4c9001a0f7a8e3d1c72859528e391850e8a8b1d9c2a254a184e616e411e549f8eee))) (q (q (ReplayFast.packedGroup 6 0x395c20381e10fb615ec2bf8c6b18c6312c4ba84c1097e04f470c9289066e0d045f8413d8af615fc21284231026217403e84630c4e11e47174139a37222ac41e88a10822021ca678e57080e0a4c64e87df03ca15e42be856f0af615fc730813918d6318c6258975023a130425f84e3014e386494484931a5a04f4a7785b90bc6217423086831c5e127ca848479118e35fc158807d10b22f4467c817904ba027a249c1390af215f41498e61010e533c72b8c6309c6229c47c88ab107a04d4089819309261ddc2ad856b1cd5124e2bc8087052604d4089857f0afa38649448d550af631aca678e570fbe079463b84931cd614a471795091afe0ac414d8bd08927064c0d884e519f237647178085076e027a09cce61115620f44508087299e395c1498c9d0f9a15e42be856f0fb615ec2bf85090a1a311c4b88c6118ce1d5c2c28c690a9e39ac2b680c3032613947178139161a34b209cc75b0fda14240fb88d5080e038c09c84c9014e1b1442c890b12b6124c9fa458586760a4c284857d0af631844b8857f188e07dc04394cf1cae101c64e856f1046029c5868d2d0272041457d8e7b07321ea41e68e6b185e14b42c2948907dd39ee0e981db0ad606da586d2b3010d208e04394cf1cae0a4c09a870381be038ca898d2c810f021c6ff82930f9a15e43ed8703089a39843a788230a16142463a48239cf6021c6ff8703089a39843ed87cd0e9e208c71787d50af215f423d847d1cd6392473b87ad0b061e04643482388863864149857d0afe39242488c4f0a16311a381ccf9010e37fc73d87d503ca1f340e98ccd0e0638bc72480d508f611f40668e6b1cee1eb43c08a2e8e071c0c6668cf9010e37fc0f281d31c92035406684911c322c344118e6b0fbe1f342bc8a29095a12043598a2aa64315f42bd84d924ae00745d1c5bb23f1208e2a685291046395a586c43f1745208e7358cf903a6076ca668d2d036a06744d44703999a33e40f281d30afe392406a80e7819a286a043c087005a33e2072c3fd06e9021e73d85cf05261f342bc87db2372228445388d5125a039c58686c101ca038c26493fd0dce0c2c082830d1bb21c0c41180870a0a14243a78c7490471deca628e768e0739ec2bc8e6b0a9e1e0457f94f71ced021e3ad82932372228446a84c9023a22ac41e8401193a15e42b7857f0a9a030c2728e2f19f2021c0428c4b12ea026423080a7102621740f98855084a1c0c99040c38a6205f4717950908fe35fc73b841b19f1021e0fb858d120623fc42288ed1046053c29b8087018602629fec2931cf62c3436085cf2372228446a80e501c6132409a93fc8dfb49dc39944e5aa1211fc6bf8e7719f20a7e142942281cb50dc6968e7b161a1b0407385cf2372229c47c88a111aa45844568411052604d41ad86e5287239ac294852d1c5e54246bf80e529ea156a072c29303ee1fcc28684e50afa0a4c28687f303ee32742b7857f09920034072814b1086211c41189450e661bf438083df1c324a246aa829f046550e673d8293026a50e40d88dd906063684a8ac0ef2a2700dc08a5439852604d408954379a5a39ec58686c101ce173c8dc88a7125a22ac41e8293026a1b9ca1b8e6b287239dc3c18dd929ff06c408954399a5a39ac1498135287253d60c98112a87311fc67c8e491c5e02140678098a86f15ec2bf85290aa61e047178e772a1218f423c8d7f19f201f4a7f809e961b39ec2be857b1619039e73d857d0af6039c586cb0d1cad484e470885497470a4c3e685790afa1f6c2bd8e610e9e2e8ca1b8c82974715e42be857b0a1650e2586c40f23e63684a66921281cf39ec2e791b9114e24b445088d5052604d436084c50996038c0738ba3161a1b9c9fec71b0a1653d25d1c293026a1f343ed833b0ea22e8c28494f4974715e42bd8c6a961b0a4c2bc857b18d62ab608e81f70a121fb4957858c81cf39ec2e791b91142235436084cb01c6039c0078293098a0474453892d115620f409a8c9d0f9a15e42b787db0af615fc6358c49161a07dc284925b0e361d44373833b0aaa052c556884292bf0d844af4aad904633e4052809889cb257c02f93fc85272ab471782930c5a13946ff8ba31cd6544c72b85292a32545473d86c10996003c002846b117247f2a8cc62d11b2207c45e88a708d6000c8fe5515aa2a545e9598d2caa2b13946ff8ba31cd6544c72b8aad1c5e0a4c316802f23fa22848b8943f19f1544e5d18e6b052613946ff857d0af6103c8f98da1299a34b401780e123fa22ac4208109033a33e2a73c5b304e9536e02991f8a4270c146964ba38af215ec5d1856d032613946ff8cf9005a2ab47178085052615f48fe88ab108220f404f828d1bb206c469694df0212395c06f84d8974713946ff8cf9005a2ab471782930b9a18b43bb91fd114a46a4145865a8bb324a445491fc89cb1f7c149864d0f9a1acc7248aad1c5e07942bc81d30afe13946258c73092212c470c94f9145113963ef82930c9a1f343598e49155a38bc27281e503a6176424884ad095e3864a7c8a2a8bb307940e9857f189a12cca6d8a1a852733e473b8aad052617645d1848498370c646d04ba38bb239ac55694cf18352876066849114392a5e0e981db0af603fc0ce81b50a522bf22ecc5d9152e34b43d294e708221bc4a4285bb0d9e1b4472b8da129de0bf43a38dc0952f) (ReplayFast.packedGroup 6 0x15fc21f844d1a3a329406a8a1c8273102404284050afa15ec8f98d0d24ae136410c85bb01be007422691f9194a347469180250922011440b88af292d021e2ad81e503a615fc09c8485299a021c2448587087e113406a85850ab604e424280870a5212242c38505008e07943e685790afa074c2b787db0af615fc6378c6b18c231244b987510676058c54d844d087e07dc08e80d50296289c42284af014a240c7288e111936331442a8591084a009403194990efa236a2c3d4cd0f9a1f6c2bd874f0b0e208c2bc8c750b0638ea2c3c57b1046394a244c1390ab6121404394cd091215e42be857b0b0e25c47344587808e1c8c3198e5289131c6ca66804703ca15e42be81d30af615fc292816302c210fc06a84891cba33547288e210a522872244c57b0afe1c946dc8db71b6214a42488c48810f011c71b8489010e161c39287231b6638a424bc16324b5021ea668e27193207943e685790afa074c2b787db0af615fc3a7875102c6389421f844d1c1a330406a80cd143626345148a27144a125c08e875f0a5a139c043458783ca15e42be81d30afe161c714852518ea38940b080d518b1161ea6685050b0d14ae2718c66891353342c394cd1c4e38dc36080470b8e101c45c848910b622d44178e25193207942bc857d03a615bc2bd844d087e330406a8e0d004a03345128045292e13a4273849700ce28a4513852d0a56021a244c2171ae21c0c24448b98afa15fc2f585e91a964a247064199917246e2064c02d0332032404c4d7f918a126a424c84912b534b62d585a3294933e626084251025333600a8274993b018c04c4c2f8afa15fc2f585e91837351c9448de697db15ec6374b0d8196518a57ec279256d25d62be857f1aa24a2470a49719cba14a4635850718c1215e2be857f1ab64a2471048238a5231ba231c5b523e904e62ad8e2b008e533472a8463005a00946fc8ccb089a04e472f44639ce2011c24494cd1caa38ac0f281d30afe208c6fc8e430272397c226843f01aa118a411c857299a395436086c70b8e38ac20291b91142217431b882290af085c411cd7b0e07176c14893448d8f15f42bf85eb0bd2354c9448e168ab74acc2ad46c5805a027c341c83d2725108e31f867a8273390c04284050afa15fc21186830272385a341ce4303ca15f40e9857b0afe4a242218d5301aa332c10a8043049a538c01280cd00d2289c41384c11025108e72181e50af215f40e98c6309c6385c22180d50846332a319c52903ca15e40e9857b0afe312463586330b0612442578e1529f2289a319c57b0afa3184023857f1c7e138c708928908863534662824d16d5161e0f285790afa074c7138e291c5638942c18c6309c6383422180d508463302231cccb08c6385a2c2ce3b198e118c709455ba99e074c0ed857b1a52347c0da8d250a522bf468f8d29299e349429485790af6068468b8c6b0aaa31c43d3848889cb245c305449581de0bda249c291268d109e2ef82938066088a12ed423272a47f2043c1f710b2109a023c0872566011a09ec4e309220972061c50d27d1011e67c80471cc2030c6ec82930af215f40e981db1a5a06cc0cd813c84bb15f42bf8c46808f011c6ff81e503a615fc226843f199a392470c825d1cd611ec67c80d51c5e118e0668491143509762a680471bfe39242268ccd018637640f281d303b633e40dc80d5019a06844d440c3810e097473580c32a2d108e0668a288187021c0238dff299e395c14985790afa030c7308141199a110c70c84e31c92160c631425d808e37fc04394cf1cae0a4c2bc857d0af615fc3d4856d036211ec6968e491c5e030c7308141199a110c70c813989c6124462340c3808e37fc0438293026a15e42be844d0a4a33343a3813f1b81011e04380c3008e00bca8b40c3810e0a4c2bc857d03a6076c2e185cd1cee030c67c94c51bb204e436886f3290a1d1c73581b91cc2068409ecafb0a122bfa09ccdd91b4247d41808d2c818737040618da105fa0beca7e8d2c8187021c149813503a6076c36886f5290a1e9c6ec81b929e1011e04394cf1cae0a4c09a8703027246e4450825d0846386404385790afa0a4c09a85250e8e141446a94cf1cae101c2bd857f008e31244b98c610996029c21286c7102604f40618087299e395c2bd857d18c2139c149811d0afe31240fb8c9d0ade21647248427892a161c4ad413d852615ec2be8c61023a07dc64e87cd03a615bc061885912164a0c8ec8c308187020467c4047827246e4450825d0846386404394cf1cae011c061825d29aa0a4c0fb88d5115a021ca678e57080e32742b78e2f2a1235fc10b80a7027a13242d286bf0d920f7c6d084270d8e012442b44278afa15342a7855118d22bec9ad82f701de53b209ec407097e04f2023c1392372228412e84231c32021c28294cf1cae101c2bf896f1c92011c40984271c5e54246bf808319f1109e0428cf8808f021ca678e570afe15f462384e7097e0a4c08e896f03ee101c64e856f008e109c42e80c310b2072448588f308c614a43168e6b0b1a39dc3f687a518a1118e3af8c9d0ade38bc29b95090b0e35fc3198910818714b40618e6a8847021c2bc857d052604d429287471b8207843ed857f2512111c6aa8337199a3924124813f0086518c69684af228e306c5f6425d810e15e42be8293026a14943a38dc1299e)) (q (ReplayFast.packedGroup 6 0x22948d491c28c63011c69786850b8e18c2370c4892a151a16342802d0dc11a1602380070d0a46e4370d21b1c091a1690d88a3122e22ac41e8d2f006e1304a848d830af615fc70286850c221c6c3708e7f0bbe4d1c37982790b7a508c23c8193003e045a370c71b0ebe1c9473284971b851a1645094cd1cb6101ca848d83042e13042bd857f256639fc360885d0c4e11e400d801f115620f445088d5115a00dc10d822104f216c4a1191f9032638740878d2d09c639940b0816319a209546e144c18afa15fc2f585e9098504f6455883d288104e6317916d10ba48cc36486c106ee364ca828e0a819338146b6862f2385021e2bc857b0ada064c04f40498362057c089400981de043a003c049010e04e4016800729ae120402381e503a637bc06c86ab0c69001e012802d008e1f7c3e686b50012001c702844d19a1001ea66802d004a011c3ef87cd0d6a00240648007004a07940e9844d01b2130466240c99be611346634009804a00b4a66813d0012389c6f98cc70886384c8b28e3a801307940e98007019203642608e3e800f171401680090006001c2be8deb185e18b4352828b238624848b8885d08d612fc63240c98d0a074c0f280d90b8a009400085790afa18b42608cc50d4a0a2c22191c31c2217a427180c9190913063518634827b38cc7028cd1027a393209cc0470fbe1f343ed84c102721b7c37086b50efa39943a7872318f21aac726477d808e1df422684868efb07940e98cd101a6094c06589c08ebf15f42bf87232472505c2f584c28e070a1c13e8d668dc351ac04341398092021c26086310ebe011c38186e1027238da3afc279050e4d1ca608de08dc31b84381c4812566382a370c085008e172409c8e512372033c9cb41398b921a0c09c4631a56639fa2c3c0cb273113060438049008e1f7c3e6864d0d6a161ca6686310dc21a9426046e1a5663972260c62d010a10142e285790afa15ec14591c3124224a48d49171107611a4235949b013e033c0c9856d0eee25e463284bf098233e48c9881b0bc600f48fc8e108c634acc71b45878fbe1f3432686b5008e012404385870c621a1635281e503a6389432dc0d90c6b033c5154631808e1714a6686310c6a00e42f082208c6b18b420287df0f9a193435a80470b8a46e46f98c2f0d821a948e1892112f22172318c62d010a16162bc857b1156229441e85848b0f2bf404344e589ca228a2c2d1a9013e196c0c989648ab700c492e81148a5f17ac021824d045d04f6a668e5b0886113470e813d1cc9130e70e92891aad12260d885790af64a5a212c63f04e904e62bc857b0f4a15b40c9809f284602142498d70823f1b44a4240879a3e021c69184911a46011c3ef81e50f9a074c2bf8a1e8193248449188ad122e0f7c283860a810f347c02480471a3a021c0648d1b023e1204697411f8afe15f49448d0708863294021824d004a4c846928215010a101431985c50c5a047c48a916b1a45047e40984c310b903260248d1f1a3a021402385c9005a46e409c8d2f0c5a047c3bb80c8827300b42e491b91146245c455883d0afe15f49448d070c6615e42bd82470c1e04e42b681930132348c25984b1189504e62e4802d2372228c48b86330afe15f49448d07048e184438d87a51a6a1c8c693844724b6348c6528135019a536208fc8a52352172431686a50ca5032668f80470afe15f468e92891a0e0854319802d0b9246e4454840510b61afc45291a91146245c35286530c161b8438d92191a69021e68e81d303b603240d981391a36011c0438ca5088e014c21291f91a6a16c42dd87a90de9021e01685c90afe15f468e92891a0e085404284050c66324c2b7824d0086021c8dc8d351142228ca67916122e2204c48b8d25046211ac08f80e90c22183ca3086350fe21a12064cd1d0192346c09cc443194a011c3ef81e50f9a074c2bd84811a46035469786b3019a1a8c51c40c9808e032404285c9005a46e4450917108d618b409c8d2e884b021401680470b92349c8dc88a122e2119c45189170c661f342bc87db0af61b7c391874f0c16322c2568d228273349c02387cd0af21f6c2bd856d0f4a34d43a7872318dd03262bf857d1a3a4a2468380850c66324c2bc856f0af6111c6528025084a346c04385c9237234d445091710ada11ac3d28488810f171c021824d004a02148dc88a11156228c8b091711062245c118822f08d6119c03486110c1e1c0405586810c6a0334390932309390126023857d03a6076c2b7857f0ab6021c6948d1f192606d469a8405010a171c09c8d1b005a46e445088ab114645848b88831107a245c2c285050c66012423585ad0c6218d42978d1d2512111c6838ca5008603241268813247201ac118811f0e3a1c943908849029514be69a8d291a36171c01691b9114245c404281d303b606d4282804908ce124469140498c66171c01691b9114e24b445088ad080a324c2be856f0af614a42978d25081e47cc68682190d86161c38e872110ba18c4230891111c61c0c27684f1009210b2381c5790afa15fc62a855115e918ce2be857f0bd617a468392891a39161e36186e70f021e1469794c51a2d161669a8d29008e1f342bc87db0b0904e669a80470f9a15e43ed81390b0b349c3a7872317da31d42a88b02827304e46928529084912263168d2e884b348c0f281d30af6) (q (ReplayFast.packedGroup 6 0x132c084817912b218143038c790bbe087413c86710caa13024acc06f00d607b4020803f242613ca4aac601019217a42f5877f00be03fc930813f0bd217ac4aa885704aa25d490d8c2f0052236c2ce85a70b5215e42bd857f299e496c411871b01c646e454e8a8f1536228445588a3014e21044188917021201ac30a81790aa201043fb918292ab180418580c8926b180406448db8afa15fc64b9289192922d66a480512929214e6e592891a8921266ca92891a75208e2be857f1a9e4a24709481ba3f200f403547858afa15fc65f9289194d1dfe2be857f1b624a2469f477d8afa15fca614779a2c2209a381c5d72889125e3a384968a57347ca848d088507522c22940c98192001c66b92b31a06011c3bc8ce90bd21df43818cff0b8a533467887cd0afa1f6c14181b1274e1d3c67987230a550a0e67f8d030f0a532ca668cf1080e1f543e68ce10f5e0a0c66d950919d618b4144897d23251de63be870319fe011c3bc857f0afa4a2466c85c5299a33c420394cb0efe24d43c286e70e361c8c24b8cf28f0b15e42bd87770f0615b40d88ce08eff17ac10a85c510ba18c43168cdb2a1233aa3beccdf0e0633fc02387df0f9a1f6c12886b50d4a4acc3a88d030e4a2dfa381d4bd0902339a318c2170b8a50ea064c7d50f9a032431895110c620324003870319ea33fc3c08779a566340a3afc2f5072d1c0e0648007008e1f7c3e686b518f61a9467f46fb82964b4c1f746e194860b245c04631800e335a064c00719de001c66b85db0fbe1f543e694c1019218fc14884930f621aec33d40c9a982011c3ef87d503ca1f340e981db072a33d466d8ce10f6e036435d83fd0d560324a828cdd145630d41bc82c1177d03260e981db037233843ea87cd0f62340c3c2941e800f011c2bd857f000e5424064847f0c7a11f423c807d0c621bec3708d7b1ada53049d28d671156068441e8703013d1bee02387df03ca1f342bc81d303b615ec0168df91bde036435d94c1019e1aac51c8a3b037215444d746e18af615fc31e847900fa11f423f80470dc2390c6f794c1274a3744455883d0d3d1b8623e847f2a12011c37093a5115620f4067944129821c0a370c1d303b637e4a608dc903720a040d080cf008e07940e986e101b22672370c1e503a619cc06c86ab135d1a7e14081a1013d18c66848d231a361724301c02d237222ac41e827d0b0b033ca2040c9800e011c31880c90b0a03243018d27000e542468486311a521a7c69a877d28da346c494844d1076348c4998ca48d3f011c31880c9000e542468486031a4e1f7c0f287cd03a61a7c68d844d0d66348c65280d50d460334515469f8bbe18bc14286330b8a1a7a2c2d5091a1217142c24603800e54240648d09008e18c42e286030b0b11ec68d802d0b09180e0648d290c620324301469f805a1d7c89c86bf2841180e02387df0f9a15e43598d230d46160c63941398aa6155463540c9808e18c42e280072a12486c06494cd0df61de402380070c62486c06486fb0272180c2e2802d2372228c48b88a7125a54243708d870e461b9c34f85a30c9e182a34fc5c5005a46e445291a9006e54246ba90d72859180e02386310b8a00b4003921b019204e48dc88a5235222ac41e88a122da100437d85050a9a54243e6856f0fb615ec10b8083050a18bc37086032466026c89c94230cae21743a783dd06ee25540bb83a903da1a7c35085e7034a214c4ad46fba99a1714a8485ab0d7e1dfc01691b9114245b437d86c10d921b846d38d8701de472491946fb8b8a00b48dc88a5235254246bb8285285a38ea09cd4cd2a1204e43bf881b0df635da40dd5090d821b8437d8d868eff53343ea81db1be61b043648e0b1b2612241ca9504827353342e2950902721de66b68c2f1be6085c142862f080e471c6f741398b8a542401686fb1af204e438d925b026a05840b191b91956358c455872504aa20c46c3944b00d6177c3798d6f007a2e8a37dc02d0b8a16168dc862f050a020c01685848273171409c86e11b0d1a169c69238827310042bc857b082e229c49686e70eee1e0c2b681b11acd032690d80470b8a542434280c91af635b420094cd1aee105c453892d0df61b0409c46fbaa124acc6c341398f021b9a064c285042e486c02385c52a12533437d87790efe37cc2038139124203223bfc0472436533437d87790b8a1d7c35f92b31cba1b2420d8da706ee12523bcc0470bd617a495988568ebf100431782170ebd1bee31782170b8a1bec200877d0d8e3954360875fa57e105a37dc62f050a085c2e28df3185e1d7c6fc4685a436011c2e295090d0a533495986fb1ada37cc6178df91c16085c142862f0ebf101c3c086c123251bee2e2950908be00b48dc88ab114a20f48d486fb1af6361c3928d6302c60a2c2bd857f12b2189c23c807d003e027c0c9922c8df700b4142881b0ebe18bc1428083005a17142bc856f0af615fc89c860323721dfc3bc86fb114222ac452916d107a46a4919825f28465104a16865707ba154c2aa80a30d3e315c99193508ebf1d7c738481b850a00b4a66877d1caa1b043014685aa12011c34287231af237dc72f877d8802543ca36475f8c5e1c6c2e291390c061ddc35f92188d0b011ca8492b30d09180e31782170b8a10048dc88a1114a21748d486030cad1a162e28e0b1b0e00b48dc82850c5e) (ReplayFast.packedGroup 6 0xcfc2918a7681ab00446a38601098217248dc84c3115621042bc857b09be04240c980d5053e15b46a944df810e356c05480111a8e180426085c92372228c48b80071aa204d492d871b0e8e505c1ab8d3e853f1ddc0088d470c0213042e491b91142021c6ad88a5235203546a9829f0f521e946a58d451aae0ed48bb40d5810e03546ad4087815200446a38601098217248dc88a52352229c49688ab1062228446a84611a9e130c0038d510af215f436084cb06160c340438d3f1a8a1ddc26f86e71a961c6c29485251aa604d40b387ab194e355ca25862d0c12194a043c06108c2353c0088d470b921b0430084c12372228446a84c30996228c48b88ab107a21040038d510af215ec1868d4509be352c2948d530ada064c0848cd9026a021404c925b010e1c6c168860a89bf02a40088d470c0213042e491b91142100c030857b0afe542469b82170c6221746ab86270bb60a549e9847888cb0e0414783d6853f02a420180612a1211fc69b86311aad03560088d470c0213042e491b9115620f445088d522e211846a7854d098615ec2bf8cd9033a03542eb829f1a96542431e8d3708f2508c00a827904450a7e29494a9287d035666c8d570916542414f8d36802311846a784c3000e3544054857b0afe11346538d4d004e03546a58491002231242e285291aae12046a940d59a9a329c07f81e503a6076c23d8d53036a336406a819d29f50046022840300c215f42bd857f092225bc6238c49292e12fc45b88af002211942d744618afa15ec23044c38afa15ec07180e11a9e532469d44c1805e0322003c00701521084300850508a5118620791f3299e34ec1828d5a800f001c6a580a908c213046a9446188c212046ab44618c02001c6a580a90afa193423094cf1a9e53842718d4d0d463192230c0a90a0a1f343ed857f0c021d3c2308c4f09223532003c0a90a0a1084300800708f6114a003c60119b2001c07f8d530af2074c0ed8cd9036a06746a6858315fd13062bc857f1a9a12442c18c4a88c3356c3918d508833177ca3d417b84f249ba080c027288502a60bd85c90a62171c42b85c5098618040648101015212043be847d1c2e3834a678a97104505ee90d817b0c0204042988459080204043c284191146245c03085790afa1184292871b04a648e2230c40102021e1420c88a3122e22ac420817b0c020324260802700c204d4084846110ae0c3426f94c5146a130a230c601019211843be819b033a137c90b8e1682f7180408087852642208c203817b10ae177c2998013007647e429885bb0832228c48b845d08c21bca299c17b2822215a230c1010f0a018438d8747247209543bf40a98afe15f494480ff0f0a1f7c0f087cd0af2074c21f897502d635340a08a9d0b0602a46a984810d6505ee990882302021e14129840b02f6180406484c102021e1401388db0ade101c230871b0e461c744ba925b026a10fc2988419114222ac46a884110621324265810902f22562230c40b02f61b7c2bf857d251204043c280610f9a1f6c30084610e9e184448e88a9083210fc298446180c218442bf8c4f0af231d42bd8c6f12f604043c28061122a247448d885d115224b423084190dce352c298854f08f6354a261c57d0afe130a298c57d0afe306a296c0ef022d130607180e10982208c36d865489bf15f42bf8852898315f42bd80df01c6137c411424181fe03220bdc57d0af61b04361882323e61952080c101026f16c497141018c02040432a81370efe0324a09830b10ad040649a9413060a215a030c6010bc617ac2f480610f0a536c08080c8826f536c45a41018bd617a403087850bc64b8ca0985b510ae0c2c18683050efe040432a406184a601842f485eb0b4e16a42f181370caa05ec6a491f9002600f449a8027060a050418080e110ae206c6a285df104e088c409828f0efa020c69b417b80c218042bf857d2512141402f921b08b104de030850500be17a42f581e10f9a074c3ed8601026e1dfc0b88757028a1cac550413b803a0bd209bc0610a0a017c2f485eb03c21f340e987db0c0224d407f814102d604dc42b874f0e462a8209bc0610a0a017c0e981e1126a03fc0b585eb0bd205043688137073203fc0e981db0efa06cc0cd8a46826f17ac2f4923b104624d407180610282009c2d385a90bc615f42bf8101251247e440d8d45007a0074413877d10260bdc04183811a6d04063ef81e51a92372c19282f505e600741c087b70481018630080c90bd217ac303885712aa486c617802911b6179c2ce85a50bc6168c2b783052372228445588a511aa210441891a90caa48ec411806101c6132408484cb02f2256430281010026088410d85db04f2195c2604101a3f252546a440618bd617a43038857060a195491d8823243630bc014859d2372228446a85a50202132c09d85e90bd6486c617860710ae040431988db026e15bc2f385a5005216748dc88a111aa0c1432a923b1046132427988e510b2238445189170bca169c2d4852d02f614c429986c7102622e4487847f00c21c8426086a10c2919562be857f109118ce014859d237222842f485eb0b4e16a401f881300fe1df2303c5e90bd625d44aa84970c661d1c90d8c2f0052236c2f3859d0b4a168c2bc857d0ade533c378852510461ddc09a80e32372228445588a511aa210441891a90992))))) (q (q (q (ReplayFast.packedGroup 6 0x16c43f08d2d01a61a44058869a81431c04399409d8142000c04e4cc1859a0b245ae4b9d965633ac16a91ff1739326e64d89d305aa26d264dc2d705b22c824e8c7d30f961ebc2ea89d105160a247af49d18baa27444978cff19820b5464d4cff974e2e4e35390f293a317543e583fd041a33fc66089d11726086c0198d370f0633ac5d84d37a0b609147874cff8baa440c2ea85e121d61f2c1fe820d1a6e41bc637902f043600cc7af8ef5048a33fa69bd2b71fa24664455883d005e086c0198f5f1dea032ca204ceb96560b5c4f0492f8baa2e645ce86a721e61e0c89643b18bbe0ec2356c6ad0e6625044974c9381620aa21d8c2f90762175495b9137061a3fd21d8c5d522010be62ef83b105f2324c30087d90f961d4413f82890d4a0fe4675825116ba2dfc1a4835f0e4a2d1c5319073024e31bc19b4ceb85120a2c7a74c938bbe324a64dc3af1761324e35287cb07f22e6430087d30fb21ebc3a88bb1175e324c5cbc6e506aa42f21d8c5df172e0be464d827b0fa61f2c3d783f919d60ec41288d3b18de41a2675c7cb0fa61ebc1fc82cf059633aa64dc6010fb21f2c3a883f9220a42ec392825116fe0b3c5af4b9785f218043ec87cb0bbe1d443e987af07f234dc5cb8c9b1a7234ee1238251204534e65908b2707da1aac8694c9b8bbe18043ec87cb0ea234dc3e987af0b6e31bc1ca818b030e326c12882531dca00cc9b14b97972e34e430482d5173534e65908b2b073e2c7a69bd10521761c941288b289a5b072c0eb80d29a5300a4021852f1a4b1de40344cff819626d267cc201036533ae1db8b6099831f2c59583af0772330264dcb2b19d62c7c0e5818307fa326a675c39f0752330659092911569325e2d1942885f30be466086ab0fa61f2c2ef87af192e0a245938b971762091c1298b9319d5325e67c828b19fe325c1238f24992f0a2c2f085c3235e325a67fcc6f1e7133e63558b2704a646bc06b8e8919b7033c4ee4cc18d561f4c3e585df0f5e330467c8cda87632e041d88b5c99b71f4c3e585df0f5e2c9c5cb824704a6336c5c9c5b50b661f4c6378b93072a0c9407b82f499831aac6608b6e992f3d6c7928c971d1133e61db83b507562c5c9488c4499e300b4677d1b12371324e3e987cb0bbe1ebc6494c978bd6325a637c5b30b6231ba675c783235e3afa66dd1af1d793316788830d1d51330612991af1ded326e5958ab507662c8209dc3250276525264cc2d31731324e5d88b97075e0ee45cc914f159d2e5e5d88b9719260e7c9488b98992f00a464ac965190b010c45088ab11464584418891728fd0be617c8c8505120a1c7be4c859eba0a2c87a42f985f21f4c3e58c85048e413c81586a50bbe1ebc64b4c85964e1a9487a85df225e086c01b830d1fd10be62d985b105f23214637c2a5047a006c13942f98b6616c43e987cb18de2e4c64a82f898df5254009821a97271f4c1c88393054a023c13942f98b661f2c17c8c6f193227445c982a504e127461fe929119260b5c106899d13a20ea44f04b9397261a945d88b97073e2e625c9d0a521020de45c98b969933094c8d78eee98df2c9c5958b1f18de1a9494890f5073e2c8264bcbb10f06414264ac5df0f5d324e56793f117612e4e35282d51726429217cc5b50b620c94a4a801d05f13216642828904f64202642d0f504fe41b2637cab5164e2cac58f86a5075243d262ac5c9271d30be28594528ec30ebc3b04c1b8fa64552437c28510dd16fe38885be8d3f020c34f4bed8b8a50b251ac5c514692e8e2a792c495fb12bc9e446518fd61942426c3a310991dfe2f7877e8cab07c432a45318aa214c257ac5c9254d1d661f28758953700b48dc4a978b9a45da191c5c5237d02e605c832292b30a144ac4a47901a476251cc24d2921289e34684aa943f1c44a034a1d87524fe24bec56327ad25ee0f89338882f100420b4877842e21da478c7fb11e125e601991ec800f001c6aa4975a0fe0a6c82649738396075c06c497187a625be1ec8183072d25962e4893a92b3020c317825e92ab173c8dc4935806e06c408b45bf8b7e456c01084390a01246e8b7811691cb00c40b0811491b71c649df48b98bde17c43f248b7840644ea45ac7010641127621793c70939215e0c2854690a708142ca48498fb21f4c36e927890371dac40d482383aa07340da481b830a133c2b185468f0b190423c477f8c7217442e0477d80ae079a24cc0a5095e1262055c0ab0d0e127a390c72101a2033c74647219e06032c7bb471d8bd608ba363d2b323ea175469c46a1a69a0bda348c57f0166079a32ac5510b19137e28384de8ca723dc46c463395d60414543460787964d72302c6910b8116662ae846d183216640e581cf0a921f4c8b945e7814a12c433f849c8b2f084440785968bcb1f2c3e987ac8bc71ff43a745af8af64eaa2d4c8092965169e05985a5841a0362299c20307f514c60bc81a783e2069a294c349068e2aaa26fc7f327c5130e71b95091b0d13061b1816c897f2da42838b6c88c31b4437740d5a436035214fcb6316da12b45b740d58152504c9fd408791be24f2008cc4d18e612bc51540078c0203240438d5b01aa1afc003871b0bbe1bca003c0111a8e172405484df01aa021c6ad8601098246e4451891708c2353c0038d510afa15eca0b829f18ce12fc637429f83c21f6c3a38d3f066e) (ReplayFast.packedGroup 6 0x515c16682b716613d260998338840f081c30f8f490d6d06a61dc81a89e9319ac1034f378fe61b94498c55512f60ee44984acf959e2b0a78dc10516012b2e0828aca8143046c4228941029e094c0504f0fa4fa10ba781c11d16853a361b28750959f2b3c16489ae975b28ec1648bac98df35541658c6e9cf71fcc5bf478b8f161efc3974e7796fe0b245204e718aba164a735c1cb0a8d398640c814e9cbf15541d98baa978f145446d46ad8fe21ab25ccc11b2635205e0348829102d0e960f883a525b52e2e3fd92dd11e113ce37f84f2927f24dc49f4b1b88ae145c94441bf837e2f1c58d8b9905762e2a103c5db040d396e2848c649caf2c94a334ba98a1a2ea272ac4310d35394e9d4814a9ca303dc0f3497592ea1a9c82c829b211139360c7818709b938fe41780689c77053c8c3872e9c5f168c32b4e2982660cda6bad2050de1354e2f694aa824345fc0904d39839a140264dc0f71aa52c9e0f783b3128506fe5e38b1b164d054610780d8829b05440df814c834b070c0d246518aaa25ec9618650835315544bd91e3035132660828980956b2ad41658d38956b266c1688ab493a3252c4e88b2713ba0af45c54bb1859e326c5938c9913b921363f6884c97374a248f482a894f735d41688a7a8d27481c5d842f98126121a103d1af1736081c34982f89aeb35d41ad8343130935d64fe8341132d1a4e2ea86931c5131be4e482d116fd1a4e3e58b9723b208243ec85df0ea238ec7178c6f0fb21f2c5cb91d904121d4471d8e331296073c712821b002a1a4c1e08d7514821b945214e3b9c7638fc1648a631c930d6c5bf4e3f938e29041b089949c770b4416589c906b62602717ce2f1eae09f48344e339eb20a2c8734e2f851609fc79b4e2981ae0b3a601c54d091929ee601835b068629ea601cc0306822aba4dfc9c7137e389e25689c49c4b452486986a521a1386670c8ee3048e3ac270cc253048a40825d8cbb101b133060fa931693df46b419c494b93de0b4415c82cb136d0b3e660894b059e0b444de4b9ba35e2e6a70ac5610f592f1e5e382cf05720b2c5984bc7978e2d7415a8b389c27017411e4e11a3de01ba706c50d1329220e43d88829bff17ac297885f0c1d30f661484af18791cce1f789470e652e6e06b8b9a9bdf30d44ce8c729bb330d45d58c729ba331e454f850d18e5370637294b10b21360e37293e297372e6c6c182069b431b9463d4d839aea28aa6bbcff905163c7a6bac2c916dd27be6ba89c7056627ba6bac2b705922ce26a9c38305ed2f1e16382b3178d3306660894b138d2e6e17c8b9b040d353e89686a5225d34b63529112973b33ac5ce4cffa24e1a948944ceb8d561a9c7fa4b9d9fd21a947f34b9b85960b441678b5907e233fc4e04b938fd21b943974b918fe607dc2868590971b2e345c8833d17352c865918acd85ae275a564d163045d21be14d886e94cf142c97a499d83fa2e724c1d23128810ec60689462840f2e9c6a785d50bbe0be42da87cb0fb22c843a8820723b22e5c10482030436355400b8037006633ac69689b5130626741ac81051f81081e59083b10d4e353c2ea82f90732326c5c9821b163600dc01980b101a607a4103820114ce0d6c7718fc1020a05045648b9d15992e4e2ea85df0fb21f2c3a88b9294cf295416a8a66971b0d0c1aa8b8c96430be46a78b20959b08041078acc9a9b4abc2c84b218baa177c2da92b70436004c00b803316420fc46a98cff1a9a33ae7878ea70dca0c146758ed307820bda6a6c5b50bbe175410d8017006634b467f89d69a5b0b5c0658f871a5a1b9417b83c116552c8610d8033193635345904d538b6a0fc467f8d5506ca0bd46a98d719da63c3c1828ea69aab4e744ef4d538b6a16c411f82f51a5a032c4da82451a6e3e646a2c305202134b67c38f1b060a3d22590c21b0066005c00987d919360dac6968cff039a08041e88d45067246946498b1b96420b0c16a8b1a96432c8415f8b869a9f0ec43528ba69a9b081c67f4d3b860a3aba1d8c3b10baa34ec2ef913721c6086c01b830b1fe9352e8b7810e9a7717542ef91370b624adc10d8ff5002600cc7c28f0d0196035c69d4d458b621f4c6379495072d34ee4da8245060a4164a4a90ac99ff33fc0ee80d2976302cc34d43b187622e9a5d5d28323a223c25cec7fb268223c2592d24b00d10ec61d891af01ae2c925cbc20d23b12e4e5cd82d516512c962ea85df0fb21f2c3a88b251652326c8ec820904062ad452a811306b604147e143b187620be24e8c9d7058a2e22497cbab0dca2ea21d8c5d50bbe0e642d892b70436004c01983b107e2274411e86a9125d27464e885b10732177c2ea92b70436004c01983b123422c8c592c2d70c12277a4e8c5b10732177c2ea92b70436004c01983b106ca08fc3548b22925f16cc2d8869b16360b144da80b301a51aa6129922687630cec35486ab0f961f6464d83b105860b5458d80b101a607a4103820f07de0dd4592889b0e9e241c282859087632c841298f111d52489c18294951da90be617c83b1125e0a2414585d51ebd24be17c83b113a224ba37ec6fd0b2124be3e583f90fa61f642ef85d50f5e1d444978b9917622ebc5c983ed0f0643925c9c5df172d24be3e58b9d0f96177c2ea8b9307f21e0c87283ed0bbe24ba5c9c5d5172527462ef89d09a730b5c4ce4cff8b66)) (q (ReplayFast.packedGroup 6 0x530e90f81b496632cc416c82c3136d2cc659882c5137952f6086810b07d24a1c0f38181264952ce010928700a20abaa58cb5f13920b645bf54ab87460ebc60454a9824e05a2a52c56710a508162b382050a3e16529e3c5b10b7219ea44ac3cf0cf21ed2190c899112a221444493c70641525e3e987c70d69524630c861f0ec527be09988db232e384c4f754898fa61f1c35c5485824e0dd2a3fc0d5008d14861058521100e45eaa3dc5d10b7218ec8fb86249caf011435285c504a6395a87dcab715860b0c55e4c2d84a2091c80c4c07881643ea574cae9180e0ea46164aed957a2d841d48b4c95c32b8457652db854a4b6aa30c24304a240baa2bc24304a24132a29c027237151462e48a9aa057176c8154955805225528c9c807232538a638c8e289c2717fc7094a1f825a287a4bec76f12f94f3e1e393cea89700bca5b50fb8bee170260fc7f30b192e9660f8c74974329a45d08ba4a05b43ec123902ca88b05640f34e5b9cb631ca618cc3315d6154461852db80a24b6aa21c557287f23dc452543b85760b545e946ad8e02182435645f98bf208ea72dce5b153d2fe608d811d17f150e65318a5b0586295aa1bca5f16e214345b65433a7ce1492a16cec704963ab2a10ce8f04963a0a918c5d50bdd24ce499923112b1505e5ad8b4506922dea5cfcba7173e2e92a03c29b1a514ea65998b5905862dba96dc5f9047934a61268d28a4af01144b04a75869229d2822c4a123b938468ab817098cf24ec0148e1097ff01140218f2897c70114021904496271b6c9d4469b8c861a6a524cb13149129e61a78be29493292496d45298a522ffc1af8a78983f319c2848aa08187030c92b8a9c89db108425e86ff09d92c4e52481f503de293a570cb13073e0ecc5704b13983e0e7458953fd84c6060c1e1839497ff14a45ff4e558bee3952043c087172537063f98dc0a7bb4f5c50c48b5916a4f1e0e1837c988b4f1c16c8c44928f1b949ee89470e61471e08d91c6a7f73d440658edea7f30ee450c53f1a35a4f9a9f4c04b04611bee28586faa7af4f5c4d283a913fd41c61ad90709773499c2e049e39772278a578c3a107462bc29ebc39f0766268a9e4c6ab0d4e44da0fcc6e50fd207e41aa940b128e4f8a9e3cc4505822f7a9dfc1eb020a1a529d5cbc907462eea5e1cbc314314e7649b878897734e7416c8bb88dfb1fcc37f85070df94e8628c93a0a75303ec26e53a5a74a285c1ad8988a74b0d4c1aa8996a73b4e745f44d399a7245ea622cc45058a2f224f1c9f513c627ea4fec9fd28660d7c1a789f493fb285c4cb834713f94e761628bb4893b1fb424e4c3b8796482a5fac3af075a26ca5dcc2c11771278e16189e297b32fd45e982c118692f0e4f982c3148528ce05f93e08e6707bc39949eb978628cc4f54bc397860b141608c3a97872f0c16c8bd8a73327a450682c3145528ce50782c314651cce1d68732946304d45184f3f9e5e0a6c79f5393a3b2073419b538f970e0ce2869c7d30fb2434a9c6d0d51f760c3485a469585ce1a52840c555210139463f087df01e639421bfc37f112931063fc83ee98171fd41f74aed95da302c1d48c40a703046c18e5363822603f29aec5f708794d463198b9ca68b43d49a0c6a521e54ce63e987cb08321eba961d2c3181a0e8457747338fea1cca899c0fb09fd33fe67f86ab0d4e44ca524c1fd03e207dc52453238c8609da990c01f05ed4b262d892c8a62f0c04848508da17a3ed4182908ca5eb1b9455147bba2c61eea573c39b075a0ebc57352dda78e4a0a96dca8903d62bb237dc11d0df54b4e14b839304ed4b262d9869aa58b1734a3152c3875a0e6c57152bf872e0f52957c013002a02fa1c1c0f707060bc2139c64304e54ab622b845d0a3210f294bc519277949f648184bd2591495e2838a98a4970bdc19c523981e2043a5c3c1cd170d486643c8310a2ef1b943f99176a0e314340d24f398dca28ba73bd0711e71163e152858e86270b941894acf86e2476255acab5159d31be6378e768dc31b8416582d11395484e0f783ad07dd481e28c9222a3e707ec2578590a3c716ec2de869aa3a315742a351c9866a0ccc097823c834b1fb4082855503492e1e0ee80d8970b2e141cd8b86a38f0e8406251c383960ff25d4cba9174946fe33786b6a3631fa40f8917ea32714749f95187a55a16328c1d2770e6145fe1dc917e834b07ac2c68903120221148f081a5029545fe2aa86e522ef449c2c6516b929a1e322f7c5ef0c491a5650e83a902ee2142302c6950c09352e3f087df1a9545961a986fb83ea04141d686fa974314245d05163881e102c27d4b9f895a2e7a8adc40f0db617025d4cba914d12b2e5658a688f77456c28047358a3a05ca398c7350f761cc26aac20704392ebe6aa8bae96432c845d3459b8416166a8aac18509b9453e0c281b4926b03bc49a513b8ac2152289cc6e516e5166e28f859aa24f240c4808941126e1cbc3df9240a1af022c13950d38a96075428150ad90324f92840d3810f1d41ce4a089370f171b943c5506d820a2afa834c11d0fda4c6a166c61f0599036e97d80daa05717842ef9120927f24fc3975011a8a21cba0d4c1050351279e10889d38a2a166a166c66b0d6d0ad616682b513a60b1c15989e693a7274c15d89cc856b0b344da89b7056a26f2166c2cd05920b4c15e8b86859b) (ReplayFast.packedGroup 6 0x399c236817b0bae1774243440f9c6205ec20785dd0ba64da2207ce311cce10342b7843a881b103c206840b19a510ee302843b1c061dbc2e0847722e6078c27c87e49ccf3174a9d4e5988da10c467e4433886633f2718cd0118bb317428a917b039a073c9744c5d8b32233a552c5730aea30e41af8aa489b71aac73a418f831e317426d87730725386e1b4820907f537963868517239d13e63e884f91bf925de2188df482f725dc6f28e311ce239647188de512ee05ec3e487c722c6399c2ca81cb039a15242a39267099e386a733cde50aba38c2731c7cb0f9253b221dc5bb0876380a72cc5770aea311c71885991bc938c670485750ae239647188e0912ee15d42b88e629c6338246f2897702f615d42b8840f1c6238242ba85711cb138c67188c629cc737d46314e598862318a71ac43127421f642524e31899e380a70fc1890041386e23985c09c1315dc2b88c4a9c07181425284ab08ee0774a8d85c09bfb075c251854a9beb13f427d81dd0fb212aa6f2c8cf12ee54ec2bb85731bca10c46244de58aee15cc6f281cd039e14043ec84ab189137968bd87c90f961404a718c529b0b129425387d91a6707742814cfd894a129c3e9939e98bb063c989497799fa31740bd8d330aee15cc2b88c4b18d625dc2188ce521a6133c3024d3399fa34062ba857118c533f628a88cf0a2a16642bb8575188d3396252917309ea10ec0eb876f0a95334e86984a48edf1dac3b785c098bb3174236857519a615dc6234cd398ba11b42bb85710a2a312a62ecc5d119d32ee05984aa98bb15cc2b8851518d52fee1a791a717f5314e2bb85731891257646987e4924702cc91f48d38be21c442e048cf8ae615d463048c991f21562457c8af11990666016819908cd22c600780968d67232c45d441d8ae615c42ac417b883a176c3598e0302f615dc2b88ce50baa37f435184b5119e23ac4588df51bfa15dc2b88e030d4612d446488ad119a3794468891d1196248c14594290b4628d42238cba916315d42b894a28d6705ec2da85c311a61acc2ed895d0826228445888d5098922c645088a3115a232c46688b11cb2386c73184f509ae15dc2ba848308da311a458c5770ae23172359c8d302f616d42e185770ae21acc016895d116246e445088a3115a45c446588cd08ce12d435185db1cb2386c7188e630a7213d426b46b38d66234a4aec5750ae21c8c20994e50a1d1ace2e185770ae2176c67e86a30d6612d2233c5770ae6119a469c5c311a615dc2b884131146232c35384b491cf014c22948d38baa176c73a48b1a3724b2c262c5730aea1b0426246b3a9f6104a329c5730aea1b042ab86530989155e2b985710aad12de2b985750d8212dc8fe45578f02155a25bd2cb098910a62ba85710282144461488d511cd05ee2148e090d6634cc2bb8573096e334c6c288c911a645c441e8d01019a05ec2338e3482f711ec737817b12b912de2148e09096e22c446488ad0852382446684431c3d23362bb8575285d22c62148e0918a612de2278e7888531acc69985770aea15c42148e67113e228445388a3115a23ac4658511096e04d40a08cd32a620304019807a88531acc699802f0aee15d42b88e7d237216742e48e79088a114470f8cd30852340445880cd119939f62bb85750ae2228445188ad119612d43558e79088a1144a9a4467810a119a735c19d0ab130a62b9857501c6131a359c6b31c6a30a44648d858aee15c425b80cf1a01317635184b498a715dc2b886ab096930a62bb857322e2119c0428d008d673614704847b0d652ee607880208d6754cc2bb857118a611b43598c4a8813102420e8bb88d6739f46c28e09007239ac2258e790d46147c7358505263a03fc3e185770382071c3de86b3265e4b046148a93100e31741af90108d6748e408880ed0a8e1f1c3e986b3189939ae2c9951f10a616543e392391cd5314e6c28e09007215cc2ba953b18a6164ca8f88530b2a1f2491c81cd09fe3182629d53b0aee15cc2ba95370a2a314aa9bd5331cfa3614704844b1cf21a8ca9d85730aea1454a9b8c80aa7715cc2b88c6aaa73202c2c955379016474aa9accd31c3e10ae022842aaa67361423e8e08aa6315dc2ba803d00a610ac70f4d859b0a3402a97c021021601ea6c2c037019e00b42bb8571096e234c465883d114647f473e936f04f20a44a208d84919b233425b48958ad62252a96c80307f154ae14893d088d718b42355529804a01a2a93d2e32a4b16c497d4b8b83fa2e2aa91c6e90dd61812a90c3e70e1e1f92988c6632621257e0f9806312bd547e1058594aa3b187430b85c0aa371c5428053cb87124f2aa8ccf39145921460bb885126611b5e36b86d30fc9545e38887e50dae140aa89c74526fd54461478118aa1f17d411f514d8fd21d74998914d0f19542e3ae9331229a4902a7ec4bb29f7233445254f98d9a1b2c3f254f78e8a485aa7ac5df0de936fe31186b29b7b2014492470b9b7e36f40f347098e161c242e054f186ce4bf2a77c70d29db10c48e794e383ba12aa8c7d49b231e11a2279c11d0a1613caa70c809172d535e30d94d6a7331fdc9cc54d78c421d8aa6ac43127a94e660fd84b30b214d5632c9355013901be3d581b480db01bc000806c96632cc459c89c705822d725eccbd9273118f631e8478a99b17ec3f254cb901e22da89cd13916e1))) (q (q (ReplayFast.packedGroup 6 0x254452583b902ee1d741be888b110a4ecc444894d10fa22441ee8a690f820a84060896912ce169c547857709f22a7c3f592250cfe1e3c8c586e312b6193c382885d10b6486c41988a111ba0c3c8cc8107020651042648f4523463d9a27cc67323aa0dee96a86b685670a8412c8ad9153e4b8461c42a1854229a41bd8c38854313e41cc82b315461f04150820d12a2292c1de91db14fe542c55044f986f629bc9b08b75153d0dee1598aa30f820a8410689511496476c1dc8aa10dca453453f933306390ace30382b3063b46bc8d042b394be181c53482b314dd0a864a88a4b14ee0a84551880309f22a7c9b08b9707320f0419d8a7f02ee0b9c18e837a89f30a84551860715b229a218fc803159d0a864a88a4b07722fec5348a77041a2544525831f101247fc8ec8a5f077a0cec53f933105ce222c446888510e20a8495c8a6e863f0c7c54f8bfb14d229dc5508bb309f229fa5d9d33317652fee18f8bfa8f83254452585550f82203c54e4c4984f246ba3e0c54d0aaa4b5c54e431f863e3174534431f901a2e5c19d936114ee254452583bd14fe4cc4173831d91162234442887114be0a846248a6e8543089c18e831f038a1f041504c5d9872312634780b1055e203435d92cd234130e653782b314bd30662d885bb0de92fee54f8ad98596297a4a8cad914d2297c16482b3131a25445374ad984060f249a58a9f15b226345f4d2b9176729bc5bac2bf14bd2b6610183c926962a7c568c2d714bd2b261d184f8954f1f4c3ef87cb1172475a552cb1327cd18f6242863d0919246e9ca809c8f8717342e485cf226d1a0e341809c8d8f16e42d9862488d7465c8a943d191b6384c7144379a6be06ca161d2790d6908bea47822e8453338c68282c3045235ac1bc8e010f86256443588611a0a354c6f182291ad60de470087c312b245b449083d10c5e09e4a148dfb089208a46b583791c021f0c4ac886d107651941e882791972327c065809a84530f44114828f1b8d08a623582291a0a0f9c1f48aa51b222a9c59686c712352a9e1808d1888d73414161c245048e32e496a8dfa84530de468287e10f9e0f9c1f1822905760afc11386b917d108a6671946507a209e411482c505820a3c6e38aa51b2211ac494883b013e0b0c68c409f8056066c04f446b86f238041e8827907d20f94a1e8de90c5a0a3c6e381d103b20f8c8b386591c0e1ddc95981b315d908a61e8828f1b8e2a946c8846b07a20a3c6e3822905874acc1818e068453371c1f483e5287a37a41bc8e0119c65194316840507a209e4682821503a207641f383e31a3206cc01580e10336526c419883d102624ac114865705862b62235c3791c02172c2e28e071bf6509c6c892d507d20f94a1e8de906f238046719465080a0f4413c8d05042a32e464f8043293620cc8b8881308d603a407085271be234f468c43d186f20f941e89243090d0f461bc8e011ad61f0c13f83e917110de61f283e907c60f441bc932d1ad61f0c13d8b8486f30f441488d6b0f860de46c88aa5a84e51c4703830d1a310de667183991a0a0f940e881d907ce0fa41bc8bb3063236b43638d190366066c56843d19b8e0a546e383e503a207641f194c100df0f4c03783d092370c646d647c39a0a0a6c6b5465ba2de00c448d8115035a466a073ce4301ce011c35587df0f9a1aec0f281d30cb633d2073ce4319ea033c0738df9005a2a94455883d112e1f0a552c0e71bf233d451bc02d082927569ca8414919f00dc8f640e79c861f7c0f287cd03a6039c23e8cf51cda036435c80cf0d4e28aa073ce2b0882385c721849103ca074c2bf8cf501b2113c0738cca916b085c0418812912f09e408c488f8196395a3e1c09b288202146bd95091c551ef69cb893a8ddb12444ea45998fde0d544a1889920e6225a0c4c18901f91656564825e8adf298c0828ac289f30d0c173875d0dca13e490c455f901a1ad227cc881111222d20e0c55503e24eea0bdc17b09f207042bb85750a2a311a0bdc4f902f61664376855d0abe17742ca85930396201ca15856e8ddb070462946cb8d9e488a2ccc1c10aee15cc624817b0b32175c246855d09f116660e085770aea1664623817b0d961b3c36684f909fe07548e8459989f216642afc8010abe164a2ccc17b09f21bb44038e708adf151c3e38592831b063470f44f98382382226dc3c9269511de0ff816a881b50fc2ac41c7911e1e320e0c1c1081a398c0e38d00887720143ff86ec83830704206817b0e8230643d086f0838f16640e0c40d038e203c0e084f90876145428f8aa4887710340e3880f038213e42b985751cc630e41ae8b74881f08341fb41c7881a13e40e085730ae215d463f833b0f961f2421893a1081e2a9c5898bfa838313e420687cb0f9205ec36f87c30ae607040e387bd0aea15c421d8c7f0862398c9d084ab0a0a2a9c0598e3b01a228da21dc575081a202c2b9847719021a9c0bd843b0bae174c26d443b881a200427c871b08761bb40bd44f9881a13e42b985750ae231fc4038c8289f311dc20687cb02f615cc2b88c8b0e8253ba23bc40d0a2a398a21dc43b119e10340bd86cf0f961f24218840e887705ec367840d0f961f1c23684a51bfa45ca207cd33095510360bd8e31081a1b3c20784311b09103e62e85730ae211b4635440d9c62399c206840f087618142368ce48877) (ReplayFast.packedGroup 6 0x112422394c70d6e1aac568902320ba414c1b98f9b005e46e4455883d061a40c41478f330b0a401a568c9830d56091c682825104c24b8c2ef85c3235e09e42248447298e1adc20988a3114a245c8d4942928f219642d1860b17720a3c5868ad1005a1a0c3c1926b204a0dcc82a4bb9a0121c8c8014ad1848e40cc391902c9307098497185df0b8646bc13c8449298e260c82d9059209a1a9c20988a5235251e432c90050f060a3c817498384c24b8c2ef85c3235e1124a638243130644ac89690d11772057c5684bb98892260c722824321a24b8c2ef912d298e44ac13085c30b6246bc223803300a601ec5508ad19fce00bc8dc88a122da2b4418690f295a30a3c7bd888520fd2a862058c389307090c13092e30bbe16cc2e185b1235e09e4224803300a6102c4c18aa10d4e104c45088a3114a235446591a90cb2195ca3c85ab22d218b4616815f00f62b440788bb8985b1a9c83390e5051e1e0c6164ad1a5c616c401984470892014c205807b01822ee425c80df01da03ac077848f17f610f456890d895434b8c2d88033298e111c224805308162a84739815f00f630e65dc80f101da03ac0778bfb97f60dc41ba886b041a1a4421e4983a5c6170c1308449298e014c01991af0b6216cc2ef89831fea00bc8dc88ab107a44dc61c830d220130e613c828f1f0a1614844498384f2102c3538413114222ac45188a511aa20f446591a928f2196432b85ab0c5a260c616828f1e8241f4067802d013612e4007807d091e008421e847909c213442649084985b102c83790ef01263d7c01080cf01be12e4247843d08f2138426884c921f1260e13c87831fee3e1c432c0cf03360272130d2e3235e11242238443298e1adc114886504c2090c12390c32222446488e86a706e63f644c1830d21d5260e88e911104f20a3c7b49079019e00ac4c1888484c3110c9718865045216d42d891af0892111c01994c70d6e014c2059039207a40fc82086a7185a0dcc7c78c5d0042098417b8c3884c301f413c837704d23ff4317826122da24845f64c5d9f1e40f439186a718f23174182830d201a409c079828f17d23c9c21e80cf259e28ac2d38b7498bb03ec61cc30520190dce97185b10066111c029840b02be01ec5dc80f101da03ac07783731ba22fee5f4843d0d2208341b5870f06712fa638684fe977348b4057923e90cb177c432824720852ece3919042961b091c5868f2e96eb50ec5e082bf186918fe31f82bd0576283231fcbc105a627a21b9c17323264fcc1b987c9067109c631f8270961b1c8c1238f3495bf073c157420b841645ea56cce0d1475134e80f829b20c904b62058437025a13fc26985c095a313842644acf8b9217ac6774aa3848e4072550d0e3048e408a54cc8a3114a245c8d48c970c1d1a0e2e480cf0d052a1e06d8a8695271f243ec86ba884b014c205935f19f20de40ff807a84e31094138808b055d2a3e0678a77805a020c04d8833107a45b4455825f0b3e46e2534ce1322a64b3c8d39288943b12bc54949d3a35a469a279c50706c2047485684f292d71a349ae496981620aba28dc1290e1a146c27f4967824e1972435c7191e911a16342896490c314e4589460d841252a2235c3a305ce4f149f793b285bb11ac94441918a820642116c2470d4a0a2c2f585c5110a0a6c4358861122e21cc116860d06920b72447c025111d257614c895892b70a6c59949518d9e253629c84dc91bb1c3ca7848919012386a446d3f1234d222e2d985bd0de9221614d895890e3066c5738af115bd01be1f281d103b20f8c14a806e8fd71b3c37a452f853614ba3e0c5391a791e3e0218b0c8e0b0f2c1fe46fd8afa4d4a37cc3cb26951b8e058815089b7080c26d468b86ea469a33fd3cf07261db437a464f8bae540227cc031177112760e881df02d50a8621793670a6d036e06d898d14be0a841648a688543127454f82a11542188c1508aa1093a2a7c06d898d101219cc52f92a1057a29ba159cad113190a8606d898d054229a41648a5e8543036c4c682b305422a8c401849d153e19c49048a9d09f212bc8c28a8e89f3254452582b305422a8c401849d153e482454e831d06764d2c0e981cf0ce2297c06d898d03da0f8c4b5864f14de4a8430086fd09f22a62327c0db057a263227cc6710d1e4a843db82672922187c4ae449d94be036c16b898c863b20341fc42a18fd21ddc1598a5f0e36254452580db131a07b41ac92f507721bc485e8371063a2a742aa917f054214140618a7f0e3204cc8e788db26662a3c2108a6f014a12bc343849c863b4824159ca5f07960ef45518a7f0dca0d643ae82a1153a0ffc1cc8a5f07e20d643f482b32482254c4a0831d06fb14140b9431d8e624f8c3048a9913a62a7a159c54d26390a865648a770fd2254452580db131a07b42c0917f109a141406184af0e3204cc8e78a8e84b71da49054103879654b206dd2b902062a841598a690c0e2a8c3f487c1041a25445258be9153e20349b08b9707320ef419d86e506e229fc3ae924112a625344a08889143a0b9412d86010d761f6434580db271d096e39687310df21bfc28289ef1531041e8d780d68207040c5518607063a040c551860714d20a8412c820d14de096c53f83c1248e49ec927818706ca0bd42da821c8207202410682b314d247fc1de91db23b229fc19d8a7705ce)) (q (ReplayFast.packedGroup 6 0xcc0a7807b06c6454c212437f80a600cc0a7807b02b2057c1918443088e4b3c14b92e30b6216d421e837f02e60d8c99983c90796454c17980010552075c43d80fc86ff014c19192cf25c616c421e91f90b6600cc0a7807b02b20594a098443088e0dfc15587cb0b110dfe967840b05ba121c1bf802109a211e21bfc3e9016a02440f3414f8646504c223844900f216bc8a9832b2572053c97287cb0e9e0dd20a7d1af0b5e4b6c19180330886111c029840b04ce09949d1814f25121dd416e414f80660c8c02985af25b6102c9d191e70bfe1af44b982f9129e096405880d9041e08040f4915325720cac03c94130892111c210805f08624d8c25e80f106761adc1ba85e30e9e21c43f392c3123a053c5588a8115160dfc909414f829e323c08288511fa61e047ea414f829e3224082855510a1053e08e8509029e2064277491d961e29445778b09023a1424660485190a2305c60e891d150128ce89e9344923b14240d24871973a24746168871227a43ca48ec6ab0d4a44bc18290a48b5f0c8c05880792826111c2248c93055e0be43ec87cb0e9e47fc1ba4323a5c6384c000801f04c200cc22486b7088e014c20585b10b6a47e4191807b166227448ab81650b520d8c21285af123a0ff41de83cb11a32344491491d8d6e2cc41f1801f0f921f1c40183f30722248c48e8431146613fa491cb8116a62dfc5648b46923b1adc598817319fe246448e850716a22df45648b44923b2cd416289c292332cec16289c891a32ccc16289c08b5f03dc17983bd07fa1f1c1ca43238b62384c130803308921adc223805300f216bca1c836b06460f9c87d8aa116de231e0828b9c8b5f16bc8d7477589a24c0a2d7c07900a6384c00094130886111c22484250b5e0fcc14b45af8c0e08342d886b7116e0ff41de87750b5e10f4461c70d0e320dc23bac8c701b2080410681bf07aa0a5a2d7c17307c6007c00b86b708161d3c9b58775118e16bc2fd47758b6247e42da85b3087a4b2427f87e509a21dd2212d2e30b6616c48d78001003e111c029828f084a2e1c4b991ff2572083406c80b30f921f1c21e913325a51096223817307c6014c8fc8001003e005c221840b00f6455c0af8165266e4a3c21287c90f96230c13b818703ce02fc463c4a3090d230e15791e909fe21ee26885fb8ada1232191c44704c2112435b800106464b8c2d985b1235e504c00f801700a6102c2fd828f04ee1094980952e8bf7112435b8261088e014c2fd87c90f960aac598807912460dac4f7843c8bf7014c22384490b1201e4491837506d610f438c874e8b13000400f801708921adc130844700a6102c03d8b3122ae0aac96787d9087a1d3c27f836d01f621aa191d2e30b6246bc1e1832325220f0c1f280530816005c9af801f052e109413180f101d603bc9928bfb16610c8e00b913f01de109218dc80329250be614791ae815701e453140018002162443d86a50816014c019802108921adc13084430842500c17c807b090e123406c815108be024c238854d041a2de41548b6716ba2ce496e80aa85f3110c20580530066008443d85890d4a112435b82610646500c000844700f20be44e382a9019e3cfc59c40018b12000443d831b0b921a9413088c286e717ec386843c863721ec2c480010d4a172422486b704c20c6c13094130e461cac35285c91a0a40948d7837304f23e7454c889e864721ec22388c70646412c391941320a10c8e43d85890d4a0c8a17cc44305f1231e43d85890d4a098400085c90c2a2474454887b00021f162e484128b1321ec00085c904c2111c2c4904f225217ac4638611123a22a43e248c78e46504c89747c58b922a6c7be458990f600042e48261088e1aac2c490530f8a230ea3a86148f8b1c8ca09905c8b1321ec3558323800209842e4831b8bd652b2000c44300a6102c0008323063641ea191c4430002410414d887b22261aac22486b704c2014c205803300422b4459c40019892000218dc03305f20082000c31b10f6098435285c5187217ac30789192352110c2238053081600cc0008021221e024c191910a8637098443d86a5187217142f5860f122a45b48b0831b0886111c000907686370a6c317871d0016097a000c87b04c21a9461c844300a61084205803300421a942e285eb0c1e24648d4891522da00047b2888520ea024c8de9108800301f417c86a50b8a17ac307891923520c8c48f8875123a234441d891522c22fb40bd862b0c5218bc79d8d69019e196425c809b09760b7c171809d015600042c483b3118e230c118889d0f8a0c6c4784c398b8a110c2238053081640e481e8033004230e430a891923520c8c81b80931ffa18bc5f64c398e46504c8214c2d9f0a1a9c7bd4b0da68e1d524bac3cb266d21ee224887b0816014c019802104c2110c56882f912ea2cca568d287055e0aa41328d549307105c016939690f7112435b84b584c22dba24fc43d0b7211e2053c8a52352228c4658917114210040bd86570cb20c8c2d185ad0c5618a430587290e3e1f144ab88c310f624dc18a83110f1a00bc0708583096a029c24f4585851246d2130c449088e531c35b91af25c609e42e185df04c2260c12882471a0a16148279051203a412c35283730e463e5401791b91146229448b91a91c5e182a2c2c983048e3414128826125c6177c2e191af04f2) (q (ReplayFast.packedGroup 6 0x1b3c72692509c4f12c47134f458ece1eba7a0c7d90f961d4279fc3cf03753cee01c925e9e1f17d42e9873f231a53e473ec6470b8139e62ef8615a81a540a309c6150b3a184a73ac28f24dd39c601394808e3b17dca66420fa2c21c7440982992905006600c820e8ccf006433342c380320b0a737c019276d13e600c84f88edf00643b748d38032234a0c6c01903190de600c83789cdb0064a594e6780324d7a730c01929ad1c2600c87089caf0064a5e4e4f80324c52725c0192a45392600c94909c8f00649884e1180323842302c0190c09212600c88488eff00643bf4e4580324e8a057c019015d390e00c93248d2f006434b4c1b8032306a720c019270938f600c928c9c77006493c49638032258a71cc01923f51d8e00c87629c6300648ac4e2f8032455a010c0190041170600c85c09c570ecc59393270f21388e35394b69c3f1e0432c4c2d900a30b270dc5cd12c1105620a848f1245371e6e384868e1b188c3868517295d385e3e986ba9b9f07c46e74c43878a4cea553c20918851fd63f08aa68df71fd437d4b4790122d1a707c767227538362e78a9a9a432034492460d86c618320bdc17b1a4137b60bd8dec998705ec6614e0982f6391a703c17b1c8136660bd8d989b6b05ec6da4d7382f635ca676c17b19d9380e0bd8e4a9c0305ec7114dfd82f638e26fdc17b1c9d37e60bd8e0e9be305ec71e478b80324a1a1a5c7e90f1502861a580a09bd31fa48934de383e23c3a6e7c7ed21011bee1af86fa8e670d5439941a5877206920d4c1eb035124c63f689308ca30eec328427b84f651ba3b0c54f0ec12bc61cd8af097374b3c5cd4dc7891a158c23c4dbf82ce01ea400c801267d36b60bd8dce9b2300b4a114d7b85521f2c0e791d89ad704146b4c063029930b631191d2828f07cc03181468f730e3c0e58c2d07211e4e1b486f08f231e4c3dc87909a9b14348bb4d3383e2155460f47419392270c28389c48e731ce43a087e499ff00bc67f4d2d8fb21f2c3a74d19805e038c67fd215237133e600c876d0ee25472130c3af075a2c1212bc25704c133d64028a8a99cb4c140eb894e8b1b1fb42c64ce38fe6162a669c1f71a99332e4018b9691e30ebc1aa88f099734e74480470590061c123f7c75b0fde1e32199c70f0665325e2e785cb223513362ba85730999324e0b9856c9917032c04285cd0f79322640483f8990717341428657235624ea640c7d10f8e1d4a637c3c9112131762f693e898870d8c2f1838107ed2d7e1df8b5e98730cac11f45e384120d8c09385e3066916de3e485028b2f14742cb40198b6e00641104c2d8f8e0ff260ec7f10c12257a60bc8030782470c9284bfd825213f25fdc8051b7d2ebe094851909f92d9e34684a496bf44fc9484b5daa0646b407b917c968f0d941fc4b3186ca1c3c19a81cd23b50b0e2d885bb0c2e0b0a584c36726f12b7e8a993b495a330cc1698a28955f0824406836323b12a860ff914e95334b2c2654a8b8ce64a82538c2d916b5295e23f9172924753ec25c491d87864a72433c86716f1227e8cd81b490f72aec5638ac9157121c60f885511e1d0e26323838904ed219e4e28851858a2cda31dc6390c761f9240cc3b920e11dd614a93708e57295c16289808e4f2b7c1fe4001a98e000212bc25705ae0b544c446eb8bae1faa333c6770cce170231ec56d0c791ba66378bae8d7b2eac4e245e38f924762130c26114c516be5808c3518e6397c63d44ef860a3d1a269c5390ad912d65b384af16f1102e383811d1cc24c321edc86b01f6465a1bfc1cf0f961eda163c01f022909864ca82d31515095e4c08a5b05b2298a10fc7570ffa1bd2107c6e90dd617020a7c3c9247902ae05586ab1a5902ae88886a72239029e259884c8003112435b8447081600cc0a7837f09de029c0b9840f172e1f2440492b91c26098400080ab16fe2de459c801f0a1a4c545a3834f102a134c147821e814f13bc1bf8079029e112435b8443088e10841078a8b01560b1c15d826114e24c0452881ef044a0f6c02f92e32826170c1a883ad0eaa205455793eb18162264433887d04ae1c8c86290d5062a029c44f420f89de0dfc0a784490d6e16bc25a8e130162111c22492e30bbe1d5440a80790d6e03641078dd08b5f111c22492e30bbe1d541ab8e4889df0dfc03c814f088e112471294130eaa13bc2f185af06ae0d4c5af45e380f200cc205820d172e1f2406c92b9015a384c98a826116920d0453245af951a0b545324589991a2ff46478ac918390dfe0a7803308921adc223805300f64b8c8d785b10bbe1d541bf94010412040c14783bd23b21f243e585af04c20aac2c484ef123116be2058e1312ce29a49d180ef02d9162613092fd124513be67f8e250e564fac39386a722591096a58842505ae0b5450b442594820b4c621414f829e46ba191c5e3084a0c8a1bfc4490d6e0dfc2d7842585ae0b54506437f8d6e2dbc191c4ef1381053e0298033029e01ec0b2815f0646504c22184470892102c1bf82f904ce09941318379004210942c48487276a102c0298033004205640af8443088e11e4246853925c616c42da86bd03ae47a407e919705e51af615791750fb2488c9ae458984c60fa435b85ff22a6479c15191f906ce4f848cb85890bc72dbc2d7ca2b05a630d22c4ccff10e24bcc8a582d709df0b645ac442580a6) (ReplayFast.packedGroup 6 0x193c69f85a12a1d193e08094cf1b72193c3838db08c9f177c45985a18026088206ac101060a3714a678db903ca07840e981db01aa16846d8864f0e0e1c2a327c0d50202337c015801901ce177c3d485790af6485c2b6871b03261a14019844d0446193c6d78279051e370c12e8d628d0b01840808cb1049a1a1490d8dae8b43035403081010032039c2d09217088e1c6c658824d087e1a146d745a18c02006407387cd0fb61d5c90b434582721f8c0238061060a038410c87df03ca0d14a0982f924364b8c3db8d871c1616c468195270106100401794db1ab6388414d8247009608ba1a2c1390fc6011c07080ff05ca086400c80e70fbe07940f087cd03a61f6c4db94870bbe51fc0b5822501a60ce490d94c5043a0dac35a88b701fe2dac0f081d302d6091c1a2856f0d4a33421a2c01901ce010c48f85a10b9217146738df71c0a39c423f8827068a37aa48fc04300c215e42be8a7319ce37dc06581411ce2264c4c788310a0e247c3084a7380c2325251ad1ef1ce126de1828cd50fc6011c030830505ca486ca628e0b20e62594451891714691f8e18280ff05ca1f7c0f292d50baa0464a88921b0442531413c87b700261f8c4db8d028fc7006407381e103a6521c0b587e2936f03fc5b590731b0e382c66a89858b9a020c2c347e38032039c0f087db0f521d1437783710b764be220dc993131e141c4cb413982720fbc120c0c90fbe07940e992d5023254446528d070f6e342466b80d30536091406589b6828b4e4444241399a2e4af41208d1682031f340e9833b23b2106c08092d503ca07843ed8af502d2034c3f1833514e61d0c5fd8d27194a335c09c814501960cf44c24bfb83c20cec3ed833502024b5417e8cdd195e032c09f8985067a26223f1c41b020217543f187df0faa07943e68bfb1ece08741108013002e08f4982950297f7106c368810103c20cec2ea87db066e38da09ccca503a6078419d81690f9a47640f285790afa335c06980cb274a284c50789890e86142409c4af5a566106a52dc7772a19106e08085d523ea106a49ac019126a039a20dc33b0fb6078457a8225066e040496a87cd03a605a420d8cd517f6092452c833d23b2296a20dc1010baa088400b921b20ee0cec3ed81e115ea089419b830b05fe0c2468d8d0d19ae345c178828f052a0ddc684841b1a5d41de08c810095eb040408c810115ea0c2c18492bd1a0f17543ef81e51a0e345c2fa828f04421edc6eac01304792bd608085d50fbe07946ad92bd0bea34d41108307002637849c5823c82031f7c0f280470482032418583071baa51fc00380a91bc2040414782951a061edc73f888f2a4e3352080d26f1c162bd44558831235e0cec5fd810119a937566ea87db06761f343a881e1044a0cdc0e991d917d5375606482fd060e177c023824b044a0cec6ea871b20ee363c66e9089051e0a546af822d1b494226030822324de00cc6c98685195d41de2ef87db03c20cdc3688e37a81a0bd26eac01901ce485c37986d11b1d30c640e823e82030954013806b020241da5fdcdc51a6a04fc66a4b6b96d600bc0148ca496d7346c0138cbc916715f42bf87b0876309141d847b18be610f2383c4e30e0e22cca0a413983ca07840e981db027116e62dc92fa8e0f138c87043fb996e05046ea4345810a204a158ce0b1cfe512c71b401980321ec4a3f8047048e2daa09cc70b199204fc693401996d61ec487782b10f621c1c0f281e103a6076c844857b0af21c1c3e681d302721ec45fd87a707f630c400c82250fb6078419b82b1068a4424658434586ba0d125fdd21b18050ac686987b10ba6436409c82b10cf24dc2158c019044a486c2a687df03ca1f340e984832a120ac48ec8b7480331ec409c85790af61c1c3f187d50f9a074c87c90c517f6442c3d3866507f600646188f6706a234fa885d21b0a9a1f7c0f287cd03a6120ca8491d90f6e2dd25fdc139218a1f7c5fd50d382721f3433787df0d7143163d885d3243604e42a6937f0b76434c31250898e8605c40899089218a0d5c3855109a5661ec40f281e10af215f40e981db24c241f48448ba51a4e04fc38550f98f6243be2e990d98e8a1bcc3d8921b027215342dd91d721a719bc24650c58af215f45d28745215a344c0a28ca4a15b05040a18cb0a1131c1ca794b6b8e0e15e42bd8b6aa06740cc62550858af215f425fc4bf16e12dae55f8b6d0aa22daa3d8c7cd0faa153409c87b10f5904e63838139283d420633a821c8f631c1c09c941f0faa1f342a694c50f6104e638385790af604e4a5d8afe827315e42bd8138a0ff12bc612507d83c2074c3a1925b08a205a283cc07300412fee3378bfa98fb141c63e47078a9a074c0ed81b507df4af412043218e0e0cf4173832107dd41de02180a899a7047466950739b4a0c1473f507180860114054506f96fa1b945bd4df39be648ec6c9494786b6251a82ac7ff26f9413e1cf8baaa097198433585c0a06f005400d808f00f60594a225033895e12c4639502d85820b4c59b48db9c26236a264c0e3099111862e9874508c14076a4283389c2b1d9c70a5011900e4b02804c50b0dfe0d6c5c9436f8c220dbc03542018ac6061410050038ba61bd25d2c0c317491df602d877c9feb188430d85c0840308040da4f6983fe498c0d94f67844a49542fa947e9e9302ec0104e4d8f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9762be857b195e5324663420f82720e641f78241019203546579073111e33720edc1b1274d032609c801901ce1ea406481018da253d2064c6df01aa040409c8399062221f44a980c90032039c3d4848901ca521c0f281e10af2074c2bd8d9d19ba504c0b58caf01a6050406589991322264c3ad87ed0f19032609c801901ce1ea424480e501aa03242308d0c8273035409c81db299e48ec6d341db82720fbc06a801901ce1f543e681d303b6083c6d38d9b1b1e0e4ca0985df195e0974023947f0562364c93781b309024c2c6d283fd0d4a4b0a158c24d00c20fbc06a8d0d004e172464a425d87de0354686802701c6101c90d81190442364c13c8013116633746ca819b008a0d146af95090522365c6458da4841f04e41f787d503b6083c158839504ba4b542ea921b023208845b582790026005c45995031c4234d472e8d031b0e33547058403008a038c0cd8345916a20cc6c8425d8faa076c1588395041e04e400c80e7068a0dbc064802b033609740238e791cba361c66a8e0b080e038c10b808320e24b644b2425da826486c8d794c71b0e382c13c825d1cfd0d163ea81db05620e5409c834486df49bc2408296868b39e468142b1841e04e41f781d303b606cc1a2804701920ac4a0985df28fe08943ef81e50f9a074c10e82910d6a0ff406982af17b10ac6a8482590986340c1b78cd5243646bca6382791cfe1a94158436f833641c401580851cba038c203921b1c1617244b288a111563464409883d193a25b21a2c25902720fbc96a921b02322dac13c8291068a130c6818cd51c16322c73f434581ca1b44a89420f827203941f78dd31a2e378420380e30da2544c1078ce12a12373404283ef1a2e04e46f09413196e009c06a8101062221e444086d10fbe07943e6857d03a6011ca3f806120e2093410a822f10420a6443193cd062e4ecc17a801f2a561ad41fe80d313d5083e09c8de10bbe1f540ed83950c2904e61f7857d0af6083ca64813901920c34670857b0afa0fbc10794c9027203241868dd301c61b0420380470b8e018401583451ace085c041836f10ba216c450882120e232dc90d94c71b92105c6ef436f8032039c31786371bbe11fc6e643458af615f41f7820f299204e4064830d068a486c6e443458af615f41f7820f299204e4064830d2a123734042802b008e171c95388a523520d1465b91af298e09e46ef86a523790d162bd857d07de083ca648139008e41c44518917115620c4450857b0afa03941f7820f299204e4064830d1ba6038c20380470b8e01843e681d310260854003832507fa094c1b7420f81aa363c1868d0c8273175411080131166046413c92d507de486c5b58139061a374c65b8dc919c2372c20380e30b9e01148dc88a1115620f445a8d672a1252746e64139823209e496a83ef24362dac00c80e71a2e329468d8cd70b9e46e445291a9027234bc23f82911a3e342404485868273173c3c18a9728fa14aa072c10101ca371409c8dab061a344c95e80c8827304e4a88810102724b5465880d51b1624d468980270af615f4a648db901c6175466f84070fbe07946b18119052a370c3db81451a7e17d46ea8220828b020c10b8043028904e6080857b0afa03546c594c91b7203946e286c1080e0064073804700c2171c09c8cdf041e358c10b83451b8611fc14a8db324de18dc6d7885d11422a6a1a2c10101ca3714030857b0afa03546c594c91b721b042038631050a18bc4908bed1b6d083e3e681d3051e0e048ec83d2827304042bd857d01aa362ca648db901ca37141078daf0032039c3d58dc30272011c03086c1080e337c20b88a10c62358c14783810446005400b82750b7a0bda107c1010032039c3d58dc30eee03946e280470b8e01842bd857d01aa362ca648db90d82101c9378279051e358c35286310c5e509209cc0e50202371406a8d8b0272006407387ab1b8616cc02380610af615f4a648db90d82101c06485e11b5e466445086311ac60a3c1c091a5003e09d209cc0e50fb61f343a88047020215ec2be80d51b1653246dc81e503c215e40e981db0192176c2f08dc31b5e04e40c98cdf29be04d45d285250e1504e603081010af615f406a8d8b299236e40728dc50d82101c8cc88a10c6211946b140e5820203546c586d10fb60784072947f044a0cdc17a80172821039608081e503c215e42be81d303b64acc83e816d0e162e94080857d01aa362c9598d1303b607940f081d320fa1c2c0b685d30da2006407387d50af21bd43d48dab25aa42b4543839b075629fc5d093871fe9035608080d506060c0409c80e52566344a09cc3ef1a69039600c80e701921d140728451092e111492d8ca52836347409a844b1a5e011468d8d230b9a25840668cd681cb03243a2839903c21f340e992bd2826039206ac2e5043204043ea81e103a6076c09c80ff01c20c1406a8dab07263784a6794131ba632dc3648027068a011ca3f8061049a010c10783fb02d601ac4139161279a0b9c53f420fa82632dc021824d00c2006407394cf1ba6101c3a3925b0832506c09a85bd1bbe01ac4138631041e359a1a2c01901ce177c07f857b0afe1d1490d8221002a0d1420c941b0b7a4c0a1a2d41303c21f340e980e582d6039206ac139060a03fc172810103ca07840e981db0fb60d1419a8dc50bbe0354023907d0e16) (ReplayFast.packedGroup 6 0x258401f937510e100fe1dd827924de0a2c04a8ef721da376c6ee9101049e00fc39289c70ca22712211c5db084526de13c92f11cee26dc370821b043a004c00a85b10b66525460b827493d716c411f49b7876a09e410d821d002616c42ef823f168e1ba43728f63051644124c8c71d059e261635b896f84f24bc24b6c5fd187125864b08289050e3d5a438c8711ebd22e645c867a92c33d3c14590ba92b71a9c9a04949847a52842d893d292731ff43d7471d84f2041a170c23f1cce38c40f341ef8b9a248c49d41958fa21f1c3a840998e3a24ea020c14128a633fc455800d106239c201fc5c9004a032c12986ab1536319ca3188ab1146002c020803f107a21d448b88cb01320b8430984bb03de0d7c2868c0b1756226c0ca81c8926b2034947491f856e0b4469442ef85de170245cc709056122d6401872691671e7c2bc489f8af21702447c5c919dd0ade02185eb04a600a42e482b68c1f172467842b79bfe183c15b8b249103478c3bf48798ffe1bc2438c7251ec521be73381e6838f05e43ad81c68fd717743f5485b931a04144d448218ede1f7a409ce2f2365151e0c6854681b307440f180d88fcb1f243ec86b8868f30ac1a38bee8a4f27b415d8a12899716ac31384cb0a4e11e2048c091011a125a090c7010241018634480608fc7119417a47df8c8a11e23edc76f0a911f561f28cf904810d3606c897301fa02ba113c13f049e319a090c227069a04823e6c1cf26311eae1f3812703cd0e464b783908efb016402a81e68ec312b44c9475981f61b6ca4644c98d82132239cc5c722bd1c7612985eb19091c2e05e8a26811f023c0f347078e1e3a320e0c75d07520702382c20303060efc0d946d787c62cc426184651cf90f6e38c813313de0f6c01080af0316079a003c0070ef91b4e00393828d43001c7874685800e1c7232dc007206d193e00387388c77001c44f4631800e18ea30ac0070cb5161e00395168aff001c350457d800e395a2bdc0070dad15e600394f88a57001ca3d44c3800e548224bc0072335122600388b88903001c3ac4465800e4d3220cc00727b5100600393e087f7001c72043ef800e4d3a1d9c00725150eae003918886df001c4a44345800e4952188c00723ed0ac60038e3884fb001c8c6425d800e45ba120c0070fc9079e00381e6841f05dc3ae81c683cb0aec15e8a0e83c3297c5b6850916d1001600780050135074e2dd86d325f60ce20a2c6a3236d04e602892f681cf0ecc5c540e589662d9206ac17910e103262da862481871b0431840a9a4e60ce2030c6610d71011e2dd86f280330f241ba4007800e486c0234007803204e43ef81e525aa0be497180070f6e5492023c019028a04e41cc83ef04821f7c0f28047023254442ea82950f6e088400988b325ee35446538d571a8e33646a481410b9a032c92b404783c205140e980e507de05ac00c80c902721f343ed80470e9e001c05494c506e20c941074019844a07943ef82af0032486c0f0814503a60fbc02f816b048a04e41cc824100c2050452f4061848a04e41cc83ef0482009c0a280c91cd237dc2e78a73008e54444ad8d788033486c11281e50fbe0abc0a280c902721f342bc857d0fb6018400c92d505f25314023874f05621ad4123829b16722cec59b8b350d4a141c7324019828a04e41cc83ef0482032406a801901ce07842bc857d03a615ec664816b19aa097465e85cf0d8215b4061877712721b9a030c22503ca1f7c157921b028a03243e687db00c232846798d0325aa011c3a78723048e2dc2030c14502720e641f78241019200ac13e82b105f254446648cd5197a011c0308723048e3152158c14501921f343ed8d7919564b54023874f048e421213ec27d053604e41cc83ef048200ac00c80e7032615e40e9857b0ad6508c5e88b89179e2f5c41983c9123a45b45e08bbd10ee1d820a2c139298a486c1588421088e0c440a2821c86230ac490d8447084216c48fc8013028a086a158c139056203941f787df03ca07840e987db068a16d41888033235e0be40b383c9123a1edc1b5952706720bdc00e80d900f50c461a285d506210d1609c82b101ca0fbc3ef81e10f9a074c3ed83450e9a04641e4891d04420db400b86b924e618942dd924a868b08743e687df0d6a04e415887df03ca0a3c3db83c903a603645ec42b1856204e400c80e70fbe1eac14a85db07b204648d7926f04464ca400993c723f2115a158c2b1068a046402380a903ca1f7c11282af02321f3435a91af03ca074c06989d0868b0ac4072813907320fbc12087df03ca1f3414787b7068a4b540b384472a4e011c35a8e1d1a921a94123856e868b1f7c0f28139051e1edc158801901ce1f342bc81d30af6034c1a286b50ada1c145ec4145868a011c054806107de03245b581451cfe334470285c706dd05161f78b6b015204e41478399048203541d58cbd1be6339c6b6840701c605121d5c0a9080217140308139051e032406a836f19aa09746508cab0d8221ba1b7c24719290d1609c828f04f20fbc222844b197e38746748d6f1bce2dac4c242b181ca0ac4023874d0896175411080150272046414a87df0f9a15ec2bf86b90d8e4c0a158c421027218041588295235e49bc22b42b183ca074c06c82b10c021084188d21b08ad0ac6072857b0afe00cc0b392e3243601ec2d9801b2605)) (q (ReplayFast.packedGroup 6 0x1b943964ac196fa0ee456042ef84d60bbc1c945bf9c7616fa576cae715d9041e98581068dfb1bf412042c3900a0b0a18fc3e70ffe0c7c35c45998752373a1d7c3af0b312ede72882f08f671ffc3d9446587ce1ac4330904b0e2e119419c4bad8c3e17025d0c5250ada13449f34b8b8f063c1a5b5c3850afd1d5e3118756967315e49bf46698ed219a226ec7d30f65074e58981d309b92cdea2c91b68497092c77a8249205d092e12a824b1d65108e3e8842287b70f9c1ed43459a0a0d1259ac86b1c264f9a46dc8db10d52c96176836a8a9310dc21c854895eb4fb455f4ab5a6561492546c72308252a262e4941d0c151d5e4028a930ead29fe5a78b6d16b2413c5b94a7b85ea25c2272c5872a361702209c5c909ca104a4fdc35706a20d6454649d38e121f524c2c3e503cd25be5628ab906922af202dc05b025210f24a5d4fd1535248e2d892a28a8311e42a0848c912f248c8fe479d87ce170438b846523911ace24884690d6612e23cdcb4b16c20d245c146698ffe1eba18fc65f0cd21d8c18f475383e626b238ec1dd039e1f34228816c8e2b07748bc82ae8e0f134c24646e98aba4c0a370c487091a1aee2ae95068cf71c5c19c464b8406291a2dfc64b0b8105a60e881df02d100fe44b803e825b16fc0968a1e875717441d546318912475a1cbc7f30fd2323a15bc3970eda0ada2c7c5d30af21bba2afc7d90f961d4a22dc7dd03be1402211c64b11a50f4e3b6839687773eec86690d5217e466496584c8875718c433d4391890e1234239856c86571ffc35a42cb97aa2ef45eb8ac9176d00fe6248985007d09fe238917283c707dc6a640d383a2078c06942238f8e385a103cf1b153d00fe01f80d7129504064e9919681df202438340b58a4a116a050c24f04863ae201fc279235e0b2c1dd82791aaa081c16580ef020200fc40180a1259e09e415587b703ae073c0ee80b523b20cac1d5879d0ece1f7c10dd26f0915040640180a107d200fc13c879b1aaa0aac3db8241039e0cac8ec40ef8596081c05082790202178c3068d5501de1edc01b878a82030b2c103821b10122cc40808706843725bc16580a1007e09e46aa92e50dc2088c374835b0dca086c1f986f104fd086e05082791aaa4b944b787b7039e075c10382ab0dd20b2c1f4803f23b20cac120821d043600dc4fd83bf036a158c90742cb8e3a1a3c16588050d750b2e38e86b701421c7496881dd039e081c8dd82370d1e031c01f827907220b2c1e983d90afa494c192871487231a3c1f4865f0ffe19a43cd831f8e2e0902165c71d01424b440ee8207237608dc01f827906ea0f4c16587d1070a0cd2165d04b07a60bb41c84207814209e410e821b0b62081c009823f05550a2e02a823e84472cd416482cb1329028613c91af014100d603d803508a5028659b803f04f202841048d5504462a9c1b1860d024e031c8ec857d15e9088e59b80a10b52108c13c8d550abe4684374803f24de0c7c370821b043a1b9400985b10bbe08fc14540a1966e108c13c8d550abe09e401f8b370142088c4048b310e0e476c2c7838104061e641eb4223966e4684211803f04f21ba418f822313f71b8413c8ab514f60b2416589fb132929ee13c8ab50dc22cd44fdd2b7043a1b9408285df1aed088e1df8222863f0f04111c21b043a0054a7340a1966e4684211803f04f21adc937845708ba454c9da80a11012145c11182af016a4f2c5444223a4de081ca2e8b24814314148a9803f04f2355437482af039e02d418f93cb0dc22ce43f48223156a29ec16482cb175a27ec4ca81f7014129ee59a8b6b14fd088e37082790dd200fc1df8a7b06e2088c3728e3296d72dac370458f9012476c1b2858f09852dae13c881915692ce6407851515112c965928456966f1c7421186b6964b117428b935c8ffb1ff4261471d84f21c745d849eb8436087400989ea8847108c13c90808847108c1dd8b24884709e42114b3593020b445314b25807e09e41ec8b250cd60872592d3011761028669980a1120529fe4e282d116f11c5613c8c1b07211bf637e87150b81283e4d48a0d1452397c517406b8ef201aa1a7cbe7069e30fa3b8ca2f145a27dc5648a0084ff41ac13f90e6856f1dc42e042238bbe512466682228517283c15b828b14fe44da15bcf6d1f0e0adc7494af590060f5a544c3e90d0a47a253fd05d22420adc7884a1b943612b4514406d819601b2539c4870ac6541a518c5392a0d1006200924c941f41741458f3489a7134c24347178e2e1c4c2e0438787d209bc1c38e2f03cd106e518841a8a931dbc0c6c18d0a9126de32282408c7707fc31d49919e36036a4b0c73d0e9609024a4c253111d0d3e1a78a88923f022c05f487183fe06ca01fc27924de08748d781190bb600fa328c3f707f2073c9a142b980860a2606892c4807f00fc14488710ca20ae41459101056e43b2438cef705163a2215ccf5f056e3d6a139c2731eb90a2614482871d223e147998f6b056f247c15c82b68ca33c941459030807f09e408c803e859f1ffc72487ae807f00fc38e827912de39dc10d821d002a00dc2d982750e0a0b341674273819e032c777403f8e3a09e401f894b056a4bc473b855f1292006c139403f8e3a264401f83bb8d1e4ca201fd209053209e455a89b72a5a50041fb83f90dc2244c0e787cb10120eec3db86e90846) (ReplayFast.packedGroup 6 0x1ec1f48dc70a82123435d86848093486c0e98451009232dc14183ff066e2e1c95c840f172e332c2d285a703110cde19b800100920a0c1ff837b00664b8c03d85df009a135c9ea84ab1e82127c25a44d796ca039224fc35b06b20f6e3958a62866f0004024828307fe32dc1bd83370b4e4f544e8846d0206053ca6385fa866f012414183ff196e0cdc024828307fe0deca63914900210cde5c392b9081e2e5c66585a503131f2405694c7091a53fc01991af25c6549c057814f077a16cc2da833708f21c1c179818886e71e9c375428386f6000426a828303a60deca6392e30b66054414f8cbf298e01248a4834da98e12348d78505196e0dec1a68297194e541a1a6c54d0a0a0e646ec429fa47e02b46e3428386f60c8a106c0c926fd074e00080fda5aa114a058c00127aa2f62038c1910de9012665b80b101fa4ae40248809041a0ff42d280ad07c62e1c4b9869106f601c439e844d088e127ca6392e325922ba2038c0ad00e232dc1bd921b170e25cc34881d30e76188430d81370d2611e43b7831083a7114c1b9874f026e11e40c88703091a0a0c29c8be88323478c2bc41378c8226da07ec0b100921cd41b28809196e0dec00088e7089a03f456f89d1116e11b401994c725c601ec24685b5009a15b425583cb267103f602488e70ab602c43a6873510120dec8d794c7116e036c0088075020a33aa07dc3e30fc60bc417a8caf1aa901d658089a909662bfa024d2d5016201242d380b1196e01d498e9209101e084409b4075992a012407e844706e232dc236852502661c640e9404981fa111c226837101620f8c65b80fb263a48244078211178e01240c88b8700ea1694056847f0aba1ba43ef87850b7a090426b832706990646058931d241208444078cb7026f325417783e3006646bc36988b7077a064207dccb7026e02c407e83710a4a169405692b900ea2e1c22387190a0602bc26880fb08f216e4435413781fa111c2268371196e0bbca6392e3091a16cc5cc847881fb32f465b80fd0162128c2d288e681fb02c465e837100a6110c47380752572083470983db026e522a058c0b106ea0dac65b837b000203f426a837523260a7a07ec00105de2f649ea80fc853f0dec14f454396da2dbc25989c081fb039428e88070b26157432240b1a5aa486c1bd800106ea114c28e8ae101fa4e9c91f80b1194903f6000837b01fa13569ea8ca481fb000422983750a3a2b8403a80710a0a0dec19d8cb701fa02b4049923f235e531c14b848d073215346ec820185aa4d4207ecb8712e632dc1ba836b07ce127c3a5850506f60cec0108645040203f417594c70b5e123207ec74b0e1e0f9c19c80fd0a72150c26a848d12c20d143338d5495c332dc1ba836b07ce127c000837b05de2f649ea8033298e01ec6e385410d0b084c1d946458fbe1e1426141d3a7aa074c28145af88f215842d783d5227a0984570449f8c8219144b0428388a6127c141853f0d092a8ea939457154505360a681f7230d32fe5b2829e997b486c2294cb7a98e32c690d84869317202445b4761932a1d844c54cafa666478a642c8090e1e3212473c0332576486c4734b6586a20d5c54344e5a5ce139256fcadf27a92b4e5b28ad305aa43ea574c0d9091a121c65d82410a7e11e211bc267046d2b8689e8ae915c132ae29291a710c24f9a653c5610b5d1e1e3c381a126a905462468151015a1ba2473c8e700f52c3e16b8b0e994b2dd49d444d989b214e42434c418fa21f1c3a74bdf9fca3ddc0cd90f096cb2d9457740af815e1692518c487146212325eec6e9091903262dd80c8973314e4a194ae9895a2ba25c0c2ef192a39b45ec4b7fa6362e647814b0f85aa284a57cc033194a2f624f9caff15f6142452544b5923212d24f8c9f1057e0b5c4f949f194860af45ef49bf95f226bc2578b0e9233246415f82d713e124665ee82bd148112d648c8b7e81cb26fc07284b496ef2ddc5c08b7920d2298a072c9bf1c4e03922a1c5430a76121219bcb87066d2d9687d82bb15ad2b4e87d82bf15a507166208cc1133a226c0e28d7f16c9329648992a8994321ac2924237846e170264ec35d1441325600b925c9737384c2ff8b9a991717a42094c8586ca4e4a641c1cd03651f5640287d4828b17140a243b180860ec262ac50919a53126093924a987f00fc711457d83fe15f2440c6af11011a0e0168682987300fca1442db807e0b6a171c03f05c50b7e01f82de872f1fc41cb406fa98201ba13ac3810b6a0a3c2d9932104e90d161128344845f17f41204215842a08ba3dec0290f7924163f88904985718bc641467f830619fa349c1070d2521963728de88d0700fc3414287850e21924f7c71913dd0ea61d4914c8c7307fca61452b8c7214aa5f6c24d1bfd0dee1bd93710ce60dea4fdc9fb17d90bbe00a91f0830f061c1774c0b901a480232dc08b0cb52fee31f8b5913820b0459945418a82121a399c7010e650cd6718833497df111416e4bed96e22d641af8a5e95d730dc1dc8aea8a530a3c95f434f8a520d3a177c2ef07292f9e80f82451dc12ef607b81e696a33b641229016820f035c96a81068ebf007c0c5875e8ea320143a8496fa172094c76c479b8002114a1a4caed0f3625bca0b8dcf06912cf680b824721712a8e55190d086932d3459e834916a92d165a28b7d16f62b245a8472d8fd2))) (q (q (ReplayFast.packedGroup 6 0x3af414d8ec8809f013c4fd8271101a013c5499393015909c6138804f13f6186435885d10d5e47640e68465015909c60fe804f015a38a429240a19d0e0914791404f814219cc02781219c32041c328803f1369013e05086730776041c30c804f088a09c48dd82b5020e19cc328866b0cc21abc35891bb0f3a412c300866f07c647640e68587007e26d44f089df13b6273c4e689d90fda0482138c0a10d5e1ac430c8673009e19ac3308271265a306c37e8524831719cc083831d050209c41f781d7031646049e84281a3760ad2050c6b701420e6408c827905020eec083869d0ca212342a682b90dd21bac14785cd0c9251e449488a912761cac8dc46499d8609147fd42b98d7a26f2050c6510776028408c85d5052e0a0430c84450572041c2468487012649943698649156a190215ccb510571192650f86488da71ffc82a8561230a1e12324c4870c92024c24681070da64db4a6a8a2708da008413b81cf0ada00dc48e46d38da6283a320cbf527f22692140c6b7063a0a041de83cb101a1f949c9861f0d72476410186f12576005c38382f110910a06406824b9aaa1ae2124c64104960a04124474b805a52d239ec62f29690926a16825504924012395c02d1d0d1b4e539848c8caf0c0c1868fa88a8307b44c940af83f607c44bf40ad815e02b21ddc3bb0a0a19cc02743bb8a0a07f635b81fd0d7647341ff810717f507f60fe8289a57a05ba050c0a11dc2407c0218288814302845f342b9a16a405c76c90b3057242ea1a1c243049e3ad20fec62303f90a2686090df0512433a0fec1fd068627ec40687e51a420eec70984fba43611521ddc9fb2726028405643438c3e1a747708343216e486c86790df218200a48fe88ab23ea20f47df82871ea50d0e90d86bb051e1b4a0fec6bb03fa041c1a189fb286e040c18e880d029e0ef41ab8ab315062aac529884d230a13ea0fed21b174a187c22a84390862121c24683bb23ea07f21ddc13107a2543c69088610d1507f6246854d0fca2e942709437020e1a7435d82790dd61ba495d85cd0b7200548dc88a3114a232c8d486590cae1ddc31386f10a82371c27f83bb039a48bc25d8a47141a2fd44c68a2d03fa353238cc01f1c891c0e3478e6e8dd73b9412290228dd33b6c12290188dc731642578507188d1b4e8608ee121be3d4c61590648d97175431246bb823249bc22e46938eaa4d1c0b744e582521bf427287d90d96301a19ecb41067a2d6202dc05b08b11a461048e108d0b073c963465d895602ec97b4651a45e4fea323c4890b81190e42f87388c83508412a82491e6113ee4cb84fb1555181e8e492488bfb00a403345b9805200bc74d45b79fea190c323827c8b5f384c22a43f588be0fd227dc4af15290d0e1ac9436809f13ec01f804f1752205410e40ad815a29941a18a58815b0d6c05644fd8c420ac639f8737056215e480144fba6ea04643aa43d1a32e454c27d84fd0bfa1972098c3d10472384c11d81312a3514c604a8530809f013c1ab835914d5169e07982f68a67202429940af86ae0d6405745a587420ee461145938c0a12922adcb11136212cc58a426184c22baa29fc48d090e14fc3ef45419b8e1c1a284caf115ce302226bca0d20fe30ca177c2ef09ae28fc2588c5a89af12b42598a2289ab16c492c440f8d324d721fac1790a690e2e0ea8c82869b1d842598a1c837f041c0df8d5512d10cde3ee87cf0e9d0bbe5218c8f095e317a079c0f317790a7e06d8bd10a122f32141c3c90375074e12e8114838b326c17b838b052d05468a286d1016303dc079898505e502be19f8a7c815b0d5c1a08b4880f72d940f04049a4364b5402480b10b4a02b41f185a725722e1ca638001196e0dec01991af25c602bc30385b32592114c6e38479091a0544383853f00f653845cb85b70a4901ee4b08ba106e1013e594835b14a9012696a800108a6325417794c7016201241bd804f11ca00cc8d792e3122601ec0a785b3009a07140e98033255208061478650809f00042298c9505de531c058804906f600cc8d792e3122601ec2d9804d11ca071402793d509561f2c45b81d383a63f9c78c8b9d1fbe17a43078fd683a715bc395810513360b1455b404f8002114c64a94c7091a239403d804f0b6a16cc19d850505de02c41f18049196e117c1bd805f1b8e150423c86e9129a1b4c29f856107ea0fc40e992c925a6090419380fa83a739bc99987d90cfa0bdc281833916ee2e74519885b15821fdc5bf8afd14b907160e281d309561f2c45b819483a7371c0ca41c59fce091c7ca419590b60b5c4c841898e8a0832058c00100664aec05894c706f64b8c2ef89fb06763d045c08cbb0b6646bc14f8113032a16c40248189194a25a498392e524b20a3c3fe8aed21ea256c5b7418984a208041038fe681630624a6381d30a0a02c497185b300664aec000804906f6464c26a829f038a389414141c583a606243a594c7091a4b8c05891930a9a14142d98033257601241bd829f1492044c1418b9d040218cc652850525c6177ca6391af009232dc22f805f038a0a3c13195071e8a29fa0e2c7f9052e4b941cc867d038a267453042839bde30d41d68b008313074c05894c700664aec000804906ea431c7a890bf21a238942f4802d111e2a8c9ea93010dc60d32058d2e30b66531c0198cb706f60bbc5ec80b115f2) (ReplayFast.packedGroup 6 0x473c0f08721050107a603a92370be611520d2c4ad142505a64d282d715dd052e00992ba80eb22a403a82952411026643d8ac480eb0a5406b8074810f502452b81ba80eb22a403a928f0f960d8c4488679010e026422e850502c6052ca0481bb08fe45cc072877105ae00420a5c8a900ea021c04c8679251e1f9c1b188910c9a0cec3b8814b05ae16240fd8c790b22240c4a086e911ca1cbc3808bf282972dc45a281fb0b22240c4a091390e5e1c045a04099a33a1c12043c8a900ea4a3c3e58363112219e419d809908ae11743c9842122a6141428c808702d207a48378ac12785021e04384b3052209cc155814b19220ee42ad414b83fa46c4580408782960a441558a2d13e246c4043414b933627248d889ca813322a403a928f0f960d8c44886790132052c282845922a605a40d281e985220aac35641a5968a4ccc4334169938a28f44b9933312d1052e1b188910cf2193419d814b11220d8c4d68b79168a4ccc428414b947a1a049998972813322a403a836306760264282845c81334a3c3f388910cf2193404c81fb029605a463c91b11b821c0456e416983f60b1416b8169158a2cec2cc933316a905a68d88dc10e022ae20a5c1fb0b22240c4a086790296324460287011b421cba0a5c1fb0b22240c4a082d717062d2c38091390e5d026604c814b03e226c44cd89a1135e2b2415f89a32666267a0a5c59102d2052c4d741699e6e28b20a5c9b10dd2266a04cc9cb148a26cc52186e912fd01d633c88a90676026422b845d084214141778b471012145c45b83fd03d20fbc03a81a5153a04145fc814b1086237c20583b902d1102e600930f190d069655f8adb13222c1c031840a80eb12cc03a80db034a31ea1f7ca2900ea036c0d28a2e85df026422e8505086e19e4454864d067626ac45b940903761c142b187cb0a9a11fc8b98a2105de203c1f782730746304425984af181d0fbe3b08a2903ee45dc1f783a30eb6280a279c06309e526ae22e850508ae1bc4292843114420bbc4078075077246c477c80d11451264652784b314a1021e4d089b313561c04043930e813322a44c88809116e2d1c21b8098935b0b5c63942818502260204cc45708ba454c3a382910131239689c86e91b410266472809910b5269e3c582a8932310dc33c84570de2169414891e711ca02644e0951920a244b41268f06813309cc186911520a23c1c017809891cb3f9c7eb8fa31d463e540148099280d16964728fcd21ee0c1484944f58b4a2c641d18ae4886f19e4454845708ba044c45b87c90f8e2024378852509ea10dc33388e70db902660658f7b1eca3dfc2e3809892c30b5c4b04985848e094c75f497f83e216424bec3a322ed25ce51f89f9159228124b4c9ed057e28ea4b0cad7057a2b0a4adc7f30e5d1ab616b82bd17b51a064f68a3b0d021ab2159c2b3153d253608a80ed037124a600587bc9227145c1ba490587362aea38bc7170ff1239e0b1951491cb23947d6830d214d239618083031fd520964128a389153035c191488f8f161eda42fc3b910bd220604287bc895b12b42598a0a90bf0e8c55d44b18962309a40dc761152212c4554480f85de1b945104807872e1fb43fb8c90816f02dc7a447fd895a269a3fcd01d06d91f760b18870835b06bc0d681e6858f0054163466b8a4a21ac33593e68d5b27e44e286ad14791f5604187bc8ed72ecc81f474f891248da36cd3c10dee1b649ec4733986e31ec16c8a2e81531c5c054472ba95630dc1cd8c148da72bd45b644ff825213fc3e486d28dd3182448246d38fa21f6437e46938dee0bd4091816a8cd72c4ca5c91ac8c8326fc4d684b115ed18f63e887d90fba1bf2058c0b105e916861118c7688cb2c0456a82bf157d0d266348c7d18ed088e5f88c63182211ac63541fd97ae28bc1628c7a8243220431e876b0481028611a81270afa494a027c1fd0ce6013c05081210a461a4a0fec0a103fa148c02741218c46028605086730da5028636994bf0c820284027822303fe52a45f540a181420482124c5df0b41088e11180a1237d088e050930b009e166c050804f0d6e19ac33084650c9a028435d8505009e302c0908b8d297e4dbc93187cd002a46049e883d90492302c1118a93072a4bf41a446d381421ada320cc0b009d17664be881b0b81161e094858685ff176418582ff1f5517667ea82fd21310ae601780291d39001e00381e701160082139c27302d3033c0688e888143013c08c80a1181617645f540a1823219cc02781190bb219442ea8c0b0c02041c34e81fd0a0a4aec95e8015002e498c3e68169230219040ff81b51ed215341cc80a126560ae2320c1fd0a0a19440278c0b020e19044de89c913361ccc4dc4641a9121f94328804f18161a74050810716a219041b79269228a4b4a324c24f04863aca2ecd2fd0e2617c472387e488cb1c5c97e418b8bb21962047c08b011d013e02784650316147422e446588ca192235ed19f1ea51926324867303160482324c6b703171864027864907fe1abc405932b0cde19cc82583d903151926027880b0d721a248c28bdd0b73005495d446588ca27ea2c6ce3b0d7111961ff804f88ca19cc0274465a5e2013e02786b687df1fb465c858c809f188c02743bb900a1f542bf4281939627140d2899a814300fc37486eb23ea0a3c2e68651014216e459b864884e3)) (q (ReplayFast.packedGroup 6 0x46bc76b825504f625947d988ab027e20c403642db8d4a2b3a13dd26f2142089ca6083f72161089e1139099056a424418392b71f65089e7a682271dae4b5485794c724364b8c85890a10b8600b413d91b91146245c00086a528ce428a13dd2d5215e0ad41289090844f009415a909104f60a4485880cb243642842e683f7215e4af41138fb284f725ac13c9063004a032ca20883d115620d44399099056a42444b290af049e0fb413d82db202a0a640a5c14b25ed25cea6e9440856b486c15a896386fe4bc215ac96b2162258c95e90af056a3b5c4b4c02907ed258e15a8ed72162258c84c8f4d12d242bc08c9511243609e483190a10106032c34d496992d225ae90d90a092d342c415a8ed71f66009c1fb49639f660ad476b90b11e9a0a340cd921b2142173449d88ab107a032c04e43f78d4a171401f83f70b4651da15ac2b525aa42ba15ac04902ce00043008cbc837f06fc15a494d930a34da306c8030ffe2ec22f1c7c9101a1fe224ac60d092a178a4a4c5d30e86191c9584593a37224ec2c94939805e24c60168f1e912b0904327933c8caf195c98b8fc4911b38a4709888c8f5f4a8413b432b8f5e0caa397cb910a1a460a19fc76504ed0cf619f833c879f0f3c44a92b30e5d191e3d087970af2191a44fceff048a4102023c0470bbe227a200c40103cd00c6018816c91672b64520457d82a615f209dc5b50b6204ea32fc7ff0ba61e5432f86af1166191a46fc6a328ed000e360800f00062a648dc40c3880e030a156c8df055923c6485889d11e10e161c283d6924704d402448e580921aea156c5150862398c15684aa8417147c10548df88621f2c3ec85151a71234e46987f71cf5234e5bc87f116f50e6e1cd845c916b35d408948a99cc224e243dc35727c9012e2f6804a89bb1f2c26e4843879622d2397c56b037502fe8b094d2809b013405f46a98d52210a2fbc72f04a6091c75944f78bee4112071c0e30a51100627b8400902f0384294459583363daa294c403008a205a025c29b0096165210ac4030536012c10a43d98a520f623efce150fbe1eb2435c74304191cfe95290030e7e06423d7c7cb0fa61eba10fc21f0ea9217e801879704f91a6e2e687bc86a3186c34d8310867f0d4419f8be480f301e406b4851954a469a023c5b1008d20e641c81088f870c1488145c78f86171c88f85cb2239171e2e285c72241201e4038fda90873c341229058900f0c3489047fd80524ffc2fe405b82de4af48fa85b100b515060f585408fc72d4c59782c5137516be09c85ae8fbb3924a4b45918fda16423dcca111426153c50c47899efa3fa40cd90f48ec33c2412290528eb741ec0418f6a8b2700b474044b183ae4b4224ec4310b2506960d28c3d096612c2205c40b0fc50ce624e9434821f06ac087428ba5a20a2c155412f8fb221ac19c812f12d51d460af80488e932b345d34709963e2cac58e8ac9165110d605692f0803b004c00e84348ccf29d454243958e8a4a92056c29501590dfe3398074815b19e43848291072a504c2eb91f50cce02b41bf86730645199ea74816e815b0e542eb82210026486ca0982910e1219cc3268c19047a199c3688681243a2f6436f8c89029e483495280ad1c3226ac5a28099126207f2384c6730e111cee3f487888e5f3bd4122902e872b19cc1ca422f847617e4908822e8cef0b045964395a4360e52331c67725c50e56331839500ea500419146638ce6198c384d21b00e9198e3318c89064519b6151891e8cc719b433186230e121d421cdc7b108a90d7e30e839a868f0d7c1a341e386b6078a24fc7c7093d02ee05d937a8e2f0efc9a447138b02201a18dc3c106351b5e14f80d6825b16d4096460390121b5a2a9c5cf0c05108e3ec8422873720144e941c78aa6071a190c39b06411ab6a308b3c893f1f4c5b543f7805225221cac291243601d419183f703960fe43e38395009248f41bf8679093d004600886ad143510de21a827e86bf0d7c53c4435886a10da1bfc3f906fe0fda374c0af0b2105363f9814c86c30d846b44641937e190425989bf0ffa1902356c4b32065129e73381b881d703ac281449f896a07f4372849f217a3b9c7ac83b90746032c4d141f7a76a435c25340af83ee02ba340c5bb0e26472211ac6970f6d031e06382350fb2393a335c07720f118f63e4863c80a7114c22e805324e1185642f8b5707422b1a2f7d2730192258a17fc2ff2119016e02d81708ba303cc178439da7ba4f5c504839d1365166615292f68b1309cc507455b8e2e0db219bc3e7066e0db2295c017095b52342dd949488cb059c0244437816e12aa205c3e505e10fbe13289a684ff008405b827e80eb531c03a41a5834a2852177c61503650ab60e7917a853f01e402442818dca07f2111c9b913762b244e541e9988a2f0a0f0c94d037501d606b829500ea48241914121848a3a7a043c8d3277901d606b88a90cf201d42e8833b02421d3422291eb246e17bc0648923257a0a4414a89632576005c0f083630a320bd43dc81e90fba021c0c281fd0ee2169411184b3002107a623281fd0ee20ee413941e18cd60dc2090c07511520f8c2958679067607a42d487490e760d947fa88b705220a5495d83fd002600540e681cf055a0aa40f083fd039a16a41f18121239e0a0472d82bf053d0a06089872107de2f7c4d441e18242) (q (ReplayFast.packedGroup 6 0xb9418291350f521d1437783950d9a041c082866d1332082c90f83d88cdb041c30087911c56254c4a08731132e082c50b466b8a52441a334c445220d198e35b89c6880b093439c4089880a022494045fd8a0e307a2f6c0450bda0914a6945bf887e37e20cfc5bf033e066c7c145bf9ec2067487f4593a12e066c7a5453f890e024c518853f0db9161e12292c48afb172c2e790ec8a832f245b082bd14311396191870317f5127e77c83051d9d125e01f8253092d101e35394b4825b16f40964367880e0d9a001c5cf00050f062e691bc864f1f64193425b8782096a11cc1f10a81015602a866c846b1f5c24f41c5847e16ec2d882350471030606086e281ef03dc0e2433787c60cda25dc3571ad5129e146878688b71a3493f85191c6a10c49d08e6308b611bc2c3863d2096187ca0244638b8211cc2df444783fe129a21bd2690ffe19a43b287ae85971dc415e82ca87570eac10586b688672dc44328b72878f1f9494b420b841625d408c420ba5aa0eac40686b90d1252248c28925126a2abc10483e3020e082c30f8221043a486c00992af077a136c5db83c70e0e21221e3d4e909ca0e6a01cc03922b90eaea628934872719d43b186fc830b061423684330fb5003e01591b911562104362800f021108b609d92e281af08b42af8ff907263fdc06b83c687273c7c21b83931d56118c1278fc5048a3e740a582990baa49cc08c85f5007e0eac22380d71fba157c7fc85cd1a62032c8dc8a7711563e9c41e828f054a098c04e8fd511520c440c981a10ede3fcc649850888c70e4c755803f01ae3f742af8ff90b9a3c7c0658462888f035c4988fdc87570eac22384451fed111e2af8ff901ae3f741d5844712d23aaa1d5c55f1ff2035c7ee8feb0b9a3f841d58eab005224ec02288a11156228c45288ad1062232c8d4803f0d4e0344a5a8659097601a42fe85a3049e12341ef854d1559157e0fb92f0892f032c235c5c908c5035e20c80d7045b0eac75540d79e3e3fdc065846b1ff200fc02f84371fd6035c11686ab13b908b602f822c88d71a94065825300be10dc06b89c6886f0ad421b86b688c724a4a31443788321a7415a8ff9007e3c7c1d58eab004a032c7ee84271f4e54447ea8f1f056a3fe42e683ab1d56032c01f869d0b2622ac452883d235202741dc8658884f173459b441980764aea1e3c9691fb90eae8d783ab1fba0eee2f092e287573fac1c98ff70b9200fc1d58ff905223e9c78f8083019e4e6a1d5c3931fee1aac2e48411007e193478f8939019e2a6ca3b889727362284317862d091e003c03e88d51f4e3f8c51884cb1fdd0e4e227897904f211247f0839308a23fc47f58ff90d4e3f742e68f1f1272033c54d9477112e4e6c45085a30c5e123c00588ad1f4e28c41ef84e31fdd0e4e3318978871f1f4c42b8784870f4bdc02743678432515202bc05708b10bbe3e487d10fb22252160c3e907c62f6215bcd0507ca0f9c1f483e313c60adc14d8d811aba35f435282e7181a0b04a2f42b787ce0f8c1f489e31a0a0ac41738cad1b46367c2e286a517d90ac61f283e907c62efc4f28bba84df2f6405686b4843f45a473941f78dae02b2091c0372a0a177c526852d0246068a0c3c7e10f961f6435783aa82ff07fc438817f0cd6487a0a8c46b1825043e291810f0eaa504c0b7410f8a46043c0b78369027301e4191410f80ee4aea05bc3c3030d0136087804d016e0462091c10f009a07fc291874502da02dc0b78b09259a07742e9818307ca05449e7888b183219fc37a82b7056211240ee862300ee38bc1c3809303ee478a087c04d016e148c026810f0eaa109c0b7410f821e048c1e191ae824707fc026929c821f148c02680b708ee048c97f836903fe2c240c189eb043a4dd42da8871188234b41e38a7b055e4dca05bc1ff1239013695b80b70a4601340c183c3021e4f3c1c9876d29ea3102087c36702be07fc2318692816f043495d404d821a042c291818307ca07fc026808b00360bbc2be8091016e2374942870f05da04e410f87550bba175c24540b787ca060c1778497009a07fc291810b021a022c8a083c30e2e02dc048801b0afa043c9ad826f089e0e3c6408cf90e7d0e3e1f2875f12e216ec2de85b50da21b542af83bb1172122a177c10f0a46450c1c783c30d7509be3aa922b24421d7a087c1ff07ca060c291810b021a022c13481191619022e1fd8e10809b04340858523030606c4087838f0db20e4c8a387550abe022c21b804c811706c4086810b03060f940ff878b04de0bbc708404d83620e3c08681ff009a106471782690231013603c86850116013236cc3e50fa648ac640876d10bd0e3e0c186d9071d043e086810b0a46060c1f281ff00f223748a187ab0efa1e2c05b891f027248ac9ec40ed81da043a39dc07906e916562ca8fda8817153439d403d801600f412f829904790c9e3e48327081525764b7892b84a2093c77a48e3815a49ba278c62306e90fde2cd8374856b041c21a427b839e07740b64255808a54a20e4c8e303925264278422d81ae02b2113c22704aa09e414a828f21623d34831862f045a3b5c01280cb288220cc41e916d125622144ac8c39202a0a640a590ae845b089c12a829521620a3c831862f1e9a0ad484892d5215e08b461c90151242549c8b6895c84ab3d3408c926f214200b415a9091215e) (ReplayFast.packedGroup 6 0x914a3140bf82324aec009801700ce12b40208445033e01a413c8023061a2f8c7c4905d01960914a34809c80cf01043a692bb002604642ea8067017e4bdc939868f20aa2424a748374817f019c020819f07361d3408c886b0dae178c3f287f9116e0eac42d4067808211140cf811904f24aec01180132436175496a80dd017e544411a810917c6032c03341098e9a4bdc939868f020e41541cd9518817f067c020844501ba1d3495d80130232486c2ea8297017e543c4b692f724e61c2c29f823681bb3d2c1828f88817f01042228be3033e032c033822706024412033c5cf060a518c12290128083067c034811904f24aec01180bf0082042406e812f0196019a097d0a9060a44d206ed2bd25aa0ce408c874501ba04bc1e587a30f321fe43f2863081bb1d142ea80dd26ee156a06ec745257a4b5419c85d502324aec00a8297041603742f1928f07fa0dc40e693770cf5082e37884dd26ae1fe49058843182e0cfa084c041257a4b5419c819f00d2046495d8023002e1754084832704f2032c03391350b2a540c23086d51e7e1374621825b09022b4a084d2bb008202fc96a819f00d2046413c80230b9e032c03390530ec251ca020c0bf033e01a495d8023002e3e047998245008605047388041104e20b42ce85cf22c220fc7c4823102120c5c07091451e9502fe0cf92bb0026046495e92d50bea221c97b80bf1e960c147c4874523ae1a3c1808f612a2204bc3db83cb25fe0dd2033c141001b082c033800b001a20e404b420b905a20ac41f88371162042205fc1192576008c03480cb04f202fa0cfc069023209e495d802324364af496a8ea91fb63c7406580bf93aa0272034d2bd25aa02fc7548f1d019601a206ec5d50e8a0e52034d2bd017e486c96a8ea92576008c06e8f9b008609147ed93ff00d103762ea92bd24364aec00980bf1e3a067c7e9820b1f4a04647ed950f110e4bdc18b8fb1046e1afc1408fed01d228dc45080dd07420ba2140c6cf04ab0c0c06b420b833e046412c8296833f4af405f8f1d24363f6c96a8ea9023209e495d80132a223e94065819f14ed075e06582450bda1de412a419f85320a6c97b8f9a817f064c08c82792576008c00b80132436175496a80bf088a1d340cf820b2a2208d490b86d505024bdc939868f25a2242482a81d729120f62140d2d505023a447a18f331ee22ffc12285ed10c620bc1cd8068850306747859123210e415c8558217010609140658816846b3c447c49121224a422c06580450b1e41741228d250bd9082e05f92d50b26067c3a684452576005c00981192436175414b86d7073627041228d05082a1abca8792f70b3208dc93986190fca0c7c38586f10a7d067e17280bf0e9a064c95d8013023217540cf888725ee49cc347905512125224105951109620f62105c10703260e6c105419f85ca02fc3a681932576005c08c921b257a175411a828f033e1e2436b839b0416189406485f105020fcc20a824519311056949903087e7482499b856d090e11b4407428186da0dd45ec82631891082e36f850506760b3c42d820b0a3e283a11ac119052e0b9405f874d03264aec00b85d50dae08d414091bb0736216c1058bfa8737032c0688f7c850318942f78bd907c60fcc24442358fa21f4c11a948905561fe425a83cb05010b9690d92d51dfe3a442c995110d2502fe2a98305017e0b9433f4395a54a1fd4363864685cb4aec0098745257a008c96a83390cda154c96a8593033e0b940c981192436175414b83952a1e166497b9273046e3394133869d0d9e15e43239197101a142487a8273073610548764593a5363bda1cac141072a066c065903121da010c3fe439586023d8205fc55305ca4af496a83392576004c08c9511017e3e243a2812f07961e8c3cc83750c624bfc96892f70fca1fe205fd5110aa60b9433692d5023209e495d80230026486c0ce83951e22448484580cb017e163e97b829914ed0e56a8892bd25aa0ce495d801302321d1409783cb0f521e8c3cc836d06ea18c403c92ff25a24bdc46d90571e16032c12295390e8104be3a295110baa4af496a833924361bbc1ca94490d9e11541e885e30ab6163c1d5812f06e10f461e88b9a8aa7154c36c82271e96164c0ce94f721551b6633692bd25aa0ce495d8023002e004c08c921b0baa12b435795110daa3e2405f8f108dab540c1e28460817f0504890905d2116010c065824529b2019c2ce80bf104d1abe0cf85950cff44140cd8f888b2b0c9c36884610f421e5c1208e3b0c61154e33692bb002e004c90d92bd25aa154c1cc819b0b2a164c7488955095a22ac79988310086091473845538cda4aec00b801324364b542a985931dee43b47b0857d095a050481880cb29b1154e90d95110cfe427c7a590610aa6429233fd5110cda4b5490d867f1dfe3a44349cec90aa63c1233fd2bb0026005c2569511023209e4011921b25aa050433f80cb0d5e020c032467f9ed63ccc4aa8043048a28d2032c1410d5e19fc03286931e651abe83d90070d27173ca6c467f828219fc032d041113e010c14d8065104e45b48b0825f0b46534a33fc5cf0f7919b696a92bb002e004c90d8f0922363e040cd819d21fa44c4065866d215212b48298761008619fc89a8c9728c519fe3d484608cdb3e040cd90fd25aa3c242ea80cb033a44c40c992bd0676))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc0cd813b20b2246c20b413b86fe4dd209cc253048a042407b80cb025e3e6401f8139061a17da09cc02d298a416420b88ab107a5104a4d9005208e0a3c92183811a8904be016803f28d64acc95b9059129a105c45588a5107a46a4a209005051e17dc2c286a7209904260848253048a486c81f41098212091c90d8eb48213486c77e40f7a4523a3c91482471d0503b63c191670cb216ac30486e6801f067400740e182c6497a06ec13b0441036634693d50cb9012e12980d10cc50016002921b1f8d001636b80d91fa610440028e9d01c2014406e8fd11f9a1a8c78b80cf0002198c229825100963ed2071c5cd10d221da070c0dd1fa23e342f580d91fa61a94123860f1e2d037600292d51d3900160028fcc8127010c2c340059e2e03647e98029007e101c3168fcb0c5e3e8406885cd1276228c46586a70972123c04988ab107a228446a8411000a28c42658fce81b31b5c06c8fcd01ba3a742218fc9015a355401f847d1e2e3f2c25280cf0dd90376056803f01a2275a06cc5db0dae02b406c82931d39036636b80ad12c63ed47e6803f049e03444da40d3807e2a3a05fc59b275a04e204bc35b1b05022631b8088811b0d1c3338a9480df486c037808c810b1c044ad406f810a180406e806f010a341412382290b92516c04b8cfb0f1e333a04bc2291a0a021464f824705b501be037808d811a0a7c0428d050c0208943f087cf07d20f8c13781be811b341411283e907c6013c0698bd880df0214300822901ba034c0378ca912d210d46c0406f810a180406e8d0505360364046806f017e025a06ec46528260cda06cc0d30fc21f3c04286010d6a503c15b40bf845202142e48d05052e176c03a92e30d3a2fb465a408d807e0f941f483e3170a0e641bf8296810b08a405f808d01b235f467b802d007e516c739821f14b602fc04680d907ca375c1f18509045202fc04680d91afa516c73985cd07d20f94a1e8e2d19ee021401f81930d89036606c83e907ca50f4a2d848681b3025c6b280d9052e0384a3880dc811b02fc04680e281bb0f940e881d907c606cc33c8508811b02fca3880ed1bae363404680d901ba36a2076c0971a0a02fc14d8259052e0f941f483e301b20ad4158867903d20e7c9d540e381c602346eb8d2b281e0c046cf40e3817e503c0718d151b520bf46c640e39a0a0a6c0718d1106023622071cd0507ce0fa41f183ed060e2ed418c8d0a817f341411280bf0baa023406c82c125c6013a070c08d1aba358406ecd0507ce0fa41f1824306322cfc33b89b8817f08a467b802d007e34141f283e3012e0a541478e731afa1734442886d22da20ec49094231ab251f204bcd05044a0fa41f181be811b077c0e883e707c64af496a836b06da1d340b5406d95de0b4c4d740698bea181a033c3b707720272032c19d1e15012e0198dbe8083058c3a388b506e900f601e828f256e08747ed804b205500f6006911d20f600f477f941322421d440248fdb0002059c883911b0e46010482082470536190c6a94041a82644841168040807b00fc7b5802520f6085c3ad803d0326003488e80652082094c06580672532384c1929107213e14a407080e91fb6445c01b915c80cf003488e80652082094c7b580cb0d6e009402f907b007a064c03380691fb625cc0368135015615ba034c2a7007a064c006911d23ea4acc815813b00d2446c69687231392468439d4069806e1f4c0b194ff1a9603b42f283f107b1019e88e825325ca2702032cf6b001a44741268043004a41ec0658d250a5d012e13a8041860a427a01ec00d223a3dac0208fdb256e00dc8fa8279051e1d442d885c3205641ec3ad8eff04a6032c0128097106620d48b6916111aa245c414852f208204ec84f803d2236058c92f911706ce505402284e11736441a01ec7232a5218442d1803c8083010484f804b28260c14890404b8082427c025828f043a0c14815404b9dfe010484f80e104323dac015800d223a41ec3ad803f04a6032c04b8833106a4584439852f2082012c14c8e130cd5012e88e80cb04a602ac16f40419ed6003402591af043a09d483d875b007e0102025cf6b005608a4006911d04f20a3c83d875b008200cc971822d009200042da904102b2059488380f70bd6091c0f3821500960ecc06f910d011a0082020c2170056447477f82530196025c41991610a5e41043ac91e7222e038c883400da5aa4aec90d81190026005c011827900d2067c0068eff1ed60104a88907b0eb6032c04b883322c2019c89080bf213e12b482080650bda19a488d40bfa43600340339121060a067a033d21b008253dc2464041a4360034114819f00d24aec00b8119257a175487680dd017e019c02040dd900e43b205fc29702310106180909e801b4b540068e9100d2046413c92bb0046004c02095111d92020ca1186c51066167c8b6825f05324bdc1384041a5aa003495e8ef7198a046414b800d25aa3bdc667819f00d24aec00b92bd0baa0104033c5952a0611840dd8263071a096c3d98ad280830c0476a400d8baa01043a6806703464aec009801700ce12b40208445023209e4011921b25aa02fca8882350b9e003479983b11ef9003602080bf2576008c08c82790e9a067c03480cb001a1b5c09a801910b502fe02084452576004c00b8067095a2f8c90d80bf220a3d842be90310196) (ReplayFast.packedGroup 6 0x2a1c36b8035266601d408183ff04de2cc473c80ee84df04140f5826f05263a6c1ab834116810a4e03180d1169e2dcc140c84d16d909be50089f7145e28a42aa869480eb0fac2d48a87020a044c024871b06760d9403a826f138228044fb824507420b9c1878883270109be082806302f609ba03ac33b020a328c03a826f138101d603a800e84df04145a791c7168101d6753921b1d3e09bc34e86a500ea3aa2137d15319163a82018c12903fe030c01891de806b1b5c01a826f17a500d601a82718c46084615a86b6806b1b5c4f48271006a07cc0fd8a6f0b362f4201ac293178209c401a83ab14dd02d6222844b01b21144027403585262f04140827117aa1b5c4f482a7179a00d45e882111666018c5338847128a02d45eb86f905922e2205ad00917a900d61538bcd026a09c45ea86d713d216043f98525056212bc5e5936d1666257c2798601084200d405a42b1854e2f3408e8bd505021b5c4f482b727bd0a9e1588903108a0a9a15bc06316650ac65ea827105262f044f38bd10a1a1fcc36b89e923e6307c5e5854d0d1a10c4252846d179e19542a78ad517ae0f3433787dd0f650a9e13882931782279c5e88b3305262f041388bd50dae27a4286803f1712136c25d8ad485271b5c1f58bfa85030a4c1408a6e85270d6c5ea428184e20a041d58bc085030d545ea427184e22f4a13ec09109f109c636b826f93d20b5c5994021804213442a342619b4231e2038cabf16da2d640388b7284bf316463a425d93522bcc2578afe845b08343ff822c80cb3aa40328e9084ab044c002406f80de0e4a126c06f05dd074e03781d2811701bc045409180de0242047c06f011d011e0378046848f01bc4a4424180de197a11bc06f06a108d603785d0845f01bc117423380de1d3a0d6c06f035908c603784fe845b01bc59c400780de001a114c06f09f9089603785a681e701bc079413780de04da0c8c06f0321087e037877c843b01bc170421780de193a10ac06f0c75082e037857e83d301bc2bd41e780de15e20efc06f07f50766037836e83a301bc18841bf80de09f20d9c06f04b9067e037824082d301bc0f3416580de10020acd2bb2436004c1c3413d80de0a94350413b80de16da09cc3a100090426037808f04ed03b612782431d29039e18082548137005404d40c380de07fc437409b803e0fba038c55501cd01b60378070807b27ec9848bea801f026c0248079001e00f403680c3243603b41d58bfb00920eaca6391af0066059c3a887032376007c17c843702fe098487540ed8186026c024803d2436003c3a880ed00da447c8d78079064616a44ba810912321b944f8410980920d8c97185b5235e4ccc1798305213903b690d8fd88187026c01e8411013f01240b3879a80db504c04d403da436026c00794c7007a438c1219058807b026ca6394130b8e46bc007803f007a090c81f8f3120b600b48dc88a1115645b441e806d051e40144ac82bd288101b6184902e807b026ca6394130b8e46bc00790c320423d54872802d23722284452916d23522214833828f0d5a38942c2402f861a4392007c251048e003c791809b0ea20004123803d001e030ca09921b1e6a3ccc7948f131e4e1c8c35285e9005e2a2201ec00f048e026c024803d02ce3cba01ec00f048e0944791400f818600f4123825101360004024813501da01b4084941302ce486c7cb800f03363e3c06b8f9b1f221c8c04f400f807e409c8188d412052350c00286a5001d042680b819b1f1503b6061803d048e094404d804900f2057c0b09401203e4acc81287550e461adc212406d81da030c01e824704a2026c02480790212500481186a500e604bc35b806c825f07fc1bc410980de026c01e80c3009201e40b392e3235e0a5c32d817f059a04bc4b08263021104be03c89af05aa18240b485a91361042616982d715de2b8c4ba83630b522c5c56e80f795922c52076c0330135030ea63809a807b026c3ba803c801f00ac2f485c5082e52d420988a5001e18a431587290e461c7c8d4890d22d6196201ec24704a2026c01f803d20461a9406182f91ff5030e317921b0e96406201ec09b2826091c000804905f2059c971921b0b8603b410b80f7007a410c81e90350d4a18bc3b584030bd2182c48a916d10ba030c91986c320760ddc8d6900c81ef4b8c2e1804902ce00b40418247007e46e445088ab22da20f4a2082bd05ae256412f905d20a6168c54640ed9ffa401c7ff8bb9013f1a94645409b807e042407b802d025e026c123809f298a1aa4352873d1d5a0a3c95b9375043a3a544a682751a75027e04d82470212172409780f7007e17dc04f86a9082e22ac45388a5107a24b48d480ed129a4acc74a82871d6d027e04d82511c32027c084409b825e03dc0848ebb0486386409c809b244e027e978841106fd026e2fb8ebb007e105c45088ab22c220f404d894d256650447539275002e027c04e800b057a0b5c3a583010b463b4c11983172289026e20b88a5235222ac41e88a122c200b401f830d0b0a459c1818ea705ae0afc2d18ed323ea026c2da800b0dee0c5c1194139825e3aec07b8109298a1aa420b88a122da2214763828f256e4dd410e82751ae104be08480f7005a00fc12782530196091470c8139129a4dd409794c5051e4164802813d082d04be1298245019604bc7cc8411007e)) (q (ReplayFast.packedGroup 6 0xd941ff804901b600441ab8fbb0ca2216a036c2eb001e0b0c03682331012003c07789eb116e01d614c80748467486c2d480490bbe4dd41109333002639e4598823f25561d1c0818c1880db202494c80ef16622d1c2ef823300d90b0e40482c30d6a4a8411e85f90026504407742f9a4de013a090c1211f1d0bce155828f0e4d0bbe4f5800e85d716a402492f123aa02b2046c4af01190ba6311833b0c9627ea173c68d27110ade15b852713890b961d5803f00f225d459042cb8412049c2604281806e53d40bd811684834ac42e987ff0482163205ec0490412476440185a90de202f2079c9d1077a234205ec281017a0b9456f80f28503012410491d90f920a04a9392fc850346bc0249401029e0ef417440f380920eac03c83ff01ca08248ec88030b5203cc89c828101ae089c17e90d485030124a008281077a46ba140c0490412476440180790b520eac1ff82cb05e20a0400f82a681e70124104812701e60b2c0b640bd809208248ec87c925fa549c05e80f3809208248ec87c926121f2c1758aa700ee223a05ec049075608248ec87c925fa549c093816d00f20ffc1658011009208248ec87c9261202f49d880f305cd0ba610491d9100616a41ff83ab00f20a04172d2d525c61354007428181322dcc2a18280859708248ec88030f961f9ca0083990b520ffc03c850505ca1f34a54823505d20f5c177828f0f6e0b2a177c6f122721b4c5a280d7044e162c17e843285d3053c08c89eb001e00fc38442e585ca053c8d742e5a80208248ec880307ae16a437883ff075601e417280ad08a20ba4177825106163f9a177ce2504c10ba686a825122590b961728b7285cf08248ec87cb0f920bdc17885bb25fa4bec02880771c890b9655f828185022d3a154c28f0551067635e8f5321be436c25390b680cb153403287811d26067406b42e19626393216fc2df157a0e845a642df875a2412119d3752436177c36883c505ee007c3d48b5d05e61e9c379823309150b6e1a2823c84671e8c3cc84c31c9619120e4c7950f3e090411940e981d20722166c0e91ca50b06074884e818b03a406242b181d2243a156c0e910a9092e0748858848f03a44ab421d81d224420d0c0e9121906663d18799033d0616151821c82f748141e786d7176218340a1d2f10495048e34786810bf2013a08fcf7b0d4a3df207ac5d303ce1702074c2ad01d2380c2e6814301ea05ec676802d030a47f40cc88a11c0223540918d9905b6047a091c0f502f6048c0c2411f8f8237f2074c1850286506c2ba82b11bfa15cc0c280f50286047c6cc80e9098e235c47481a11b5a15c438d82470a1e37c2158c0f5028606143d285d702f61b3c69e82e5285614ec1588e08848f06143a382fb1b6906860c2817b0aea15c4a7f8373242e146c2908c62828703d40bd81431c060b040a18e031c0e0ab407a817b19da00b40c285730ae206842ac88fb107a1a7c2498d7282870ab420892ee81eb33b4156802d0ae615c40a18e0301ea381c16f91fc81eb0ab40a18e030b9a06141708dfd0d9e33b42bb857301ea38241238df9033238044a8944d08624792123cced055a00b416640f5830a174c1708dfd19da0ab40a18e030b9a1b3c2bb8573033238044a8944d01ea479423786050c7a170412385f30a01050e0c282e11bfa1b3c67685750ae20b9c70482e908fe513c700871b0e861d142338df11b6a050c45f42e999da0ab401685730ae2381c0ce855911f2529a173c2ad19da15cc2b885c905ca381c0ce840d15350b9615685c919da11fc0cc8e0085c333b41568c2911b2207c45e88f7114e105c70185730ae2119c700847f1cd6381a158c77f037d0ab61708ced1bda05ec15882e51c0e06740c285dd0aee15cc2ba8571083e0ab457b8b0b160e11b42a48cfc855b15dc2ba8af3055a2bea172c5770ae20b94625847b030a17746808431094a3614367860485cb15cc2ba855d18a60ab463042b183260b946f882e71c0e1134661841d11ea22b415885be85cf061423d85630ad610fc3f585670aee15cc2ba857118ae361463f42e582f6061428282e51c0e0b9c66184291bfa15ac3f542e7830a15dc2b985750ae2110ca5285630ad6315c63f87eb1be90b960c982e51986113c70482e711ea1072173c8ad119a110c6fc42e58a0a1534429817b0ae2017c0a0863915390b86959818485b71b2407484cc85ab094c5b7418599da37ec2af8e0305b6381c3c082d51bda17842bb85730aae23e4493946d1ae639d46d687b503423144638818516090b6e6fd855f1c060b846f8857705b637b423d843f1c02112c6fc84691c1222bc45d42db85ca37f42b985750ae2104416d853918c2314c1568c6a85c3172c90d8ded005a46e417088a71c1223ac2ba85710a224b5495e8cc3028205ea172c2e51bda0b9c700865308f6381a173c57708d222fc40f84c485cb00b425b42cd859a47f20b2c53d02c90b862ba85710e46143ca7287c48287050c475851285bf229c0ce88c885b733b47008ded0b9e066216ac5730ae2510c70642cda3962332160d4c11b590ade8168b5b057a2f12158c5770aea10aa153c07700e6390c409422d845a1bc20dbc183077e06da149d2df08ed054e0868153018509be36b832280eb1b5c01a807519ea0c8a03ac6d7006a202403a89a9157e0b5c5458b0080eb16a4089804907d6) (q (ReplayFast.packedGroup 6 0xc740838651033626944cd82bb133e098c9b2839c83370a3c76c819b257a002a0dbc5191225038e56580e2833b16ec2da823d0cf506663f4893f0f190656019803702dd038601b80e081e303c43678280832305eca7440cd904a2592049c1130c66002a03ec1130015012e184830701ad01160228ee1102a4b8a022c03f008a437c0fb8194808b06543268f53004a017c35e80452192012c860807d20ca024c867901f0d4e225c2478a3105b901f62e687d48097012c86e8191008b017c35e864d1ea60664832828f216e06dc0ce8045219e1acc8e04045808a017c35e864d1ea600946dd90c1019a173470d893b296a01f4040807f026a228445585a30c4e1b5c456883d085a0f7c04e848f023a2f7411c819b059906de35390ce8333017c35e8f530106486c066cf530d364302025c601019a437c86786a30dae012a066d0cf03ee3d4c06686d7007e275a0cac05f0d75064622090c882a7006c97b4133869a206a095c6d70565016695e85f500b208fc196832f025604cc97b917903ba07340c881530f961a3c8ec826e8323175490d81190cae0bfc14a828f0f6e1f4c34b86dd09b212320a9c5f5045208b20a2c46d1c69050e78d825481f30b6c007402b81f24552013c02b004e3a2209dc1411e3104de30f92e280374b54144801b00921aec097880d0f920ad40748299020e1a7439093a51dc23d4c86f90cf1266419413281370276110486486b3219611ec147819c8277433c15a90df1dc2205434e804f2182121c2fa81ef08aa4994247805d025a1ec209bc0e9020e04bc406801b00921c849d282991ea60ad486f8ee1219e24cc832869d0026107c02790c12a1e07bc22a813b091e1ec200dc12f101a202c3e480e90d1e041c09b8441083e012435d814300361c620a1c0490f76050a09bc049009e04dc074812f101611548a9880d020e04ec0a1c41b13f6194209dc6bb04c6040209bc12f0092013c2fa84550f8e0ad41e88a690c3e1b6c2318b12825f0ad449240e98c46201415a92a081a7054c09740678196024a005cfbb0016486c7db400b80da002c0fb8fc280171a9c78a800b1d3603340338fc1005a10440748fb901a63e7c09b8fc3112e024c2478f8b14622fba069c0d305320a6c7098f8a81d303a47e1813b00163a6c0338fc101a6075c14c814b1f1504ee7cf8137852201b2074c00b1d36011401f80cd005a104432685cd23fa101c70d848d1296228445285a30a9a22b48d49419155a1962005c0671f8200b42088d0f298e3f0c2e6803f019e109c7cf8a9b296a252c44b939b114222ac45285a30b5a18a4315848f001601fc456883d23521124518809d0cb23ee47de81f10fda0f7c273821d09d2138c0744067a8a222948d4813b298e3f0c09b8fb5051a19640679451115620f4033413b9d36033401f825308d504de09b89691d3504dea2888a5235205147cf828f0c9a180414f86b7007e336a090c203036d03be378913901c7044c06b406d81c603b434e86d700d903b601f8b2281c702cc03a880d028502ce01f8ba680eb1b5c08c8bb125e21ada032c11905dd0186030800f00ca27ac0328d5500c2202438780ef06ca2cc45a384c303324a7c1c2406580c201940778b31168e0ef473c406580c2003c40488b700ea4a62030c0650b52012440480e301da47640e781210166187430b91850cde018495a879d0ce60d7c11782f88167048440480ed23b2073c1ff929f01c602cc03289d1020602b42559151088217ea090c0ed01c601949da85f5259e20241fc8adf166209d430140ed80ca20241b280fb15be03b207dc2b5230903b607181d1016620244e888b70c42186c0568e610ede1d3490d8c930919038e05980651aaa02b434c80ed01c632c2076cd55016601943468699101222dc2d48049032a044c0a580ed1d3609147c540e38c4613dc2d480490e9a13ea059c0650b52012405981bc80db00fc3a4406585d616a4024880900da188c95d801700ca052c64280fb01c600343758243049e3af2071c14b257a486c0df80e3068604847688edb0e8a0c1478040e382964aec0118015257a188c09d80ed1d323a0474a80e31d3647f4450916d110a039c74b8137000904ee0a592bb0046005408c92bd04660aa409d8ebf0e8a0bf4758413b8c46090c0718ee71d2647f4450916d110a039c7658ef9026f0e2411b40e38c4600fc0c887370e8a04ec7fa8ec3026e0a6c0718edc8553089c757874504863b32119d199060a22847428eaf22da0c344428ecf051e3b020dfc14b2576005495e86230c361884122824f0466477441081d1037e3e2c8058305204908ce127824502964aec0118119257a486c01f82330b9a0bcc3a282a91e260b0c7c942f3807e3c8c161901a85531734122803f0552412479a82c381962202154c03f2332228445588a522da20f48d482fb07822a5c16b82bf0f06526c1618f25051e3c82119c24f048a4064090900d0e8a0c14821406580da4aec0118809023222dc95e86230c42486c17585a900921c6c8d093330466321417986970d7e0aa43a2806500190bee807830520910b0e43b89591e550196024819501ae048403280db252a27dc4d48a010f024efa032c19501ae012416b80db17e64a546098b0100c601949df42a9a3b20fe40e782a8846701b408c85a90092468495d8013101222dc95e86232a1e) (ReplayFast.packedGroup 6 0x1b5c51581fb03fe2a840da8c6d02ea153c5d182a10c9a117c10d404d840a31cc00381ff02f601340848094809b05ec63d820518e61fec1f586d7145607ec0ff8011021e0134636806f182649145d8406f8a9e31e436b8a2b03f60e7c0be80bb113601bc4a1410f800e2a82084cc7b07d61b5c51581fb27ea153c47f89011216222449b889d007e2e9c922872b1826502c9d787ee814b033c0528c78819f01845b740a58dae28ac38d80cf014a2a7c36b8a2b02124bb40bd8dd10022081c0898b6f0092018c75282bd0a4a535401a410984c21bc436b8a2b017a034474940a598f21b5c5158021017e25d40158c7300220e5c63d8261160207ec1dc85550212071c1078c6d1826029423683bd031d042636b8634809b31ec29181ff000e01340878b0918260da45f9875d186a0c844118de518c902ee4838893250617f42828c65086238d45fe845f097a14d2010c021160205ec0108b010176001c05f8c730b5231e45d38c7b076e04243828c12821331ec3ae86d7145607ec6d08ac927762fcc28282ca817700845808007017e31cc2a6817b18f6153c04acaa118d9008605f8c730b5202542a685830aaa154463d802118d902565d383b5017e31cc2d48c7901761b5c515809518e60e94609801103da069c29881c302ea31b43b980a508da31942a586ff0bfa141c93e40bba3c2240442588ed0dae28ac0f68581002216a463c8c1f0bfa141463284311bea029471a84bd07ea31b2052c6d7028a0042037c35518f1008636b8581002231e4010814508da33f44708c6509da1512010cc790fe6240c46085810dae28ac3b3856108ea01bc22f846d08e6313400880a523e6126424d85051ba2141c210867d18ca4ef4094927f021218f43e486750fbe03d422c807300ee0082037c56118f2240c36b8a2b03f616040378a9f172200442548e59006a3194051811d043d01be2b0876718f21fcc48186d7145601bc8f98c4d0176063420f848480df383c0ea81cb0ac21d9c23a8c790a0a141c632806f0872008403b803702d501be2b08545099e49fc70781d50ece14043e487d900de1eb49ac848a843f158470792eb02ea304c1ee82ac843b044c103800a83bf0b4c51541b982f631ea0d6c00724a50186030826e80733cec0038038835744e405480d6832b0eac0544191872e234c3898c8d05ae28f2057c239015e1d4a0c1c3c524a1034e039807701a5030e061818182fe258a061c1f711ca07dc06140e3925e038a0bfc6d711c505a61de8890821f001c0874161832603ba0afcc7506ba2db20abcb6306ba313a0aaca2d141a0d744e04137806e14b40038a4c825b188c05a9185101a0dd2074c12d002b03a495d85d50296005400b8119056a0a5c31187e5026e0eac1b687f902aa06fc1358c4882ab16f41768276826f522414b837506e220341fe890903961a249918e3b05da4b4a074c0e9021a04640838151056a04dc4929335257a4aec90d8375002a0a5c12c826702aa11143858dc706ea09640aa8505067614242c44155852614241398a2f145a300c5008f39075226a2086c1190ce20b3c086829682a30ad4690412da4120fda086d2bb002a004c08c87ff0ba61d143f2948920aa4d9412081d905b64c8c3688c170ab5042e03b80731c5e13e40b640bd821601240b081670179042e96a921b0f35042620f812d081103761da8004818f2e9402240c3832a4dba058c0dd002614aa056c21d05fd02a683680da81230d8c1ff408ba40e2ebc220940480f3250415840578d8e02a2015c3c900ae504c0c8802a80b70c140024057829e0d8c19d800703fe0f24936934b18de081403c81bb2812158c2b5929d02fe08d428c80570ee216842598c6d18ca31ec0a88bf280af0f242d2405180a2035c00283031f5d01460289095061a089a028c3010f8500ae00381ff071605aa003c007256e042c086820503fe4af4110946b256616c42d98057029e00ac0568157024e259c0948755001e12fc5f5804480574adc08682210b6a16cca35921b000e042c028805b03560604015829704ee39bc9da838f0915016e02b810d28d6486c08581ff037202c4045848b08e2024402d40b18216486c0868057256e053c028828f134e01e40b0804f17b1014695b8057029e05ec08682210b6616c4a3592bd2436001c08581ff12ce38f40b480c303560604028829704ee031c19e872b21723b647a784972165015e08682210b624af490d810b02c6055402b8e3d103a030a02bc057021a042c03c84e480af07fc086810b256e001ca3582210b660554056815f02c60f2402b8446815b06c40d682970f16042202bd2bd2436015c0aa946b243606b42464007a56e042c08681ff03060f0c056816302be055490d92bd28d6001c14b40ad81624adc0a780ac81634adc1e18183021604340ff878b27fa253c3d5876d016102b695b8079015a4adc1e18297256e060c08581ff00f209a472181df043e2f64117d21b009d08b695e800e800f001c22c42298dae2b42112c68d04fd031e00980c6843b012c32b412d8e2204b20f7c5d524e5016e90d805a80df199403741dd8b92237a0ebc68f051502364fe808d069d07360e681dd044903ee40680fa83a32c941e941cf86520a8c0b441bf8c322eb20dec11302f6222a0cdc06d1d0e1a740cd86731d8609e476d802d0e7a3b920cdc28f1db2)))) (q (q (ReplayFast.packedGroup 6 0x604246408980521c6c09a803312463a2c09f8f5106e20c5c0448f7f016e3d1c0588f2d019a3dec2228f6f233222848b0824518b902de1828f7e8113248c745813f1ea200a438d85df290e068c7ae83011e8d018e1ad8f5080bf1adc08f8b6e8053248c0198e8b0052017c7bb80891efe02dc0c08f7d00c63dec06f8f1901c23dd436092950f061e047ae81db1ef1037e0199199060a228c7a38917080a02c47964063816e02247bf8e8b00be3ddc09a92bd0e9a0dd408c8f1916e24754186810500c63d7400c89b0816f04d40448e8b1ea204fc78c8f7f01be53fc05b40df827e3c640198411091a530405bc3091eb902260198e8b0052017c7bb8135082203142ef8f7b0b92050c7a8813f1e3200dc9a380f1022a29347ba9447058e044c0de824d01be3d1c0bd833504321b24a7a8c190de21b3405b851708ae085c21e840f094250c413b8f731e5a022479e41438066017c7bb80c51ef617247458029030246e445189171ef6094c08f86128273248c745405f826a017c0248e8a80bf00cc282841100be050478c92bd08b900c613d803082672db45b184af138104a6291845282472e444808937120625041ad850d07461b941a586a50e5d04861988333194104762dd85f529d504461ea8509000903f614b81d107a903ae088923901d61492065c5f502a61892057c6a516dd02ae7828b8b1ddd00ce90d802581564af401980011df602ac03680250066000477d80ab088a443c7eb81410dae42fc0b7824f246a3d92055c06d2616444403681f7015600cc0008b6f04a63bea019c033015e3bec024816701f902be019818100da02bc888930b023902be019806d004b005488a92bd1fae3d940c09113060a0c3484d90e901620a3c012907480671b5c85f8f6500663bec12780cb08ae42fc95e8fd7015e0c2c4c09115018a05ba019c06d0066048c95d94c70241048e01990bf04a24aec8884121a61602ac5b7411d81560b52012d039008600940658245110a38fc4364109a2da2564182905e81cb069464e80e48203044c0d540d59af60aaa05dc3c90a6502ce0aa80bb016500560c480150e8a03541b681272822004c37887ff2a2616f436881e70d1e067206ac0150e8a0eac10640158e8a031400a817306e9005606a8745002a083207ac4411dd503762de846f0939035608c874506ea0f2c37840cf94421904099810506b6002a062c86b0e86186406281c903ee061c358866101e9031630c844b08a21d0c06285bd0da2033c091887901e9033e225848d0e8653dc07440c58ba638ec21d86b88177135c257815e8167055c61240af9df604fc7eb40919dbe01b413c81f71dca02442208edb1d0e00b420b88ab107a1b5c32880af0d4e027444b85810326123c0cd8010815f3a1c2e68edf0ca21a9c4a540918122025690d8eda812301b40fb8ee51dbe09e420884551d0e1d0c20b88a523521bc4353949e80f71c3c924406f822605740d940658bea259c174805880c301bc39a83eb0b522a1c032804d012202540308afb13e604749cc8903108a2afc031887a80c316a439a806507d62a1c057806f012202540898105009a12cc3fb83eb150e01ec19d8c5500c22da203dc00b00f6002c25983eb150e4e64481884505ae2da41a0811d1682052406581a900da2dcc1e58b4681231cd4048809580c22db2048c065012a01bc0268091014b0b1401a4091812201942d480a500c2044c59180a901b90296089933300c202a409c8b4e812301bc02685a900ca02441de82d701d90246048809580c22afa048c091009a0fac5438095014a30541e58b9505922d3a052c0a517ee0f2c01f8b8e814b0fac543810507320d0408d80c4812b12cc4bd8903108a02440538be1020a0d0408d8147169d02461b28517020101be03089c080cb262c10180651316018402682d1164501968ed806513810136067802180de09bc5b780210dae28ac63c835901222a7c0268207043a018c3b3818101660f2c61d88010a9a31cc6e8814c812302cc63c826f00422c0404a8c7b01764ccc0528c13109a2b24639809117e502ee5b786d71456028e15e8034812b25d4137406f84de01bc1728b6f019e31e41ac826f00de200c0108b0118da05e436b8a2b03da2a7c103821d00c606041b880b30796050c1d08c130ed20c6c999825b26ee0b8401a83e101460b0408e8c6511864f9c72a819e80df31b41378021160231ec1dc809518e61fb405d806f007e213406a8ba7182605a410340bb80422c0463d826f04c202949dc409584de008404a93ad0099025628e8c930b2d013601082610de2044c10380d6804306e40268a9f004230d401580b280431b5c515804d153e081463981fb0042153403787ed085e242c44e800703fe0fac04a8c790a462c2419e940a812b1b5c515804d153e081463981fb0042153403787ed11e210ba026c6d714560134639856918f6025461a80bb18f20424282851503f23192084c04d294a31ca05dc04d202231ca04ac04d263e31ca026c1350b02013405d8095029e02ca04ac09518f205ec63d8b6f06761b5c51581f300de1644481884504060d8401f8ba701fe0f24141929d0a9a25f460940958406025205dc2031ba202564c591db00ca2dba037c0a5009b30d436b81df16dd00861028c73009a30d40bd8c7b0fda001c0908c130eba00ac5d383a70042) (ReplayFast.packedGroup 6 0x21449f3915b0db61dbc34486b9101a11cc23185d909060154078816480e701142258451009e145422282b50072187c30c870d003a01cc8d393e722b61a2435c880d13f501ce00682b5047634840464045808a006c098822e808b012401cc61f056a146405a801b02620114039804f0072022a039c51900e611240ad8baf252e021c085827d04da108a022c519056a01140b740b58a320ad435d804588920f1a00ec211023208441bd801d02d6011405a816e808b007422d82b5185a011406c8b9b051e03a2022c2e7276a04e200ec211056a30b400e80fb06e9007615a868d121204b400e95390c3e0ad4616868d008a2e944bb8e6303d203740df4045825a0ad461689fb0089007600e844108f62d9a00ec61f025a0ad4616868d003a0124065804e825b0ad4096821082d70ad495e86b681ef2b7458b80f715c505a69e48d4e82671b5c09941678dae22ca067c6d7019d02ce36b80b282bf1b5c0c840618dae0182046c6d7011903ce36b80f282bb1b5c15b41598dae097a0abc6d704b9055636b854082a71b5c399414d8dae1ee20a5c6d70fc5052636b86e880a71b5c02940558dae01520a3c6d70445051636b83da82871b5c0fe41418dae219a09fc6d709ad04f636b8b0e82771b5c4f840118dae004209cc6d717f504a636b8918823f1b5c25a41158dae1dc2088c6d7141d043636b885a82131b5c0f241078dae1d0207ec6d70c7d03e636b825681eb1b5c79c40f18dae084a072c6d71319038636b899481bf1b5c4e140d38dae26e2068c6d71335033636b89bc818f1b5c4eb40c58dae281a061c6d713fd02de36b898681571b5c50540a18dae266204fc6d71351027636b89c081131b5c51740818dae28b203fc6d7141901ee36b914a80ef1b5c51240718dae28ea035c6d7138901a636b8a2880cf1b5c4c940638dae263a02fc6d71395016e36b89f480831b5c4d7403d8dae2622018c6d7142d00a636b8a18804f14940634003806201b4326802700063b3c0148015257a016c77c4029804e000c76c80290fca0c74311803c8053000c03180271db22dbc32481ef0052009c95e8297027a017a013c02700823bda031ceef0d4e00c6018806c80bf0014001849e805301ec03440039dde00a400186ab0001000e01480031dde233c353803183ee3bda014c003006e3bbca35921b25764acc95b8ef71dd2000477c82791d12514401688a503ba46a42d18e1f15123bcc39280288007000c00080311dee3bbc351821116de2574058800e8063000c013c2b500023bbc01f86ab03ee2e9a001c003004e060476c80630009009e00180c50185000e2ea8eef1dee009c77482b900060314368803f0d4e52d422a86270be61702001c0271dd20ae477c80051dee3bbc8cc806708be22ac41e805f0a9a32cc7448273007e1a9c4c1809d296a020403f81970c5601ac12588f311fa000c0188ef080d73bdc77c80051dde009c7749199114a46a402f82b91142019c01f86a70cb21deca5a862b0c523a2413989830102117c46a854d196600c477884c9232213ac29b88ef048d019e77b8eef1dd230fc776402780be3bdc0028eef007e3a24013827308f63bb48c7849101e9017e02f84191dd1018e1858ef880bf104424640478422011c1e58118808f0434a964043856a525c07c404180021a94108804c805300044b48ef90d4a00fc2a6802d0b8a52d40c585a3015609cc341894b151207c4391917680030844000817f077600a4519895d16dd0006000855f220100060208029217243cc36b821100920004094940108a62f6428f93d501c9010687990eb0b9a193401490b91dea24ec45588751466257406882e306a6319a014c181042200a2018c861090d00a6519804c804701240118031005201242918756806301240ff8007024e01040b64023809207fc0038023020e01cc03b80311cce0034020827b054e01143ab87ab01a6085400f856b0ac608948a580c10b420f0c03640318a32001c039803080530eac5f540258ffe3852011c59b0091004e00d85ae801b084400992d50052188c021814b056a003408c82792576008c90d80250d3a52d431780e92a2240040338ec48087004c01dd2d502b1004e03682b51b7a09e4347829900861a7401492bb0026008c01b803b004a011c02f800d01d252d420b95110c5e22841558fa3210602c4084405f856a4d943478d2125aa010c027871d2a1e1edc98280a1051e1424088938d061643da023c2b5090e1234492880b1b7a348496a83750036013c2228cab2a1d010e00a80c50036504c0ac404188a20842019d377008d00a60148f7b0066104403681f700be09441298f51013e3a2a014c02900c63cb402092bd1e3200547bf85d525c63a2c95d80170232060419d830d060a3d747a3951107060bd417893f7077a0f0c12280fd06da148403840298baa01049718e8b00c63cb402180151efe4aec01192bd1e3200a418b830d1eba544479e8245053601ac115406380824af478c80151efe02c4277404180823dfc95e8f1906163d42020d2bd1ea200a406292d51d1605bc1278a5e805300a47bd85d500823ddc95e92e31e3205047454029805201047bb87231efe504c74592b30275010603180290e3604d40448041256e3dfc08988e700323d1c1818f5c80c7018c01440899e32022405b8f51027e04e205bc0330822)) (q (ReplayFast.packedGroup 6 0x2d0a004c00901ed0166004805880c70024365405b8012033a01ec0090079015e0048b6e809f00245d3404d801204aa024c00903dd011e004820c808700242f7403b80120322008c009002100e60048b9e805b00243634029801248c2013c009150100960048aa880470024528401f80122ac200ec0091841006e004826e80275004016400d809a0026108921b001a06fc01481d90026166c00482b50721003690d801b002a008c01280270b7a004c1d5833b0b36188c30f86010012003400e82b5091a007c118813f02ae056401d8349164e01ec060889918c6250437f872c804f0024009859b00360eac19d800d003a141401d40238b7a007401185b908f1008e15a8cb08037004c011859b0c46003400e80b3003a004c00d8001025e1ffc28280230b36002401d800c8037006c00040238756004e08c801302a20002009c62306ea004c3118027239a0002009c62313f5002690d82110012136c08c40098012084427880128013084400983ab0011004e1088023009e004c021803900ca06b455a4025856a0092021c01d0c462c6a009c01308b900ee099813f05a60442013c039004d00b664483f90f9203aa001c0950006157c7724003882200b42088003257a010a001c4110076011c001828f00d9011e0058edb1d0e105c455883d050e3b7a021c04f1dc6003c057403b9d863b6c74380830c5e0a1420b874b130622848b682c512b100b67438edb005a00fc021803b0e7a3b0a021c69d0d4a3b8c04381ee807700fc7438edb082e013445291a900763b9c2c280030ca20a3c063403b80760842020c13d00d500f6043815e807700540484029856a1f92010c1850479007e2af84d28013021c96a806d067608142af81ff000e0db41498001024e1414225844527aa002400680e9073212342a6813f02662eac114400986da05ec40886c700121754918891d0416015a004c55f003e371a000c02104220004043803500120afc01e8ca524120af40b3807100420124022800f023e00a419d8371064a00ec02091b1074204ec60b80c4807700a40108009001e021c0008371064a00f40248045006a0af415f8ca502f62d7c0a183a301890026000803d194a4824043811f004200a40c08b6f02820514004817b008e050c37286f12791002601e8ca524120504043811f00020514286803516de0b14469802903020cec03680d10076017c90181cb020a010c0a48c551206037c43e8009000a0e840a5831b03061b7c1894009810e00a41b880370116002459a4043806a2dbc16280d10002051408280490042486c014818119d64e9c22e403b8002051401e8ca52412016c0a04001807a32949048087023e00840148181006a01b40158975028600ec5b78141058a03441dc8001227a1a9479b403b994a00a41b180212532003a010c03b006a00845b782c501390086043803b006a0afc010403b805200f404380e8805300d401482bd058a2dbc15a86b7006300d401482bd058a00ec5b74029807a021c036803116e200a41f59209063a053ca00806900cd00a6014803b194900c60188b75007600a2018c035057e00f418e804c805300f4043806300522dc4094831d006100a60148063007a01b40218211019a48240a7940100d3050406888190289010e0148035007a01b415f804324120c740a7940100e2010440c80e0808708445ba402980c600f4036806700d22dd401482b50ffe0cac124804280d30c74a96813a80cf017c08180cc80c70fac1088ca480b7021c40c811e808f021c5b88b91120224dc48189410a1a0d6c5b7803d02f6050c372812317261cc40a587bf0d4a102c9a4403d810e01b404680a7007a136c0bd83c3006a0aec15e8155018600c4564805b008e27bc0db888c808f023401a82bb014e01b401e84db010e0af4018817b02aa0f0c061875d07c20424023807300f21a1c00e80aa808f023401a82bb014e01b401e84db010e0af401886ff02f605541e180c306b21d743728399040a025c0cc854d021e053201ec08d014600d4053808d0576018c03380cb007a011c0504067811a021c1ab8135014e0aec0318089008e024a031c0870102023415d809f06b21b943f4806900c604140f58c2f00ed018e372808d06b20aec053806d00c6042403980972362019a04bc50700cf166c0ae40638fd20eac1de80b700c61bfc04b893d09be4f8c1be8066812f1d741f0888903420a749984069811a029c03480fd0756036a034c08d06b2021c036813500d20ef4049c375012501a604f8777014e0f544f3881900d101e63f486ff0a1601e404b40a7811a00d415f804c811b01b405380b5194a2dbc1e4808c81970eac09c40b58272029c03684db157d029e09c80a70326065404380a70756011c0b040a78326021c0368ca507960ef40798143014e0d8c0a2810501dd029e0438b710dca052c5b78ca507fe22340a080a7020e0702046cab7058a0342045c0372471021e138826f00c309c4030406b94e201aa039c03d057a29b202cc0f90a0a2dbc5b8837513f61fc403982d900b2054c0bd80d1020a459437d800b0236037ca68868b01a501ce4fd837500921944066405983ea251c35283ae808b000c1298000807301142258451009e186401c8073010e0ad411d8059088a00743f281d71462140a043c44b08a2013c28a8445056a187c30c801d234e) (q (ReplayFast.packedGroup 5 0xd8c4ba8793001200745b891390c2a4f0c0a3401d85ae0452004c057001201141d083b9003900f600d804f051e0f2c02a8069010e486c378803d000a003416b810d00ea035a01ec08706760d8c22e8505009a146401e811500e22dc489c8b450da604cc671927700c901c616b800c804b0144022825301ce089c011c30d1d31007e07282d7004a008c00f406fa3ea486c2d88c30806b01dc01a4067810600d2026c04d00690186033803480030a640004031853200c2021c0430069017e38a803480bb4ed401a4059817200d202ad2cf006901061578034807f0a9401a4027810e00ea00cc00f000b00040138a5f003200fc0768041000a01545b88059266601e42a681e307462d3a02cc03f157d01561b280bb157d001600280610031001602a80ed007e00640028371029e026202ac0ed00324ccc000404180822db2027d333006900fe002804f007e2d5c1d08005009e00fc5ab81770082017c02b8b7d09661fdc0c98a5f0da604146f1403f800a013c02f803f1656015c00c93330149013e52f8041010e2dc440c8b6c8083006498f807a8033027400c807e804f2dcc002c005010e0dd452f800500fe05ec02b8027020a0b640684027800a05ec52f807f06a601f2002c005169e157c0bd808700ae0c6c02392b301522e72002c03f000a0f2c591400582f6044c054800507422afa011c3bd0792009c4268022807317c40e6811c80330b6402b4013a56600dc01f8013007206040b192bb0226147402094cb00310106039804f125e05a201cc01307fe006602681388027004c00c92b7007201c400040398026006495b8039026e04842af8505010e4af4116800100ae01fc5f58089229226740204039800e053c95e800f010e016200cc013026e058c0438ca106e1004e2af80370026058c08992b7288e399c043837506e2000400c8203039e0a5a009c069006e00e495b82210b6216d400d8037029e004c1de8113232a125411f4039a57a157c09b92b300d200dc01f843f00ba17fc246848700de001c0d881af211e074c2518055052e00e2037c43f0226045c95684a300dd01d607a8080809b022c03a851f0a2a14740fb921b091a159c089800d009a231c042408b80ea07dc28e844b088a4f5437080838baa010a03ac03f0a3a147c041931f00e9020e039808280ff003403f82d716b102261cc807705bd021655f8b031496027c0068c1d15f5020e37880e280f71cd403986f1020101e6101802b079206ec01b81e080ef098c14b400380d2000a039d21b0aca157c246407184020352008c0bf002101ae304805080d302f400d4013a47a004a033c09b04ca0712032d3e3010a) (ReplayFast.packedGroup 4 0x368003257a000c0008087008d00060008005015a000c000808703ee009c0318031006a00e2002c28f00060004043803100cd0006043801b0006005495e85d5257600a4024802d00760004021801700be013c02e951105ee19ec1b880110b49000e00d8009029e000c00d800904060f240fb898b006e0a5c0098007000a0dc490d91f5001e0ca42d8881d011e0082004c069010e002400580190006004c00d82090d0a47140b88125006e1a4400080608017000c009800b2436014a005c0030026006c8e2806e8013000c08980030676004c07f801b06c625d4004800f00ae000489c8b71009e01740a38615062a21fc462921b08b210842f38b628013000c009806e8007006c004814f00d2002400d8003003208243e6800123b21f2c02040038006002400d8103010e1bc2001c00900360034a00800512ba0074001800b04a600ba006c001003600241ff81f700460014043828f00aa016c00f8e250019007e00d800902060ffc1ab801e8047082493187cd2952476402c828f03890076025892a8013000400d8009131605ec37888b70f960f2401580692812010405880250009002600081f7003600f414b808700d2013c004800506e2003c0228325007e0074401803301ce014411382530045007637884f500d60032004c08700d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33747 : (runProg 6 (evenMask 217) (s33747,get4 s33747 0) p33747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h70 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3293 127),(R Z7300 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z4842 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5649,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6562,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3572,(R Z7472 u104 104),(R u1 Z199 1)⟩,⟨Z1084,Z4999,Z1084,Z1084⟩,⟨(R u102 Z1967 102),Z5854,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2815 63),(R Z6713 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u26 Z462 26),Z3759,Z7730,(R u26 Z462 26)⟩,⟨(R u26 Z1294 26),(R (R Z5175 u42 42) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2240,(R Z6099 u70 70),Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z6847,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4734 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R Z5311 u84 84),Z1478,Z1478⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨Z3194,(R Z7029 u70 70),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3325,Z7340,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z4881,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z6600,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z273 u38 38),Z3632,Z7596,(R Z273 u38 38)⟩,⟨Z1155,(R (R Z5040 u42 42) u106 106),Z1155,Z1155⟩,⟨Z2015,(R Z5956 u70 70),Z2015,Z2015⟩,⟨Z2870,Z6739,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z531 15),Z3810,Z7768,(R u15 Z531 15)⟩,⟨Z1364,(R Z5197 u84 84),Z1364,Z1364⟩,⟨Z2287,(R Z6143 u104 104),Z2287,Z2287⟩,⟨Z3082,(R Z6917 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z691,Z4755,Z691,Z691⟩,⟨(R u26 Z1506 26),(R (R Z5397 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2512 49),Z6440,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3215,Z7071,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,Z7360,(R u1 Z90 1)⟩,⟨(R Z969 u81 81),Z4901,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z1847 100),Z5749,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),(R Z6639 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3683,Z7647,Z353⟩,⟨(R u24 Z1190 24),(R Z5069 u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6780,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,⟨(R u26 Z1397 26),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2330,Z6249,Z2330,Z2330⟩,⟨Z3109,(R Z6943 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1530,(R (R Z5457 u42 42) u106 106),Z1530,Z1530⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6484,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3241 63),Z7115,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z149,Z3500,Z7421,Z149⟩,⟨Z1048,(R Z4933 u84 84),Z1048,Z1048⟩,⟨Z1885,(R (R Z5838 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u102 Z2782 102),Z6680,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,Z7681,(R u1 Z414 1)⟩,⟨(R u24 Z1207 24),Z5134,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2189,(R Z6060 u70 70),Z2189,Z2189⟩,⟨Z2966,Z6824,Z2966,Z2966⟩⟩,⟨⟨Z606,Z3885,Z606,Z606⟩,⟨Z1414,(R Z5267 u84 84),Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z6302,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),(R Z6990 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4798,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5591 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6532,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3261 127),Z7144,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3297 127),Z7306,(R u1 Z7 1)⟩,⟨(R u79 Z790 79),Z4848,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5656 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,Z6567,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z213 1),Z3589,Z7486,(R u1 Z213 1)⟩,⟨(R u24 Z1091 24),Z5008,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5861,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6720 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3763,(R Z7741 u104 104),(R Z481 u42 42)⟩,⟨(R u26 Z1301 26),Z5180,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2249,Z6112,Z2249,Z2249⟩,⟨(R u127 Z3045 127),Z6876,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4740,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R (R Z5320 u42 42) u106 106),Z1482,Z1482⟩,⟨Z2471,Z6402,Z2471,Z2471⟩,⟨Z3198,(R Z7036 u70 70),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7344,(R u1 Z39 1)⟩,⟨Z934,(R (R Z4885 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1786 u36 36),Z5729,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2701 49),Z6612,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3639,Z7625,(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z5051,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2027 u104 104),Z5970,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2877 24),Z6746,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z545 79),Z3816,(R Z7825 u104 104),(R u79 Z545 79)⟩,⟨Z1375,(R Z5206 u84 84),Z1375,Z1375⟩,⟨Z2300,Z6156,Z2300,Z2300⟩,⟨Z3088,(R Z6923 u70 70),Z3088,Z3088⟩⟩,⟨⟨Z697,(R (R Z4761 u42 42) u106 106),Z697,Z697⟩,⟨Z1510,(R (R Z5401 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2517 49),Z6450,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3222,Z7095,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3439,Z7376,(R u1 Z103 1)⟩,⟨Z978,Z4910,Z978,Z978⟩,⟨(R u100 Z1854 100),(R (R Z5818 u42 42) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2745 113),(R Z6644 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3689,Z7655,Z364⟩,⟨(R u24 Z1194 24),Z5077,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2107 u42 42),Z6012,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),Z6791,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z587,Z3866,Z587,Z587⟩,⟨Z1401,(R Z5245 u84 84),Z1401,Z1401⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨Z3115,(R Z6968 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),(R Z4782 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1540,Z5463,Z1540,Z1540⟩,⟨(R u49 Z2544 49),Z6496,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),Z7119,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3517,Z7432,(R Z164 u36 36)⟩,⟨Z1057,(R (R Z4945 u42 42) u106 106),Z1057,Z1057⟩,⟨(R Z1894 u38 38),(R (R Z5842 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,Z6688,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z426 1),Z3726,(R Z7690 u104 104),(R u1 Z426 1)⟩,⟨Z1261,Z5140,Z1261,Z1261⟩,⟨Z2204,(R Z6068 u70 70),Z2204,Z2204⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨Z612,(R (R Z4095 u42 42) u106 106),Z612,Z612⟩,⟨Z1439,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1439,Z1439⟩,⟨Z2390,Z6309,Z2390,Z2390⟩,⟨(R u127 Z3154 127),(R Z6998 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z758,(R (R Z4806 u42 42) u106 106),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5605,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6538,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),(R Z7156 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3316,Z7329,(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4854,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,(R (R Z5689 u42 42) u106 106),Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z6576 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3596,Z7577,(R u65 Z238 65)⟩,⟨(R u82 Z1109 82),Z5032,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1978,Z5872,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6729 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z507 u106 106),Z3773,(R Z7751 u104 104),(R Z507 u106 106)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5188,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6122,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z6883,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4746,Z669,Z669⟩,⟨Z1495,Z5350,Z1495,Z1495⟩,⟨Z2479,Z6410,Z2479,Z2479⟩,⟨Z3202,Z7059,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z7351,(R u65 Z63 65)⟩,⟨Z941,Z4890,Z941,Z941⟩,⟨(R u100 Z1796 100),(R (R Z5733 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2712 49),Z6623,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3645,Z7632,(R u79 Z334 79)⟩,⟨Z1181,Z5055,Z1181,Z1181⟩,⟨Z2040,Z5984,Z2040,Z2040⟩,⟨Z2896,Z6767,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z556 79),Z3829,Z7844,(R u79 Z556 79)⟩,⟨Z1388,(R Z5211 u84 84),Z1388,Z1388⟩,⟨Z2313,Z6166,Z2313,Z2313⟩,⟨Z3095,(R Z6929 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z716,Z4766,Z716,Z716⟩,⟨Z1515,Z5416,Z1515,Z1515⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,Z7105,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z7382 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z988 24),Z4918,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u100 Z1864 100),(R (R Z5822 u42 42) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2768,(R Z6652 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z372 24),Z3694,(R Z7670 u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1198 24),Z5090,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2122,Z6024,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6808,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z591,Z3875,Z591,Z591⟩,⟨(R u26 Z1405 26),(R Z5254 u84 84),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2352,Z6276,Z2352,Z2352⟩,⟨Z3119,(R (R Z6975 u70 70) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z745 79),Z4787,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1547 u90 90),(R (R Z5490 u42 42) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2568 113),(R Z6508 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),Z7125,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3540,Z7442,(R u100 Z174 100)⟩,⟨(R Z1071 u81 81),Z4963,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1901 102),(R (R Z5846 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,Z6700,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z441 65),Z3739,(R Z7713 u104 104),(R u65 Z441 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5147,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2212,(R Z6080 u70 70),Z2212,Z2212⟩,⟨(R (R Z3014 u90 90) u106 106),Z6833,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z616,(R (R Z4649 u42 42) u106 106),Z616,Z616⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5296 u42 42) u84 84) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6320,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7007 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4811,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1644,(R (R Z5634 u42 42) u106 106),Z1644,Z1644⟩,⟨(R u113 Z2622 113),Z6546,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),Z7166,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,Z7333,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4858,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5700,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2679 100),Z6592,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3616,Z7587,(R Z269 u38 38)⟩,⟨Z1129,(R (R Z5036 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1999,Z5922,Z1999,Z1999⟩,⟨(R u127 Z2852 127),Z6735,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3795,Z7760,(R (R Z511 u90 90) u106 106)⟩,⟨Z1343,Z5192,Z1343,Z1343⟩,⟨(R u100 Z2277 100),Z6130,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3063 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z686,Z4750,Z686,Z686⟩,⟨Z1500,Z5370,Z1500,Z1500⟩,⟨(R Z2504 u104 104),(R Z6423 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3210,Z7065,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,(R Z7355 u104 104),(R u65 Z70 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4895,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u100 Z1800 100),Z5738,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),(R Z6631 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,Z7640,(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),(R Z5060 u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5990,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6774,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z569,Z3848,Z569,Z569⟩,⟨Z1393,(R Z5219 u84 84),Z1393,Z1393⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨Z3100,(R Z6935 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R Z721 u70 70),(R Z4771 u84 84),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u26 Z1519 26),Z5440,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),Z7109,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7395,(R u65 Z128 65)⟩,⟨Z1023,(R Z4924 u84 84),Z1023,Z1023⟩,⟨(R u100 Z1868 100),Z5833,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2777 u38 38),Z6667,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3701,Z7675,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z5116,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2131 u106 106),(R Z6040 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6818,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,⟨(R u26 Z1409 26),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6290,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3123,(R Z6981 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z749 79),Z4793,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1552 u90 90),Z5496,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2573 113),Z6524,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),Z7134,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3563,Z7450,(R u100 Z185 100)⟩,⟨Z1076,Z4987,Z1076,Z1076⟩,⟨Z1923,(R (R Z5850 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u102 Z2799 102),Z6707,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3746,Z7720,(R u65 Z450 65)⟩,⟨(R Z1287 u81 81),Z5169,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2229,(R Z6092 u70 70),Z2229,Z2229⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4661 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5307 u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6332,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3185,(R (R Z7018 u70 70) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z766 15),Z4834,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1654 u88 88),Z5639,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3273 63),Z7172,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3294 127),Z7302,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4844,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5650,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6563,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3574,(R Z7473 u104 104),(R u1 Z200 1)⟩,⟨Z1085,Z5000,Z1085,Z1085⟩,⟨(R (R u102 Z1971 102) u104 104),Z5855,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2820 63),(R Z6715 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u26 Z465 26),Z3760,Z7731,(R u26 Z465 26)⟩,⟨(R u26 Z1295 26),(R (R Z5176 u42 42) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2241,(R Z6100 u70 70),Z2241,Z2241⟩,⟨(R u63 Z3035 63),(R Z6864 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4735,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R Z5312 u84 84),Z1479,Z1479⟩,⟨Z2465,Z6344,Z2465,Z2465⟩,⟨Z3195,(R Z7032 u70 70),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z7341,Z35⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4882,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1782,Z5707,Z1782,Z1782⟩,⟨(R u100 Z2690 100),(R Z6603 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,Z7604,(R u15 Z308 15)⟩,⟨Z1167,(R (R Z5041 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2016,Z5959,Z2016,Z2016⟩,⟨Z2871,(R Z6741 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z539 79),Z3811,Z7792,(R u79 Z539 79)⟩,⟨Z1366,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1366,Z1366⟩,⟨(R u100 Z2288 100),(R Z6144 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3085,(R Z6920 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z692,Z4756,Z692,Z692⟩,⟨(R u26 Z1507 26),(R (R Z5398 u42 42) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),Z6442,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,(R Z7075 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,Z7361,(R u1 Z91 1)⟩,⟨(R u24 Z975 24),Z4902,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u100 Z1848 100),Z5750,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),(R Z6640 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3684,Z7649,Z354⟩,⟨(R u24 Z1191 24),(R Z5070 u84 84),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2102,(R Z6003 u104 104),Z2102,Z2102⟩,⟨(R u49 Z2921 49),Z6781,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z581,Z3861,Z581,Z581⟩,⟨(R u26 Z1398 26),(R Z5241 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2338,Z6251,Z2338,Z2338⟩,⟨Z3111,(R Z6944 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z731 15),(R Z4778 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,Z5458,Z1534,Z1534⟩,⟨Z2541,Z6488,Z2541,Z2541⟩,⟨(R u63 Z3242 63),Z7116,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z7422,Z158⟩,⟨Z1051,(R Z4934 u84 84),Z1051,Z1051⟩,⟨Z1886,(R (R Z5839 u42 42) u106 106),Z1886,Z1886⟩,⟨Z2783,Z6683,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z415 1),Z3722,Z7685,(R u1 Z415 1)⟩,⟨(R u24 Z1208 24),Z5135,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2191,(R Z6062 u70 70),Z2191,Z2191⟩,⟨(R u26 Z2972 26),Z6826,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z607,Z3886,Z607,Z607⟩,⟨Z1426,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1426,Z1426⟩,⟨(R u102 Z2383 102),Z6304,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3151 127),(R Z6991 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4800,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5600,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6534,Z2594,Z2594⟩,⟨(R u127 Z3262 127),Z7151,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3298 127),Z7320,(R u1 Z8 1)⟩,⟨(R u79 Z791 79),Z4851,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),Z6568,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,Z7488,(R u65 Z232 65)⟩,⟨(R u24 Z1092 24),Z5009,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5864,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2837 127),(R (R Z6724 u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z486,Z3764,Z7743,Z486⟩,⟨(R u26 Z1304 26),Z5183,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2252,Z6118,Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z6879,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4743,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5324,Z1490,Z1490⟩,⟨Z2475,Z6404,Z2475,Z2475⟩,⟨Z3199,Z7056,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7346 u104 104),(R u1 Z40 1)⟩,⟨Z938,(R (R Z4886 u42 42) u106 106),Z938,Z938⟩,⟨(R Z1787 u36 36),Z5730,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2705 49),Z6616,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3641,Z7628,(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z5052,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2028 u104 104),Z5972,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u24 Z2878 24),Z6747,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3817,(R Z7830 u104 104),(R u79 Z550 79)⟩,⟨Z1376,(R Z5207 u84 84),Z1376,Z1376⟩,⟨Z2301,Z6158,Z2301,Z2301⟩,⟨Z3091,(R Z6924 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z703,Z4762,Z703,Z703⟩,⟨(R u26 Z1511 26),(R (R Z5402 u42 42) u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2518 49),Z6452,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3223,Z7096,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R Z7378 u104 104),(R u1 Z104 1)⟩,⟨Z979,(R (R Z4914 u42 42) u106 106),Z979,Z979⟩,⟨(R u100 Z1858 100),(R (R Z5819 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2750,(R Z6647 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z3690,Z7662,(R u24 Z365 24)⟩,⟨(R u24 Z1195 24),(R (R Z5081 u42 42) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2108 u42 42),Z6016,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6792,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z588,Z3868,Z588,Z588⟩,⟨Z1402,(R Z5246 u84 84),Z1402,Z1402⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3116,(R Z6969 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z742 79),(R Z4783 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1541,(R (R Z5481 u42 42) u106 106),Z1541,Z1541⟩,⟨(R u49 Z2546 49),Z6500,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),Z7120,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3519,Z7433,(R Z165 u36 36)⟩,⟨Z1058,Z4950,Z1058,Z1058⟩,⟨(R Z1896 u38 38),(R (R Z5843 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),Z6692,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,Z7694,(R u65 Z434 65)⟩,⟨Z1273,(R (R Z5141 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2205,(R Z6072 u70 70),Z2205,Z2205⟩,⟨Z3002,Z6830,Z3002,Z3002⟩⟩,⟨⟨Z613,(R (R Z4096 u42 42) u106 106),Z613,Z613⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5293 u42 42) u84 84) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u102 Z2394 102),Z6310,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),(R Z6999 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4807,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6540,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R Z7157 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7330,(R u65 Z19 65)⟩,⟨Z810,Z4855,Z810,Z810⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5690 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2672 u36 36),Z6580,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z7581 u104 104),(R u65 Z239 65)⟩,⟨Z1111,Z5033,Z1111,Z1111⟩,⟨Z1980,Z5882,Z1980,Z1980⟩,⟨(R u127 Z2847 127),(R Z6730 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3774,(R Z7752 u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 (R Z1312 u18 18) 26),Z5189,(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R Z2265 u42 42),Z6124,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6885 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4747,Z671,Z671⟩,⟨Z1496,Z5352,Z1496,Z1496⟩,⟨(R Z2501 u104 104),Z6412,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3203,Z7060,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3372,Z7352,(R u82 (R u65 Z64 65) 82)⟩,⟨Z943,Z4891,Z943,Z943⟩,⟨(R u100 Z1797 100),(R (R Z5734 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2713 49),Z6624,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3647,Z7633,(R u79 Z335 79)⟩,⟨(R u24 Z1183 24),Z5056,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2050,Z5985,Z2050,Z2050⟩,⟨(R Z2906 u104 104),Z6768,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3830,Z7846,(R u79 Z557 79)⟩,⟨Z1389,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1389,Z1389⟩,⟨Z2314,Z6167,Z2314,Z2314⟩,⟨Z3096,(R Z6930 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R Z718 u70 70),Z4767,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1516,Z5431,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6464,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,Z7106,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,Z7390,(R u65 Z118 65)⟩,⟨(R u24 Z989 24),Z4919,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5823,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6656,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3696,(R Z7671 u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨(R u24 Z1199 24),Z5091,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2125,Z6027,Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6815,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z593,Z3876,Z593,Z593⟩,⟨(R u26 Z1406 26),(R Z5255 u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2358,Z6280,Z2358,Z2358⟩,⟨Z3120,(R Z6977 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z746 79),Z4788,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1548 u90 90),(R (R Z5491 u42 42) u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2569 113),Z6512,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),Z7126,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3546,Z7443,(R u100 Z176 100)⟩,⟨(R Z1072 u81 81),Z4980,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1905 102),(R (R Z5847 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),Z6702,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,(R Z7715 u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5165 u42 42) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2214,(R Z6084 u70 70),Z2214,Z2214⟩,⟨(R (R Z3015 u90 90) u106 106),Z6835,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z617,(R (R Z4653 u42 42) u106 106),Z617,Z617⟩,⟨(R Z1445 u84 84),(R (R (R Z5297 u42 42) u84 84) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4812,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1645,(R (R Z5635 u42 42) u106 106),Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),Z7169,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,Z7335,(R u65 Z24 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R Z4876 u42 42) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5701,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u100 Z2681 100),Z6595,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3618,(R Z7590 u104 104),(R Z270 u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z5037 u42 42) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2001,(R Z5926 u104 104),Z2001,Z2001⟩,⟨Z2855,Z6736,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3797,Z7761,(R u15 Z518 15)⟩,⟨Z1350,(R Z5193 u84 84),Z1350,Z1350⟩,⟨Z2278,Z6132,Z2278,Z2278⟩,⟨Z3071,(R Z6898 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z688,(R Z4751 u84 84),Z688,Z688⟩,⟨(R u26 Z1501 26),Z5371,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2505 u104 104),Z6428,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3212,Z7066,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3378,Z7356,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z965 u81 81) u84 84),Z4898,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1808,Z5740,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z6632 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3663,Z7641,(R u79 Z344 79)⟩,⟨(R u24 Z1187 24),(R Z5061 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5991,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6776,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,⟨Z1394,(R Z5220 u84 84),Z1394,Z1394⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨Z3106,(R Z6936 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R Z722 u70 70),(R Z4772 u84 84),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1520,Z5443,Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z6473,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R Z7111 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,Z7396,(R u65 Z129 65)⟩,⟨Z1025,(R Z4926 u84 84),Z1025,Z1025⟩,⟨(R (R u100 Z1869 100) u104 104),Z5834,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2778 u38 38),Z6668,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3703,Z7678,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1203 24),Z5123,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2133 u106 106),(R Z6044 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z602,Z3882,Z602,Z602⟩,⟨(R u26 Z1410 26),(R Z5264 u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6292,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),(R Z6982 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4795,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5503,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6525,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3258 127),Z7135,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3564,Z7451,(R Z188 u84 84)⟩,⟨(R u24 Z1078 24),Z4988,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1955 102),(R (R Z5851 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2801,Z6708,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z452 65),Z3749,Z7724,(R u65 Z452 65)⟩,⟨(R u26 Z1289 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2236,(R Z6094 u70 70),Z2236,Z2236⟩,⟨(R u63 Z3019 63),(R Z6841 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4665 u42 42) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1468,(R Z5308 u84 84),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,(R (R Z7019 u70 70) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z767 15),Z4835,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1655,Z5643,Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3274 63),Z7295,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3295 127),Z7304,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4845,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5651,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z6564,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z201 1),Z3575,Z7476,(R u1 Z201 1)⟩,⟨Z1086,Z5004,Z1086,Z1086⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5857,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u63 Z2821 63),(R Z6718 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u26 Z471 26),Z3761,Z7732,(R u26 Z471 26)⟩,⟨(R u26 Z1298 26),(R (R Z5177 u42 42) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨(R u63 Z3036 63),(R Z6867 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4738,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,Z5315,Z1480,Z1480⟩,⟨Z2466,Z6347,Z2466,Z2466⟩,⟨Z3196,(R Z7034 u70 70),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z7342,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4883 u42 42) u106 106),Z917,Z917⟩,⟨Z1783,(R (R Z5725 u42 42) u106 106),Z1783,Z1783⟩,⟨(R Z2695 u84 84),(R Z6604 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,(R Z7616 u104 104),(R u15 Z309 15)⟩,⟨Z1168,Z5042,Z1168,Z1168⟩,⟨(R Z2024 u104 104),Z5960,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2872 24),Z6743,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z543 79),Z3813,Z7796,(R u79 Z543 79)⟩,⟨Z1369,(R Z5204 u84 84),Z1369,Z1369⟩,⟨(R Z2291 u106 106),Z6148,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,(R Z6921 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨Z1508,(R (R Z5399 u42 42) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z6444,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z7080,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z7368,(R u1 Z92 1)⟩,⟨(R u24 Z976 24),Z4903,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1852 100),Z5751,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2743 113),(R Z6642 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3686,Z7651,(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),(R Z5071 u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2104 u42 42),(R Z6004 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2926 49),(R Z6786 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z585,Z3863,Z585,Z585⟩,⟨Z1399,(R Z5243 u84 84),Z1399,Z1399⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨Z3112,(R Z6961 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z735 15),(R Z4780 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1535,Z5460,Z1535,Z1535⟩,⟨(R u49 Z2542 49),Z6492,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3247 63),Z7117,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z162,Z3506,Z7429,Z162⟩,⟨Z1052,(R Z4935 u84 84),Z1052,Z1052⟩,⟨Z1891,(R (R Z5840 u42 42) u106 106),Z1891,Z1891⟩,⟨(R u102 Z2787 102),Z6684,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3724,Z7686,(R u1 Z421 1)⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨Z2192,(R Z6063 u70 70),Z2192,Z2192⟩,⟨(R u26 Z2978 26),Z6827,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨Z1427,(R Z5288 u84 84),Z1427,Z1427⟩,⟨(R u102 Z2388 102),Z6306,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3152 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4801,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5601 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6535,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3263 127),(R Z7153 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3299 127),Z7322,(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R (R Z4852 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,Z6572,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3594,Z7567,(R u65 Z233 65)⟩,⟨Z1096,Z5010,Z1096,Z1096⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5869,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6726 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z496,Z3765,Z7746,Z496⟩,⟨(R u26 Z1307 26),Z5186,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2261,Z6120,Z2261,Z2261⟩,⟨(R u127 Z3050 127),Z6881,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4744 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5341,Z1491,Z1491⟩,⟨Z2477,Z6406,Z2477,Z2477⟩,⟨Z3200,Z7057,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z7348,(R u1 Z42 1)⟩,⟨Z939,(R (R Z4887 u42 42) u106 106),Z939,Z939⟩,⟨(R Z1788 u36 36),Z5731,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6618,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3642,Z7630,(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),Z5053,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨Z2880,Z6764,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R Z7831 u104 104),(R u79 Z551 79)⟩,⟨Z1381,(R Z5209 u84 84),Z1381,Z1381⟩,⟨Z2302,Z6160,Z2302,Z2302⟩,⟨Z3093,(R (R Z6925 u70 70) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨(R u26 Z1512 26),Z5412,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2520 49),Z6454,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3224,(R Z7100 u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z7380 u104 104),(R u65 Z115 65)⟩,⟨Z980,Z4916,Z980,Z980⟩,⟨(R u100 Z1859 100),(R (R Z5820 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2753,(R Z6648 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z366,Z3691,(R Z7667 u104 104),Z366⟩,⟨(R u24 Z1196 24),Z5084,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2109,Z6020,Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z6806,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z589,Z3873,Z589,Z589⟩,⟨Z1403,(R Z5247 u84 84),Z1403,Z1403⟩,⟨Z2348,(R Z6268 u104 104),Z2348,Z2348⟩,⟨Z3117,(R Z6970 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z743 79),Z4784,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1542,(R (R Z5488 u42 42) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6504,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R Z7121 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3524,(R Z7437 u104 104),(R Z166 u36 36)⟩,⟨Z1059,Z4955,Z1059,Z1059⟩,⟨(R u102 Z1899 102),(R (R Z5844 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2792,Z6696,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z437 65),Z3733,Z7695,(R u65 Z437 65)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨Z2210,(R (R Z6075 u70 70) u104 104),Z2210,Z2210⟩,⟨(R Z3012 u106 106),Z6831,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z614,(R Z4121 u84 84),Z614,Z614⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5294 u42 42) u84 84) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2397 u106 106),Z6312,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7000 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4809,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u24 Z1617 24),(R (R Z5625 u42 42) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),(R Z6543 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),Z7161,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7331,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4856,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5692 u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2673 u36 36),Z6584,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z261,Z3614,Z7585,Z261⟩,⟨(R u82 Z1120 82),Z5034,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1983,Z5890,Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z6732,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3793,(R Z7753 u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5190,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u100 Z2273 100),Z6126,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3061 127),(R Z6889 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z680,Z4748,Z680,Z680⟩,⟨Z1497,(R (R Z5356 u42 42) u106 106),Z1497,Z1497⟩,⟨(R Z2502 u104 104),Z6416,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3208,(R Z7061 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,Z7353,(R u65 Z65 65)⟩,⟨Z960,Z4892,Z960,Z960⟩,⟨(R u100 Z1798 100),(R (R Z5735 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2717 49),Z6627,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3649,(R Z7636 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1184 24),(R Z5057 u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5986,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),Z6769,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z565,Z3842,Z7848,Z565⟩,⟨Z1390,(R Z5216 u84 84),Z1390,Z1390⟩,⟨Z2317,Z6168,Z2317,Z2317⟩,⟨Z3097,(R Z6931 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R Z719 u70 70),(R Z4768 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u26 Z1517 26),Z5432,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2527 113),(R Z6467 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,Z7107,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7391,(R u65 Z126 65)⟩,⟨Z990,(R Z4921 u84 84),Z990,Z990⟩,⟨(R (R u100 Z1866 100) u104 104),Z5824,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2775,Z6660,Z2775,Z2775⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3697,(R Z7672 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u24 Z1200 24),(R (R Z5095 u42 42) u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2128,Z6028,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6816,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z594,Z3879,Z594,Z594⟩,⟨(R u26 Z1407 26),(R Z5256 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2364,Z6284,Z2364,Z2364⟩,⟨Z3121,(R Z6979 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z747 79),Z4791,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1549 u90 90),(R (R Z5492 u42 42) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6516,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3255 127),Z7127,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3551,(R Z7446 u104 104),(R u100 Z180 100)⟩,⟨(R Z1074 u81 81),Z4983,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1906 102),(R (R Z5848 u42 42) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6703,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3742,(R Z7716 u104 104),(R u65 Z447 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5166,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2217,(R Z6088 u70 70),Z2217,Z2217⟩,⟨(R (R Z3016 u90 90) u106 106),Z6836,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z618,(R (R Z4657 u42 42) u106 106),Z618,Z618⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5298 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6324 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,(R (R Z7016 u70 70) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z764 15),Z4827,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1651,(R (R Z5636 u42 42) u106 106),Z1651,Z1651⟩,⟨(R u113 Z2624 113),Z6551,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3271 63),Z7170,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R Z7336 u104 104),(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),Z4878,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5702,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2684,Z6596,Z2684,Z2684⟩⟩,⟨⟨(R Z271 u38 38),Z3619,Z7594,(R Z271 u38 38)⟩,⟨(R u24 Z1133 24),(R (R Z5038 u42 42) u106 106),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2002,Z5942,Z2002,Z2002⟩,⟨Z2859,Z6737,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3799,Z7766,(R u15 Z519 15)⟩,⟨Z1362,(R Z5195 u84 84),Z1362,Z1362⟩,⟨(R u100 Z2285 100),Z6136,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3073,(R Z6899 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z689,Z4752,Z689,Z689⟩,⟨Z1503,Z5372,Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6432,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3213,Z7067,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z7357,Z88⟩,⟨(R (R Z966 u81 81) u84 84),Z4899,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1817,Z5747,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R Z6635 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3665,Z7642,(R u79 Z346 79)⟩,⟨(R u24 Z1188 24),(R Z5062 u84 84),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),Z6777,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z578,Z3858,Z578,Z578⟩,⟨(R u26 Z1395 26),(R Z5235 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨Z3107,(R (R Z6939 u70 70) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R Z723 u70 70),(R Z4773 u84 84),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1528,(R (R Z5447 u42 42) u106 106),Z1528,Z1528⟩,⟨(R u113 Z2534 113),Z6474,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z7112,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,Z7397,(R u65 Z130 65)⟩,⟨Z1027,(R Z4929 u84 84),Z1027,Z1027⟩,⟨(R (R u100 Z1870 100) u104 104),Z5835,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2779 u38 38),Z6672,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3704,Z7679,(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1204 24),Z5124,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2134 u106 106),(R Z6052 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z6821,Z2961,Z2961⟩⟩,⟨⟨Z604,Z3883,Z604,Z604⟩,⟨Z1412,(R Z5265 u84 84),Z1412,Z1412⟩,⟨(R u102 Z2376 102),Z6298,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3128 63),(R (R Z6985 u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4796,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5506,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6527,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),Z7136,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z194,Z3566,Z7465,Z194⟩,⟨(R u24 Z1079 24),Z4989,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1956 102),(R (R Z5852 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,Z6711,Z2806,Z2806⟩⟩,⟨⟨Z455,Z3756,Z7725,Z455⟩,⟨(R u26 Z1291 26),(R (R Z5173 u42 42) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2237,(R Z6095 u70 70),Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z6845,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4669 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R Z5309 u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6338,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3189,(R (R Z7020 u70 70) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z768 15),Z4836,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),Z5647,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z6559,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),Z7297,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3296 127),Z7305,(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z4846,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5655,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2656,Z6566,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z207 1),Z3579,Z7484,(R u1 Z207 1)⟩,⟨(R u24 Z1090 24),(R (R Z5005 u42 42) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5859,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6719 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u26 Z476 26),Z3762,Z7739,(R u26 Z476 26)⟩,⟨(R u26 Z1300 26),Z5179,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z6868 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4739,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,Z5316,Z1481,Z1481⟩,⟨Z2468,Z6348,Z2468,Z2468⟩,⟨Z3197,(R Z7035 u70 70),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7343,(R u1 Z37 1)⟩,⟨Z922,(R (R Z4884 u42 42) u106 106),Z922,Z922⟩,⟨Z1785,Z5728,Z1785,Z1785⟩,⟨Z2700,Z6608,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3637,(R Z7617 u104 104),(R u15 Z315 15)⟩,⟨Z1174,Z5047,Z1174,Z1174⟩,⟨(R Z2025 u104 104),Z5968,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2875 24),Z6745,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z544 79),Z3814,(R Z7824 u104 104),(R u79 Z544 79)⟩,⟨Z1371,(R Z5205 u84 84),Z1371,Z1371⟩,⟨Z2295,Z6152,Z2295,Z2295⟩,⟨Z3087,(R Z6922 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z695,Z4760,Z695,Z695⟩,⟨Z1509,(R (R Z5400 u42 42) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2516 49),Z6448,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3221,Z7081,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,Z7374,(R u1 Z101 1)⟩,⟨(R u24 Z977 24),(R Z4904 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1853 100),(R (R Z5817 u42 42) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2744 113),(R Z6643 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3688,(R Z7653 u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1193 24),(R Z5072 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2105 u42 42),Z6008,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2929 49),Z6790,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z586,Z3864,Z586,Z586⟩,⟨Z1400,(R Z5244 u84 84),Z1400,Z1400⟩,⟨Z2344,Z6256,Z2344,Z2344⟩,⟨Z3113,(R (R Z6964 u70 70) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z737 15),(R Z4781 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1536,Z5461,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6494,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),Z7118,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3510,Z7431,(R Z163 u36 36)⟩,⟨Z1053,Z4941,Z1053,Z1053⟩,⟨(R Z1893 u38 38),(R (R Z5841 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2789 102),Z6687,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3725,Z7687,(R u1 Z424 1)⟩,⟨(R u26 Z1236 26),Z5137,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2203,(R Z6064 u70 70),Z2203,Z2203⟩,⟨(R Z2986 u42 42),Z6828,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z611,(R (R Z4093 u42 42) u106 106),Z611,Z611⟩,⟨Z1430,(R Z5289 u84 84),Z1430,Z1430⟩,⟨(R u102 Z2389 102),Z6308,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3153 127),(R Z6995 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4802,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5604,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6536,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3264,(R Z7155 u104 104),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3300 127),Z7324,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z4853,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5684,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6575 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R Z7571 u104 104),(R u65 Z237 65)⟩,⟨(R u82 Z1107 82),(R (R Z5029 u42 42) u106 106),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1977,Z5870,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6728 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3767,(R Z7749 u104 104),(R Z506 u90 90)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5187,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6121,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3051 127),Z6882,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4745,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R (R Z5345 u42 42) u106 106),Z1494,Z1494⟩,⟨Z2478,Z6408,Z2478,Z2478⟩,⟨Z3201,Z7058,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7350,(R u1 Z44 1)⟩,⟨Z940,(R (R Z4888 u42 42) u106 106),Z940,Z940⟩,⟨(R Z1789 u36 36),(R (R Z5732 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6620,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3644,Z7631,(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),Z5054,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2039,Z5980,Z2039,Z2039⟩,⟨Z2886,Z6766,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z555 79),Z3828,(R Z7832 u104 104),(R u79 Z555 79)⟩,⟨Z1387,(R Z5210 u84 84),Z1387,Z1387⟩,⟨Z2303,Z6164,Z2303,Z2303⟩,⟨Z3094,(R Z6927 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z710,Z4765,Z710,Z710⟩,⟨(R u26 Z1513 26),Z5415,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,Z7104,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z7381 u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z987 24),Z4917,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u100 Z1860 100),(R (R Z5821 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2755,(R Z6651 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u24 Z369 24),Z3692,(R Z7668 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1197 24),Z5085,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2121,Z6022,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6807,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,⟨Z1404,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1404,Z1404⟩,⟨Z2351,Z6272,Z2351,Z2351⟩,⟨Z3118,(R Z6971 u70 70),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z744 79),Z4786,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1546,(R (R Z5489 u42 42) u106 106),Z1546,Z1546⟩,⟨(R u49 Z2549 49),(R Z6507 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),Z7122,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3525,Z7441,(R Z167 u36 36)⟩,⟨Z1063,(R (R Z4959 u42 42) u106 106),Z1063,Z1063⟩,⟨(R u102 Z1900 102),(R (R Z5845 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z6699,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7709,(R u65 Z440 65)⟩,⟨Z1280,Z5145,Z1280,Z1280⟩,⟨Z2211,(R (R Z6076 u70 70) u104 104),Z2211,Z2211⟩,⟨(R Z3013 u90 90),(R Z6832 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z615,(R (R Z4621 u42 42) u106 106),Z615,Z615⟩,⟨(R Z1443 u90 90),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨(R u127 Z3164 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4810,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,Z5630,Z1629,Z1629⟩,⟨(R u113 Z2621 113),(R Z6544 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3268 63),Z7162,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7332,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4857,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5695,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩⟩,⟨⟨Z268,Z3615,Z7586,Z268⟩,⟨(R (R Z1126 u70 70) u88 88),Z5035,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z1984,Z5918,Z1984,Z1984⟩,⟨(R u127 Z2850 127),Z6733,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3794,Z7757,(R (R Z510 u90 90) u106 106)⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨(R u100 Z2276 100),Z6128,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3062 127),(R Z6890 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,Z4749,Z682,Z682⟩,⟨Z1499,Z5360,Z1499,Z1499⟩,⟨Z2503,Z6420,Z2503,Z2503⟩,⟨Z3209,Z7063,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3375,Z7354,(R u82 (R u65 Z69 65) 82)⟩,⟨Z961,Z4894,Z961,Z961⟩,⟨(R u100 Z1799 100),(R (R Z5737 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,Z7638,(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),(R Z5058 u84 84),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5988,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6772 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z567,Z3847,Z7852,Z567⟩,⟨Z1392,(R Z5218 u84 84),Z1392,Z1392⟩,⟨Z2319,Z6236,Z2319,Z2319⟩,⟨Z3099,(R Z6934 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z720,(R Z4769 u84 84),Z720,Z720⟩,⟨(R u26 Z1518 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2528 113),(R Z6468 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,Z7108,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7393,(R u65 Z127 65)⟩,⟨(R Z994 u18 18),(R Z4922 u84 84),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5828,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2776 u38 38),Z6664,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3699,Z7673,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1201 24),Z5099,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2130 u106 106),(R Z6032 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6817,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z595,Z3880,Z595,Z595⟩,⟨(R u26 Z1408 26),(R Z5257 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6288,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3122,(R Z6980 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4792 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1551 u90 90),(R (R Z5493 u42 42) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2572 113),Z6522,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R Z7130 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3553,Z7448,(R u100 Z182 100)⟩,⟨(R Z1075 u81 81),(R (R Z4984 u42 42) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1911,(R (R Z5849 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u102 Z2798 102),Z6704,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3745,(R Z7717 u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5168,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2219,(R Z6090 u70 70),Z2219,Z2219⟩,⟨(R (R Z3017 u90 90) u106 106),Z6837,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4660 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R Z5300 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6328,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,(R (R Z7017 u70 70) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4831 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1653 u88 88),(R (R Z5637 u42 42) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z6552,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3272 63),Z7171,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,Z7338,(R u65 Z28 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4880,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5704,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2685 100),Z6599,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3620,Z7595,(R Z272 u38 38)⟩,⟨Z1141,(R (R Z5039 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2003,(R Z5954 u70 70),Z2003,Z2003⟩,⟨Z2860,Z6738,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3800,Z7767,(R u15 Z524 15)⟩,⟨Z1363,(R Z5196 u84 84),Z1363,Z1363⟩,⟨(R u100 Z2286 100),Z6140,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3079,(R Z6900 u70 70),Z3079,Z3079⟩⟩,⟨⟨Z690,Z4753,Z690,Z690⟩,⟨Z1504,(R (R Z5390 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6438,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,Z7070,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,Z7359,(R u1 Z89 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4900,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u100 Z1846 100),Z5748,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2733 113),(R Z6636 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3666,(R Z7645 u104 104),Z349⟩,⟨(R u24 Z1189 24),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2095,Z5996,Z2095,Z2095⟩,⟨Z2912,Z6778,Z2912,Z2912⟩⟩,⟨⟨Z579,Z3859,Z579,Z579⟩,⟨(R u26 Z1396 26),(R Z5236 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2329,Z6248,Z2329,Z2329⟩,⟨Z3108,(R Z6941 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z727 15),(R Z4776 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1529,Z5451,Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6476,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),Z7113,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z7416 u104 104),Z141⟩,⟨Z1046,(R (R (R Z4930 u42 42) u84 84) u106 106),Z1046,Z1046⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨Z2781,Z6676,Z2781,Z2781⟩⟩,⟨⟨Z406,Z3716,Z7680,Z406⟩,⟨(R u24 Z1205 24),Z5127,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2135,(R Z6056 u70 70),Z2135,Z2135⟩,⟨Z2965,(R Z6822 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z605,Z3884,Z605,Z605⟩,⟨Z1413,(R Z5266 u84 84),Z1413,Z1413⟩,⟨Z2377,Z6300,Z2377,Z2377⟩,⟨(R u63 Z3138 63),(R Z6989 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4797,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5507,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6528,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3260 127),(R Z7138 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3569,(R Z7471 u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1080 24),(R (R Z4995 u42 42) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1958 102),Z5853,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2814 63),Z6712,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3758,Z7728,Z459⟩,⟨(R u26 Z1292 26),(R (R Z5174 u42 42) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2238,(R Z6096 u70 70),Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6846,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4733,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5310 u84 84),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6340,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3191,(R (R Z7021 u70 70) u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z785 79),Z4838,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1657 u88 88),Z5648,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z6560,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),Z7298,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33747 ok33747)
